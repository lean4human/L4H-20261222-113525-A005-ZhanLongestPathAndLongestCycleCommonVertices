import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-- A finite simple graph is `k`-connected when it has more than `k` vertices and stays
connected after deleting any set of fewer than `k` vertices. -/
def ZhanLongest.IsKConnected {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((↑S : Set V)ᶜ)).Connected

/-- A detour is a path whose length is maximum among all paths of the graph. -/
def ZhanLongest.IsDetour {V : Type} {G : SimpleGraph V} {a b : V} (P : G.Walk a b) : Prop :=
  P.IsPath ∧ ∀ (c d : V) (Q : G.Walk c d), Q.IsPath → Q.length ≤ P.length

/-- A cummerbund is a cycle whose length is maximum among all cycles of the graph. -/
def ZhanLongest.IsCummerbund {V : Type} {G : SimpleGraph V} {v : V} (C : G.Walk v v) : Prop :=
  C.IsCycle ∧ ∀ (u : V) (D : G.Walk u u), D.IsCycle → D.length ≤ C.length

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ),
    2 ≤ k → ZhanLongest.IsKConnected G k →
    ∀ (a b v : V) (P : G.Walk a b) (C : G.Walk v v),
      ZhanLongest.IsDetour P → ZhanLongest.IsCummerbund C →
      k ≤ (P.support.toFinset ∩ C.support.toFinset).card
