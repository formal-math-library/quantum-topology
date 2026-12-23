/-
Every marking bundle of Kronheimer and Mrowka is given by a submanifold.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.DualMarking
import Canon.Lemmas.InstantonFloer.Webs.Marking.Groupoid

/-!
# Every marking bundle is given by a submanifold

Kronheimer and Mrowka mark a bifold connection by an isomorphism from a given `SO(3)` bundle over a
region.  The second Stiefel-Whitney class of the bundle is dual to a submanifold `w`, and the marked
connections by `w` are those marked by the bundle, with the same isomorphisms.

## Main results

* `InstantonWeb.BundleMarking.exists_equivalence`: the submanifold and the equivalence.
-/

open scoped Manifold ContDiff
open Set Module CategoryTheory

namespace InstantonWeb.BundleMarking

/-- **Every marking bundle is given by a submanifold**: for each bundle `P` and each region `U` that
is open off the singular set there is a `w` such that the groupoid of the bifold connections with an
isomorphism from `P` over `U` is equivalent to that of the marked connections by `(U, w)`.  The
dimension is three, or it is four and no part of `U \ S` but the empty one is compact and open. -/
theorem exists_equivalence {n : ℕ} {M : Type*} [TopologicalSpace M] [SigmaCompactSpace M]
    [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {S U : Set M}
    {A : BifoldAtlas n (𝓡 n) M S} (P : BifoldBundle A) (hU : IsOpen (U \ S))
    (hn : n = 3 ∨ n = 4 ∧ ∀ K ⊆ U \ S, IsCompact K → IsOpen K → K = ∅) :
    ∃ w : Set M, Nonempty (Connection P U ≌ MarkedConnection A U w) :=
  have ⟨w, _, hL⟩ := GaugeAnalysis.Marking.exists_isMarking P (by lia) hU
  ⟨w, nonempty_equivalence (by simpa using hn.imp (fun h => h ▸ Nat.lt_succ_self 3) id) hL⟩

end InstantonWeb.BundleMarking
