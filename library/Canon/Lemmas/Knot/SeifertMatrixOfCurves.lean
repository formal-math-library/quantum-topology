/-
Linking numbers of curves of a surface with their push-offs.
-/
import Canon.Knot.SeifertMatrix
import Canon.Lemmas.Knot.SeifertMatrixPushOff

/-!
# The matrix of linking numbers of curves with their push-offs

Finitely many smooth closed curves of a compact surface have a matrix of linking numbers with
their small push-offs along a normal field, since each of these numbers does not depend on the
size of the push-off (`Knot.exists_eventually_curveLinkingNumber_add_smul_eq`).

## Main results

* `Knot.exists_isSeifertMatrixOfCurves`: the matrix.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The matrix of linking numbers of curves of a surface with their push-offs.**  Let `F` be a
compact smooth surface in `ℝ³` with boundary curve `C` and `ν` a smooth vector field, of length
one on `F` and orthogonal to the curves of `F`.  Then finitely many smooth closed curves of `F`
have a matrix of linking numbers with their push-offs along `ν`: the linking number of a curve
with the push-off of another by `ε` is the same for all small enough `ε > 0`. -/
theorem exists_isSeifertMatrixOfCurves (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {r : ℕ} (c : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)) (hsm : ∀ i, ContDiff ℝ ∞ (c i))
    (hper : ∀ i, Function.Periodic (c i) (2 * Real.pi)) (hcF : ∀ i t, c i t ∈ F) :
    ∃ S : Matrix (Fin r) (Fin r) ℤ, IsSeifertMatrix.OfCurves ν c S := by
  have hoff := eventually_forall_add_smul_notMem hF hint hedge hν.continuous.continuousOn hunit ho
  choose m hm using fun i j => exists_eventually_curveLinkingNumber_add_smul_eq hν hoff
    (hsm i) (hsm j) (hper i) (hper j) (hcF i) (hcF j)
  exact ⟨Matrix.of m, Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
    (hm i j).mono fun ε hε => hε.symm⟩

end Knot
