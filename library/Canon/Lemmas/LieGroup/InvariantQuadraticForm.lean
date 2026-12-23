/-
Invariant quadratic forms on a Lie algebra as quadratic polynomials.
-/
import Canon.Lemmas.SharedLemmasB.InvariantForms
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# Invariant quadratic forms are the quadratic polynomials unchanged by the adjoint action

## Main result

* `LieGroup.InvariantQuadraticForm.exists_equiv_adjointInvariant`: an invariant quadratic form is
  given by its values `Tr(x x)`, and these are all quadratic forms unchanged by the adjoint action.
-/

open SharedLemmasB.InvariantForms
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup.InvariantQuadraticForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The values of an invariant quadratic form are those of a bilinear form. -/
theorem exists_bilinForm (P : InvariantQuadraticForm I G) :
    ∃ B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G), ∀ x y, P.tr x y = B x y := by
  have h0 : ∀ x y z : GroupLieAlgebra I G, Function.update ![z, y] 0 x = ![x, y] :=
    fun x y z => Fin.update_cons_zero _ _ _
  have h1 : ∀ x y z : GroupLieAlgebra I G, Function.update ![x, z] 1 y = ![x, y] :=
    fun x y z => by ext i; fin_cases i <;> rfl
  refine ⟨LinearMap.mk₂ ℝ P.tr (fun x x' y => ?_) (fun c x y => ?_) (fun x y y' => ?_)
    fun c x y => ?_, fun _ _ => rfl⟩
  · have h := P.1.map_update_add ![0, y] 0 x x'
    rwa [h0, h0, h0] at h
  · have h := P.1.map_update_smul ![0, y] 0 c x
    rwa [h0, h0] at h
  · have h := P.1.map_update_add ![x, 0] 1 y y'
    rwa [h1, h1, h1] at h
  · have h := P.1.map_update_smul ![x, 0] 1 c y
    rwa [h1, h1] at h

variable (I G) in
/-- **Invariant quadratic forms are the homogeneous polynomials of degree two on the Lie algebra
that the adjoint action leaves unchanged**: the polynomial of `P` is `x ↦ Tr(x x)`. -/
theorem exists_equiv_adjointInvariant :
    ∃ e : InvariantQuadraticForm I G ≃ {Q : QuadraticForm ℝ (GroupLieAlgebra I G) //
        ∀ g x, Q (adjoint I G g x) = Q x}, ∀ P x, (e P).1 x = P.tr x x := by
  choose B hB using exists_bilinForm (I := I) (G := G)
  have hs := fun P => (exists_tr_eq_iff (B P)).1 ⟨P, hB P⟩
  refine ⟨Equiv.ofBijective (fun P => ⟨(B P).toQuadraticMap, fun g x => (hs P).2 g x x⟩)
    ⟨fun P P' h => ?_, fun ⟨Q, hQ⟩ => ?_⟩, fun P x => (hB P x x).symm⟩
  · have h : ∀ x, B P x x = B P' x x := fun x => DFunLike.congr_fun (Subtype.ext_iff.1 h) x
    refine Subtype.ext (MultilinearMap.ext fun v => ?_)
    have h₂ := h (v 0 + v 1)
    simp only [map_add, LinearMap.add_apply, h, (hs P).1 (v 1), (hs P').1 (v 1)] at h₂
    have h₃ : P.tr (v 0) (v 1) = P'.tr (v 0) (v 1) := by rw [hB, hB]; linarith
    have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    exact hv ▸ h₃
  · have hi : ∀ g x y, QuadraticMap.associated Q (adjoint I G g x) (adjoint I G g y) =
        QuadraticMap.associated Q x y := fun g x y => by
      rw [QuadraticMap.associated_apply, QuadraticMap.associated_apply, ← map_add, hQ, hQ, hQ]
    obtain ⟨P, h⟩ := (exists_tr_eq_iff (QuadraticMap.associated Q)).2
      ⟨QuadraticMap.associated_isSymm ℝ Q, hi⟩
    exact ⟨P, Subtype.ext (QuadraticMap.ext fun x => (hB P x x).symm.trans ((h x x).trans
      (QuadraticMap.associated_eq_self_apply ℝ Q x)))⟩

end LieGroup.InvariantQuadraticForm

end
