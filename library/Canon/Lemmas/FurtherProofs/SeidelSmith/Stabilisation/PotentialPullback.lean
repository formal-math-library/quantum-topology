import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.TotallyReal
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked

/-!
# Maps that carry the flat Kähler form to that of a potential

A map of a submanifold that carries the primitive of the Kähler form of a potential to the Liouville
form, up to a differential, carries the Kähler form of the potential to the flat one.

## Main results

* `SeidelSmith.kahlerFormOf_eq_of_exact`
-/

open Set Function EmbeddedKahler HigherBord
open scoped ContDiff InnerProductSpace

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {Y : Set E} {Ψ κ : E → ℝ} {g : E → E}

/-- **Exact maps are symplectic**, for the Kähler form of a potential. -/
theorem kahlerFormOf_eq_of_exact (hY : IsSubmanifold d Y) (hΨ : ContDiff ℝ ∞ Ψ)
    (hg : ContDiff ℝ ∞ g) (hκ : ContDiff ℝ ∞ κ) (h : ∀ y ∈ Y, ∀ v ∈ tangent Y y,
      potentialForm Ψ (g y) (fderiv ℝ g y v) = liouvilleForm y v + fderiv ℝ κ y v) {y v w : E}
    (hy : y ∈ Y) (hv : v ∈ tangent Y y) (hw : w ∈ tangent Y y) :
    kahlerFormOf Ψ (g y) (fderiv ℝ g y v) (fderiv ℝ g y w) = symplecticForm v w := by
  let J : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hdΨ : Differentiable ℝ (fderiv ℝ Ψ) :=
    (hΨ.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hdg : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hgd : Differentiable ℝ g := hg.differentiable (by simp)
  let α : E → E →L[ℝ] ℝ := fun y =>
    -((fderiv ℝ Ψ (g y)).comp (J.comp (fderiv ℝ g y))) - (1 / 2 : ℝ) • imInner E y
  have hα : Differentiable ℝ α := by fun_prop
  have h1 : ∀ a b, fderiv ℝ α y a b = -fderiv ℝ (fderiv ℝ Ψ) (g y) (fderiv ℝ g y a)
      (Complex.I • fderiv ℝ g y b) - fderiv ℝ Ψ (g y) (Complex.I • fderiv ℝ (fderiv ℝ g) y a b) -
        symplecticForm a b / 2 := fun a b => by
    have h2 : HasFDerivAt (fun y => α y b) _ y := (((hdΨ _).hasFDerivAt.comp y
      (hgd y).hasFDerivAt).clm_apply (J.hasFDerivAt.comp y ((hdg y).hasFDerivAt.clm_apply
        (hasFDerivAt_const b y)))).neg.sub (((imInner E).hasFDerivAt.clm_apply
          (hasFDerivAt_const b y)).const_mul (1 / 2))
    have h3 : fderiv ℝ α y a b = fderiv ℝ (fun y => α y b) y a := by
      rw [fderiv_clm_apply (hα y) (differentiableAt_const _)]
      simp
    rw [h3, h2.fderiv]
    simp [J, symplecticForm]
    ring
  have h2 := fderiv_symm_of_isSubmanifold hY contDiff_id hα hκ (fun y hy v hv => ?_) hy hv hw
  · have h3 : fderiv ℝ (fderiv ℝ g) y v w = fderiv ℝ (fderiv ℝ g) y w v :=
      (hg.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (n := 2) (by simp) v w
    have h4 : symplecticForm w v = -symplecticForm v w := im_inner_symm v w
    rw [fderiv_id, id, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, h1, h1, h3,
      h4] at h2
    rw [kahlerFormOf]
    linarith
  · rw [fderiv_id, ← sub_eq_iff_eq_add'.2 (h y hy v hv)]
    simp [α, J, potentialForm, liouvilleForm, symplecticForm]
    ring

end SeidelSmith
