/-
Thickened disks in 3-space with a given axis.
-/
import Canon.Lemmas.Analysis.ThinTube

/-!
# Thickened disks

A disk in `ℝ³` that crosses a curve at its centre is the middle slice of a thickened disk whose
axis is the curve.

## Main result

* `FurtherProofs.SingularDetection.exists_thickening`: the thickened disk.
-/

open Function Module NormalFrame
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularDetection

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The cross product of two smooth maps into `ℝ³` is smooth. -/
theorem contDiff_crossRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → E3}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ fun x => crossRight (b x) (a x) := by
  rw [contDiff_euclidean] at ha hb ⊢
  intro i
  have h : ∀ x, crossRight (b x) (a x) i =
      crossProduct (EuclideanSpace.equiv (Fin 3) ℝ (a x))
        (EuclideanSpace.equiv (Fin 3) ℝ (b x)) i := fun x =>
    congrFun (equiv_crossRight (b x) (a x)) i
  simp only [h, cross_apply]
  fin_cases i
  · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
  · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
  · exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))

/-- A map of the plane with injective differential and the cross product of its two partial
derivatives: their combinations vanish only trivially. -/
theorem eq_zero_of_smul_crossRight_add {A : ℂ →L[ℝ] E3} (hA : Injective A) {r : ℝ} {z : ℂ}
    (h : r • crossRight (A Complex.I) (A 1) + A z = 0) : r = 0 ∧ z = 0 := by
  have h1 : A 1 ≠ 0 := fun h => one_ne_zero (hA (h.trans (map_zero A).symm))
  have h2 : ∀ c : ℝ, A Complex.I ≠ c • A 1 := fun c hc => by
    have h3 := hA (hc.trans (map_smul A c 1).symm)
    simpa using congrArg Complex.im h3
  have h3 : A z = z.re • A 1 + z.im • A Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  obtain ⟨h4, h5, h6⟩ := eq_zero_of_combination_eq_zero h1 h2 (α := z.re) (x := z.im) (y := r)
    (by rw [← h3, add_comm]; exact h)
  exact ⟨h6, Complex.ext h4 h5⟩

/-- **Thickened disks**: a disk in `ℝ³` whose differential does not contain the velocity of a curve
at the centre is the middle slice of a thickened disk with the curve as its axis. -/
theorem exists_thickening {γ : ℝ → E3} (hγ : ContDiff ℝ ∞ γ) {D : ℂ → E3} (hD : ContDiff ℝ ∞ D)
    (h0 : D 0 = γ 0) {B : Set ℂ} (h0B : 0 ∈ B) (hi : ∀ w ∈ B, Injective (fderiv ℝ D w))
    (ht : ∀ w, fderiv ℝ D 0 w ≠ deriv γ 0) :
    ∃ Φ : ℝ × ℂ → E3, ContDiff ℝ ∞ Φ ∧ (∀ w, Φ (0, w) = D w) ∧ (∀ s, Φ (s, 0) = γ s) ∧
      ∀ w ∈ B, Bijective (fderiv ℝ Φ (0, w)) := by
  have hdim : ∀ A : ℝ × ℂ →ₗ[ℝ] E3, Injective A → Bijective A := fun A hA =>
    ⟨hA, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_prod, finrank_self, Complex.finrank_real_complex,
        finrank_euclideanSpace_fin])).1 hA⟩
  have hD' : ContDiff ℝ ∞ (fderiv ℝ D) := hD.fderiv_right (by simp)
  let c (w : ℂ) : E3 := crossRight (fderiv ℝ D w Complex.I) (fderiv ℝ D w 1)
  have hc : ContDiff ℝ ∞ c := contDiff_crossRight (hD'.clm_apply contDiff_const)
    (hD'.clm_apply contDiff_const)
  -- the velocity of the curve at the centre
  let A : ℝ × ℂ →ₗ[ℝ] E3 := (LinearMap.toSpanSingleton ℝ E3 (c 0)).coprod (fderiv ℝ D 0).toLinearMap
  obtain ⟨⟨r, a⟩, hra⟩ := (hdim A ((injective_iff_map_eq_zero A).2 fun p hp => by
    obtain ⟨h1, h2⟩ := eq_zero_of_smul_crossRight_add (hi 0 h0B) (r := p.1) (z := p.2) hp
    exact Prod.ext h1 h2)).2 (deriv γ 0)
  replace hra : r • c 0 + fderiv ℝ D 0 a = deriv γ 0 := hra
  have hr : r ≠ 0 := fun h => ht a (by rwa [h, zero_smul, zero_add] at hra)
  let N (w : ℂ) : E3 := r • c w + fderiv ℝ D w a
  have hN : ContDiff ℝ ∞ N := (hc.const_smul r).add (hD'.clm_apply contDiff_const)
  refine ⟨fun p => D p.2 + (γ p.1 - γ 0 - p.1 • deriv γ 0) + p.1 • N p.2,
    ((hD.comp contDiff_snd).add (((hγ.comp contDiff_fst).sub contDiff_const).sub
      (contDiff_fst.smul contDiff_const))).add (contDiff_fst.smul (hN.comp contDiff_snd)),
    fun w => by simp, fun s => ?_, fun w hw => ?_⟩
  · simp only [N, h0, hra]
    abel
  · have h1 : HasFDerivAt (fun p : ℝ × ℂ => D p.2) ((fderiv ℝ D w).comp (.snd ℝ ℝ ℂ)) (0, w) :=
      (hD.differentiable (by simp) w).hasFDerivAt.comp ((0, w) : ℝ × ℂ) hasFDerivAt_snd
    have h2 : HasFDerivAt (fun p : ℝ × ℂ => γ p.1) ((fderiv ℝ γ 0).comp (.fst ℝ ℝ ℂ)) (0, w) :=
      (hγ.differentiable (by simp) 0).hasFDerivAt.comp ((0, w) : ℝ × ℂ) hasFDerivAt_fst
    have h3 : HasFDerivAt (fun p : ℝ × ℂ => N p.2) ((fderiv ℝ N w).comp (.snd ℝ ℝ ℂ)) (0, w) :=
      HasFDerivAt.comp (g := N) ((0, w) : ℝ × ℂ) (hN.differentiable (by simp) w).hasFDerivAt
        hasFDerivAt_snd
    have h4 : HasFDerivAt (fun p : ℝ × ℂ => p.1) (.fst ℝ ℝ ℂ) (0, w) := hasFDerivAt_fst
    have h5 := (h1.add ((h2.sub_const (γ 0)).sub (h4.smul_const (deriv γ 0)))).add (h4.smul h3)
    refine hdim (fderiv ℝ _ ((0, w) : ℝ × ℂ)).toLinearMap ((injective_iff_map_eq_zero _).2
      fun p hp => ?_)
    have h6 : (p.1 * r) • c w + fderiv ℝ D w (p.2 + p.1 • a) = 0 := by
      rw [← (DFunLike.congr_fun h5.fderiv p).symm.trans hp, map_add, map_smul]
      simp [fderiv_eq_smul_deriv, N, mul_smul]
      abel
    obtain ⟨h7, h8⟩ := eq_zero_of_smul_crossRight_add (hi w hw) h6
    have h9 := (mul_eq_zero.1 h7).resolve_right hr
    rw [h9, zero_smul, add_zero] at h8
    exact Prod.ext h9 h8

end FurtherProofs.SingularDetection

end
