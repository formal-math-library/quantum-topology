/-
Necks of genus two with the circle in the other direction.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Layer

/-!
# Reflected necks

The coordinates of a neck of genus two may be reflected in the direction of the circle.  The first
field of the frame changes its sign, so that the orientation is reversed.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.reflect`
-/

open scoped ContDiff Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

/-- The reflection of the time. -/
def reflectTime : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℂ)

theorem reflectTime_apply (x : ℝ × ℂ) : reflectTime x = (-x.1, x.2) := rfl

theorem reflectTime_reflectTime (x : ℝ × ℂ) : reflectTime (reflectTime x) = x :=
  Prod.ext (neg_neg _) rfl

theorem reflectTime_mem_sheet {x : ℝ × ℂ} (hx : x ∈ sheet) : reflectTime x ∈ sheet := hx

theorem eq_add_latticeVector_of_reflectTime {x y : ℝ × ℂ} {m n k : ℤ}
    (h : reflectTime y = x + latticeVector m n k) :
    y = reflectTime x + latticeVector (-m) n k := by
  rw [← reflectTime_reflectTime y, h, map_add]
  exact congrArg (reflectTime x + ·) (Prod.ext (Int.cast_neg m).symm rfl)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [MulAction (Fin 2 → ℤˣ) N] {d d' : Fin 3 → Fin 2 → ℤˣ} {p up low : ℝ × ℂ → N}

/-- Reflected sheets. -/
theorem IsSheet.reflect (hp : IsSheet I d p) : IsSheet I d (p ∘ reflectTime) where
  isLocalDiffeomorphAt x hx := (reflectTime.toDiffeomorph.isLocalDiffeomorph x).comp I N
    (hp.isLocalDiffeomorphAt (reflectTime x) (reflectTime_mem_sheet hx))
  add_time x hx := by
    have h1 := hp.add_time (reflectTime (x + (1, 0)))
      (reflectTime_mem_sheet (add_time_mem_sheet.2 hx))
    have h2 : reflectTime (x + (1, 0)) + (1, 0) = reflectTime x := Prod.ext (by
      simp only [reflectTime_apply, Prod.fst_add]
      ring) (by simp [reflectTime_apply])
    have h3 : d 0 * d 0 = 1 := funext fun i => Int.units_mul_self _
    show p (reflectTime (x + (1, 0))) = d 0 • p (reflectTime x)
    rw [← h2, h1, smul_smul, h3, one_smul]
  add_one x hx := by
    have h1 := hp.add_one (reflectTime x) (reflectTime_mem_sheet hx)
    rwa [show reflectTime x + (0, 1) = reflectTime (x + (0, 1)) from
      Prod.ext (by simp [reflectTime_apply]) rfl] at h1
  add_I x hx := by
    have h1 := hp.add_I (reflectTime x) (reflectTime_mem_sheet hx)
    rwa [show reflectTime x + (0, Complex.I) = reflectTime (x + (0, Complex.I)) from
      Prod.ext (by simp [reflectTime_apply]) rfl] at h1
  exists_eq_add g x y hx hy h := by
    obtain ⟨m, n, k, h1⟩ := hp.exists_eq_add g _ _ (reflectTime_mem_sheet hx)
      (reflectTime_mem_sheet hy) h
    exact ⟨-m, n, k, (eq_add_latticeVector_of_reflectTime h1).trans
      (by rw [reflectTime_reflectTime])⟩

/-- Reflected coordinates. -/
theorem IsGenusTwoNeck.reflect (h : IsGenusTwoNeck I d d' up low) :
    IsGenusTwoNeck I d d' (up ∘ reflectTime) (low ∘ reflectTime) where
  isSheet_up := h.isSheet_up.reflect
  isSheet_low := h.isSheet_low.reflect
  up_eq t z hz := h.up_eq (-t) z hz
  exists_mem_ring g x y hx hy hxy := by
    obtain ⟨t, z, hz, m, n, k, m', n', k', h1, h2⟩ := h.exists_mem_ring g _ _
      (reflectTime_mem_sheet hx) (reflectTime_mem_sheet hy) hxy
    exact ⟨-t, z, hz, -m, n, k, -m', n', k', eq_add_latticeVector_of_reflectTime h1,
      eq_add_latticeVector_of_reflectTime h2⟩
  exists_eq y := by
    obtain ⟨g, x, hx, h1⟩ := h.exists_eq y
    refine ⟨g, reflectTime x, reflectTime_mem_sheet hx, ?_⟩
    simpa only [Function.comp_apply, reflectTime_reflectTime] using h1

/-- **Reflected necks.** -/
theorem IsFramedNeck.reflect {e e' : Fin 3 → (x : N) → TangentSpace I x} {q : (Fin 2 → ℤˣ) → ℍ[ℝ]}
    (h : IsFramedNeck I e q d d' up low)
    (he : ∀ i x, e' i x = (![-1, 1, 1] : Fin 3 → ℝ) i • e i x) :
    IsFramedNeck I e' q d d' (up ∘ reflectTime) (low ∘ reflectTime) where
  toIsGenusTwoNeck := h.toIsGenusTwoNeck.reflect
  toIsNeckTwist := h.toIsNeckTwist
  isTwist := { h.isTwist with
    mfderiv_smul := fun g i x => by rw [he, he, map_smul, h.isTwist.mfderiv_smul] }
  mfderiv_eq i x hx := by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I up (reflectTime x) :=
      ((h.isSheet_up.isLocalDiffeomorphAt (reflectTime x)
        (reflectTime_mem_sheet (widePlane_subset hx))).contMDiffAt).mdifferentiableAt (by simp)
    have h2 : reflectTime (sheetBasis i) = (![-1, 1, 1] : Fin 3 → ℝ) i • sheetBasis i := by
      fin_cases i <;> simp [sheetBasis, reflectTime_apply]
    have h3 : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) reflectTime x (sheetBasis i) =
        (![-1, 1, 1] : Fin 3 → ℝ) i • sheetBasis i := by
      rw [mfderiv_eq_fderiv, reflectTime.fderiv]
      exact h2
    refine (mfderiv_comp_apply x h1 reflectTime.differentiableAt.mdifferentiableAt _).trans
      ((congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) I up (reflectTime x)) h3).trans ?_)
    refine (map_smul (mfderiv 𝓘(ℝ, ℝ × ℂ) I up (reflectTime x)) _ _).trans ?_
    exact (congrArg (_ • ·) (h.mfderiv_eq i (reflectTime x) hx)).trans (he i _).symm

end FurtherProofs.PropertyP
