import Canon.Lemmas.FurtherProofs.PropertyP.Flat.FrameDerivative
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Conjugation

/-!
# Rotations of smooth twisted forms

* `FurtherProofs.PropertyP.IsTrivialisation.isCarried_mapForm`: the rotations of a twisted form
  with support in the set are a twisted form.
* `FurtherProofs.PropertyP.IsTrivialisation.contMDiffAt_mapForm`: the rotations of a form are
  smooth where the form is.
* `FurtherProofs.PropertyP.IsTrivialisation.contMDiff_mapForm`: the rotations of a smooth form
  with support in the set are smooth.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [CommGroup G] [MulAction G M]
  {q : G → ℍ[ℝ]} {O : Set M} {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {w : M → FormSpace} {x : M}

namespace IsTrivialisation

section Forms

variable {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]}
  (h : IsTrivialisation I e q A O T)

include h

/-- The rotations of a twisted form with support in the set are a twisted form. -/
theorem isCarried_mapForm (hw : IsCarried (twistForm q) imaginaryForms w)
    (hwO : ∀ x ∉ O, w x = 0) :
    IsCarried (twistForm q) imaginaryForms fun y => mapForm (T y) (w y) where
  mem x := by
    by_cases hx : x ∈ O
    · obtain ⟨p, hp, hT⟩ := h.exists_eq x hx
      have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
      exact fun i => by
        rw [mapForm_apply, hT, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
        exact hw.mem x i
    · rw [hwO x hx, map_zero]
      exact zero_mem _
  smul g x := by
    by_cases hx : x ∈ O
    · ext i : 1
      rw [hw.smul]
      exact h.smul_eq g x hx _
    · rw [hw.smul, hwO x hx, map_zero, map_zero, map_zero, map_zero]

theorem contMDiffAt_mapForm (hO : IsOpen O) (hx : x ∈ O)
    (hw : ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ w x) :
    ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ (fun y => mapForm (T y) (w y)) x := by
  have h1 : ContDiff ℝ ∞ mapForm := isBoundedLinearMap_mapForm.contDiff
  exact (ContDiffAt.comp_contMDiffAt (f := T) h1.contDiffAt
    (h.contMDiffOn.contMDiffAt (hO.mem_nhds hx))).clm_apply hw

/-- The rotations of a smooth form with support in the set are smooth. -/
theorem contMDiff_mapForm (hO : IsOpen O) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwO : tsupport w ⊆ O) : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun y => mapForm (T y) (w y) := by
  have h1 : Function.support (fun y => mapForm (T y) (w y)) ⊆ Function.support w :=
    fun y hy hy' => hy (by simp only [hy', map_zero])
  exact contMDiff_of_tsupport fun x hx =>
    h.contMDiffAt_mapForm hO (hwO (closure_mono h1 hx)) (hw x)

end Forms

end IsTrivialisation

end FurtherProofs.PropertyP
