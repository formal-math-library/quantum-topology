/-
Sections of an `SO(3)` bundle that turn once along the boundary of a disc.
-/
import Canon.Lemmas.InstantonFloer.ClutchingLoop
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Canon.Lemmas.Topology.FiberBundle.CrossingDisc

/-!
# Sections that turn once along the boundary of a disc

The clutching map of singular bundle data is continuous off the origin of the plane, and its values
on the unit circle form a loop of `SO(3)` that is not null-homotopic.  So a section of an `SO(3)`
bundle along the boundary of a disc, given by a section over the disc moved by this loop, does not
extend over the disc.

## Main results

* `InstantonFloer.continuousOn_clutchingMap`: the clutching map is continuous off the origin.
* `InstantonFloer.not_exists_section_of_eq_clutchingMap_smul`: the section does not extend.
-/

open Metric MulOpposite Set

noncomputable section

namespace InstantonFloer

/-- The clutching map is continuous off the origin. -/
theorem continuousOn_clutchingMap : ContinuousOn clutchingMap {0}ᶜ := by
  have hc : ContinuousOn (fun z : ℂ => Real.cos z.arg) {0}ᶜ :=
    ContinuousOn.congr (f := fun z : ℂ => z.re / ‖z‖)
      (Complex.continuous_re.continuousOn.div continuous_norm.continuousOn fun z hz =>
        norm_ne_zero_iff.2 hz) fun z hz => Complex.cos_arg hz
  have hs : ContinuousOn (fun z : ℂ => Real.sin z.arg) {0}ᶜ :=
    ContinuousOn.congr (f := fun z : ℂ => z.im / ‖z‖)
      (Complex.continuous_im.continuousOn.div continuous_norm.continuousOn fun z hz =>
        norm_ne_zero_iff.2 hz) fun z _ => Complex.sin_arg z
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
  fin_cases i <;> fin_cases j <;>
    first | exact continuousOn_const | exact hc | exact hs | exact hc.neg

/-- Let `τ` be a section of an `SO(3)` bundle over a disc and `f` a section over its boundary
circle that is `τ` moved by the clutching map.  Then `f` does not extend over the disc. -/
theorem not_exists_section_of_eq_clutchingMap_smul {X : Type} [TopologicalSpace X]
    (P : SO3Bundle X) {τ f : ℂ → P.E} (hτ : ContinuousOn τ (closedBall 0 1))
    (hf : ∀ z, ‖z‖ = 1 → f z = op (clutchingMap z) • τ z) :
    ¬ ∃ s : ℂ → P.E, ContinuousOn s (closedBall 0 1) ∧
      (∀ z, ‖z‖ ≤ 1 → P.proj (s z) = P.proj (τ z)) ∧ ∀ z, ‖z‖ = 1 → s z = f z := by
  rintro ⟨s, hs, hp, h1⟩
  have : IsTopologicalGroup SO3 := Matrix.isTopologicalGroup_specialOrthogonalGroup 3
  obtain ⟨d, hd, hds⟩ := P.exists_continuousOn_smul_eq hτ hs fun z hz =>
    (hp z (mem_closedBall_zero_iff.1 hz)).symm
  let r : ℂ → ℂ := fun z => (max 1 ‖z‖)⁻¹ • z
  have hr : ∀ z, r z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv,
      Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _)),
      inv_mul_le_one₀ (zero_lt_one.trans_le (le_max_left _ _))]
    exact le_max_right _ _
  have hrc : Continuous r :=
    ((continuous_const.max continuous_norm).inv₀ fun z =>
      (zero_lt_one.trans_le (le_max_left 1 ‖z‖)).ne').smul continuous_id
  refine not_exists_continuous_eq_clutchingMap ⟨fun z => d (r z), hd.comp_continuous hrc hr,
    fun z hz => ?_⟩
  have hrz : r z = z := by simp [r, hz]
  simp only [hrz]
  have h2 := hds z (mem_closedBall_zero_iff.2 hz.le)
  rw [h1 z hz, hf z hz] at h2
  exact P.smul_left_injective (τ z) h2

end InstantonFloer
