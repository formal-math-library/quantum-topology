/-
Gauge transformations near a closed subset of the sphere.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.InstantonFloer.SphereIntegral
import Canon.Lemmas.Manifold.DenseComplImage
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gauge transformations near a closed set

A gauge transformation `g` which is given near a closed subset `S` of the sphere continues to the
complement of `S`, after a change away from `S`.

Let `φ` be a smooth function which is `1` near `S` and `0` where `g` is not given. The sphere has
dimension three, so some quaternion `q` is different from `φ x / (1 - φ x) • g x` for all `x`. So
`φ g - (1 - φ) q` has no zero, and we divide it by its norm.

## Main result

* `SingularInstanton.exists_mem_gaugeGroup_eq_near`
-/

open scoped Quaternion ContDiff Manifold
open Metric Set

noncomputable section

namespace SingularInstanton

/-- The cone over an open subset of the sphere is open. -/
private theorem isOpen_cone {U : Set ℍ[ℝ]} (hU : IsOpen U) :
    IsOpen {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ sphere 0 1 ∩ U} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  have hx0 : x ≠ 0 := by
    rintro rfl
    simpa using hx.1
  filter_upwards [(contDiffAt_inv_norm_smul hx0).continuousAt.preimage_mem_nhds
    (hU.mem_nhds hx.2), isOpen_ne.mem_nhds hx0] with y hy hy0
  exact ⟨mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hy0), hy⟩

/-- A smooth map from an open subset of the sphere to the quaternions is not surjective. -/
theorem SmoothOn.exists_forall_ne {U : Set ℍ[ℝ]} (hU : IsOpen U) {f : ℍ[ℝ] → ℍ[ℝ]}
    (hf : SmoothOn f (sphere 0 1 ∩ U)) : ∃ q ≠ 0, ∀ x ∈ sphere 0 1 ∩ U, f x ≠ q := by
  have h0 : ∀ y : ℍ[ℝ], ‖y‖⁻¹ • y ∈ sphere 0 1 ∩ U → y ≠ 0 := by
    rintro y hy rfl
    simpa using hy.1
  have h1 : ContDiffOn ℝ ∞ (fun y : ℍ[ℝ] => (f (‖y‖⁻¹ • y), ‖y‖))
      {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ sphere 0 1 ∩ U} :=
    hf.prodMk fun y hy => (contDiffAt_norm ℝ (h0 y hy)).contDiffWithinAt
  have h2 := Manifold.dense_compl_image_of_contMDiffOn (I := 𝓘(ℝ, ℍ[ℝ])) (isOpen_cone hU)
    (contMDiffOn_iff_contDiffOn.2 (h1.of_le (by simp))) (by
      rw [Module.finrank_prod, Module.finrank_self]
      exact Nat.lt_succ_self _)
  obtain ⟨⟨q, r⟩, ⟨hq, hr⟩, h3⟩ := h2.inter_open_nonempty ({0}ᶜ ×ˢ Ioi 0)
    (isOpen_compl_singleton.prod isOpen_Ioi) ⟨(1, 1), one_ne_zero, one_pos (α := ℝ)⟩
  refine ⟨q, hq, fun x hx hxq => h3 ⟨r • x, ?_⟩⟩
  have h4 : ‖r • x‖ = r := by
    rw [norm_smul, mem_sphere_zero_iff_norm.1 hx.1, mul_one, Real.norm_of_nonneg (le_of_lt hr)]
  have h5 : ‖r • x‖⁻¹ • r • x = x := by
    rw [h4, inv_smul_smul₀ (ne_of_gt hr)]
  exact ⟨by rwa [mem_ofPred_eq, h5], Prod.ext ((congrArg f h5).trans hxq) h4⟩

/-- A gauge transformation that is given near a closed subset `S` of the sphere continues to the
complement of `S`, after a change away from `S`. -/
theorem exists_mem_gaugeGroup_eq_near {S : Set ℍ[ℝ]} (hS : IsClosed S) {ε : ℝ} (hε : 0 < ε)
    {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup ((sphere 0 1 \ S) ∩ thickening ε S)) :
    ∃ g' ∈ gaugeGroup (sphere 0 1 \ S), ∃ δ > 0,
      ∀ x ∈ (sphere 0 1 \ S) ∩ thickening δ S, g' x = g x := by
  obtain ⟨φ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℍ[ℝ])
    (isClosed_cthickening (δ := ε / 3) (E := S)) (t := thickening (ε / 2) S) (by
      rw [isOpen_thickening.interior_eq]
      exact cthickening_subset_thickening' (by positivity) (by linarith) S)
  have hφ : ContDiff ℝ ∞ φ := φ.contMDiff.contDiff
  have hgs : SmoothOn g (sphere 0 1 ∩ (Sᶜ ∩ thickening ε S)) := by
    rw [← inter_assoc]
    exact hg.1
  have hU : IsOpen (Sᶜ ∩ thickening ε S) := hS.isOpen_compl.inter isOpen_thickening
  have hne : ∀ {y : ℍ[ℝ]}, ‖y‖⁻¹ • y ∈ sphere (0 : ℍ[ℝ]) 1 → y ≠ 0 := by
    rintro y hy rfl
    simp at hy
  have hφ' : ∀ {y : ℍ[ℝ]}, ‖y‖⁻¹ • y ∈ sphere (0 : ℍ[ℝ]) 1 →
      ContDiffAt ℝ ∞ (fun z => φ (‖z‖⁻¹ • z)) y := fun hy =>
    hφ.contDiffAt.comp _ (contDiffAt_inv_norm_smul (hne hy))
  have hg' : ∀ {y : ℍ[ℝ]}, ‖y‖⁻¹ • y ∈ sphere 0 1 ∩ (Sᶜ ∩ thickening ε S) →
      ContDiffAt ℝ ∞ (fun z => g (‖z‖⁻¹ • z)) y := fun {y} hy =>
    (hgs y hy).contDiffAt ((isOpen_cone hU).mem_nhds hy)
  obtain ⟨q, hq, hqg⟩ := SmoothOn.exists_forall_ne (U := Sᶜ ∩ thickening ε S ∩ φ ⁻¹' {1}ᶜ)
    (hU.inter (isOpen_compl_singleton.preimage hφ.continuous))
    (f := fun x => (φ x / (1 - φ x)) • g x) fun y hy =>
      ((((hφ' hy.1).div (contDiffAt_const.sub (hφ' hy.1)) (sub_ne_zero.2 (Ne.symm hy.2.2))).smul
        (hg' ⟨hy.1, hy.2.1⟩)).contDiffWithinAt)
  let N : ℍ[ℝ] → ℍ[ℝ] := fun x => φ x • g x - (1 - φ x) • q
  have hφ0 : ∀ x ∉ thickening ε S, φ x = 0 := fun x hx =>
    h0 x fun h => hx (thickening_mono (by linarith) _ h)
  have hN0 : ∀ x ∈ sphere 0 1 \ S, N x ≠ 0 := fun x hx h => by
    by_cases hxt : x ∈ thickening ε S
    · have h2 : φ x • g x = (1 - φ x) • q := sub_eq_zero.1 h
      by_cases h3 : φ x = 1
      · have h4 : ‖g x‖ = 1 := hg.2 x ⟨hx, hxt⟩
        rw [h3, one_smul, sub_self, zero_smul] at h2
        simp [h2] at h4
      · refine hqg x ⟨hx.1, ⟨hx.2, hxt⟩, h3⟩ ?_
        rw [div_eq_inv_mul, mul_smul, h2, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm h3))]
    · simp [N, hφ0 x hxt, hq] at h
  have hN : ∀ {y : ℍ[ℝ]}, ‖y‖⁻¹ • y ∈ sphere 0 1 \ S →
      ContDiffAt ℝ ∞ (fun z => N (‖z‖⁻¹ • z)) y := by
    intro y hy
    by_cases hyt : ‖y‖⁻¹ • y ∈ thickening ε S
    · exact ((hφ' hy.1).smul (hg' ⟨hy.1, hy.2, hyt⟩)).sub
        ((contDiffAt_const.sub (hφ' hy.1)).smul contDiffAt_const)
    · have h2 : ‖y‖⁻¹ • y ∈ (cthickening (ε / 2) S)ᶜ := fun h =>
        hyt (cthickening_subset_thickening' hε (by linarith) S h)
      refine (contDiffAt_const (c := -q)).congr_of_eventuallyEq ?_
      filter_upwards [(contDiffAt_inv_norm_smul (hne hy.1)).continuousAt.preimage_mem_nhds
        (isClosed_cthickening.isOpen_compl.mem_nhds h2)] with z hz
      have h3 : φ (‖z‖⁻¹ • z) = 0 := h0 _ fun h => hz (thickening_subset_cthickening _ _ h)
      simp [N, h3]
  refine ⟨fun x => ‖N x‖⁻¹ • N x, ⟨fun y hy => ?_, fun x hx => norm_inv_norm_smul (hN0 x hx)⟩,
    ε / 3, by positivity, fun x hx => ?_⟩
  · exact ((contDiffAt_inv_norm_smul (hN0 _ hy)).comp y (hN hy)).contDiffWithinAt
  · have h2 : φ x = 1 := h1.self_of_nhdsSet x (thickening_subset_cthickening _ _ hx.2)
    have h3 : ‖g x‖ = 1 := hg.2 x ⟨hx.1, thickening_mono (by linarith) _ hx.2⟩
    simp [N, h2, h3]

end SingularInstanton
