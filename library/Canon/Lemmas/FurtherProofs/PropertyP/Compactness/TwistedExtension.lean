/-
Extension of local functions to twisted functions near an orbit.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry

/-!
# Twisted extensions of local functions

The group of a twist acts freely, so a small open set has disjoint translates, and a function on it
extends to a twisted function on the union of the translates.

## Main results

* `FurtherProofs.PropertyP.exists_disjoint_translates`: small neighbourhoods.
* `FurtherProofs.PropertyP.IsTwist.gaugeTransform_conj`: transforms by translated functions.
* `FurtherProofs.PropertyP.IsTwist.exists_isTwisted_extension`: the twisted extension.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {x : M}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Small neighbourhoods have disjoint translates.** -/
theorem exists_disjoint_translates [T2Space M] [Finite G] (h : IsTwist e q) {U : Set M}
    (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ ∀ g : G, ∀ y ∈ V, g • y ∈ V → g = 1 := by
  have h1 : ∀ g : G, ∃ V ∈ 𝓝 x, ∀ y ∈ V, g • y ∈ V → g = 1 := fun g => by
    by_cases hg : g = 1
    · exact ⟨univ, univ_mem, fun _ _ _ => hg⟩
    · obtain ⟨V, W, hV, hW, hxV, hxW, hd⟩ := t2_separation
        fun h2 : x = g • x => hg (h.eq_one_of_smul_eq g x h2.symm)
      refine ⟨V ∩ (fun y => g • y) ⁻¹' W, inter_mem (hV.mem_nhds hxV)
        ((h.contMDiff_smul g).continuous.continuousAt.preimage_mem_nhds (hW.mem_nhds hxW)),
        fun y hy hy' => ?_⟩
      exact (disjoint_left.1 hd hy'.1 hy.2).elim
  choose V hV hVg using h1
  refine ⟨interior (U ∩ ⋂ g, V g), interior_subset.trans inter_subset_left, isOpen_interior,
    mem_interior_iff_mem_nhds.2 (inter_mem hU (iInter_mem.2 hV)), fun g y hy hy' => ?_⟩
  exact hVg g y (mem_iInter.1 (interior_subset hy).2 g) (mem_iInter.1 (interior_subset hy').2 g)

/-- Derivatives of a function carried along by an element of the group. -/
theorem IsTwist.frameDeriv_conj (h : IsTwist e q) {f : M → ℍ[ℝ]}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) (g : G) (i : ι) :
    frameDeriv e i (fun y => q g * f (g⁻¹ • y) * (q g)⁻¹) (g • x) =
      q g * frameDeriv e i f x * (q g)⁻¹ := by
  have h0 : g⁻¹ • g • x = x := inv_smul_smul g x
  have hf' : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f (g⁻¹ • g • x) := by rwa [h0]
  have h1 := (h.isFrameIdentification g⁻¹).frameDeriv_comp (x := g • x) (mem_univ _) i (f := f) hf'
  have h2 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => f (g⁻¹ • y)) (g • x) :=
    hf'.comp (g • x) (((h.contMDiff_smul g⁻¹) _).mdifferentiableAt (by simp))
  have h3 := frameDeriv_clm_apply e i (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (q g) (q g)⁻¹) h2
  simp only [ContinuousLinearMap.mulLeftRight_apply] at h3
  rw [h3]
  congr 2
  exact h1.trans (congrArg (frameDeriv e i f) h0)

/-- The transform by a function carried along by an element of the group. -/
theorem IsTwist.gaugeTransform_conj (h : IsTwist e q) {f : M → ℍ[ℝ]}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) {B : ι → M → ℍ[ℝ]} {i : ι}
    (hB : IsTwisted q (B i)) (g : G) :
    gaugeTransform e (fun y => q g * f (g⁻¹ • y) * (q g)⁻¹) B i (g • x) =
      q g * gaugeTransform e f B i x * (q g)⁻¹ := by
  have h1 : ∀ X : ℍ[ℝ], (q g)⁻¹ * (q g * X) = X := fun X => by
    rw [← mul_assoc, inv_mul_cancel₀ (h.ne_zero g), one_mul]
  rw [gaugeTransform, gaugeTransform, h.frameDeriv_conj hf]
  simp only [hB g x, inv_smul_smul, mul_inv_rev, inv_inv, mul_assoc, h1, mul_add, add_mul]

omit [TopologicalSpace M] in
/-- Two translates of a small set are disjoint. -/
theorem eq_of_smul_mem {V : Set M} (hV : ∀ g : G, ∀ y ∈ V, g • y ∈ V → g = 1) {y z : M}
    (hy : y ∈ V) (hz : z ∈ V) {g g' : G} (hg : g • y = g' • z) : g = g' := by
  have h1 : (g'⁻¹ * g) • y = z := by rw [mul_smul, hg, inv_smul_smul]
  exact (inv_mul_eq_one.1 (hV _ y hy (h1 ▸ hz))).symm

/-- **Local functions extend to twisted functions** near the translates of a small open set.  Away
from the translates the extension is one. -/
theorem IsTwist.exists_isTwisted_extension (h : IsTwist e q) {V : Set M} (hVo : IsOpen V)
    (hV : ∀ g : G, ∀ y ∈ V, g • y ∈ V → g = 1) (f : M → ℍ[ℝ]) :
    ∃ F : M → ℍ[ℝ], IsTwisted q F ∧ (∀ y, (∀ g : G, g • y ∉ V) → F y = 1) ∧ ∀ g : G, ∀ y ∈ V,
      F =ᶠ[𝓝 (g • y)] fun z => q g * f (g⁻¹ • z) * (q g)⁻¹ := by
  classical
  set F : M → ℍ[ℝ] := fun y =>
    if hy : ∃ g : G, g⁻¹ • y ∈ V then
      q hy.choose * f (hy.choose⁻¹ • y) * (q hy.choose)⁻¹ else 1 with hF
  have h1 : ∀ g : G, ∀ y ∈ V, F (g • y) = q g * f y * (q g)⁻¹ := by
    intro g y hy
    have h1 : ∃ g' : G, g'⁻¹ • g • y ∈ V := ⟨g, by rwa [inv_smul_smul]⟩
    have h2 : h1.choose = g := by
      refine eq_of_smul_mem hV h1.choose_spec hy ?_
      rw [smul_inv_smul]
    simp only [hF, dif_pos h1, h2, inv_smul_smul]
  refine ⟨F, fun g y => ?_, fun y hy => dif_neg fun ⟨g, hg⟩ => hy _ hg, fun g y hy => ?_⟩
  · by_cases hy : ∃ g' : G, g'⁻¹ • y ∈ V
    · obtain ⟨g', hg'⟩ := hy
      obtain ⟨z, hz⟩ : ∃ z, g'⁻¹ • y = z := ⟨_, rfl⟩
      rw [hz] at hg'
      obtain rfl : y = g' • z := by rw [← hz, smul_inv_smul]
      rw [← mul_smul, h1 _ z hg', h1 _ z hg']
      rcases h.mul g g' with h2 | h2 <;> simp [h2, mul_assoc]
    · have hy' : ¬∃ g' : G, g'⁻¹ • g • y ∈ V := fun ⟨g', hg'⟩ =>
        hy ⟨g⁻¹ * g', by rwa [mul_inv_rev, inv_inv, mul_smul]⟩
      simp only [hF, dif_neg hy, dif_neg hy', mul_one, mul_inv_cancel₀ (h.ne_zero g)]
  · filter_upwards [(hVo.preimage (h.contMDiff_smul g⁻¹).continuous).mem_nhds
      (by simpa using hy : g⁻¹ • g • y ∈ V)] with z hz
    have h2 := h1 g (g⁻¹ • z) hz
    rwa [smul_inv_smul] at h2

end FurtherProofs.PropertyP
