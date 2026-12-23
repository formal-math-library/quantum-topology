/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Radial maps of a normed space

A continuous injective map that sends every vector to a positive multiple of itself increases
along every ray from the origin, so its range is star shaped and it may be deformed into the
squeeze `v ↦ ε v / (1 + ‖v‖)` through injective maps.

## Main definitions

* `KTheory.squeeze`: the squeeze of a space into a ball.
* `KTheory.IsRadial`: a map preserving the open rays.

## Main results

* `KTheory.IsRadial.smul_mem_range`: the range is star shaped.
* `KTheory.IsRadial.injective_comb`: the segment between two such maps consists of injective maps.
* `KTheory.injective_comb_squeeze`: so does the segment from the identity to a squeeze.
-/

open Set

noncomputable section

namespace KTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ}

/-- The squeeze of a normed space into the ball of radius `ε`. -/
def squeeze (ε : ℝ) (v : E) : E :=
  (ε / (1 + ‖v‖)) • v

/-- A map sending every vector to a positive multiple of itself. -/
def IsRadial (φ : E → E) : Prop :=
  ∀ v, ∃ c : ℝ, 0 < c ∧ φ v = c • v

/-- The squeeze is continuous. -/
theorem continuous_squeeze : Continuous (squeeze ε : E → E) :=
  ((continuous_const.div (continuous_const.add continuous_norm) fun v =>
    (add_pos_of_pos_of_nonneg one_pos (norm_nonneg v)).ne').smul continuous_id)

/-- The squeeze takes its values in the ball. -/
theorem norm_squeeze_lt (hε : 0 < ε) (v : E) : ‖squeeze ε v‖ < ε := by
  have h : 0 < 1 + ‖v‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg v)
  rw [squeeze, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε h), div_mul_eq_mul_div,
    div_lt_iff₀ h]
  nlinarith

/-- The squeeze is radial. -/
theorem isRadial_squeeze (hε : 0 < ε) : IsRadial (squeeze ε : E → E) := fun v =>
  ⟨_, div_pos hε (add_pos_of_pos_of_nonneg one_pos (norm_nonneg v)), rfl⟩

/-- The segment from the identity to a squeeze consists of injective maps. -/
theorem injective_comb_squeeze (hε : 0 < ε) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Function.Injective fun v : E => (1 - s) • v + s • squeeze ε v := by
  obtain ⟨hs0, hs1⟩ := hs
  intro v w h
  let c : ℝ → ℝ := fun r => 1 - s + s * (ε / (1 + r))
  have hc : ∀ r, 0 ≤ r → 0 < c r := fun r hr => by
    rcases hs1.eq_or_lt with rfl | hlt
    · simp only [c, sub_self, zero_add, one_mul]
      positivity
    · have : 0 ≤ s * (ε / (1 + r)) := by positivity
      simp only [c]
      linarith
  have he : ∀ u : E, (1 - s) • u + s • squeeze ε u = c ‖u‖ • u := fun u => by
    rw [squeeze, smul_smul, ← add_smul]
  have hmono : StrictMonoOn (fun r => c r * r) (Ici 0) := fun a ha b hb hab => by
    simp only [mem_Ici] at ha hb
    have h2 : ε / (1 + a) * a < ε / (1 + b) * b := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    simp only [c, add_mul, mul_assoc]
    rcases hs1.eq_or_lt with rfl | hlt
    · simpa using h2
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hab (by linarith))
        (mul_le_mul_of_nonneg_left h2.le hs0)
  simp only [he] at h
  have hn := congrArg norm h
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (hc _ (norm_nonneg _))] at hn
  rw [← hmono.injOn (norm_nonneg v) (norm_nonneg w) hn] at h
  exact smul_right_injective E (hc _ (norm_nonneg v)).ne' h

/-- The squeeze is injective. -/
theorem injective_squeeze (hε : 0 < ε) : Function.Injective (squeeze ε : E → E) := by
  simpa using injective_comb_squeeze (E := E) hε (right_mem_Icc.2 zero_le_one)

/-- A point of the segment from the identity to a squeeze of radius at most `1` is a multiple by
a number of the interval from `0` to `1`. -/
theorem exists_comb_squeeze_eq_smul (hε : 0 < ε) (hε1 : ε ≤ 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (v : E) : ∃ c ∈ Icc (0 : ℝ) 1, (1 - s) • v + s • squeeze ε v = c • v := by
  refine ⟨1 - s + s * (ε / (1 + ‖v‖)), ⟨?_, ?_⟩, by rw [squeeze, smul_smul, ← add_smul]⟩
  · have := hs.2
    have : 0 ≤ s * (ε / (1 + ‖v‖)) := mul_nonneg hs.1 (by positivity)
    linarith
  · have : ε / (1 + ‖v‖) ≤ 1 :=
      (div_le_one (by positivity)).2 (hε1.trans (le_add_of_nonneg_right (norm_nonneg v)))
    nlinarith [hs.1]

/-- The identity is radial. -/
theorem isRadial_id : IsRadial (fun v : E => v) := fun v => ⟨1, one_pos, (one_smul ℝ v).symm⟩

namespace IsRadial

variable {φ : E → E} (hφ : IsRadial φ)
include hφ

/-- A radial map fixes the origin. -/
theorem map_zero : φ 0 = 0 := by
  obtain ⟨c, -, h⟩ := hφ 0
  rw [h, smul_zero]

variable (hc : Continuous φ) (hi : Function.Injective φ)
include hc hi

/-- Along a ray a continuous injective radial map is given by an increasing function. -/
theorem exists_profile {v : E} (hv : v ≠ 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ g 0 = 0 ∧ (∀ r, φ (r • v) = g r • v) ∧
      StrictMonoOn g (Ici 0) := by
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hv
  have hg : ∀ r : ℝ, φ (r • v) = l (φ (r • v)) • v := fun r => by
    obtain ⟨c, -, h⟩ := hφ (r • v)
    rw [h, smul_smul, map_smul, smul_eq_mul, hl, mul_one]
  refine ⟨fun r => l (φ (r • v)), l.continuous.comp (hc.comp (continuous_id.smul continuous_const)),
    by simp [hφ.map_zero], hg, fun a ha b hb hab => ?_⟩
  by_contra! hle
  have hb0 : 0 ≤ l (φ (b • v)) := by
    obtain ⟨c, hc0, h⟩ := hφ (b • v)
    rw [h, smul_smul, map_smul, smul_eq_mul, hl, mul_one]
    exact mul_nonneg hc0.le hb
  obtain ⟨r, hr, hrb⟩ := intermediate_value_Icc (mem_Ici.1 ha)
    (l.continuous.comp (hc.comp (continuous_id.smul continuous_const))).continuousOn
    (show l (φ (b • v)) ∈ Icc (l (φ ((0 : ℝ) • v))) (l (φ (a • v))) from
      ⟨by simpa [hφ.map_zero] using hb0, hle⟩)
  have hrb' : r • v = b • v := hi (by rw [hg r, hg b]; exact congrArg (· • v) hrb)
  exact (hr.2.trans_lt hab).ne (smul_left_injective ℝ hv hrb')

/-- **The range of a continuous injective radial map is star shaped.** -/
theorem smul_mem_range {c : ℝ} (hc' : c ∈ Icc (0 : ℝ) 1) (v : E) : c • φ v ∈ range φ := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, by simp [hφ.map_zero]⟩
  · obtain ⟨g, hgc, hg0, hg, hmono⟩ := hφ.exists_profile hc hi hv
    have h1 : 0 ≤ g 1 := hg0 ▸ hmono.monotoneOn self_mem_Ici (mem_Ici.2 zero_le_one) zero_le_one
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc zero_le_one hgc.continuousOn
      (show c * g 1 ∈ Icc (g 0) (g 1) from
        ⟨hg0.trans_le (mul_nonneg hc'.1 h1), mul_le_of_le_one_left h1 hc'.2⟩)
    exact ⟨r • v, by rw [hg, hr, mul_smul, ← hg, one_smul]⟩

/-- **The segment between two radial maps consists of injective maps.** -/
theorem injective_comb {ψ : E → E} (hψ : IsRadial ψ) (hψc : Continuous ψ)
    (hψi : Function.Injective ψ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Function.Injective fun v => (1 - s) • φ v + s • ψ v := by
  obtain ⟨hs0, hs1⟩ := hs
  have hpos : ∀ v : E, ∃ c : ℝ, 0 < c ∧ (1 - s) • φ v + s • ψ v = c • v := fun v => by
    obtain ⟨c, hc0, h⟩ := hφ v
    obtain ⟨c', hc0', h'⟩ := hψ v
    refine ⟨(1 - s) * c + s * c', ?_, by rw [h, h', smul_smul, smul_smul, ← add_smul]⟩
    rcases hs1.eq_or_lt with rfl | hlt
    · simpa using hc0'
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hc0) (mul_nonneg hs0 hc0'.le)
  intro v w h
  obtain ⟨a, ha, hv⟩ := hpos v
  obtain ⟨b, hb, hw⟩ := hpos w
  have hvw : a • v = b • w := hv.symm.trans (h.trans hw)
  rcases eq_or_ne v 0 with rfl | hv0
  · exact ((smul_eq_zero.1 (hvw.symm.trans (smul_zero a))).resolve_left hb.ne').symm
  · have hw' : w = (a / b) • v := by
      rw [div_eq_inv_mul, mul_smul, hvw, inv_smul_smul₀ hb.ne']
    obtain ⟨g, -, -, hg, hmono⟩ := hφ.exists_profile hc hi hv0
    obtain ⟨g', -, -, hg', hmono'⟩ := hψ.exists_profile hψc hψi hv0
    have hG : StrictMonoOn (fun r => (1 - s) * g r + s * g' r) (Ici 0) := fun x hx y hy hxy => by
      rcases hs1.eq_or_lt with rfl | hlt'
      · simpa using hmono' hx hy hxy
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hmono hx hy hxy) (by linarith))
          (mul_le_mul_of_nonneg_left (hmono' hx hy hxy).le hs0)
    have he : ∀ r : ℝ, (1 - s) • φ (r • v) + s • ψ (r • v) =
        ((1 - s) * g r + s * g' r) • v := fun r => by
      rw [hg, hg', smul_smul, smul_smul, ← add_smul]
    have h' : (1 - s) • φ ((1 : ℝ) • v) + s • ψ ((1 : ℝ) • v) =
        (1 - s) • φ ((a / b) • v) + s • ψ ((a / b) • v) := by
      simp only [one_smul, ← hw']
      exact h
    rw [he, he] at h'
    have h1 := hG.injOn (mem_Ici.2 zero_le_one) (mem_Ici.2 (div_pos ha hb).le)
      (smul_left_injective ℝ hv0 h')
    rw [hw', ← h1, one_smul]

/-- A convex combination of two values on one ray lies in the star shaped range. -/
theorem comb_mem_range {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {v w : E} {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) {u : E} (hva : φ v = a • u) (hwb : φ w = b • u) :
    (1 - s) • φ v + s • φ w ∈ range φ := by
  have he : (1 - s) • φ v + s • φ w = ((1 - s) * a + s * b) • u := by
    rw [hva, hwb, smul_smul, smul_smul, ← add_smul]
  have h0 : 0 ≤ (1 - s) * a + s * b :=
    add_nonneg (mul_nonneg (sub_nonneg.2 hs.2) ha.le) (mul_nonneg hs.1 hb.le)
  rcases le_total b a with hle | hle
  · have hc1 : ((1 - s) * a + s * b) / a ≤ 1 := by
      rw [div_le_one ha]; nlinarith [mul_le_mul_of_nonneg_left hle hs.1]
    have h := hφ.smul_mem_range hc hi ⟨div_nonneg h0 ha.le, hc1⟩ v
    rwa [hva, smul_smul, div_mul_cancel₀ _ ha.ne', ← he] at h
  · have hc1 : ((1 - s) * a + s * b) / b ≤ 1 := by
      rw [div_le_one hb]; nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hs.2)]
    have h := hφ.smul_mem_range hc hi ⟨div_nonneg h0 hb.le, hc1⟩ w
    rwa [hwb, smul_smul, div_mul_cancel₀ _ hb.ne', ← he] at h

/-- An open radial embedding whose range contains the ball of radius `δ` is moved to the squeeze
through maps of the space: there is a continuous family `K` of maps, injective for parameters
from `0` to `1`, with `φ (K t v)` the point at `t` of the segment from `φ v` to the squeeze. -/
theorem exists_lift_comb (hφo : Topology.IsOpenEmbedding φ) {δ : ℝ} (hδ : 0 < δ)
    (hball : Metric.ball 0 δ ⊆ range φ) :
    ∃ K : ℝ → E → E, (Continuous fun q : E × ℝ => K q.2 q.1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Function.Injective (K t)) ∧
      ∀ t v, φ (K t v) = (1 - (projIcc 0 1 zero_le_one t : ℝ)) • φ v +
        (projIcc 0 1 zero_le_one t : ℝ) • squeeze δ v := by
  let C : ℝ → E → E := fun t v =>
    (1 - (projIcc 0 1 zero_le_one t : ℝ)) • φ v + (projIcc 0 1 zero_le_one t : ℝ) • squeeze δ v
  have hp : Continuous fun q : E × ℝ => (projIcc 0 1 zero_le_one q.2 : ℝ) :=
    continuous_subtype_val.comp ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_snd)
  have hCc : Continuous fun q : E × ℝ => C q.2 q.1 :=
    ((continuous_const.sub hp).smul (hc.comp continuous_fst)).add
      (hp.smul (continuous_squeeze.comp continuous_fst))
  have hmem : ∀ t v, C t v ∈ range φ := fun t v => by
    obtain ⟨w, hw⟩ := hball (mem_ball_zero_iff.2 (norm_squeeze_lt hδ v))
    obtain ⟨a, ha, hφv⟩ := hφ v
    obtain ⟨b, hb, hσv⟩ := isRadial_squeeze hδ v
    show (1 - _) • φ v + _ • squeeze δ v ∈ range φ
    rw [← hw]
    exact hφ.comb_mem_range hc hi (projIcc 0 1 zero_le_one t).2 ha hb hφv (hw.trans hσv)
  let e := hφo.toIsEmbedding.toHomeomorph
  have hKC : ∀ t v, φ (e.symm ⟨C t v, hmem t v⟩) = C t v := fun t v =>
    congrArg Subtype.val (e.apply_symm_apply ⟨C t v, hmem t v⟩)
  refine ⟨fun t v => e.symm ⟨C t v, hmem t v⟩, e.symm.continuous.comp (hCc.subtype_mk _),
    fun t ht v w h => ?_, hKC⟩
  have h' := congrArg φ h
  rw [hKC, hKC] at h'
  simp only [C, projIcc_of_mem _ ht] at h'
  exact hφ.injective_comb hc hi (isRadial_squeeze hδ) continuous_squeeze (injective_squeeze hδ)
    ht h'

end IsRadial

end KTheory
