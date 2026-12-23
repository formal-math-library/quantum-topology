/-
A homeomorphism that pushes a disc along its normal lines.
-/
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Stretching the normal lines of a disc

* `FurtherNotions.ShadowDrawing.exists_stretch`: in a compact space with an embedded product of `K` with
  an interval, `K` is pushed along the interval to the graph of a function.
-/

noncomputable section

open Set Topology

namespace FurtherNotions.ShadowDrawing

variable {K N : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace N] [CompactSpace N]
  [T2Space N]

/-- The interval with the middle moved to `a`. -/
theorem stretch_mem {a s : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    s + a * (1 - |s|) ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_le.2 hs
  have h1 := le_abs_self s
  have h2 : 0 ≤ a * (1 - |s|) := mul_nonneg ha (sub_nonneg.2 h)
  have h3 : a * (1 - |s|) ≤ 1 - |s| := mul_le_of_le_one_left (sub_nonneg.2 h) ha'.le
  exact ⟨by linarith [hs.1], by linarith⟩

/-- **The subset `K` is pushed to the graph of a function** that vanishes on its boundary. -/
theorem exists_stretch {C : K × Icc (-1 : ℝ) 1 → N} (hC : Continuous C)
    (hC' : Function.Injective C) {U : Set K}
    (hU : IsOpen (C '' {x | x.1 ∈ U ∧ |(x.2 : ℝ)| < 1})) {h : K → ℝ} (hh : Continuous h)
    (h0 : ∀ k, 0 ≤ h k) (h1 : ∀ k, h k < 1) (hU0 : ∀ k ∉ U, h k = 0) :
    ∃ Φ : N ≃ₜ N, (∀ x ∉ range C, Φ x = x) ∧
      ∀ k s, Φ (C (k, s)) = C (k, ⟨_, stretch_mem (h0 k) (h1 k) s.2⟩) := by
  let σ : K × Icc (-1 : ℝ) 1 → K × Icc (-1 : ℝ) 1 := fun x =>
    (x.1, ⟨_, stretch_mem (h0 x.1) (h1 x.1) x.2.2⟩)
  have hσ : Continuous σ := by fun_prop
  have hσ' : Function.Bijective σ := by
    constructor
    · rintro ⟨k, s⟩ ⟨l, t⟩ hkl
      obtain ⟨rfl, h2⟩ := Prod.mk.inj hkl
      replace h2 : (s : ℝ) + h k * (1 - |(s : ℝ)|) = t + h k * (1 - |(t : ℝ)|) :=
        congrArg Subtype.val h2
      refine Prod.ext rfl (Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm ?_
        (abs_nonneg _)))))
      have h3 : |(s : ℝ) - t| = h k * |(|(s : ℝ)| - |(t : ℝ)|)| := by
        rw [show (s : ℝ) - t = h k * (|(s : ℝ)| - |(t : ℝ)|) by linarith, abs_mul,
          abs_of_nonneg (h0 k)]
      have h4 := mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le (s : ℝ) t) (h0 k)
      rw [← h3] at h4
      nlinarith [h1 k, abs_nonneg ((s : ℝ) - t)]
    · rintro ⟨k, t, ht⟩
      have h2 := h0 k
      have h3 := sub_pos.2 (h1 k)
      rcases le_total (h k) t with h4 | h4
      · have h5 : 0 ≤ (t - h k) / (1 - h k) := div_nonneg (sub_nonneg.2 h4) h3.le
        refine ⟨(k, ⟨(t - h k) / (1 - h k), by linarith, (div_le_one h3).2 (by linarith [ht.2])⟩),
          Prod.ext rfl (Subtype.ext ?_)⟩
        change (t - h k) / (1 - h k) + h k * (1 - |(t - h k) / (1 - h k)|) = t
        rw [abs_of_nonneg h5]
        field_simp
        ring
      · have h6 : 0 < 1 + h k := by linarith
        have h5 : (t - h k) / (1 + h k) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h6.le
        refine ⟨(k, ⟨(t - h k) / (1 + h k), (le_div_iff₀ h6).2 (by linarith [ht.1]), by linarith⟩),
          Prod.ext rfl (Subtype.ext ?_)⟩
        change (t - h k) / (1 + h k) + h k * (1 - |(t - h k) / (1 + h k)|) = t
        rw [abs_of_nonpos h5]
        field_simp
        ring
  let Φ : N → N := Function.extend C (C ∘ σ) id
  have hΦ : ∀ x, Φ (C x) = C (σ x) := fun x => hC'.extend_apply _ _ x
  have hΦ' : ∀ x ∉ range C, Φ x = x := fun x hx => Function.extend_apply' _ _ _ hx
  have hcont : Continuous Φ := by
    have h2 : ContinuousOn Φ (range C) := by
      rw [← image_univ, (hC.isClosedEmbedding hC').isInducing.continuousOn_image_iff,
        Function.extend_comp hC']
      exact (hC.comp hσ).continuousOn
    have h3 : ContinuousOn Φ (C '' {x | x.1 ∈ U ∧ |(x.2 : ℝ)| < 1})ᶜ := by
      refine continuousOn_id.congr fun x hx => ?_
      by_cases hx' : x ∈ range C
      · obtain ⟨⟨k, s⟩, rfl⟩ := hx'
        refine (hΦ _).trans (congrArg C (Prod.ext rfl (Subtype.ext ?_)))
        change (s : ℝ) + h k * (1 - |(s : ℝ)|) = s
        by_cases hk : k ∈ U
        · have h4 : 1 ≤ |(s : ℝ)| := not_lt.1 fun h4 => hx ⟨_, ⟨hk, h4⟩, rfl⟩
          rw [le_antisymm (abs_le.2 s.2) h4, sub_self, mul_zero, add_zero]
        · rw [hU0 k hk, zero_mul, add_zero]
      · exact hΦ' x hx'
    rw [← continuousOn_univ, ← eq_univ_iff_forall.2 fun x => ?_]
    · exact h2.union_of_isClosed h3 (isCompact_range hC).isClosed hU.isClosed_compl
    · exact (em (x ∈ range C)).imp_right fun hx ⟨y, _, hy⟩ => hx ⟨y, hy⟩
  have hbij : Function.Bijective Φ := by
    constructor
    · intro x y hxy
      by_cases hx : x ∈ range C <;> by_cases hy : y ∈ range C
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        rw [hΦ, hΦ] at hxy
        rw [hσ'.1 (hC' hxy)]
      · obtain ⟨a, rfl⟩ := hx
        rw [hΦ, hΦ' y hy] at hxy
        exact (hy ⟨_, hxy⟩).elim
      · obtain ⟨b, rfl⟩ := hy
        rw [hΦ, hΦ' x hx] at hxy
        exact (hx ⟨_, hxy.symm⟩).elim
      · rwa [hΦ' x hx, hΦ' y hy] at hxy
    · intro x
      by_cases hx : x ∈ range C
      · obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hσ'.2 a
        exact ⟨C b, hΦ b⟩
      · exact ⟨x, hΦ' x hx⟩
  exact ⟨hcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hbij), hΦ', fun k s => hΦ (k, s)⟩

end FurtherNotions.ShadowDrawing
