/-
A height function of a bicollared splitting.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# The height of a splitting

A closed set and its complementary one, meeting in a bicollared submanifold, are the sublevel and
the superlevel at zero of a smooth function which is regular there and is the height near the
submanifold: glue the height to the constants `-1` and `1`. The function is bounded by four and
is less than one in absolute value only near the submanifold.

## Main results

* `FusionFieldTheory.exists_height_of_bicollar`: the function.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FusionFieldTheory

/-- The height cut off: it is `r` near zero and the sign of `r` far from it. -/
private def cutHeight (χ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then χ r * (r + 1) - 1 else χ r * (r - 1) + 1

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {S : Type*} [TopologicalSpace S] [ChartedSpace G S]
  [CompactSpace S]

/-- **The height of a splitting.** If an injective local diffeomorphism `β` of `ℝ × S` has the
non-positive heights in `H₁` and the non-negative ones in `H₂`, two closed sets which cover the
manifold and meet in the height zero, they are the sublevel and the superlevel at zero of a smooth
function, regular at zero, which is the height on the heights in `[-1, 1]`, bounded by four and
smaller than one in absolute value only at the heights in `(-1, 1)`. -/
theorem exists_height_of_bicollar {β : ℝ × S → M}
    (hd : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) I ∞ β p) (hinj : Injective β)
    {H₁ H₂ : Set M} (hc₁ : IsClosed H₁) (hc₂ : IsClosed H₂) (hu : H₁ ∪ H₂ = univ)
    (h₁ : ∀ p, β p ∈ H₁ ↔ p.1 ≤ 0) (h₂ : ∀ p, β p ∈ H₂ ↔ 0 ≤ p.1)
    (hmeet : H₁ ∩ H₂ ⊆ β '' {p | p.1 = 0}) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ m, f m = 0 → mfderiv I 𝓘(ℝ) f m ≠ 0) ∧
      H₁ = {m | f m ≤ 0} ∧ H₂ = {m | 0 ≤ f m} ∧ (∀ p : ℝ × S, |p.1| ≤ 1 → f (β p) = p.1) ∧
      (∀ m, |f m| < 4) ∧ ∀ m, |f m| < 1 → ∃ p : ℝ × S, |p.1| < 1 ∧ β p = m := by
  classical
  let b : ContDiffBump (0 : ℝ) := ⟨2, 3, two_pos, by norm_num⟩
  have hnear : ∀ r : ℝ, |r| ≤ 2 → cutHeight b r = r := fun r hr => by
    rw [cutHeight, b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall] using hr)]
    split_ifs <;> ring
  have hfar : ∀ r : ℝ, 3 ≤ |r| → cutHeight b r = if r ≤ 0 then -1 else 1 := fun r hr => by
    rw [cutHeight, b.zero_of_le_dist (by simpa using hr)]
    split_ifs <;> ring
  have hb01 : ∀ r, b r ≤ 1 ∧ 0 ≤ b r := fun r => ⟨b.le_one, b.nonneg⟩
  have hpos : ∀ r, 0 < r → 0 < cutHeight b r := fun r hr => by
    rw [cutHeight, if_neg hr.not_ge]
    rcases (hb01 r).1.lt_or_eq with h | h
    · nlinarith [mul_nonneg (hb01 r).2 hr.le]
    · rw [h]; linarith
  have hneg : ∀ r, r < 0 → cutHeight b r < 0 := fun r hr => by
    rw [cutHeight, if_pos hr.le]
    rcases (hb01 r).1.lt_or_eq with h | h
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos (hb01 r).2 hr.le]
    · rw [h]; linarith
  have hsmooth : ContDiff ℝ ∞ (cutHeight b) := contDiff_iff_contDiffAt.2 fun r => by
    rcases lt_trichotomy r 0 with hr | hr | hr
    · refine ((b.contDiff.mul (contDiff_id.add contDiff_const)).sub
        contDiff_const).contDiffAt.congr_of_eventuallyEq (f := fun s => b s * (s + 1) - 1) ?_
      filter_upwards [Iio_mem_nhds hr] with s hs
      exact if_pos (le_of_lt hs)
    · subst hr
      refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) two_pos] with s hs
      exact hnear s (by simpa [Metric.mem_closedBall] using hs)
    · refine ((b.contDiff.mul (contDiff_id.sub contDiff_const)).add
        contDiff_const).contDiffAt.congr_of_eventuallyEq (f := fun s => b s * (s - 1) + 1) ?_
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact if_neg (not_le.2 hs)
  let f : M → ℝ := fun m =>
    if h : m ∈ range β then cutHeight b h.choose.1 else if m ∈ H₁ then -1 else 1
  have hfβ : ∀ p, f (β p) = cutHeight b p.1 := fun p => by
    have h : β p ∈ range β := mem_range_self p
    simp only [f, dif_pos h, hinj h.choose_spec]
  have hfn : ∀ m, m ∉ range β → f m = if m ∈ H₁ then -1 else 1 := fun m h => dif_neg h
  have hcont : Continuous β := continuous_iff_continuousAt.2 fun p =>
    ((hd p).contMDiffAt).continuousAt
  let K : Set M := β '' (Icc (-3) 3 ×ˢ univ)
  have hK : IsClosed K := ((isCompact_Icc.prod isCompact_univ).image hcont).isClosed
  -- near the collar and away from it
  have hloc : ∀ p, ContMDiffAt I 𝓘(ℝ) ∞ f (β p) := fun p => by
    obtain ⟨Φ, hpΦ, heq⟩ := hd p
    have hpt : β p ∈ Φ.target := heq hpΦ ▸ Φ.toPartialEquiv.map_source hpΦ
    have hs : ContMDiffAt I (𝓘(ℝ, ℝ).prod J) ∞ Φ.symm (β p) :=
      Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds hpt)
    refine (hsmooth.contMDiff.contMDiffAt.comp _
      (contMDiffAt_fst.comp _ hs)).congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds hpt] with z hz
    have hz' : β (Φ.symm z) = z :=
      (heq (Φ.toPartialEquiv.map_target hz)).trans (Φ.toPartialEquiv.right_inv hz)
    conv_lhs => rw [← hz']
    exact hfβ _
  have haway : ∀ m, m ∉ K → ∀ {T : Set M} {c : ℝ}, IsClosed T → m ∉ T →
      (∀ p : ℝ × S, β p ∉ T → 3 ≤ |p.1| → cutHeight b p.1 = c) →
      (∀ z, z ∉ range β → z ∉ T → f z = c) → ContMDiffAt I 𝓘(ℝ) ∞ f m :=
    fun m hm {T c} hT hmT hin hout => (contMDiffAt_const (c := c)).congr_of_eventuallyEq <| by
      filter_upwards [hK.isOpen_compl.mem_nhds hm, hT.isOpen_compl.mem_nhds hmT] with z hz hzT
      by_cases h : z ∈ range β
      · obtain ⟨p, rfl⟩ := h
        refine (hfβ p).trans (hin p hzT (le_of_not_gt fun h3 => hz ⟨p, ⟨?_, mem_univ _⟩, rfl⟩))
        exact ⟨(abs_lt.1 h3).1.le, (abs_lt.1 h3).2.le⟩
      · exact hout z h hzT
  have hbig : ∀ r : ℝ, |cutHeight b r| < 4 := fun r => by
    rcases le_or_gt 3 |r| with hr | hr
    · rw [hfar r hr]
      split_ifs <;> norm_num
    · have h3 := abs_lt.1 hr
      have := (hb01 r).1
      have := (hb01 r).2
      rw [abs_lt, cutHeight]
      split_ifs <;> constructor <;> nlinarith
  have hsmall : ∀ r : ℝ, |cutHeight b r| < 1 → |r| < 1 := fun r h => by
    by_contra hr
    obtain ⟨hlo, hhi⟩ := abs_lt.1 h
    rcases le_or_gt r 0 with h0 | h0
    · have : r ≤ -1 := by rw [not_lt, abs_of_nonpos h0] at hr; linarith
      rw [cutHeight, if_pos h0] at hlo
      nlinarith [(hb01 r).2]
    · have : 1 ≤ r := by rwa [not_lt, abs_of_pos h0] at hr
      rw [cutHeight, if_neg (not_le.2 h0)] at hhi
      nlinarith [(hb01 r).2]
  refine ⟨f, fun m => ?_, fun m hm hzero => ?_, ?_, ?_, fun p hp => ?_, fun m => ?_,
    fun m hm => ?_⟩
  · by_cases hr : m ∈ range β
    · obtain ⟨p, rfl⟩ := hr
      exact hloc p
    have hmK : m ∉ K := fun h => hr (image_subset_range _ _ h)
    by_cases hm₁ : m ∈ H₁
    · have hm₂ : m ∉ H₂ := fun h => hr (image_subset_range _ _ (hmeet ⟨hm₁, h⟩))
      refine haway m hmK (c := -1) hc₂ hm₂ (fun p hp h3 => ?_) fun z hz hzT => ?_
      · rw [hfar _ h3, if_pos (not_le.1 (mt (h₂ p).2 hp)).le]
      · rw [hfn z hz, if_pos ((hu ▸ mem_univ z : z ∈ H₁ ∪ H₂).resolve_right hzT)]
    · refine haway m hmK (c := 1) hc₁ hm₁ (fun p hp h3 => ?_) fun z hz hzT => ?_
      · rw [hfar _ h3, if_neg (mt (h₁ p).2 hp)]
      · rw [hfn z hz, if_neg hzT]
  · obtain ⟨p, rfl⟩ : m ∈ range β := by
      by_contra h
      rw [hfn m h] at hm
      split_ifs at hm <;> norm_num at hm
    have hp : p.1 = 0 := by
      rw [hfβ] at hm
      rcases lt_trichotomy p.1 0 with h | h | h
      · exact absurd hm (hneg _ h).ne
      · exact h
      · exact absurd hm (hpos _ h).ne'
    have hev : f ∘ β =ᶠ[𝓝 p] Prod.fst := by
      filter_upwards [(continuous_fst.tendsto p).eventually
        (Metric.closedBall_mem_nhds p.1 two_pos)] with q hq
      exact (hfβ q).trans (hnear _ (by simpa [Real.dist_eq, hp] using hq))
    have hcomp := mfderiv_comp p ((hloc p).mdifferentiableAt (by simp))
      ((hd p).contMDiffAt.mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq, mfderiv_fst, hzero] at hcomp
    have := DFunLike.congr_fun hcomp ((1 : ℝ), (0 : F))
    exact one_ne_zero (α := ℝ) this
  · ext m
    by_cases hr : m ∈ range β
    · obtain ⟨p, rfl⟩ := hr
      rw [h₁, mem_ofPred_eq, hfβ]
      rcases lt_trichotomy p.1 0 with h | h | h
      · exact iff_of_true h.le (hneg _ h).le
      · rw [h, hnear 0 (by norm_num)]
      · exact iff_of_false h.not_ge (hpos _ h).not_ge
    · rw [mem_ofPred_eq, hfn m hr]
      split_ifs with h <;> simp [h]
  · ext m
    by_cases hr : m ∈ range β
    · obtain ⟨p, rfl⟩ := hr
      rw [h₂, mem_ofPred_eq, hfβ]
      rcases lt_trichotomy p.1 0 with h | h | h
      · exact iff_of_false h.not_ge (hneg _ h).not_ge
      · rw [h, hnear 0 (by norm_num)]
      · exact iff_of_true h.le (hpos _ h).le
    · rw [mem_ofPred_eq, hfn m hr]
      split_ifs with h
      · exact iff_of_false (fun h' => hr (image_subset_range _ _ (hmeet ⟨h, h'⟩))) (by norm_num)
      · exact iff_of_true ((hu ▸ mem_univ m : m ∈ H₁ ∪ H₂).resolve_left h) (by norm_num)
  · rw [hfβ, hnear _ (hp.trans one_le_two)]
  · by_cases hr : m ∈ range β
    · obtain ⟨p, rfl⟩ := hr
      rw [hfβ]
      exact hbig _
    · rw [hfn m hr]
      split_ifs <;> norm_num
  · by_cases hr : m ∈ range β
    · obtain ⟨p, rfl⟩ := hr
      rw [hfβ] at hm
      exact ⟨p, hsmall _ hm, rfl⟩
    · rw [hfn m hr] at hm
      split_ifs at hm <;> norm_num at hm

end FusionFieldTheory
