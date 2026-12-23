/-
Smooth choices of one of two opposite unit vectors along the real line.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Real.Cardinality

/-!
# Signs along the real line

A smooth field of pairs of opposite unit vectors along the real line has a smooth section,
whatever happens to it after a period: on an interval two continuous sections that agree at one
point agree everywhere, so the local sections fit together.

## Main results

* `Knot.eqOn_of_eq_or_eq_neg`: uniqueness on an interval.
* `Knot.exists_contDiff_section_of_pairs`: the section.
-/

open scoped Topology ContDiff
open Set Filter

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two continuous fields of unit vectors on a preconnected set that are opposite or equal at
each point and equal at one point are equal. -/
theorem eqOn_of_eq_or_eq_neg {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s)
    {f g : X → E} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (hu : ∀ x ∈ s, ‖f x‖ = 1)
    (hfg : ∀ x ∈ s, g x = f x ∨ g x = -f x) {x₀ : X} (hx₀ : x₀ ∈ s) (h₀ : g x₀ = f x₀) :
    EqOn g f s := by
  intro x hx
  have hff : ∀ y ∈ s, inner ℝ (f y) (f y) = (1 : ℝ) := fun y hy => by
    rw [real_inner_self_eq_norm_sq, hu y hy, one_pow]
  rcases hfg x hx with h | h
  · exact h
  · exfalso
    have h1 : inner ℝ (f x₀) (g x₀) = (1 : ℝ) := by rw [h₀, hff x₀ hx₀]
    have h2 : inner ℝ (f x) (g x) = (-1 : ℝ) := by rw [h, inner_neg_right, hff x hx]
    obtain ⟨y, hy, hy0⟩ := hs.intermediate_value hx hx₀ (hf.inner hg)
      (show (0 : ℝ) ∈ Icc (inner ℝ (f x) (g x)) (inner ℝ (f x₀) (g x₀)) by
        rw [h1, h2]; norm_num)
    change inner ℝ (f y) (g y) = (0 : ℝ) at hy0
    rcases hfg y hy with h3 | h3
    · rw [h3, hff y hy] at hy0
      exact one_ne_zero hy0
    · rw [h3, inner_neg_right, hff y hy] at hy0
      norm_num at hy0

/-- A field of pairs of opposite unit vectors along the real line with smooth local sections has
a smooth section through each of its vectors. -/
theorem exists_contDiff_section_of_pairs {L : ℝ → Set E}
    (hL : ∀ t, ∃ (U : Set ℝ) (n : ℝ → E), IsOpen U ∧ t ∈ U ∧ ContDiffOn ℝ ∞ n U ∧
      ∀ s ∈ U, ‖n s‖ = 1 ∧ L s = {n s, -n s})
    {a₀ : E} (ha₀ : a₀ ∈ L 0) :
    ∃ ν : ℝ → E, ContDiff ℝ ∞ ν ∧ ν 0 = a₀ ∧ ∀ t, ν t ∈ L t := by
  choose U n hU htU hn hpair using hL
  have hunit : ∀ t, ∀ a ∈ L t, ‖a‖ = 1 := fun t a ha => by
    rw [(hpair t t (htU t)).2] at ha
    rcases ha with rfl | rfl <;> simp [(hpair t t (htU t)).1]
  have hor : ∀ t, ∀ a ∈ L t, ∀ b ∈ L t, b = a ∨ b = -a := fun t a ha b hb => by
    rw [(hpair t t (htU t)).2] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  -- extension over one piece
  have step : ∀ (l c d : ℝ), l ≤ c → c ≤ d → ∀ τ, Icc c d ⊆ U τ → ∀ f : ℝ → E,
      ContinuousOn f (Icc l c) → (∀ t ∈ Icc l c, f t ∈ L t) →
      ∃ g : ℝ → E, ContinuousOn g (Icc l d) ∧ (∀ t ∈ Icc l d, g t ∈ L t) ∧
        EqOn g f (Icc l c) := by
    intro l c d hlc hcd τ hτ f hf hfL
    obtain ⟨σ, hσ, hσc⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ f c = σ • n τ c := by
      have hc := hfL c ⟨hlc, le_rfl⟩
      rw [(hpair τ c (hτ ⟨le_rfl, hcd⟩)).2] at hc
      rcases hc with h | h
      · exact ⟨1, Or.inl rfl, by simp [h]⟩
      · exact ⟨-1, Or.inr rfl, by simp [Set.mem_singleton_iff.1 h]⟩
    have hext : ContinuousOn (fun t => σ • n τ t) (Icc c d) :=
      ((hn τ).continuousOn.mono hτ).const_smul σ
    refine ⟨fun t => if t ≤ c then f t else σ • n τ t, ?_, fun t ht => ?_, fun t ht => if_pos ht.2⟩
    · rw [← Icc_union_Icc_eq_Icc hlc hcd]
      refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
      · exact hf.congr fun t ht => if_pos ht.2
      · refine hext.congr fun t ht => ?_
        rcases eq_or_lt_of_le ht.1 with rfl | h
        · simp [hσc]
        · simp [not_le.2 h]
    · by_cases h : t ≤ c
      · simpa [h] using hfL t ⟨ht.1, h⟩
      · have ht' : t ∈ U τ := hτ ⟨(not_le.1 h).le, ht.2⟩
        simp only [if_neg h]
        rw [(hpair τ t ht').2]
        rcases hσ with rfl | rfl <;> simp
  -- sections on all intervals
  have hseg : ∀ l r : ℝ, l ≤ r → ∃ f : ℝ → E,
      ContinuousOn f (Icc l r) ∧ ∀ t ∈ Icc l r, f t ∈ L t := by
    intro l r hlr
    obtain ⟨T, hT0, hTm, ⟨m, hm⟩, hTU⟩ := exists_monotone_Icc_subset_open_cover_Icc hlr
      (c := fun τ => (Subtype.val : Icc l r → ℝ) ⁻¹' U τ)
      (fun τ => (hU τ).preimage continuous_subtype_val)
      fun x _ => mem_iUnion.2 ⟨x, htU x⟩
    have key : ∀ k, ∃ f : ℝ → E, ContinuousOn f (Icc l (T k)) ∧
        ∀ t ∈ Icc l (T k : ℝ), f t ∈ L t := by
      intro k
      induction k with
      | zero =>
        obtain ⟨U₀, hU₀⟩ : ∃ f, f ∈ L l := ⟨n l l, by rw [(hpair l l (htU l)).2]; simp⟩
        exact ⟨fun _ => U₀, continuousOn_const, fun t ht => by
          rw [hT0] at ht
          rw [le_antisymm ht.2 ht.1]; exact hU₀⟩
      | succ k ih =>
        obtain ⟨f, hf, hfL⟩ := ih
        obtain ⟨τ, hτ⟩ := hTU k
        obtain ⟨g, hg, hgL, -⟩ := step l (T k) (T (k + 1)) (T k).2.1
          (hTm (Nat.le_succ k)) τ (fun x hx => hτ (a := ⟨x, (T k).2.1.trans hx.1,
            hx.2.trans (T (k + 1)).2.2⟩) ⟨hx.1, hx.2⟩) f hf hfL
        exact ⟨g, hg, hgL⟩
    have := key m
    rwa [hm m le_rfl] at this
  -- normalised at zero they agree
  have hnorm : ∀ N : ℕ, ∃ f : ℝ → E, ContinuousOn f (Icc (-(N : ℝ)) N) ∧
      (∀ t ∈ Icc (-(N : ℝ)) N, f t ∈ L t) ∧ f 0 = a₀ := by
    intro N
    have h0 : (0 : ℝ) ∈ Icc (-(N : ℝ)) N := ⟨by simp, by simp⟩
    obtain ⟨f, hf, hfL⟩ := hseg (-(N : ℝ)) N (h0.1.trans h0.2)
    rcases hor 0 a₀ ha₀ (f 0) (hfL 0 h0) with h | h
    · exact ⟨f, hf, hfL, h⟩
    · refine ⟨fun t => -f t, hf.neg, fun t ht => ?_, by simp [h]⟩
      have := hfL t ht
      rw [(hpair t t (htU t)).2] at this ⊢
      rcases this with h' | h'
      · simp [h']
      · simp [Set.mem_singleton_iff.1 h']
  choose f hf hfL hf0 using hnorm
  have hagree : ∀ M N : ℕ, M ≤ N → EqOn (f N) (f M) (Icc (-(M : ℝ)) M) := by
    intro M N hMN
    have hsub : Icc (-(M : ℝ)) M ⊆ Icc (-(N : ℝ)) N := Icc_subset_Icc (by simpa) (by simpa)
    exact eqOn_of_eq_or_eq_neg isPreconnected_Icc (hf M) ((hf N).mono hsub)
      (fun t ht => hunit t _ (hfL M t ht))
      (fun t ht => hor t _ (hfL M t ht) _ (hfL N t (hsub ht)))
      (x₀ := 0) ⟨by simp, by simp⟩ (by rw [hf0, hf0])
  set ν : ℝ → E := fun t => f ⌈|t|⌉₊ t with hν
  have hνeq : ∀ (N : ℕ) (t : ℝ), |t| ≤ N → ν t = f N t := fun N t ht =>
    ((hagree _ N (Nat.ceil_le.2 ht)) (abs_le.1 (Nat.le_ceil _))).symm
  have hνL : ∀ t, ν t ∈ L t := fun t => hfL _ t (abs_le.1 (Nat.le_ceil _))
  have hνc : Continuous ν := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (|t| + 1)
    have hnb : Icc (-(N : ℝ)) N ∈ 𝓝 t := Icc_mem_nhds
      (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
    exact ((hf N).continuousAt hnb).congr
      (Filter.eventuallyEq_of_mem hnb fun s hs => (hνeq N s (abs_le.2 hs)).symm)
  refine ⟨ν, contDiff_iff_contDiffAt.2 fun t => ?_, ?_, hνL⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hU t) t (htU t)
    have hor' : ∀ s ∈ Metric.ball t δ, ν s = n t s ∨ ν s = -n t s := fun s hs => by
      have := hνL s
      rw [(hpair t s (hball hs)).2] at this
      exact this
    have hsm := (hn t).contDiffAt ((hU t).mem_nhds (htU t))
    rcases hor' t (Metric.mem_ball_self hδ) with h | h
    · exact hsm.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds t hδ)
        (eqOn_of_eq_or_eq_neg (convex_ball t δ).isPreconnected ((hn t).continuousOn.mono hball)
          hνc.continuousOn (fun s hs => (hpair t s (hball hs)).1) hor'
          (Metric.mem_ball_self hδ) h))
    · exact hsm.neg.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds t hδ)
        (eqOn_of_eq_or_eq_neg (convex_ball t δ).isPreconnected
          (((hn t).continuousOn.mono hball).neg) hνc.continuousOn
          (fun s hs => by simp [(hpair t s (hball hs)).1])
          (fun s hs => by rcases hor' s hs with h' | h' <;> simp [h'])
          (Metric.mem_ball_self hδ) h))
  · simpa [hν] using hf0 0

end Knot
