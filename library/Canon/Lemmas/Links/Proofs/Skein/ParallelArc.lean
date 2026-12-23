import Canon.Lemmas.Links.Proofs.Skein.HalfDiscArc
import Canon.Other.Proofs.Skein.Stated.Reduced

/-!
# Parallel arcs of a surface

Two arcs of a surface are parallel when they are homotopic with ends moving in the boundary, up to
the direction in which they run.  In the half-plane without the origin all paths that join the two
half-lines of the boundary are parallel, so the same holds around every puncture of the boundary.

## Main definitions and results

* `IsProperArc g`: the path `g` is an embedded arc with its ends in the boundary.
* `AreParallel g k`: the paths are homotopic with ends moving in the boundary.
* `IsProperArc.areParallel`: proper arcs with one image are parallel.
* `areParallel_comp`: paths around the origin of the half-plane are parallel.
-/

open Set Function Topology
open Canon.Skein (endTime endTime_mem)
open Skein Skein.HalfPlaneBoundary
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.MullerDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- A proper arc of a surface: an embedded path that meets the boundary exactly in its two ends. -/
structure IsProperArc (g : ℝ → M) : Prop where
  /-- The path is continuous. -/
  continuousOn : ContinuousOn g (Icc 0 1)
  /-- The path has no double point. -/
  injOn : InjOn g (Icc 0 1)
  /-- Exactly the ends are boundary points. -/
  mem_boundary_iff : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ (𝓡∂ 2).boundary M ↔ t = 0 ∨ t = 1

/-- Two paths of a surface are parallel: up to turning one of them round, they are homotopic with
ends moving in the boundary. -/
def AreParallel (g k : ℝ → M) : Prop :=
  ∃ (r : Bool) (H : ℝ × ℝ → M), ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = g t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = k (if r then 1 - t else t)) ∧
    ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (H (s, endTime b))

theorem turn_mem {r : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (if r then 1 - t else t) ∈ Icc (0 : ℝ) 1 := by
  cases r <;> simp_all

theorem exists_turn_endTime (r b : Bool) :
    ∃ b', (if r then 1 - endTime b else endTime b) = endTime b' := by
  cases r
  · exact ⟨b, rfl⟩
  · exact ⟨!b, by cases b <;> simp [endTime]⟩

theorem continuous_turn (r : Bool) : Continuous fun t : ℝ => if r then 1 - t else t := by
  cases r <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

namespace AreParallel

variable {g k l : ℝ → M}

/-- Being parallel is symmetric. -/
protected theorem symm (h : AreParallel g k) : AreParallel k g := by
  obtain ⟨r, H, hH, h₀, h₁, hb⟩ := h
  refine ⟨r, fun p => H (1 - p.1, if r then 1 - p.2 else p.2),
    hH.comp (Continuous.continuousOn ((continuous_const.sub continuous_fst).prodMk
      ((continuous_turn r).comp continuous_snd))) fun p hp => ⟨⟨by linarith [hp.1.2],
      by linarith [hp.1.1]⟩, turn_mem hp.2⟩, fun t ht => ?_, fun t ht => ?_, fun b s hs => ?_⟩
  · simp only [sub_zero]
    rw [h₁ _ (turn_mem ht)]
    cases r <;> simp
  · simp only [sub_self]
    exact h₀ _ (turn_mem ht)
  · obtain ⟨b', e⟩ := exists_turn_endTime r b
    show (𝓡∂ 2).IsBoundaryPoint (H (1 - s, _))
    rw [e]
    exact hb b' _ ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- Being parallel is transitive. -/
protected theorem trans (h : AreParallel g k) (h' : AreParallel k l) : AreParallel g l := by
  obtain ⟨r, H, hH, h₀, h₁, hb⟩ := h
  obtain ⟨r', H', hH', h₀', h₁', hb'⟩ := h'
  refine ⟨xor r r', fun p => if p.1 ≤ 1 / 2 then H (2 * p.1, p.2) else
    H' (2 * p.1 - 1, if r then 1 - p.2 else p.2), ?_, fun t ht => ?_, fun t ht => ?_,
    fun b s hs => ?_⟩
  · refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have e : p.1 = 1 / 2 := by
        simpa using frontier_le_subset_eq continuous_fst continuous_const hp.2
      simp only [e]
      norm_num
      rw [h₁ _ hp.1.2, h₀' _ (turn_mem hp.1.2)]
    · refine hH.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨?_, hp.1.2⟩
      have e : p.1 ≤ 1 / 2 :=
        closure_minimal (subset_refl _) (isClosed_le continuous_fst continuous_const) hp.2
      exact ⟨by linarith [hp.1.1.1], by linarith⟩
    · refine hH'.comp (Continuous.continuousOn (Continuous.prodMk (by fun_prop)
        ((continuous_turn r).comp continuous_snd))) fun p hp => ⟨?_, turn_mem hp.1.2⟩
      have e : 1 / 2 ≤ p.1 := closure_minimal (fun q hq => (not_le.1 hq).le)
        (isClosed_le continuous_const continuous_fst) hp.2
      exact ⟨by linarith, by linarith [hp.1.1.2]⟩
  · norm_num
    exact h₀ t ht
  · norm_num
    rw [h₁' _ (turn_mem ht)]
    cases r <;> cases r' <;> simp
  · dsimp only
    split_ifs with hc
    · exact hb b _ ⟨by linarith [hs.1], by linarith⟩
    all_goals
      obtain ⟨b', e⟩ := exists_turn_endTime r b
    all_goals simp_all only [if_true, Bool.false_eq_true, if_false]
    all_goals exact hb' b' _ ⟨by linarith [hs.1, not_le.1 hc], by linarith [hs.2]⟩

end AreParallel

/-- **Proper arcs with one image are parallel.** -/
theorem IsProperArc.areParallel [T2Space M] {g k : ℝ → M} (hg : IsProperArc g) (hk : IsProperArc k)
    (h : MapsTo g (Icc 0 1) (k '' Icc 0 1)) : AreParallel g k := by
  choose! ρ hρ hρe using fun t (ht : t ∈ Icc (0 : ℝ) 1) => h ht
  have hemb : IsEmbedding ((Icc (0 : ℝ) 1).domRestrict k) :=
    (hk.continuousOn.domRestrict.isClosedEmbedding fun x y e =>
      Subtype.ext (hk.injOn x.2 y.2 e)).isEmbedding
  have hρc : ContinuousOn ρ (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun t : Icc (0 : ℝ) 1 => (⟨ρ t, hρ t t.2⟩ : Icc (0 : ℝ) 1) :=
      hemb.isInducing.continuous_iff.2 (hg.continuousOn.domRestrict.congr fun t => (hρe t t.2).symm)
    exact continuous_subtype_val.comp this
  have hend : ∀ b, ρ (endTime b) = 0 ∨ ρ (endTime b) = 1 := fun b =>
    (hk.mem_boundary_iff _ (hρ _ (endTime_mem b))).1 (by
      rw [hρe _ (endTime_mem b)]
      exact (hg.mem_boundary_iff _ (endTime_mem b)).2 (by cases b <;> simp [endTime]))
  have hne : ρ (endTime false) ≠ ρ (endTime true) := fun e => by
    have := hg.injOn (endTime_mem false) (endTime_mem true)
      (by rw [← hρe _ (endTime_mem false), ← hρe _ (endTime_mem true), e])
    simp [endTime] at this
  -- the straight change of parameter
  set r : Bool := decide (ρ (endTime false) = 1) with hr
  set τ : ℝ → ℝ := fun t => if r then 1 - t else t with hτdef
  have hτe : ∀ b, τ (endTime b) = ρ (endTime b) := by
    have h0 := hend false
    have h1 := hend true
    rintro (_ | _) <;> rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    all_goals first
      | exact absurd (h0.trans h1.symm) hne
      | (simp only [endTime, cond_false, cond_true] at h0 h1; simp [hτdef, hr, endTime, h0, h1])
  have hK : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (1 - q.1) * ρ q.2 + q.1 * τ q.2 ∈ Icc (0 : ℝ) 1 := fun q hq =>
    convex_Icc (0 : ℝ) 1 (hρ _ hq.2) (turn_mem hq.2) (by linarith [hq.1.2]) hq.1.1 (by ring)
  refine ⟨r, fun q => k ((1 - q.1) * ρ q.2 + q.1 * τ q.2), hk.continuousOn.comp
      (((continuous_const.sub continuous_fst).continuousOn.mul
        (hρc.comp continuous_snd.continuousOn fun q hq => hq.2)).add
        (continuous_fst.mul ((continuous_turn r).comp continuous_snd)).continuousOn) hK,
    fun t ht => ?_, fun t _ => ?_, fun b s hs => ?_⟩
  · simpa using hρe t ht
  · simp [hτdef]
  · dsimp only
    rw [hτe b, show (1 - s) * ρ (endTime b) + s * ρ (endTime b) = ρ (endTime b) by ring,
      hρe _ (endTime_mem b)]
    exact (hg.mem_boundary_iff _ (endTime_mem b)).2 (by cases b <;> simp [endTime])

/-- The straight way from one point of the half-plane to another. -/
def segment (s : ℝ) (x y : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  ⟨!₂[max 0 ((1 - s) * x.1 0 + s * y.1 0), (1 - s) * x.1 1 + s * y.1 1], le_max_left _ _⟩

theorem segment_val_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x y : EuclideanHalfSpace 2) :
    (segment s x y).1 0 = (1 - s) * x.1 0 + s * y.1 0 :=
  max_eq_right (add_nonneg (mul_nonneg (by linarith [hs.2]) x.2) (mul_nonneg hs.1 y.2))

theorem segment_val_one (s : ℝ) (x y : EuclideanHalfSpace 2) :
    (segment s x y).1 1 = (1 - s) * x.1 1 + s * y.1 1 := rfl

theorem segment_zero (x y : EuclideanHalfSpace 2) : segment 0 x y = x := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k
  · exact (segment_val_zero (by simp) x y).trans (by simp)
  · exact (segment_val_one 0 x y).trans (by simp)

theorem segment_one (x y : EuclideanHalfSpace 2) : segment 1 x y = y := by
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k
  · exact (segment_val_zero (by simp) x y).trans (by simp)
  · exact (segment_val_one 1 x y).trans (by simp)

/-- **Paths around the origin of the half-plane are parallel** in the half-plane without the
origin, and so are their images. -/
theorem areParallel_comp {Ψ : EuclideanHalfSpace 2 → M} (hΨ : ContinuousOn Ψ {0}ᶜ)
    (hΨb : ∀ x, x ≠ 0 → x.1 0 = 0 → Ψ x ∈ (𝓡∂ 2).boundary M) {c q : ℝ → EuclideanHalfSpace 2}
    (hc : ContinuousOn c (Icc 0 1)) (hq : ContinuousOn q (Icc 0 1))
    (hc0 : ∀ t ∈ Icc (0 : ℝ) 1, c t ≠ 0) (hq0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (q t).1 0)
    (hce : ∀ b, (c (endTime b)).1 0 = 0) (hqe : ∀ b, (q (endTime b)).1 0 = 0)
    (hcs : (c 0).1 1 * (c 1).1 1 < 0) (hqs : (q 0).1 1 * (q 1).1 1 < 0) :
    AreParallel (Ψ ∘ c) (Ψ ∘ q) := by
  obtain ⟨r, hr⟩ : ∃ r : Bool, ∀ b, 0 < (c (endTime b)).1 1 *
      (q (if r then 1 - endTime b else endTime b)).1 1 := by
    rcases mul_neg_iff.1 hcs with ⟨c₀, c₁⟩ | ⟨c₀, c₁⟩ <;>
      rcases mul_neg_iff.1 hqs with ⟨q₀, q₁⟩ | ⟨q₀, q₁⟩
    · exact ⟨false, by rintro (_ | _) <;> simp [endTime] <;> nlinarith⟩
    · exact ⟨true, by rintro (_ | _) <;> simp [endTime] <;> nlinarith⟩
    · exact ⟨true, by rintro (_ | _) <;> simp [endTime] <;> nlinarith⟩
    · exact ⟨false, by rintro (_ | _) <;> simp [endTime] <;> nlinarith⟩
  have hqr : ∀ b, (q (if r then 1 - endTime b else endTime b)).1 0 = 0 := fun b => by
    obtain ⟨b', e⟩ := exists_turn_endTime r b
    rw [e]
    exact hqe b'
  have hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      segment p.1 (c p.2) (q (if r then 1 - p.2 else p.2)) ≠ 0 := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩ e
    have e₀ := (segment_val_zero hs _ _).symm.trans (congrArg (fun x => x.1 0) e)
    have e₁ := (segment_val_one s _ _).symm.trans (congrArg (fun x => x.1 1) e)
    have z₀ : (0 : EuclideanHalfSpace 2).1 0 = 0 := rfl
    have z₁ : (0 : EuclideanHalfSpace 2).1 1 = 0 := rfl
    simp only [z₀, z₁] at e₀ e₁
    have hcn := (c t).2
    have hqn := (q (if r then 1 - t else t)).2
    by_cases hend : ∃ b, t = endTime b
    · obtain ⟨b, rfl⟩ := hend
      have h := hr b
      have hs' : s ∈ Icc (0 : ℝ) 1 := hs
      generalize (c (endTime b)).1 1 = x at e₁ h
      generalize (q (if r then 1 - endTime b else endTime b)).1 1 = y at e₁ h
      have hx : x ≠ 0 := left_ne_zero_of_mul h.ne'
      have : 0 < (1 - s) * (x * x) + s * (x * y) := by
        rcases hs'.1.eq_or_lt with rfl | h0
        · simpa using mul_self_pos.2 hx
        · exact add_pos_of_nonneg_of_pos
            (mul_nonneg (by linarith [hs'.2]) (mul_self_nonneg x)) (mul_pos h0 h)
      exact this.ne' (by linear_combination x * e₁)
    · have ht' : (if r then 1 - t else t) ∈ Ioo (0 : ℝ) 1 := by
        have h0 : t ≠ 0 := fun h => hend ⟨false, h⟩
        have h1 : t ≠ 1 := fun h => hend ⟨true, h⟩
        have h2 := lt_of_le_of_ne ht.1 (Ne.symm h0)
        have h3 := lt_of_le_of_ne ht.2 h1
        cases r <;> simp <;> constructor <;> linarith
      have hq' := hq0 _ ht'
      obtain rfl : s = 0 := by
        refine le_antisymm (not_lt.1 fun h => ?_) hs.1
        nlinarith [mul_pos h hq', mul_nonneg (sub_nonneg.2 hs.2) hcn]
      rw [segment_zero] at e
      exact hc0 t ht e
  refine ⟨r, fun p => Ψ (segment p.1 (c p.2) (q (if r then 1 - p.2 else p.2))), ?_, fun t _ => ?_,
    fun t _ => ?_, fun b s hs => ?_⟩
  · refine hΨ.comp ?_ hne
    have hc' : ∀ k : Fin 2, ContinuousOn (fun p : ℝ × ℝ => (c p.2).1 k) (Icc 0 1 ×ˢ Icc 0 1) :=
      fun k => (continuous_coord k).comp_continuousOn
        (hc.comp continuous_snd.continuousOn fun p hp => hp.2)
    have hq' : ∀ k : Fin 2, ContinuousOn (fun p : ℝ × ℝ => (q (if r then 1 - p.2 else p.2)).1 k)
        (Icc 0 1 ×ˢ Icc 0 1) := fun k => (continuous_coord k).comp_continuousOn
      (hq.comp ((continuous_turn r).comp continuous_snd).continuousOn fun p hp => turn_mem hp.2)
    have hl : ∀ k : Fin 2, ContinuousOn (fun p : ℝ × ℝ => (1 - p.1) * (c p.2).1 k +
        p.1 * (q (if r then 1 - p.2 else p.2)).1 k) (Icc 0 1 ×ˢ Icc 0 1) := fun k =>
      ((continuous_const.sub continuous_fst).continuousOn.mul (hc' k)).add
        (continuous_fst.continuousOn.mul (hq' k))
    refine IsInducing.subtypeVal.continuousOn_iff.2 ((PiLp.continuous_toLp 2 _).comp_continuousOn
      (continuousOn_pi.2 fun k => ?_))
    fin_cases k
    exacts [continuousOn_const.sup (hl 0), hl 1]
  · simp only [segment_zero, comp_apply]
  · simp only [segment_one, comp_apply]
  · refine hΨb _ (hne (s, endTime b) ⟨hs, endTime_mem b⟩) ?_
    simp only [segment_val_zero hs, hce, hqr, mul_zero, add_zero]

end Published.Links.MullerDiagram

end
