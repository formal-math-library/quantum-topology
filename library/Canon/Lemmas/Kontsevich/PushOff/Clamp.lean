/-
The parameters of the points of the edges of a string picture as continuous functions of the height.
-/
import Canon.Lemmas.Kontsevich.Milnor.BridgeArcs

/-!
# The parameter on an edge as a function of the height

The height is strictly monotone on the arc of an edge of a string picture. So the parameter of the
point of the arc at a given height is a continuous function of the height, and it extends to all
heights by the parameters of the two end points.

## Main definitions

* `Kontsevich.PushOff.edgeClamp`: the extended parameter.

## Main results

* `Kontsevich.PushOff.continuous_edgeClamp`: the extended parameter is continuous.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture Set

/-- An injective continuous function on a compact interval has a continuous left inverse, which is
constant below and above the values of the function. -/
theorem exists_continuous_leftInverse {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ x ∈ Icc a b, g (f x) = x) ∧
      ∀ y, g y = g (max (min (f a) (f b)) (min (max (f a) (f b)) y)) := by
  have hF : Topology.IsClosedEmbedding ((Icc a b).domRestrict f) :=
    (continuousOn_iff_continuous_domRestrict.1 hf).isClosedEmbedding (injOn_iff_injective.1 hi)
  have hle : min (f a) (f b) ≤ max (f a) (f b) := min_le_max
  have hmem : ∀ y : Icc (min (f a) (f b)) (max (f a) (f b)),
      (y : ℝ) ∈ range ((Icc a b).domRestrict f) := fun y => by
    rw [range_domRestrict]
    have h := intermediate_value_uIcc (by rwa [uIcc_of_le hab]) y.2
    rwa [uIcc_of_le hab] at h
  have hm : ∀ x ∈ Icc a b, f x ∈ Icc (min (f a) (f b)) (max (f a) (f b)) := fun x hx => by
    have ha := left_mem_Icc.2 hab
    have hb := right_mem_Icc.2 hab
    rcases hf.strictMonoOn_of_injOn_Icc' hab hi with h | h
    · exact ⟨min_le_of_left_le (h.monotoneOn ha hx hx.1),
        le_max_of_le_right (h.monotoneOn hx hb hx.2)⟩
    · exact ⟨min_le_of_right_le (h.antitoneOn hx hb hx.2),
        le_max_of_le_left (h.antitoneOn ha hx hx.1)⟩
  set e := hF.isEmbedding.toHomeomorph with he
  refine ⟨IccExtend hle fun y => (e.symm ⟨y, hmem y⟩ : ℝ), ?_, fun x hx => ?_, fun y => ?_⟩
  · refine Continuous.Icc_extend' (continuous_subtype_val.comp (e.symm.continuous.comp ?_))
    exact continuous_subtype_val.subtype_mk _
  · rw [IccExtend_of_mem _ _ (hm x hx)]
    have h1 : e ⟨x, hx⟩ = ⟨f x, hmem ⟨f x, hm x hx⟩⟩ := rfl
    rw [← h1, e.symm_apply_apply]
  · have h1 : projIcc _ _ hle (max (min (f a) (f b)) (min (max (f a) (f b)) y)) =
        projIcc _ _ hle y := Subtype.ext <| by
      rw [coe_projIcc, coe_projIcc, min_eq_right (max_le hle (min_le_left _ _)),
        max_eq_right (le_max_left _ _)]
    simp only [IccExtend, Function.comp_apply, h1]

variable {m : ℕ} {M : StringPicture m} {T : TangleB m 0} {a b : Fin M.c → ℝ} {e : Fin M.c}
  {t : ℝ}

/-- The parameter of the point of the edge `e` at the height `t`. Below the edge this is the
parameter of its lower end, and above the edge that of its upper end. -/
def edgeClamp (M : StringPicture m) (T : TangleB m 0) (a b : Fin M.c → ℝ) (e : Fin M.c)
    (t : ℝ) : ℝ :=
  if t ≤ M.lo e then if M.up e then a e else b e
  else if M.hi e ≤ t then if M.up e then b e else a e else edgeParam M T a b e t

theorem edgeClamp_of_le_lo (ht : t ≤ M.lo e) :
    edgeClamp M T a b e t = if M.up e then a e else b e :=
  if_pos ht

theorem edgeClamp_of_alive (ht : M.Alive e t) : edgeClamp M T a b e t = edgeParam M T a b e t := by
  rw [edgeClamp, if_neg ht.1.not_ge, if_neg ht.2.not_ge]

theorem lo_lt_hi (hP : M.PresentsBy T a b) (e : Fin M.c) : M.lo e < M.hi e := by
  have h := hP.alive_arcHeight (e := e) (x := (a e + b e) / 2)
    ⟨by linarith [(hP.mem e).2.1], by linarith [(hP.mem e).2.1]⟩
  exact h.1.trans h.2

theorem edgeClamp_of_hi_le (hP : M.PresentsBy T a b) (ht : M.hi e ≤ t) :
    edgeClamp M T a b e t = if M.up e then b e else a e := by
  rw [edgeClamp, if_neg ((lo_lt_hi hP e).trans_le ht).not_ge, if_pos ht]

/-- The parameter on an edge depends continuously on the height. -/
theorem continuous_edgeClamp (hP : M.PresentsBy T a b) (e : Fin M.c) :
    Continuous (edgeClamp M T a b e) := by
  have hi : InjOn (T.arcHeight (M.strand e)) (Icc (a e) (b e)) := by
    cases he : M.up e
    · exact (hP.strictAntiOn_arcHeight he).injOn
    · exact (hP.strictMonoOn_arcHeight he).injOn
  have hab := (hP.mem e).2.1
  obtain ⟨σ, hσ, h1, h2⟩ := exists_continuous_leftInverse hab.le
    (TangleB.contDiff_arcHeight T (M.strand e)).continuous.continuousOn hi
  rw [← hP.lo e, ← hP.hi e] at h2
  have ha := h1 _ (left_mem_Icc.2 hab.le)
  have hb := h1 _ (right_mem_Icc.2 hab.le)
  have hlt := lo_lt_hi hP e
  convert hσ using 1
  funext t
  rcases le_or_gt t (M.lo e) with ht | ht
  · rw [edgeClamp_of_le_lo ht, h2, min_eq_right (ht.trans hlt.le), max_eq_left ht, hP.lo e]
    by_cases he : M.up e = true
    · rw [if_pos he, min_eq_left ((hP.up e).1 he).le, ha]
    · rw [if_neg he, min_eq_right (not_lt.1 fun h => he ((hP.up e).2 h)), hb]
  · rcases le_or_gt (M.hi e) t with ht' | ht'
    · rw [edgeClamp_of_hi_le hP ht', h2, min_eq_left ht', max_eq_right hlt.le, hP.hi e]
      by_cases he : M.up e = true
      · rw [if_pos he, max_eq_right ((hP.up e).1 he).le, hb]
      · rw [if_neg he, max_eq_left (not_lt.1 fun h => he ((hP.up e).2 h)), ha]
    · rw [edgeClamp_of_alive ⟨ht, ht'⟩, ← h1 _ (Ioo_subset_Icc_self (hP.edgeParam_mem ⟨ht, ht'⟩)),
        hP.arcHeight_edgeParam ⟨ht, ht'⟩]

/-- The point of an edge at one of its heights has this height. -/
theorem arcHeight_edgeClamp (hP : M.PresentsBy T a b) (ht : t ∈ Icc (M.lo e) (M.hi e)) :
    T.arcHeight (M.strand e) (edgeClamp M T a b e t) = t := by
  have h1 : M.up e = true → T.arcHeight (M.strand e) (a e) ≤ T.arcHeight (M.strand e) (b e) :=
    fun he => ((hP.up e).1 he).le
  have h2 : ¬ M.up e = true → T.arcHeight (M.strand e) (b e) ≤ T.arcHeight (M.strand e) (a e) :=
    fun he => not_lt.1 fun h => he ((hP.up e).2 h)
  rcases ht.1.eq_or_lt with h | h
  · rw [edgeClamp_of_le_lo h.ge, ← h, hP.lo e]
    split_ifs with he
    · rw [min_eq_left (h1 he)]
    · rw [min_eq_right (h2 he)]
  · rcases ht.2.eq_or_lt with h' | h'
    · rw [edgeClamp_of_hi_le hP h'.ge, h', hP.hi e]
      split_ifs with he
      · rw [max_eq_right (h1 he)]
      · rw [max_eq_left (h2 he)]
    · rw [edgeClamp_of_alive ⟨h, h'⟩, hP.arcHeight_edgeParam ⟨h, h'⟩]

theorem edgeClamp_mem (hP : M.PresentsBy T a b) (e : Fin M.c) (t : ℝ) :
    edgeClamp M T a b e t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1, h2⟩ := hP.mem e
  have ha : a e ∈ Icc (0 : ℝ) 1 := ⟨h0, h1.le.trans h2⟩
  have hb : b e ∈ Icc (0 : ℝ) 1 := ⟨h0.trans h1.le, h2⟩
  rcases le_or_gt t (M.lo e) with ht | ht
  · rw [edgeClamp_of_le_lo ht]
    split_ifs
    exacts [ha, hb]
  · rcases le_or_gt (M.hi e) t with ht' | ht'
    · rw [edgeClamp_of_hi_le hP ht']
      split_ifs
      exacts [hb, ha]
    · rw [edgeClamp_of_alive ⟨ht, ht'⟩]
      exact hP.mem_Icc_of_mem_Ioo (hP.edgeParam_mem ⟨ht, ht'⟩)

end Kontsevich.PushOff

end
