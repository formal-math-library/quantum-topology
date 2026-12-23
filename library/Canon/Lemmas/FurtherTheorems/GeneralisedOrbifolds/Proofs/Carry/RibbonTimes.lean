/-
Parameters of the tubes round the ribbons of a graph.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.FrameTimes
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.GraphFrame

/-!
# Parameters of the tubes round the ribbons

The height of a point of the axis of a tube tells how far it is along the ribbon.  The ends of the
tube are near the coupons on which the ribbon ends, and at a free base the tube reaches the face.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.tubeEnd`: the ends of the heights of a tube.
* `FurtherTheorems.GeneralisedOrbifolds.IsTubeTime`: the parameters.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isTubeTime`: they exist.
-/

open CategoryTheory DGGPR.Spanning MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis
open TangleB (revParam revParam_revParam)
open scoped ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B} {r : Fin D.graph.ribbons}

open Classical in
/-- The heights of the middle of a tube in the three cases. -/
theorem tubeMiddle_eq (r : Fin D.graph.ribbons) : tubeMiddle D r =
    if D.graph.IsFree (r, D.graph.dir r) then Ioo (3 / 8) 3
    else if D.graph.IsFree (r, !D.graph.dir r) then Ioo (-2) (5 / 8) else Ioo (3 / 8) (5 / 8) := by
  unfold tubeMiddle freeSide
  split_ifs <;> rfl

open Classical in
/-- The ends of the heights of a tube. -/
def tubeEnd (D : Diagram A B) (r : Fin D.graph.ribbons) (top : Bool) : ℝ :=
  if top then if D.graph.IsFree (r, D.graph.dir r) then 3 else 2
  else if D.graph.IsFree (r, !D.graph.dir r) then -2 else -1

/-- The heights of the tube of a ribbon run along it by `f`, and what is not in the middle is in
the set `G`. -/
structure IsTubeTime (D : Diagram A B) (G : Set (ℝ × ℝ × ℝ)) (r : Fin D.graph.ribbons)
    (f : ℝ → ℝ) : Prop where
  /-- The parameter is smooth in the height. -/
  smooth : ContDiff ℝ ∞ f
  /-- It increases. -/
  deriv_pos : ∀ t, 0 < deriv f t
  /-- The heights belong to the ribbon. -/
  mem_Icc : ∀ z ∈ Icc (tubeEnd D r false) (tubeEnd D r true), f z ∈ Icc (0 : ℝ) 1
  /-- Those of the tube are inside it. -/
  mem_Ioo : ∀ z ∈ Icc (-1 : ℝ) 2 ∪ tubeMiddle D r, f z ∈ Ioo (0 : ℝ) 1
  /-- The heights meet no coupon. -/
  off : ∀ z ∈ Icc (tubeEnd D r false) (tubeEnd D r true), ∀ c, ∀ q ∈ unitSquare,
    orientedStrand D r (f z) ≠ D.plaque c q
  /-- The ends of the tube are in `G`. -/
  ends : ∀ z ∈ Icc (-1 : ℝ) 2, z ∉ tubeMiddle D r → orientedStrand D r (f z) ∈ G
  /-- The rest of the ribbon is in the middle of the tube. -/
  cover : ∀ s ∈ Icc (0 : ℝ) 1, (∀ e, D.graph.IsFree (r, e) → s ≠ level (e == D.graph.dir r)) →
    orientedStrand D r s ∈ G ∨ ∃ z ∈ tubeMiddle D r, f z = s
  /-- At a free base the tube goes to the face. -/
  free : ∀ e, D.graph.IsFree (r, e) →
    f (if e = D.graph.dir r then 3 else -2) = level (e == D.graph.dir r)

/-- A base of a ribbon without annuli is free or on a coupon. -/
theorem isFree_or_mem_legs (hr : D.graph.annular r = false) (e : Bool) :
    D.graph.IsFree (r, e) ∨ ∃ c top, (r, e) ∈ D.graph.legs c top := by
  by_contra! h
  exact h.1 ⟨hr, h.2⟩

/-- Distances from a base that are in `G` if the base is on a coupon. -/
theorem exists_baseDistances {G : Set (ℝ × ℝ × ℝ)} (hG : IsOpen G)
    (hp : ∀ c, ∀ q ∈ unitSquare, D.plaque c q ∈ G) (hr : D.graph.annular r = false) (e : Bool) :
    ∃ j l : ℝ, 0 ≤ j ∧ j < l ∧ l < 1 / 2 ∧ (D.graph.IsFree (r, e) → j = 0) ∧
      (¬ D.graph.IsFree (r, e) → 0 < j ∧ ∀ t ∈ Icc 0 l,
        orientedStrand D r (revParam (e == D.graph.dir r) t) ∈ G) := by
  by_cases hF : D.graph.IsFree (r, e)
  · exact ⟨0, 1 / 4, le_rfl, by norm_num, by norm_num, fun _ => rfl, fun h => absurd hF h⟩
  obtain ⟨c, top, hl⟩ := (isFree_or_mem_legs hr e).resolve_left hF
  obtain ⟨xs, -, hxs, hF₂⟩ := D.legs_attached c top
  obtain ⟨i, hi⟩ := List.get_of_mem hl
  rw [List.forall₂_iff_get] at hF₂
  have hx := hF₂.2 i.1 i.2 (hF₂.1 ▸ i.2)
  have hbase : orientedStrand D r (revParam (e == D.graph.dir r) 0) ∈ G := by
    have h0 : revParam (e == D.graph.dir r) 0 = level (e == D.graph.dir r) := by
      cases e == D.graph.dir r <;> simp [revParam, level]
    rw [h0, ← revParam_level, orientedStrand, revParam_revParam]
    have := hx.1
    simp only [hi, Fin.eta] at this
    rw [this]
    refine hp c _ ⟨Ioo_subset_Icc_self (hxs _ (List.get_mem _ _)), ?_⟩
    cases top <;> norm_num [level]
  have hc : Continuous fun t => orientedStrand D r (revParam (e == D.graph.dir r) t) :=
    contDiff_orientedStrand.continuous.comp (TangleB.revParam_contDiff _).continuous
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hG.preimage hc) 0 hbase
  have hm : 0 < min (ε / 2) (1 / 4) := by positivity
  refine ⟨min (ε / 2) (1 / 4) / 2, min (ε / 2) (1 / 4), by positivity, by linarith,
    by linarith [min_le_right (ε / 2) (1 / 4)], fun h => absurd h hF, fun _ => ⟨by positivity,
      fun t ht => hball ?_⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [ht.2, min_le_left (ε / 2) (1 / 4)]

/-- **Parameters of tubes exist.** -/
theorem exists_isTubeTime {G : Set (ℝ × ℝ × ℝ)} (hG : IsOpen G)
    (hp : ∀ c, ∀ q ∈ unitSquare, D.plaque c q ∈ G)
    (hbase : ∃ e c top, (r, e) ∈ D.graph.legs c top) : ∃ f, IsTubeTime D G r f := by
  obtain ⟨e₀, c₀, top₀, hl₀⟩ := hbase
  have hr : D.graph.annular r = false := by
    by_contra h
    exact D.graph.annular_not_leg r e₀ c₀ top₀ (by simpa using h) hl₀
  obtain ⟨j, l, h1, h2, h3, h4, h5⟩ := exists_baseDistances hG hp hr (!D.graph.dir r)
  obtain ⟨j', l', k1, k2, k3, k4, k5⟩ := exists_baseDistances hG hp hr (D.graph.dir r)
  simp only [Bool.not_beq_self, beq_self_eq_true, revParam, Bool.false_eq_true, if_false,
    if_true] at h5 k5
  have hlo : tubeEnd D r false ≤ -1 := by
    simp only [tubeEnd, Bool.false_eq_true, if_false]
    split_ifs <;> norm_num
  have hhi : 2 ≤ tubeEnd D r true := by
    simp only [tubeEnd, if_true]
    split_ifs <;> norm_num
  obtain ⟨f, hf, hf', v1, v2, v3, v4⟩ := exists_through_four (a := tubeEnd D r false) (b := 3 / 8)
    (c := 5 / 8) (d := tubeEnd D r true) (a' := j) (b' := l) (c' := 1 - l') (d' := 1 - j')
    (by linarith) (by norm_num) (by linarith) h2 (by linarith) (by linarith)
  have hm : StrictMono f := strictMono_of_deriv_pos hf'
  have hI : ∀ z ∈ Icc (tubeEnd D r false) (tubeEnd D r true), f z ∈ Icc j (1 - j') := fun z hz =>
    ⟨v1 ▸ hm.monotone hz.1, v4 ▸ hm.monotone hz.2⟩
  have hnot : D.graph.IsFree (r, !D.graph.dir r) → ¬ D.graph.IsFree (r, D.graph.dir r) :=
    fun h h' => by
      by_cases he : e₀ = D.graph.dir r
      · exact h'.2 c₀ top₀ (he ▸ hl₀)
      · exact h.2 c₀ top₀ (Bool.eq_not.2 he ▸ hl₀)
  have hH : ∀ z ∈ Icc (-1 : ℝ) 2 ∪ tubeMiddle D r,
      z ∈ Icc (tubeEnd D r false) (tubeEnd D r true) ∧
        (D.graph.IsFree (r, !D.graph.dir r) → tubeEnd D r false < z) ∧
        (D.graph.IsFree (r, D.graph.dir r) → z < tubeEnd D r true) := by
    intro z hz
    simp only [tubeEnd, tubeMiddle_eq, if_true, Bool.false_eq_true, if_false] at hz ⊢
    by_cases h : D.graph.IsFree (r, !D.graph.dir r)
    · simp only [hnot h, if_false, h, if_true] at hz ⊢
      rcases hz with hz | hz <;> refine ⟨⟨?_, ?_⟩, fun _ => ?_, fun h => h.elim⟩ <;>
        linarith [hz.1, hz.2]
    · by_cases h' : D.graph.IsFree (r, D.graph.dir r)
      · simp only [h', if_true, h, if_false] at hz ⊢
        rcases hz with hz | hz <;> refine ⟨⟨?_, ?_⟩, fun h => h.elim, fun _ => ?_⟩ <;>
          linarith [hz.1, hz.2]
      · simp only [h', if_false, h] at hz ⊢
        rcases hz with hz | hz <;> refine ⟨⟨?_, ?_⟩, fun h => h.elim, fun h => h.elim⟩ <;>
          linarith [hz.1, hz.2]
  refine ⟨f, hf, hf', fun z hz => ⟨h1.trans (hI z hz).1, by linarith [(hI z hz).2]⟩,
    fun z hz => ?_, fun z hz c q hq e => ?_, fun z hz hzn => ?_, fun s hs hsf => ?_,
    fun e he => ?_⟩
  · obtain ⟨hz', u1, u2⟩ := hH z hz
    constructor
    · by_cases h : D.graph.IsFree (r, !D.graph.dir r)
      · have := hm (u1 h)
        rw [v1, h4 h] at this
        exact this
      · linarith [(h5 h).1, (hI z hz').1]
    · by_cases h : D.graph.IsFree (r, D.graph.dir r)
      · have := hm (u2 h)
        rw [v4, k4 h] at this
        linarith
      · linarith [(k5 h).1, (hI z hz').2]
  · obtain ⟨e', top, hl, -, es⟩ := orientedStrand_eq_plaque
      (Or.inr ⟨h1.trans (hI z hz).1, by linarith [(hI z hz).2]⟩) hq e
    by_cases he : e' = D.graph.dir r
    · rw [he] at hl
      rw [he, beq_self_eq_true, show level true = 1 from if_pos rfl] at es
      linarith [(k5 fun h => h.2 c top hl).1, (hI z hz).2]
    · rw [Bool.eq_not.2 he] at hl
      rw [beq_eq_false_iff_ne.2 he, show level false = 0 from if_neg Bool.false_ne_true] at es
      linarith [(h5 fun h => h.2 c top hl).1, (hI z hz).1]
  · have hz' := hI z (hH z (Or.inl hz)).1
    have hS : ¬ D.graph.IsFree (r, !D.graph.dir r) → z ≤ 3 / 8 → orientedStrand D r (f z) ∈ G :=
      fun h hz => (h5 h).2 _ ⟨h1.trans hz'.1, v2 ▸ hm.monotone hz⟩
    have hE : ¬ D.graph.IsFree (r, D.graph.dir r) → 5 / 8 ≤ z → orientedStrand D r (f z) ∈ G :=
      fun h hz => by
        have := (k5 h).2 (1 - f z) ⟨by linarith [hz'.2], by linarith [hm.monotone hz]⟩
        rwa [sub_sub_cancel] at this
    rw [tubeMiddle_eq] at hzn
    split_ifs at hzn with h h' <;> rw [mem_Ioo, not_and_or, not_lt, not_lt] at hzn
    · exact hS (fun h' => hnot h' h) (hzn.resolve_right (by linarith [hz.2]))
    · exact hE h (hzn.resolve_left (by linarith [hz.1]))
    · exact hzn.elim (hS h') (hE h)
  · by_cases hs₀ : ¬ D.graph.IsFree (r, !D.graph.dir r) ∧ s ≤ l
    · exact Or.inl ((h5 hs₀.1).2 s ⟨hs.1, hs₀.2⟩)
    by_cases hs₁ : ¬ D.graph.IsFree (r, D.graph.dir r) ∧ 1 - l' ≤ s
    · refine Or.inl ?_
      have := (k5 hs₁.1).2 (1 - s) ⟨by linarith [hs.2], by linarith [hs₁.2]⟩
      rwa [sub_sub_cancel] at this
    refine Or.inr ?_
    rw [not_and_or, not_not, not_le] at hs₀ hs₁
    simp only [tubeEnd, if_true, Bool.false_eq_true, if_false] at v1 v4
    rw [tubeMiddle_eq]
    split_ifs with h h'
    · rw [if_pos h, k4 h, sub_zero] at v4
      have := hs.2.lt_of_ne (by simpa [level] using hsf _ h)
      exact exists_mem_Ioo_eq hf (by norm_num)
        ⟨v2 ▸ hs₀.resolve_left fun h' => hnot h' h, v4 ▸ this⟩
    · rw [if_pos h', h4 h'] at v1
      have := hs.1.lt_of_ne' (by simpa [level] using hsf _ h')
      exact exists_mem_Ioo_eq hf (by norm_num) ⟨v1 ▸ this, v3 ▸ hs₁.resolve_left h⟩
    · exact exists_mem_Ioo_eq hf (by norm_num)
        ⟨v2 ▸ hs₀.resolve_left h', v3 ▸ hs₁.resolve_left h⟩
  · simp only [tubeEnd, if_true, Bool.false_eq_true, if_false] at v1 v4
    by_cases hd : e = D.graph.dir r
    · rw [hd] at he
      rw [if_pos he, k4 he, sub_zero] at v4
      rw [if_pos hd, v4, hd, beq_self_eq_true]
      rfl
    · rw [Bool.eq_not.2 hd] at he
      rw [if_pos he, h4 he] at v1
      rw [if_neg hd, v1, beq_eq_false_iff_ne.2 hd]
      rfl

/-- The heights of a tube lie between their ends. -/
theorem tubeHeights_subset :
    Icc (-1 : ℝ) 2 ∪ tubeMiddle D r ⊆ Icc (tubeEnd D r false) (tubeEnd D r true) := by
  rintro z (hz | hz) <;> revert hz <;>
    simp only [tubeEnd, tubeMiddle_eq, if_true, Bool.false_eq_true, if_false] <;> split_ifs <;>
    rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The middle of the tube of a ribbon with a free base and one on a coupon. -/
theorem tubeMiddle_of_isFree (hbase : ∃ e c top, (r, e) ∈ D.graph.legs c top) {e : Bool}
    (he : D.graph.IsFree (r, e)) :
    tubeMiddle D r = if e = D.graph.dir r then Ioo (3 / 8) 3 else Ioo (-2) (5 / 8) := by
  rw [tubeMiddle_eq]
  by_cases hd : e = D.graph.dir r
  · rw [if_pos hd, if_pos (hd ▸ he)]
  · have hd' : e = !D.graph.dir r := Bool.eq_not.2 hd
    rw [if_neg hd, if_neg, if_pos (hd' ▸ he)]
    rintro ⟨-, h⟩
    obtain ⟨e', c, top, hl⟩ := hbase
    by_cases h' : e' = D.graph.dir r
    · exact h c top (h' ▸ hl)
    · exact he.2 c top (hd' ▸ Bool.eq_not.2 h' ▸ hl)

end FurtherTheorems.GeneralisedOrbifolds

end
