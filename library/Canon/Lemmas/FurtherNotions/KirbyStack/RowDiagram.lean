/-
Ribbon diagrams that consist of a row of round coupons with their legs.
-/
import Canon.Lemmas.FurtherNotions.KirbyStack.Row
import Canon.Lemmas.FurtherNotions.KirbyStack.VerticalCut

/-!
# Ribbon diagrams that are rows of round coupons

A ribbon diagram all of whose ribbons follow the legs of a row of round coupons has the row of the
colours of these coupons as value.  The directions of the ribbons are arbitrary: along a leg they do
not change.

## Main definitions

* `FurtherNotions.KirbyStack.IsRow`: the diagram is such a row.

## Main results

* `FurtherNotions.KirbyStack.IsRow.arrow_presentedVal_eq`: its value.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open FurtherNotions.RelativeHandlebody (spread ofUnitInterval ofUnitInterval_toUnitInterval)
open FurtherNotions.KirbyPlug (IsStrict arrowMonoid)
open scoped ContDiff Topology Real

universe v u

noncomputable section

namespace FurtherNotions.KirbyStack

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

namespace Column

variable {K : Column} {top : Bool} {y : ℝ}

/-- At a face of the slab the vertical distance from the foot is the reach of the column. -/
theorem outward_mul_elevation_level (K : Column) (top : Bool) :
    outward top * K.elevation (level top) = K.reach top := by
  cases top <;> simp [outward, elevation, level, size]

/-- A leg ends at the bottom or at the top of the slab. -/
theorem leg_level (hy : y ∈ K.strip) : K.leg top y (level top) = (1 / 2, y, level top) := by
  rw [leg, outward_mul_elevation_level, RelativeHandlebody.spread_of_ge (K.lt_reach top).le,
    mul_one, add_sub_cancel,
    RelativeHandlebody.toUnitInterval_ofUnitInterval (mem_strip_iff.1 hy).1]

/-- At the face of the slab a leg runs outside the foot. -/
theorem level_mem_legTimes (K : Column) (top : Bool) (y : ℝ) : level top ∈ K.legTimes top y := by
  have h := K.lt_reach top
  refine ⟨level_mem_Icc top, by rw [outward_mul_elevation_level]; linarith, ?_⟩
  have h1 : K.elevation (level top) ^ 2 = K.reach top ^ 2 := by
    rw [← outward_mul_elevation_level K top, mul_pow, sq (outward top), outward_mul_self, one_mul]
  rw [h1]
  nlinarith [sq_nonneg ((ofUnitInterval y - K.place) *
    spread (outward top * K.elevation (level top)))]

/-- Opposite sides have opposite outward signs. -/
theorem outward_eq_neg {top' : Bool} (h : top' ≠ top) : outward top' = -outward top := by
  cases top <;> cases top' <;> simp_all [outward]

/-- At the bottom of the slab there are only legs that run down, at its top only legs that run
up. -/
theorem eq_of_level_mem_legTimes {top' : Bool} (h : level top ∈ K.legTimes top' y) :
    top' = top := by
  by_contra hne
  have h1 := h.2.1
  have h2 := K.lt_reach top
  rw [outward_eq_neg hne, neg_mul, outward_mul_elevation_level] at h1
  linarith

/-- The heights at which a leg runs form an interval. -/
theorem isPreconnected_legTimes (K : Column) (top : Bool) (y : ℝ) :
    _root_.IsPreconnected (K.legTimes top y) := by
  refine OrdConnected.isPreconnected ⟨fun a ha b hb t ht => ?_⟩
  have hs := K.size_pos
  obtain ⟨c, hc, h1⟩ : ∃ c ∈ K.legTimes top y,
      outward top * K.elevation c ≤ outward top * K.elevation t := by
    cases top
    · refine ⟨b, hb, ?_⟩
      simp only [outward, elevation, Bool.false_eq_true, if_false]
      nlinarith [ht.2]
    · refine ⟨a, ha, ?_⟩
      simp only [outward, elevation, if_true]
      nlinarith [ht.1]
  have hsq : ∀ t, K.elevation t ^ 2 = (outward top * K.elevation t) ^ 2 := fun t => by
    rw [mul_pow, sq (outward top), outward_mul_self, one_mul]
  obtain ⟨-, h2, h3⟩ := hc
  refine ⟨⟨ha.1.1.trans ht.1, ht.2.trans hb.1.2⟩, h2.trans_le h1, h3.trans ?_⟩
  rw [hsq, hsq, mul_pow, mul_pow (ofUnitInterval y - K.place)]
  have h4 := RelativeHandlebody.monotone_spread h1
  have h5 := RelativeHandlebody.spread_pos h2
  gcongr

/-- A leg is a smooth curve. -/
theorem contDiff_leg (K : Column) (top : Bool) (y : ℝ) : ContDiff ℝ ∞ (K.leg top y) := by
  have h : ContDiff ℝ ∞ K.elevation := (contDiff_const.mul contDiff_id).sub contDiff_const
  exact contDiff_const.prodMk ((contDiff_toUnitInterval.comp (contDiff_const.add
    (contDiff_const.mul (RelativeHandlebody.contDiff_spread.comp (contDiff_const.mul h))))).prodMk
      contDiff_id)

end Column

/-- The ribbons of the diagram `T` follow the legs of the coupons of `L`, which stand in a row. -/
structure IsRow (T : Diagram A B) (L : List (Column × Arrow C)) : Prop where
  snd_eq : T.figure.2 = {w | ∃ x ∈ L, w = (unitSquare.domRestrict x.1.disc, x.2)}
  exists_leg : ∀ z ∈ T.figure.1, ∃ x ∈ L, ∃ top, ∃ y ∈ x.1.strip, z.1.2.2 ∈ x.1.legTimes top y ∧
    z.1 = x.1.leg top y z.1.2.2 ∧
    (∀ t ∈ x.1.legTimes top y, ∃ z' ∈ T.figure.1, z'.1 = x.1.leg top y t) ∧
    ∃ b > (0 : ℝ), ∃ k : ℝ, z.2.2.1 = b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + k • z.2.1

namespace IsRow

variable {T : Diagram A B} {L : List (Column × Arrow C)}

/-- A point of a boundary is the end of a ribbon with its colour and direction. -/
theorem exists_mem_figure_of_mem_pts (T : Diagram A B) (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A).pts) :
    ∃ z ∈ T.figure.1, z.1 = (a.1.1, a.1.2, level top) ∧ z.2.1.2.2 = outward a.2.2.2 ∧
      z.2.2.2 = a.2.2.1 := by
  obtain ⟨δ, hδ, -, -, h2, -, h4, -⟩ := T.exists_collar
  refine ⟨((a.1.1, a.1.2, level top), (0, 0, 1 * outward a.2.2.2),
    (1 * a.2.1.1, 1 * a.2.1.2, 0), a.2.2.1), ?_, rfl, one_mul _, rfl⟩
  cases top
  · exact h2 _ ⟨a, ha, _, level_mem_Icc _, 1, one_pos, 1, one_pos, 0, rfl⟩ hδ.le
  · refine h4 _ ⟨a, ha, _, level_mem_Icc _, 1, one_pos, 1, one_pos, 0, rfl⟩ ?_
    show 1 - δ ≤ (1 : ℝ)
    linarith

/-- The end of a leg lies over a point of a boundary. -/
theorem exists_mem_pts {x : Column × Arrow C} {top : Bool} {y : ℝ}
    (hy : y ∈ x.1.strip)
    (hc : ∀ t ∈ x.1.legTimes top y, ∃ z ∈ T.figure.1, z.1 = x.1.leg top y t) :
    ∃ a ∈ (if top then B else A).pts, a.1.2 = y := by
  obtain ⟨z, hz, e⟩ := hc _ (x.1.level_mem_legTimes top y)
  rw [Column.leg_level hy] at e
  obtain ⟨a, ha, e'⟩ := T.exists_pt_of_mem_support top (T.fst_mem_support_of_mem_figure hz)
    (by rw [e])
  rw [e] at e'
  exact ⟨a, ha, (congrArg (fun p => p.2.1) e').symm⟩

/-- Every point of a boundary is the end of a leg. -/
theorem exists_leg_of_mem_pts (h : IsRow T L) {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A).pts) :
    ∃ x ∈ L, a.1.2 ∈ x.1.strip ∧
      ∀ t ∈ x.1.legTimes top a.1.2, ∃ z ∈ T.figure.1, z.1 = x.1.leg top a.1.2 t := by
  obtain ⟨z, hz, e, -, -⟩ := exists_mem_figure_of_mem_pts T top ha
  obtain ⟨x, hx, top', y, hy, ht, e', hc, -⟩ := h.exists_leg z hz
  rw [e] at ht e'
  obtain rfl := Column.eq_of_level_mem_legTimes ht
  rw [Column.leg_level hy] at e'
  have e2 : a.1.2 = y := congrArg (fun p => p.2.1) e'
  rw [e2]
  exact ⟨x, hx, hy, hc⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The strips of the coupons of a row are disjoint. -/
theorem eq_of_mem_strip (hL : L.Pairwise fun x y => x.1.place + 1 ≤ y.1.place)
    {x y : Column × Arrow C} (hx : x ∈ L) (hy : y ∈ L) {p : ℝ} (hp : p ∈ x.1.strip)
    (hp' : p ∈ y.1.strip) : x = y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hy
  have key : ∀ {a b : Column}, p ∈ a.strip → p ∈ b.strip → ¬ a.place + 1 ≤ b.place := by
    intro a b ha hb h
    have h1 := abs_lt.1 (Column.mem_strip_iff.1 ha).2
    have h2 := abs_lt.1 (Column.mem_strip_iff.1 hb).2
    linarith [h1.1, h2.2]
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd (List.pairwise_iff_getElem.1 hL i j hi hj h) (key hp hp')
  · rfl
  · exact absurd (List.pairwise_iff_getElem.1 hL j i hj hi h) (key hp' hp)

/-- Near a point of a leg, the ribbon runs along this leg. -/
theorem eventually_eq_leg (h : IsRow T L) (hL : L.Pairwise fun x y => x.1.place + 1 ≤ y.1.place)
    {r : Fin T.graph.ribbons} {s : ℝ} {x : Column × Arrow C} (hx : x ∈ L) {top : Bool} {y : ℝ}
    (hy : y ∈ x.1.strip) (ht : (T.strand r s).2.2 ∈ x.1.legTimes top y)
    (e : T.strand r s = x.1.leg top y (T.strand r s).2.2) :
    ∀ᶠ s' in 𝓝[Icc 0 1] s, T.strand r s' = x.1.leg top y (T.strand r s').2.2 := by
  have hg := (T.strand_contDiff r).continuous
  have hel : Continuous fun s' => outward top * x.1.elevation (T.strand r s').2.2 := by
    unfold Column.elevation
    fun_prop
  have hstrip : (T.strand r s).2.1 ∈ x.1.strip := by
    rw [e]
    exact Column.leg_mem_strip hy ht.2.1
  have h1 : ∀ᶠ s' in 𝓝 s, (T.strand r s').2.1 ∈ x.1.strip := by
    rw [Column.strip_eq_Ioo] at hstrip ⊢
    exact hg.snd.fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hstrip)
  have h2 : ∀ᶠ s' in 𝓝 s, 0 < outward top * x.1.elevation (T.strand r s').2.2 :=
    hel.continuousAt.preimage_mem_nhds (Ioi_mem_nhds ht.2.1)
  let Φ (s' : ℝ) : ℝ := (ofUnitInterval (T.strand r s').2.1 - x.1.place) /
    spread (outward top * x.1.elevation (T.strand r s').2.2)
  have hΦ : ContinuousAt Φ s := by
    have h3 := RelativeHandlebody.contDiffAt_ofUnitInterval (Column.mem_strip_iff.1 hstrip).1
    refine ((h3.continuousAt.comp (f := fun s' => (T.strand r s').2.1)
      hg.snd.fst.continuousAt).sub continuousAt_const).div
        (RelativeHandlebody.contDiff_spread.continuous.comp hel).continuousAt
          (RelativeHandlebody.spread_pos ht.2.1).ne'
  have hleg : ∀ {s' y' : ℝ}, 0 < outward top * x.1.elevation (T.strand r s').2.2 →
      T.strand r s' = x.1.leg top y' (T.strand r s').2.2 →
        Φ s' = ofUnitInterval y' - x.1.place := by
    intro s' y' h3 h4
    have h5 : (T.strand r s').2.1 = toUnitInterval (x.1.place + (ofUnitInterval y' - x.1.place) *
      spread (outward top * x.1.elevation (T.strand r s').2.2)) := congrArg (fun p => p.2.1) h4
    simp only [Φ]
    rw [h5, ofUnitInterval_toUnitInterval, add_sub_cancel_left,
      mul_div_cancel_right₀ _ (RelativeHandlebody.spread_pos h3).ne']
  let F : Set ℝ := (fun a => ofUnitInterval a.1.2 - x.1.place) ''
    ((if top then B else A).pts \ {a | a.1.2 = y})
  have hF : F.Finite := ((Boundary.finite _).sdiff).image _
  have h3 : Φ s ∉ F := by
    rintro ⟨a, ⟨ha, hne⟩, h4⟩
    rw [hleg ht.2.1 e, sub_left_inj] at h4
    refine hne ?_
    have h5 := (Boundary.mem_openSquare _ a ha).2
    rw [mem_ofPred_eq, ← RelativeHandlebody.toUnitInterval_ofUnitInterval h5, h4,
      RelativeHandlebody.toUnitInterval_ofUnitInterval (Column.mem_strip_iff.1 hy).1]
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds h1,
    mem_nhdsWithin_of_mem_nhds h2, mem_nhdsWithin_of_mem_nhds
      (hΦ.preimage_mem_nhds (hF.isClosed.isOpen_compl.mem_nhds h3))] with s' hs' h4 h5 h6
  obtain ⟨x', hx', top', y', hy', ht', e', hc, -⟩ := h.exists_leg
    (T.strand r s', _) ⟨r, s', hs', 1, one_pos, 1, one_pos, 0, rfl⟩
  have h7 : (T.strand r s').2.1 ∈ x'.1.strip := by
    rw [show T.strand r s' = _ from e']
    exact Column.leg_mem_strip hy' ht'.2.1
  obtain rfl := eq_of_mem_strip hL hx' hx h7 h4
  obtain rfl : top' = top := by
    by_contra hne
    have h9 : 0 < outward top' * x'.1.elevation (T.strand r s').2.2 := ht'.2.1
    rw [Column.outward_eq_neg hne, neg_mul] at h9
    linarith
  obtain ⟨a, ha, rfl⟩ := exists_mem_pts hy' hc
  by_cases hay : a.1.2 = y
  · rw [← hay]
    exact e'
  · exact absurd ⟨a, ⟨ha, hay⟩, (hleg h5 e').symm⟩ h6

/-- The velocity of a ribbon that follows a leg. -/
theorem exists_eq_smul (h : IsRow T L) (hL : L.Pairwise fun x y => x.1.place + 1 ≤ y.1.place)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.figure.1)
    {x : Column × Arrow C} (hx : x ∈ L) {top : Bool} {y : ℝ} (hy : y ∈ x.1.strip)
    (ht : z.1.2.2 ∈ x.1.legTimes top y) (e : z.1 = x.1.leg top y z.1.2.2) :
    z.2.1 = z.2.1.2.2 • deriv (x.1.leg top y) z.1.2.2 := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  have h1 := ((T.strand_contDiff r).differentiable (by simp) s).hasDerivAt
  have h2 := ((x.1.contDiff_leg top y).differentiable (by simp) (T.strand r s).2.2).hasDerivAt
  have h3 : HasDerivAt (fun s' => x.1.leg top y (T.strand r s').2.2)
      ((deriv (T.strand r) s).2.2 • deriv (x.1.leg top y) (T.strand r s).2.2) s :=
    HasDerivAt.scomp (h := fun s' => (T.strand r s').2.2) s h2 h1.snd.snd
  have h4 := (uniqueDiffOn_Icc_zero_one s hs).eq_deriv _ h1.hasDerivWithinAt
    (h3.hasDerivWithinAt.congr_of_eventuallyEq (h.eventually_eq_leg hL hx hy ht e) e)
  show (a * outward (T.graph.dir r)) • deriv (T.strand r) s =
    (a * outward (T.graph.dir r) * (deriv (T.strand r) s).2.2) • _
  rw [mul_smul (a * _), ← h4]

/-- The ribbons of a row are nowhere horizontal. -/
theorem ne_zero (h : IsRow T L) (hL : L.Pairwise fun x y => x.1.place + 1 ≤ y.1.place)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ T.figure.1) :
    z.2.1.2.2 ≠ 0 := by
  obtain ⟨x, hx, top, y, hy, ht, e, -, -⟩ := h.exists_leg z hz
  intro h0
  refine (T.ne_of_mem_figure hz).1 ?_
  rw [h.exists_eq_smul hL hz hx hy ht e, h0, zero_smul]

variable [IsStrict C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

attribute [local instance] arrowMonoid

/-- **The value of a row of round coupons** with legs of any directions, in one colour. -/
theorem arrow_presentedVal_eq (h : IsRow T L) (hθ : TensorCat.IsRibbon θ) {X : C}
    (hX : ∀ z ∈ T.figure.1, z.2.2.2 = X)
    (hL : L.Pairwise fun x y => x.1.place + 1 ≤ y.1.place) (hA : A.IsCentred) (hB : B.IsCentred)
    (hu : ∀ x ∈ L, x.2.left = (part A x.1.strip).evalObj ∧
      x.2.right = (part B x.1.strip).evalObj) :
    Arrow.mk (T.presentedVal hθ hA hB) = (L.map Prod.snd).prod := by
  obtain ⟨D, hD, hDf⟩ := exists_row hθ L hL hA hB (fun top a ha => by
    obtain ⟨x, hx, h1, -⟩ := h.exists_leg_of_mem_pts ha
    exact ⟨x, hx, h1⟩) hu
  rw [← hD]
  refine congrArg Arrow.mk (Diagram.presentedVal_eq_of_figure_eq hθ hA hB (Prod.ext ?_ ?_))
  · have hmem : ∀ {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}, z ∈ D.figure.1 ↔
        ∃ x ∈ L, ∃ top : Bool, ∃ a ∈ (if top then B else A).pts, a.1.2 ∈ x.1.strip ∧
          z ∈ (curveFigureOn (x.1.legTimes top a.1.2) (x.1.leg top a.1.2)
            (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward a.2.2.2) a.2.2.1).1 := fun {z} => by
      rw [hDf]
      simp only [Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion, Column.mem_figure_fst_iff, exists_prop]
      refine exists_congr fun x => and_congr_right fun _ => exists_congr fun top =>
        exists_congr fun a => ?_
      cases top <;> exact and_assoc
    refine D.figure_fst_eq_of_subset_of_points T (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨x, hx, top, y, hy, ht, e, hc, b, hb, k, hν⟩ := h.exists_leg z hz
      obtain ⟨a, ha, rfl⟩ := exists_mem_pts hy hc
      obtain ⟨z', hz', e', hd, hcol⟩ := exists_mem_figure_of_mem_pts T top ha
      have hr := h.exists_eq_smul hL hz hx hy ht e
      set r := z.2.1.2.2 with hz2
      have e'' : z'.1 = x.1.leg top a.1.2 (level top) := by
        rw [Column.leg_level hy, e']
        refine Prod.ext ?_ rfl
        cases top
        · exact (hA a ha).1
        · exact (hB a ha).1
      have hsign : 0 < r * outward a.2.2.2 := by
        have key := fun {t₀ t₁ : ℝ} => pos_of_pos_of_isPreconnected T
          (x.1.contDiff_leg top a.1.2).continuous (x.1.isPreconnected_legTimes top a.1.2) hc
          (fun t _ z hz _ => h.ne_zero hL hz) (t₀ := t₀) (t₁ := t₁)
        have hr0 : r ≠ 0 := h.ne_zero hL hz
        have h1 := key ht (x.1.level_mem_legTimes top a.1.2) hz hz' e e''
        have h2 := key (x.1.level_mem_legTimes top a.1.2) ht hz' hz e'' e
        rw [hd] at h1 h2
        cases ha' : a.2.2.2
        · rw [ha'] at h1 h2
          simp only [outward, Bool.false_eq_true, if_false] at h1 h2 ⊢
          have h3 : ¬ 0 < r := fun h3 => by linarith [h1 h3]
          have h4 := lt_of_le_of_ne (not_lt.1 h3) hr0
          linarith
        · rw [ha'] at h1 h2
          simp only [outward, if_true] at h1 h2 ⊢
          linarith [h2 one_pos]
      refine hmem.2 ⟨x, hx, top, a, ha, hy, z.1.2.2, ht, r * outward a.2.2.2, hsign, b, hb, k * r,
        Prod.ext e (Prod.ext ?_ (Prod.ext ?_ ?_))⟩
      · rw [hr, mul_assoc, outward_mul_self, mul_one]
      · rw [hν, hr, smul_smul]
      · rw [hX z hz, ← hcol, hX z' hz']
    · obtain ⟨x, hx, top, a, ha, hy, t, ht, p, -, q, -, w, rfl⟩ := hmem.1 hz
      obtain ⟨x', hx', hy', hc⟩ := h.exists_leg_of_mem_pts ha
      obtain rfl := eq_of_mem_strip hL hx hx' hy hy'
      exact hc t ht
  · rw [h.snd_eq, hDf]
    ext w
    simp [Prod.snd_iSup, Column.figure_snd]

end IsRow

end FurtherNotions.KirbyStack

end
