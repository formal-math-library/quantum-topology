import Canon.Lemmas.Links2.Proofs.PolygonalRibbonGraph.PointCoupons

/-!
# Small coupons in the place of points

A ribbon graph whose coupons are points gets small upright coupons instead of the points. Each
strand now reaches its coupon through two short segments. One stands or hangs vertically at the
coupon, with its framing towards the viewer; on the other the framing turns by a quarter, to the
left of the strand, where the proof has it.

## Main definitions

* `Published2.Links.PolygonalRibbonGraph.thicken`: the layout with small coupons.

## Main results

* `Published2.Links.PolygonalRibbonGraph.isEmbedded_thicken`: it is an embedded ribbon graph if the
  coupons are small enough.
* `Published2.Links.PolygonalRibbonGraph.eventually_isSmall`: all sufficiently small coupons are.
-/

open CategoryTheory RibbonGraphB Set Filter Canon Canon.Skein.RibbonLevel
  Published2.PolygonalRibbonGraph
open scoped Topology

universe v u

namespace Published2.Links.PolygonalRibbonGraph

/-- Independence does not depend on the length of a vector. -/
theorem linearIndependent_pair_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {x n : V} {k : ℝ}
    (hk : k ≠ 0) : LinearIndependent ℝ ![k • x, n] ↔ LinearIndependent ℝ ![x, n] := by
  have h : ![k • x, n] = ![Units.mk0 k hk, 1] • ![x, n] := by
    ext i
    fin_cases i <;> simp [Units.smul_def]
  rw [h]
  exact LinearIndependent.units_smul_iff _ _

/-- A vector that is independent of all vectors between two others is independent of all their
combinations. -/
theorem linearIndependent_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {x y n : V}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![AffineMap.lineMap x y t, n]) {c c' : ℝ}
    (hc : 0 ≤ c) (hc' : 0 ≤ c') (hcc : 0 < c + c') :
    LinearIndependent ℝ ![c • x + c' • y, n] := by
  have h1 : c' / (c + c') ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hcc).2 (by linarith)⟩
  have h2 : c • x + c' • y = (c + c') • AffineMap.lineMap x y (c' / (c + c')) := by
    rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, smul_smul]
    congr 2 <;> field_simp
    ring
  rw [h2, linearIndependent_pair_smul hcc.ne']
  exact h _ h1

/-- Independence for all parameters of an interval persists. -/
theorem eventually_linearIndependent {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × ℝ → Fin 2 → V} (hf : Continuous f)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ (f (0, t))) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ (f (δ, t)) :=
  isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun δ t => LinearIndependent ℝ (f (δ, t))) fun t ht =>
      (hf.tendsto (0, t)).eventually (h t ht).eventually

/-- A horizontal vector is independent of one that is not horizontal. -/
theorem linearIndependent_of_height {x n : ℝ × ℝ × ℝ} (hx : x.2.2 ≠ 0) (hn : n.2.2 = 0)
    (hn0 : n ≠ 0) : LinearIndependent ℝ ![x, n] := by
  refine LinearIndependent.pair_iff.2 fun a b h => ?_
  have h1 : a * x.2.2 + b * n.2.2 = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  obtain rfl : a = 0 := by simpa [hn, hx] using h1
  exact ⟨rfl, by simpa [hn0] using h⟩

/-- A segment that is cut at both ends. -/
theorem lineMap_cut {V : Type*} [AddCommGroup V] [Module ℝ V] (a b : V) (x y t : ℝ) :
    AffineMap.lineMap (AffineMap.lineMap a b x) (AffineMap.lineMap b a y) t =
      AffineMap.lineMap a b ((1 - t) * x + t * (1 - y)) := by
  simp only [AffineMap.lineMap_apply_module]
  module

/-- The condition on the framing of a segment may be read from either end. -/
theorem linearIndependent_end {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Bool → V × V)
    (b : Bool) (h : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![(f !b).1 - (f b).1, AffineMap.lineMap (f b).2 (f !b).2 t]) :
    ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![(f true).1 - (f false).1, AffineMap.lineMap (f false).2 (f true).2 t] := by
  cases b
  · exact h
  · intro t ht
    have := h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [AffineMap.lineMap_apply_one_sub, ← neg_sub, ← neg_one_smul ℝ,
      linearIndependent_pair_smul (by norm_num)] at this
    exact this

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : PolygonalRibbonGraph C} (L : Layout Γ)

/-- The direction of the strand at a place: upwards or downwards. -/
noncomputable def sense (p : Place Γ.row) : ℝ :=
  RibbonGraphB.outward p.1.above

/-- The points of the corners and places after the thickening of the coupons. -/
noncomputable def thickSpot (δ : ℝ) : LegCorner Γ ⊕ Place Γ.row → ℝ × ℝ × ℝ
  | .inl (.inl v) => L.corner v
  | .inl (.inr (p, true)) => L.place p + (3 * δ) • slope L p
  | .inl (.inr (p, false)) => L.place p + (2 * δ) • (0, (slope L p).2.1, sense p.1)
  | .inr p => if p.1.isRight then L.place p + δ • (0, 2 * (slope L p).2.1, sense p) else L.place p

/-- The framing vectors at the corners after the thickening of the coupons. -/
noncomputable def thickNormal (δ : ℝ) : LegCorner Γ → ℝ × ℝ × ℝ
  | .inl v => L.normal v
  | .inr (p, true) => AffineMap.lineMap (flatFrame L (.inr p.1))
      (flatFrame L (endNode Γ (strandAt p.1).1 !(strandAt p.1).2))
      (3 * δ / (sense p.1 * (along L p).2.2))
  | .inr (_, false) => (1, 0, 0)

open Classical in
/-- The width of the thickened coupons. -/
noncomputable def width : ℝ :=
  1 + ∑ p : Port Γ.row, 2 * |(slope L p).2.1|

/-- A ribbon graph whose coupons are points, with small coupons instead of the points. -/
noncomputable def thicken (δ : ℝ) : Layout (withLegs Γ) where
  corner v := thickSpot L δ (.inl (cornerIndex.symm v))
  normal v := thickNormal L δ (cornerIndex.symm v)
  place p := thickSpot L δ (.inr p)
  lower c := L.lower c - δ • (0, width L, 1)
  upper c := L.lower c + δ • (0, width L, 1)

/-- The places at the thickened coupons. -/
theorem place_thicken (δ : ℝ) (p : Port Γ.row) : (thicken L δ).place p.1 =
    L.place p.1 + δ • (0, 2 * (slope L p.1).2.1, sense p.1) :=
  if_pos p.2

/-- The ends of the segments after the thickening. -/
theorem endAt_thicken (δ : ℝ) (s : LegSegment Γ) (b : Bool) :
    endAt (thicken L δ) (segmentIndex s) b =
      (thickSpot L δ (legNode Γ s b),
        (legNode Γ s b).elim (thickNormal L δ) fun _ => (1, 0, 0)) := by
  rw [endAt_eq, endNode_withLegs]
  rcases legNode Γ s b with v | p
  · simp [thicken]
  · rfl

/-- The part of a segment that belongs to the coupon at its end. -/
noncomputable def cut (δ : ℝ) (s : Fin Γ.segments) (b : Bool) : ℝ :=
  (endNode Γ s b).elim (fun _ => 0) fun p =>
    if p.1.isRight then 3 * δ / (sense p * (along L p).2.2) else 0

/-- The ends of the old segments after the thickening. -/
theorem endAt_old (δ : ℝ) (s : Fin Γ.segments) (b : Bool) :
    endAt (thicken L δ) (segmentIndex (.inl s)) b =
      (AffineMap.lineMap (spot L (endNode Γ s b)) (spot L (endNode Γ s !b)) (cut L δ s b),
        AffineMap.lineMap (flatFrame L (endNode Γ s b)) (flatFrame L (endNode Γ s !b))
          (cut L δ s b)) := by
  rw [endAt_thicken]
  rcases h : endNode Γ s b with v | p
  · simp [legNode, h, cut, thickSpot, thickNormal, spot, flatFrame]
  · have hs := endNode_eq_inr_iff.1 h
    by_cases hp : p.1.isRight
    · simp only [legNode, h, cut, Sum.elim_inr, dif_pos hp, Sum.elim_inl, thickSpot, thickNormal,
        hs, if_pos hp, Prod.mk.injEq, and_true]
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, slope, along, hs, smul_smul, add_comm,
        div_eq_mul_inv]
      rfl
    · simp [legNode, h, cut, hp, thickSpot, spot, flatFrame]

/-- The vector of an old segment after the thickening. -/
theorem dir_old (δ : ℝ) (s : Fin Γ.segments) :
    (endAt (thicken L δ) (segmentIndex (.inl s)) true).1 -
      (endAt (thicken L δ) (segmentIndex (.inl s)) false).1 =
        (1 - cut L δ s false - cut L δ s true) •
          (spot L (endNode Γ s true) - spot L (endNode Γ s false)) := by
  rw [endAt_old, endAt_old]
  simp only [AffineMap.lineMap_apply_module, Bool.not_true, Bool.not_false]
  module

/-- The points of what is left of an old segment. -/
theorem point_old (δ : ℝ) (s : Fin Γ.segments) (t : ℝ) :
    AffineMap.lineMap (endAt (thicken L δ) (segmentIndex (.inl s)) false).1
      (endAt (thicken L δ) (segmentIndex (.inl s)) true).1 t =
        AffineMap.lineMap (spot L (endNode Γ s false)) (spot L (endNode Γ s true))
          ((1 - t) * cut L δ s false + t * (1 - cut L δ s true)) := by
  rw [endAt_old, endAt_old]
  exact lineMap_cut _ _ _ _ _

/-- The framing of what is left of an old segment. -/
theorem framing_old (δ : ℝ) (s : Fin Γ.segments) (t : ℝ) :
    AffineMap.lineMap (endAt (thicken L δ) (segmentIndex (.inl s)) false).2
      (endAt (thicken L δ) (segmentIndex (.inl s)) true).2 t =
        AffineMap.lineMap (flatFrame L (endNode Γ s false)) (flatFrame L (endNode Γ s true))
          ((1 - t) * cut L δ s false + t * (1 - cut L δ s true)) := by
  rw [endAt_old, endAt_old]
  exact lineMap_cut _ _ _ _ _

/-- The segment at a place begins there if and only if the strand does. -/
theorem isStart_iff (p : Place Γ.row) : p.IsStart ↔ (strandAt p).2 = false := by
  by_cases h : p.IsStart <;> simp [strandAt, h]

/-- The end of a new segment towards the coupon. -/
theorem legNode_near (p : Port Γ.row) (i : Bool) : legNode Γ (.inr (p, i)) (strandAt p.1).2 =
    if i then .inl (.inr (p, false)) else .inr p.1 :=
  if_pos (isStart_iff p.1)

/-- The other end of a new segment. -/
theorem legNode_far (p : Port Γ.row) (i : Bool) :
    legNode Γ (.inr (p, i)) (!(strandAt p.1).2) = .inl (.inr (p, i)) :=
  if_neg fun h => by
    have := (isStart_iff p.1).symm.trans h
    revert this
    cases (strandAt p.1).2 <;> simp

/-- The segments at an outer corner. -/
theorem legNode_outer {s : Fin Γ.segments} {b : Bool} {p : Port Γ.row}
    (hb : endNode Γ s b = .inr p.1) : legNode Γ (.inl s) b = .inl (.inr (p, true)) ∧
      legNode Γ (.inr (p, true)) (!b) = .inl (.inr (p, true)) := by
  refine ⟨by simp [legNode, hb, p.2], ?_⟩
  have := legNode_far p true
  rwa [endNode_eq_inr_iff.1 hb] at this

/-- The direction at a place is a sign. -/
theorem sense_mul_self (p : Place Γ.row) : sense p * sense p = 1 := by
  unfold sense RibbonGraphB.outward
  split_ifs <;> norm_num

/-- The height of a point over a place, in the direction of the strand there. -/
noncomputable def level (p : Place Γ.row) (q : ℝ × ℝ × ℝ) : ℝ :=
  sense p * (q - L.place p).2.2

variable {L}

/-- The height of the vector at a place is a sign when its length is taken out. -/
theorem slope_snd_snd {p : Place Γ.row} (h : 0 < sense p * (along L p).2.2) :
    (slope L p).2.2 = sense p := by
  have h2 : (along L p).2.2 ≠ 0 := right_ne_zero_of_mul h.ne'
  have h3 := sense_mul_self p
  have h4 : sense p ≠ 0 := left_ne_zero_of_mul h.ne'
  change (sense p * (along L p).2.2)⁻¹ * (along L p).2.2 = sense p
  field_simp
  linarith

/-- The points between the two new corners. -/
theorem level_lineMap_true {p : Port Γ.row} (h : 0 < sense p.1 * (along L p.1).2.2) (δ t : ℝ) :
    level L p.1 (AffineMap.lineMap (thickSpot L δ (.inl (.inr (p, false))))
      (thickSpot L δ (.inl (.inr (p, true)))) t) = (2 + t) * δ ∧
    (AffineMap.lineMap (thickSpot L δ (.inl (.inr (p, false))))
      (thickSpot L δ (.inl (.inr (p, true)))) t - L.place p.1).2.1 =
        (slope L p.1).2.1 * ((2 + t) * δ) := by
  simp only [level, thickSpot, AffineMap.lineMap_apply_module, Prod.snd_sub, Prod.snd_add,
    Prod.smul_snd, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul, slope_snd_snd h]
  constructor
  · linear_combination (2 + t) * δ * sense_mul_self p.1
  · ring

/-- The points of the leg between the coupon and the inner corner. -/
theorem level_lineMap_false (p : Port Γ.row) (δ t : ℝ) :
    level L p.1 (AffineMap.lineMap (thickSpot L δ (.inr p.1))
      (thickSpot L δ (.inl (.inr (p, false)))) t) = (1 + t) * δ ∧
    (AffineMap.lineMap (thickSpot L δ (.inr p.1))
      (thickSpot L δ (.inl (.inr (p, false)))) t - L.place p.1).2.1 =
        (slope L p.1).2.1 * (2 * δ) := by
  simp only [level, thickSpot, if_pos p.2, AffineMap.lineMap_apply_module, Prod.snd_sub,
    Prod.snd_add, Prod.smul_snd, Prod.fst_sub, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  constructor
  · linear_combination (1 + t) * δ * sense_mul_self p.1
  · ring

/-- The points of the old segment at a place. -/
theorem level_lineMap_old {s : Fin Γ.segments} {b : Bool} {p : Place Γ.row}
    (hs : endNode Γ s b = .inr p) (h : 0 < sense p * (along L p).2.2) (t : ℝ) :
    level L p (AffineMap.lineMap (spot L (endNode Γ s b)) (spot L (endNode Γ s !b)) t) =
      t * (sense p * (along L p).2.2) ∧
    (AffineMap.lineMap (spot L (endNode Γ s b)) (spot L (endNode Γ s !b)) t - L.place p).2.1 =
      (slope L p).2.1 * (t * (sense p * (along L p).2.2)) := by
  have e : AffineMap.lineMap (spot L (endNode Γ s b)) (spot L (endNode Γ s !b)) t - L.place p =
      t • along L p := by
    rw [along, endNode_eq_inr_iff.1 hs, hs, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact add_sub_cancel_right _ _
  rw [level, e]
  constructor
  · change sense p * (t * (along L p).2.2) = _
    ring
  · change t * (along L p).2.1 = (sense p * (along L p).2.2)⁻¹ * (along L p).2.1 * _
    generalize sense p * (along L p).2.2 = r at h
    field_simp

/-- A place at a coupon is the point of the coupon. -/
theorem exists_coupon (hpoint : ∀ c top i, L.place ⟨.base c top, i⟩ = L.lower c) (p : Port Γ.row) :
    ∃ c, L.place p.1 = L.lower c := by
  obtain ⟨⟨_ | ⟨c, top⟩, i⟩, hi⟩ := p
  · cases hi
  · exact ⟨c, hpoint c top i⟩

/-- Strands at one coupon on one side of it that have the same slope are equal. -/
theorem port_eq (hpoint : ∀ c top i, L.place ⟨.base c top, i⟩ = L.lower c) (E : IsPointed L)
    {p p' : Port Γ.row} (hp : L.place p.1 = L.place p'.1) {q : ℝ × ℝ × ℝ}
    (h : 0 < level L p.1 q) (h' : 0 < level L p'.1 q)
    (hs : level L p.1 q = level L p'.1 q → (slope L p.1).2.1 = (slope L p'.1).2.1) : p = p' := by
  obtain ⟨⟨_ | ⟨c, top⟩, i⟩, hi⟩ := p
  · cases hi
  obtain ⟨⟨_ | ⟨c', top'⟩, i'⟩, hi'⟩ := p'
  · cases hi'
  obtain rfl : c = c' := E.injective ((hpoint c top i).symm.trans (hp.trans (hpoint c' top' i')))
  simp only [level, sense, Side.above, hp] at h h' hs
  obtain rfl : top = top' := by
    cases top <;> cases top' <;> simp [RibbonGraphB.outward] at h h' ⊢ <;> linarith
  obtain rfl : i = i' := (E.order c top).injective (hs rfl)
  rfl

variable (L) in
/-- The direction from the inner to the outer new corner. -/
noncomputable def connector (p : Place Γ.row) : ℝ × ℝ × ℝ :=
  (3 : ℝ) • slope L p - (2 : ℝ) • (0, (slope L p).2.1, sense p)

variable (L) in
/-- The number `δ` is so small that all that is new for the coupons lies in disjoint balls of radius
`r`, which meet only the strands of their coupons, and that the framing has no tangent vector. -/
structure IsSmall (δ r : ℝ) : Prop where
  pos : 0 < δ
  cut (p : Port Γ.row) : 12 * δ ≤ sense p.1 * (along L p.1).2.2
  place (p : Port Γ.row) : thickSpot L δ (.inr p.1) ∈ Metric.closedBall (L.place p.1) r
  corner (p : Port Γ.row) (i : Bool) :
    thickSpot L δ (.inl (.inr (p, i))) ∈ Metric.closedBall (L.place p.1) r
  coupon (c) : Icc ((thicken L δ).lower c) ((thicken L δ).upper c) ⊆ Metric.closedBall (L.lower c) r
  disjoint (c c') : L.lower c ≠ L.lower c' →
    Disjoint (Metric.closedBall (L.lower c) r) (Metric.closedBall (L.lower c') r)
  segment (s c) : L.lower c ∉ segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true)) →
    Disjoint (segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true)))
      (Metric.closedBall (L.lower c) r)
  slab (c) : Metric.closedBall (L.lower c) r ⊆ {q | q.2.2 ∈ Ioo (0 : ℝ) 1}
  framing (p : Port Γ.row) : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![connector L p.1,
    AffineMap.lineMap (1, 0, 0) (thickNormal L δ (.inr (p, true))) t]
  turn (p : Port Γ.row) : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![AffineMap.lineMap (connector L p.1) (slope L p.1) t, thickNormal L δ (.inr (p, true))]

/-- A segment from either end. -/
theorem segment_end {V : Type*} [AddCommGroup V] [Module ℝ V] (f : Bool → V) (b : Bool) :
    segment ℝ (f false) (f true) = segment ℝ (f b) (f !b) := by
  cases b
  exacts [rfl, segment_symm ℝ _ _]

/-- The points of a new segment, from its end towards the coupon. -/
theorem mem_new {δ : ℝ} {p : Port Γ.row} {i : Bool} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inr (p, i))) false).1
      (endAt (thicken L δ) (segmentIndex (.inr (p, i))) true).1) :
    ∃ t ∈ Icc (0 : ℝ) 1, q = AffineMap.lineMap
      (thickSpot L δ (if i then .inl (.inr (p, false)) else .inr p.1))
      (thickSpot L δ (.inl (.inr (p, i)))) t := by
  rw [segment_end (fun b => (endAt (thicken L δ) (segmentIndex (.inr (p, i))) b).1)
    (strandAt p.1).2, endAt_thicken, endAt_thicken, legNode_near, legNode_far,
    segment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  exact ⟨t, ht, rfl⟩

/-- The directions of the new segments, away from the coupon. -/
theorem dir_new (δ : ℝ) (p : Port Γ.row) (i : Bool) :
    (endAt (thicken L δ) (segmentIndex (.inr (p, i))) !(strandAt p.1).2).1 -
      (endAt (thicken L δ) (segmentIndex (.inr (p, i))) (strandAt p.1).2).1 =
        δ • if i then connector L p.1 else (0, 0, sense p.1) := by
  rw [endAt_thicken, endAt_thicken, legNode_near, legNode_far]
  cases i
  · simp only [thickSpot, if_pos p.2, Bool.false_eq_true, if_false]
    ext <;> simp <;> ring
  · simp only [thickSpot, connector, if_true]
    module

section

variable {δ r : ℝ} (h : IsSmall L δ r)
include h

/-- Less than a quarter of a segment belongs to the coupon at its end. -/
theorem cut_mem (s : Fin Γ.segments) (b : Bool) : cut L δ s b ∈ Icc (0 : ℝ) (1 / 4) := by
  rcases hs : endNode Γ s b with v | p
  · simp [cut, hs]
  by_cases hp : p.1.isRight
  · have h1 := h.cut ⟨p, hp⟩
    have h2 := h.pos
    simp only at h1
    simp only [cut, hs, Sum.elim_inr, if_pos hp]
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_iff₀ (by linarith)).2 (by linarith)⟩
  · simp [cut, hs, hp]

/-- The points of an old segment, from either end. -/
theorem mem_old {s : Fin Γ.segments} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inl s)) false).1
      (endAt (thicken L δ) (segmentIndex (.inl s)) true).1) (b : Bool) :
    ∃ t ∈ Icc (cut L δ s b) (1 - cut L δ s !b), q =
      AffineMap.lineMap (spot L (endNode Γ s b)) (spot L (endNode Γ s !b)) t := by
  rw [segment_end (fun b => (endAt (thicken L δ) (segmentIndex (.inl s)) b).1) b, endAt_old,
    endAt_old, Bool.not_not, segment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  have h1 := cut_mem h s b
  have h2 := cut_mem h s !b
  refine ⟨(1 - t) * cut L δ s b + t * (1 - cut L δ s !b), ⟨?_, ?_⟩, ?_⟩
  · nlinarith [ht.1, ht.2, h1.1, h1.2, h2.1, h2.2]
  · nlinarith [ht.1, ht.2, h1.1, h1.2, h2.1, h2.2]
  · simp only [AffineMap.lineMap_apply_module]
    module

variable (hpoint : ∀ c top i, L.place ⟨.base c top, i⟩ = L.lower c) (E : IsPointed L)
include hpoint E

/-- An old segment leaves the neighbourhood of its coupon upwards or downwards. -/
theorem exists_port {s : Fin Γ.segments} {c : Fin Γ.coupons}
    (hc : L.lower c ∈ segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true)))
    {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inl s)) false).1
      (endAt (thicken L δ) (segmentIndex (.inl s)) true).1) :
    ∃ (p : Port Γ.row) (b : Bool), L.place p.1 = L.lower c ∧ endNode Γ s b = .inr p.1 ∧
      3 * δ ≤ level L p.1 q ∧ (q - L.place p.1).2.1 = (slope L p.1).2.1 * level L p.1 q := by
  obtain ⟨b, top, i, hb⟩ := E.inter_coupon s c hc
  refine ⟨⟨⟨.base c top, i⟩, rfl⟩, b, hpoint c top i, hb, ?_⟩
  obtain ⟨t, ht, rfl⟩ := mem_old h hq b
  have h1 := level_lineMap_old hb (E.rise _) t
  have h2 : cut L δ s b = 3 * δ / (sense ⟨.base c top, i⟩ * (along L ⟨.base c top, i⟩).2.2) := by
    simp [cut, hb]
  rw [h1.1, h1.2]
  exact ⟨(div_le_iff₀ (E.rise _)).1 (h2 ▸ ht.1), rfl⟩

omit hpoint E in
/-- What is left of an old segment is a part of it. -/
theorem old_subset (s : Fin Γ.segments) :
    segment ℝ (endAt (thicken L δ) (segmentIndex (.inl s)) false).1
      (endAt (thicken L δ) (segmentIndex (.inl s)) true).1 ⊆
      segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true)) := by
  intro q hq
  obtain ⟨t, ht, rfl⟩ := mem_old h hq false
  refine (segment_eq_image_lineMap ℝ _ _).ge ⟨t, ⟨(cut_mem h s false).1.trans ht.1, ?_⟩, rfl⟩
  linarith [ht.2, (cut_mem h s !false).1]

/-- The old segments meet only in old corners. -/
theorem inter_old {s s' : Fin Γ.segments} (hs : s ≠ s') {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inl s)) false).1
      (endAt (thicken L δ) (segmentIndex (.inl s)) true).1)
    (hq' : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inl s')) false).1
      (endAt (thicken L δ) (segmentIndex (.inl s')) true).1) :
    ∃ v b, q = L.corner v ∧ endNode Γ s b = .inl v ∧ endNode Γ s' (!b) = .inl v := by
  obtain hv | ⟨c, rfl⟩ := E.inter s s' hs ⟨old_subset h s hq, old_subset h s' hq'⟩
  · exact hv
  · obtain ⟨p, b, hp, -, h1, -⟩ := exists_port h hpoint E (old_subset h s hq) hq
    have := h.pos
    simp only [level, hp, sub_self, Prod.snd_zero, mul_zero] at h1
    linarith

omit hpoint in
/-- The levels of the points of a new segment. -/
theorem level_new {p : Port Γ.row} {i : Bool} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inr (p, i))) false).1
      (endAt (thicken L δ) (segmentIndex (.inr (p, i))) true).1) :
    q ∈ Metric.closedBall (L.place p.1) r ∧ δ ≤ level L p.1 q ∧ level L p.1 q ≤ 3 * δ ∧
      (q - L.place p.1).2.1 = (slope L p.1).2.1 * max (level L p.1 q) (2 * δ) ∧
      (i = true → 2 * δ ≤ level L p.1 q) ∧ (i = false → level L p.1 q ≤ 2 * δ) := by
  obtain ⟨t, ht, rfl⟩ := mem_new hq
  have h0 := h.pos
  constructor
  · refine (convex_closedBall _ r).segment_subset ?_ (h.corner p i)
      ((segment_eq_image_lineMap ℝ _ _).ge ⟨t, ht, rfl⟩)
    cases i
    exacts [h.place p, h.corner p false]
  · cases i
    · have h1 := level_lineMap_false (L := L) p δ t
      have h2 : (1 + t) * δ ≤ 2 * δ := by nlinarith [ht.2]
      simp only [Bool.false_eq_true, if_false, h1.1, h1.2, max_eq_right h2, false_implies,
        forall_const, true_and]
      exact ⟨by nlinarith [ht.1], by linarith, h2⟩
    · have h1 := level_lineMap_true (E.rise p.1) δ t
      have h2 : 2 * δ ≤ (2 + t) * δ := by nlinarith [ht.1]
      simp only [if_true, h1.1, h1.2, max_eq_left h2]
      exact ⟨by linarith, by nlinarith [ht.2], trivial, fun _ => h2, by simp⟩

omit hpoint in
/-- A new segment has one point at the level of its ends. -/
theorem new_eq {p : Port Γ.row} {i : Bool} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inr (p, i))) false).1
      (endAt (thicken L δ) (segmentIndex (.inr (p, i))) true).1) :
    (level L p.1 q = (if i then 3 else 2) * δ → q = thickSpot L δ (.inl (.inr (p, i)))) ∧
    (level L p.1 q = (if i then 2 else 1) * δ →
      q = thickSpot L δ (if i then .inl (.inr (p, false)) else .inr p.1)) := by
  obtain ⟨t, ht, rfl⟩ := mem_new hq
  have h0 := h.pos
  have h2 : level L p.1 (AffineMap.lineMap
      (thickSpot L δ (if i then .inl (.inr (p, false)) else .inr p.1))
      (thickSpot L δ (.inl (.inr (p, i)))) t) = ((if i then 2 else 1) + t) * δ := by
    cases i
    exacts [(level_lineMap_false p δ t).1, (level_lineMap_true (E.rise p.1) δ t).1]
  rw [h2]
  constructor <;> intro h3 <;> have h4 := mul_right_cancel₀ h0.ne' h3
  · obtain rfl : t = 1 := by
      cases i <;> simp at h4 <;> linarith
    rw [AffineMap.lineMap_apply_one]
  · obtain rfl : t = 0 := by linarith
    rw [AffineMap.lineMap_apply_zero]

/-- An old segment and a new one meet only in an outer corner. -/
theorem inter_old_new {s : Fin Γ.segments} {p : Port Γ.row} {i : Bool} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inl s)) false).1
      (endAt (thicken L δ) (segmentIndex (.inl s)) true).1)
    (hq' : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inr (p, i))) false).1
      (endAt (thicken L δ) (segmentIndex (.inr (p, i))) true).1) :
    ∃ b, q = thickSpot L δ (.inl (.inr (p, i))) ∧ i = true ∧ endNode Γ s b = .inr p.1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := level_new h E hq'
  have h0 := h.pos
  obtain ⟨c, hc⟩ := exists_coupon hpoint p
  by_cases hcs : L.lower c ∈ segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true))
  · obtain ⟨p', b, hp, hb, h7, h8⟩ := exists_port h hpoint E hcs hq
    obtain rfl : p = p' := port_eq hpoint E (hc.trans hp.symm) (h0.trans_le h2)
      (by linarith) fun hl => by
        rw [hc, hl, max_eq_left (by linarith)] at h4
        rw [hp] at h8
        exact mul_right_cancel₀ (by linarith : level L p'.1 q ≠ 0) (h4.symm.trans h8)
    obtain rfl : i = true := by
      by_contra hi
      have := h6 (Bool.eq_false_of_not_eq_true hi)
      linarith
    exact ⟨b, (new_eq h E hq').1 (by simp; linarith), rfl, hb⟩
  · exact absurd (hc ▸ h1) (disjoint_left.1 (h.segment s c hcs) (old_subset h s hq))

/-- Two new segments meet only in an inner corner. -/
theorem inter_new {p p' : Port Γ.row} {i i' : Bool} (hne : (p, i) ≠ (p', i')) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inr (p, i))) false).1
      (endAt (thicken L δ) (segmentIndex (.inr (p, i))) true).1)
    (hq' : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex (.inr (p', i'))) false).1
      (endAt (thicken L δ) (segmentIndex (.inr (p', i'))) true).1) :
    p = p' ∧ i' = !i ∧ q = thickSpot L δ (.inl (.inr (p, false))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := level_new h E hq
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := level_new h E hq'
  have h0 := h.pos
  obtain ⟨c, hc⟩ := exists_coupon hpoint p
  obtain ⟨c', hc'⟩ := exists_coupon hpoint p'
  have hcc : L.place p.1 = L.place p'.1 := by
    by_contra hcc
    exact disjoint_left.1 (h.disjoint c c' (hc ▸ hc' ▸ hcc)) (hc ▸ h1) (hc' ▸ h1')
  obtain rfl : p = p' := port_eq hpoint E hcc (h0.trans_le h2) (h0.trans_le h2') fun hl => by
    rw [hcc, hl] at h4
    exact mul_right_cancel₀ (lt_max_of_lt_right (by linarith)).ne' (h4.symm.trans h4')
  have hi : i' = !i := by
    cases i <;> cases i' <;> simp at hne ⊢
  subst hi
  refine ⟨rfl, rfl, ?_⟩
  cases i
  · have := h6 rfl
    have := h5' rfl
    exact (new_eq h E hq).1 (by simp; linarith)
  · have := h5 rfl
    have := h6' rfl
    exact (new_eq h E hq').1 (by simp; linarith)

/-- The segments meet only in corners. -/
theorem inter_thicken {s s' : LegSegment Γ} (hs : s ≠ s') {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex s) false).1
      (endAt (thicken L δ) (segmentIndex s) true).1)
    (hq' : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex s') false).1
      (endAt (thicken L δ) (segmentIndex s') true).1) :
    ∃ v b, q = thickSpot L δ (.inl v) ∧ legNode Γ s b = .inl v ∧ legNode Γ s' (!b) = .inl v := by
  obtain s | ⟨p, i⟩ := s <;> obtain s' | ⟨p', i'⟩ := s'
  · obtain ⟨v, b, hv, h1, h2⟩ := inter_old h hpoint E (fun h => hs (congrArg _ h)) hq hq'
    exact ⟨.inl v, b, hv, by simp [legNode, h1], by simp [legNode, h2]⟩
  · obtain ⟨b, hv, rfl, hb⟩ := inter_old_new h hpoint E hq hq'
    exact ⟨.inr (p', true), b, hv, (legNode_outer hb).1, (legNode_outer hb).2⟩
  · obtain ⟨b, hv, rfl, hb⟩ := inter_old_new h hpoint E hq' hq
    exact ⟨.inr (p, true), !b, hv, (legNode_outer hb).2,
      (congrArg _ (Bool.not_not b)).trans (legNode_outer hb).1⟩
  · obtain ⟨rfl, rfl, hv⟩ := inter_new h hpoint E (fun h => hs (congrArg _ h)) hq hq'
    have h1 := legNode_near p true
    have h2 := legNode_far p false
    cases i
    · exact ⟨.inr (p, false), !(strandAt p.1).2, hv, h2, by rw [Bool.not_not]; exact h1⟩
    · exact ⟨.inr (p, false), (strandAt p.1).2, hv, h1, h2⟩

/-- The segments meet a coupon only where they are attached. -/
theorem inter_coupon_thicken {s : LegSegment Γ} {c : Fin Γ.coupons} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (endAt (thicken L δ) (segmentIndex s) false).1
      (endAt (thicken L δ) (segmentIndex s) true).1)
    (hc : q ∈ Icc ((thicken L δ).lower c) ((thicken L δ).upper c)) :
    ∃ top i, q = (thicken L δ).place ⟨.base c top, i⟩ := by
  have h0 := h.pos
  have hlevel {p : Place Γ.row} (hp : L.place p = L.lower c) : level L p q ≤ δ := by
    have h1 : (L.lower c).2.2 - δ * 1 ≤ q.2.2 := hc.1.2.2
    have h2 : q.2.2 ≤ (L.lower c).2.2 + δ * 1 := hc.2.2.2
    rw [level, hp, sense, RibbonGraphB.outward]
    change _ * (q.2.2 - (L.lower c).2.2) ≤ δ
    split_ifs <;> linarith
  obtain s | ⟨p, i⟩ := s
  · by_cases hcs : L.lower c ∈ segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true))
    · obtain ⟨p, b, hp, -, h1, -⟩ := exists_port h hpoint E hcs hq
      linarith [hlevel hp]
    · exact absurd (h.coupon c hc) (disjoint_left.1 (h.segment s c hcs) (old_subset h s hq))
  · obtain ⟨h1, h2, -, -, h3, -⟩ := level_new h E hq
    have hp : L.place p.1 = L.lower c := by
      obtain ⟨c', hc'⟩ := exists_coupon hpoint p
      by_contra hcc
      exact disjoint_left.1 (h.disjoint c' c (hc' ▸ hcc)) (hc' ▸ h1) (h.coupon c hc)
    have h4 := hlevel hp
    cases i
    · have e := (new_eq h E hq).2 (by simp; linarith)
      obtain ⟨⟨_ | ⟨c', top⟩, j⟩, hj⟩ := p
      · cases hj
      obtain rfl : c' = c := E.injective ((hpoint c' top j).symm.trans hp)
      exact ⟨top, j, e⟩
    · linarith [h3 rfl]

omit hpoint in
/-- The framing is not tangent to the segments. -/
theorem framing_thicken (s : LegSegment Γ) : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![(endAt (thicken L δ) (segmentIndex s) true).1 -
        (endAt (thicken L δ) (segmentIndex s) false).1,
      AffineMap.lineMap (endAt (thicken L δ) (segmentIndex s) false).2
        (endAt (thicken L δ) (segmentIndex s) true).2 t] := by
  have h0 := h.pos
  obtain s | ⟨p, i⟩ := s
  · intro t ht
    have h1 := cut_mem h s false
    have h2 := cut_mem h s true
    rw [dir_old, framing_old, linearIndependent_pair_smul (by linarith [h1.2, h2.2])]
    exact E.framing s _ ⟨by nlinarith [ht.1, ht.2, h1.1, h1.2, h2.1, h2.2],
      by nlinarith [ht.1, ht.2, h1.1, h1.2, h2.1, h2.2]⟩
  · refine linearIndependent_end (fun b => endAt (thicken L δ) (segmentIndex (.inr (p, i))) b)
      (strandAt p.1).2 fun t ht => ?_
    rw [dir_new, linearIndependent_pair_smul h0.ne', endAt_thicken, endAt_thicken, legNode_near,
      legNode_far]
    cases i
    · have e : AffineMap.lineMap ((1, 0, 0) : ℝ × ℝ × ℝ) (1, 0, 0) t = (1, 0, 0) :=
        AffineMap.lineMap_same_apply _ _
      change LinearIndependent ℝ ![(0, 0, sense p.1), AffineMap.lineMap (1, 0, 0) (1, 0, 0) t]
      rw [e]
      exact linearIndependent_of_height (left_ne_zero_of_mul (E.rise p.1).ne') rfl (by simp)
    · exact h.framing p t ht

omit hpoint E in
/-- The direction of an old segment stays the same. -/
theorem exists_dir_old (s : Fin Γ.segments) : ∃ k > (0 : ℝ),
    (endAt (thicken L δ) (segmentIndex (.inl s)) true).1 -
      (endAt (thicken L δ) (segmentIndex (.inl s)) false).1 =
        k • (spot L (endNode Γ s true) - spot L (endNode Γ s false)) :=
  ⟨_, by linarith [(cut_mem h s false).2, (cut_mem h s true).2], dir_old L δ s⟩

omit h hpoint E in
/-- The segments at the new corners. -/
theorem eq_of_legNode {s : LegSegment Γ} {b i : Bool} {p : Port Γ.row}
    (hs : legNode Γ s b = .inl (.inr (p, i))) : s = if b = (strandAt p.1).2 then
      (if i then .inl (strandAt p.1).1 else .inr (p, true)) else .inr (p, i) := by
  obtain s | ⟨p', i'⟩ := s
  · rcases hn : endNode Γ s b with v | q
    · simp [legNode, hn] at hs
    · by_cases hq : q.1.isRight
      · obtain ⟨rfl, rfl⟩ : ⟨q, hq⟩ = p ∧ true = i := by simpa [legNode, hn, hq] using hs
        simp [endNode_eq_inr_iff.1 hn]
      · simp [legNode, hn, hq] at hs
  · by_cases hb : b = (strandAt p'.1).2
    · subst hb
      rw [legNode_near] at hs
      cases i' <;> simp at hs
      obtain ⟨rfl, rfl⟩ := hs
      simp
    · obtain rfl := Bool.eq_not.2 hb
      rw [legNode_far] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inl.inj hs))
      exact (if_neg hb).symm

omit hpoint in
/-- The direction of the old segment at a place. -/
theorem exists_dir_strandAt (p : Place Γ.row) : ∃ k > (0 : ℝ),
    (endAt (thicken L δ) (segmentIndex (.inl (strandAt p).1)) !(strandAt p).2).1 -
      (endAt (thicken L δ) (segmentIndex (.inl (strandAt p).1)) (strandAt p).2).1 =
        k • slope L p := by
  obtain ⟨k, hk, e⟩ := exists_dir_old h (strandAt p).1
  refine ⟨k * (sense p * (along L p).2.2), mul_pos hk (E.rise p), ?_⟩
  have h1 : (sense p * (along L p).2.2) • slope L p = along L p := smul_inv_smul₀ (E.rise p).ne' _
  have h2 : endNode Γ (strandAt p).1 (strandAt p).2 = .inr p := endNode_eq_inr_iff.2 rfl
  rw [mul_smul, h1, along]
  rcases hb : (strandAt p).2 with _ | _
  · rw [hb] at h2
    rw [Bool.not_false, e, h2]
    rfl
  · rw [hb] at h2
    rw [Bool.not_true, ← neg_sub, e, h2, ← smul_neg, neg_sub]
    rfl

omit hpoint in
/-- The framing is not tangent where strands turn at a corner. -/
theorem turn_thicken {s s' : LegSegment Γ} {v : LegCorner Γ} (hs : legNode Γ s true = .inl v)
    (hs' : legNode Γ s' false = .inl v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : LinearIndependent ℝ
      ![AffineMap.lineMap ((endAt (thicken L δ) (segmentIndex s) true).1 -
          (endAt (thicken L δ) (segmentIndex s) false).1)
        ((endAt (thicken L δ) (segmentIndex s') true).1 -
          (endAt (thicken L δ) (segmentIndex s') false).1) t, thickNormal L δ v] := by
  have h0 := h.pos
  -- the vectors may be longer
  have key {x y n : ℝ × ℝ × ℝ} (hxy : ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![AffineMap.lineMap x y t, n]) {k k' : ℝ} (hk : 0 < k) (hk' : 0 < k') :
      LinearIndependent ℝ ![AffineMap.lineMap (k • x) (k' • y) t, n] ∧
        LinearIndependent ℝ ![AffineMap.lineMap (-(k' • y)) (-(k • x)) t, n] := by
    have h1 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
        LinearIndependent ℝ ![AffineMap.lineMap (k • x) (k' • y) t, n] := by
      rw [AffineMap.lineMap_apply_module, smul_smul, smul_smul]
      refine linearIndependent_add_smul hxy (mul_nonneg (by linarith [ht.2]) hk.le)
        (mul_nonneg ht.1 hk'.le) ?_
      rcases ht.1.eq_or_lt with rfl | h2
      · simpa using hk
      · have := mul_pos h2 hk'
        have := mul_nonneg (sub_nonneg.2 ht.2) hk.le
        linarith
    refine ⟨h1 ht, ?_⟩
    have h2 := h1 (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [← linearIndependent_pair_smul (k := -1) (by norm_num)] at h2
    have e : (-1 : ℝ) • AffineMap.lineMap (k • x) (k' • y) (1 - t) =
        AffineMap.lineMap (-(k' • y)) (-(k • x)) t := by
      simp only [AffineMap.lineMap_apply_module]
      module
    rwa [e] at h2
  obtain v | ⟨p, i⟩ := v
  · obtain ⟨s, rfl, h1⟩ := exists_of_legNode_eq Γ hs
    obtain ⟨s', rfl, h2⟩ := exists_of_legNode_eq Γ hs'
    obtain ⟨k, hk, e⟩ := exists_dir_old h s
    obtain ⟨k', hk', e'⟩ := exists_dir_old h s'
    rw [e, e']
    exact (key (E.turn s s' v h1 h2) hk hk').1
  · obtain rfl := eq_of_legNode hs
    obtain rfl := eq_of_legNode hs'
    have h1 := dir_new (L := L) δ p
    obtain ⟨k, hk, h2⟩ := exists_dir_strandAt h E p.1
    have h3 : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![AffineMap.lineMap (0, 0, sense p.1) (connector L p.1) t, (1, 0, 0)] := fun t _ => by
      refine linearIndependent_of_height ?_ rfl (by simp)
      have h4 : (AffineMap.lineMap (0, 0, sense p.1) (connector L p.1) t).2.2 = sense p.1 := by
        simp only [AffineMap.lineMap_apply_module, connector, Prod.snd_add, Prod.smul_snd,
          Prod.snd_sub, smul_eq_mul, slope_snd_snd (E.rise p.1)]
        ring
      rw [h4]
      exact left_ne_zero_of_mul (E.rise p.1).ne'
    rcases hb : (strandAt p.1).2 with _ | _ <;>
      simp only [hb, Bool.not_false, Bool.not_true] at h1 h2
    · cases i
      · simp only [Bool.true_eq_false, if_false, if_true, Bool.false_eq_true, h1]
        exact (key h3 h0 h0).1
      · simp only [Bool.true_eq_false, if_false, if_true, h1, h2]
        exact (key (h.turn p) h0 hk).1
    · replace h1 (i) := (neg_sub _ _).symm.trans (congrArg Neg.neg (h1 i))
      replace h2 := (neg_sub _ _).symm.trans (congrArg Neg.neg h2)
      cases i
      · simp only [if_false, if_true, Bool.false_eq_true, h1]
        exact (key h3 h0 h0).2
      · simp only [Bool.false_eq_true, if_false, if_true, h1, h2]
        exact (key (h.turn p) h0 hk).2

omit hpoint in
/-- The strands leave the coupons and the faces vertically. -/
theorem vertical_thicken (hvert : ∀ top i, (along L ⟨.face top, i⟩).1 = 0 ∧
      (along L ⟨.face top, i⟩).2.1 = 0) {s : LegSegment Γ} {b : Bool} {p : Place Γ.row}
    (hs : legNode Γ s b = .inr p) : ∃ k > 0,
      (endAt (thicken L δ) (segmentIndex s) !b).1 =
        (thicken L δ).place p + (0, 0, RibbonGraphB.outward p.1.above * k) := by
  obtain s | ⟨p', i⟩ := s
  · rcases hn : endNode Γ s b with v | q
    · simp [legNode, hn] at hs
    by_cases hq : q.1.isRight
    · simp [legNode, hn, hq] at hs
    obtain rfl : q = p := by simpa [legNode, hn, hq] using hs
    refine ⟨(1 - cut L δ s !b) * (sense q * (along L q).2.2),
      mul_pos (by linarith [(cut_mem h s !b).2]) (E.rise q), ?_⟩
    have e1 : (thicken L δ).place q = L.place q := if_neg hq
    have e2 : spot L (endNode Γ s !b) = L.place q + along L q := by
      rw [along, endNode_eq_inr_iff.1 hn, add_sub_cancel]
    have e3 : along L q = (0, 0, (along L q).2.2) := by
      obtain ⟨top | ⟨c, top⟩, i⟩ := q
      · exact Prod.ext (hvert top i).1 (Prod.ext (hvert top i).2 rfl)
      · exact absurd rfl hq
    have e4 : (1 - cut L δ s !b) • along L q =
        (0, 0, sense q * ((1 - cut L δ s !b) * (sense q * (along L q).2.2))) := by
      conv_lhs => rw [e3]
      simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]
      linear_combination -(1 - cut L δ s !b) * (along L q).2.2 * sense_mul_self q
    rw [endAt_old, Bool.not_not, hn, e1, e2]
    refine Eq.trans ?_ (congrArg (L.place q + ·) e4)
    simp only [spot, Sum.elim_inr, AffineMap.lineMap_apply_module]
    module
  · by_cases hb : b = (strandAt p'.1).2
    · subst hb
      rw [legNode_near] at hs
      cases i <;> simp at hs
      subst hs
      refine ⟨δ, h.pos, ?_⟩
      have h1 := dir_new (L := L) δ p' false
      rw [sub_eq_iff_eq_add'] at h1
      rw [h1, endAt_thicken, legNode_near, mul_comm]
      simp [thicken, sense]
    · obtain rfl := Bool.eq_not.2 hb
      rw [legNode_far] at hs
      cases hs

/-- Small coupons in the place of points make an embedded ribbon graph. -/
theorem isEmbedded_thicken (hplace : ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top) ∧
      ∀ j, i < j → (L.place ⟨.face top, i⟩).2.1 < (L.place ⟨.face top, j⟩).2.1)
    (hvert : ∀ top i, (along L ⟨.face top, i⟩).1 = 0 ∧ (along L ⟨.face top, i⟩).2.1 = 0) :
    (thicken L δ).IsEmbedded := by
  have h0 := h.pos
  have hw (p : Port Γ.row) : 2 * |(slope L p.1).2.1| < width L :=
    (Finset.single_le_sum (f := fun p : Port Γ.row => 2 * |(slope L p.1).2.1|)
      (fun _ _ => by positivity) (Finset.mem_univ p)).trans_lt (lt_one_add _)
  have hw0 : 0 < width L := by
    unfold width
    positivity
  refine (isEmbedded_iff_endNode _).2 ⟨fun c => ?_, fun v => ?_, fun s i => ?_, fun s b p hs => ?_,
    fun s => ?_, fun s s' v hs hs' t ht => ?_, fun s s' hs q hq => ?_, fun c c' hc => ?_,
    fun s c q hq => ?_⟩
  · have h1 : ((thicken L δ).lower c).1 = (L.lower c).1 - δ * 0 := rfl
    have h2 : ((thicken L δ).upper c).1 = (L.lower c).1 + δ * 0 := rfl
    have h3 : ((thicken L δ).lower c).2.1 = (L.lower c).2.1 - δ * width L := rfl
    have h4 : ((thicken L δ).upper c).2.1 = (L.lower c).2.1 + δ * width L := rfl
    have h5 : ((thicken L δ).lower c).2.2 = (L.lower c).2.2 - δ * 1 := rfl
    have h6 : ((thicken L δ).upper c).2.2 = (L.lower c).2.2 + δ * 1 := rfl
    have h7 := mul_pos h0 hw0
    have h8 : (thicken L δ).lower c ≤ (thicken L δ).upper c :=
      ⟨by linarith, ⟨by linarith, by linarith⟩⟩
    exact ⟨by linarith, by linarith, (h.slab c (h.coupon c (left_mem_Icc.2 h8))).1, by linarith,
      (h.slab c (h.coupon c (right_mem_Icc.2 h8))).2⟩
  · obtain ⟨v, rfl⟩ := cornerIndex.surjective v
    change (thickSpot L δ (.inl (cornerIndex.symm (cornerIndex v)))).2.2 ∈ _
    rw [Equiv.symm_apply_apply]
    obtain v | ⟨p, i⟩ := v
    · exact E.corner v
    · obtain ⟨c, hc⟩ := exists_coupon hpoint p
      exact h.slab c (hc ▸ h.corner p i)
  · obtain top | ⟨c, top⟩ := s
    · exact hplace top i
    · have h1 (i) : (thicken L δ).place ⟨.base c top, i⟩ = L.lower c +
          δ • (0, 2 * (slope L ⟨.base c top, i⟩).2.1, sense ⟨.base c top, i⟩) := by
        rw [← hpoint c top i]
        exact place_thicken L δ ⟨⟨.base c top, i⟩, rfl⟩
      have h2 (i) : ((thicken L δ).place ⟨.base c top, i⟩).2.1 = (L.lower c).2.1 +
          δ * (2 * (slope L ⟨.base c top, i⟩).2.1) := by rw [h1]; rfl
      refine ⟨⟨?_, ?_, ?_⟩, fun j hij => ?_⟩
      · rw [h1]
        simp [thicken]
      · have h3 := hw ⟨⟨.base c top, i⟩, rfl⟩
        have h4 := abs_lt.1 ((abs_mul (2 : ℝ) _).trans_lt ((abs_two (α := ℝ)).symm ▸ h3))
        rw [h2]
        constructor
        · change (L.lower c).2.1 - δ * width L < _
          nlinarith [h4.1]
        · change _ < (L.lower c).2.1 + δ * width L
          nlinarith [h4.2]
      · rw [h1]
        cases top <;> simp [thicken, sense, Side.above, RibbonGraphB.outward, sub_eq_add_neg]
      · rw [h2, h2]
        have := mul_lt_mul_of_pos_left (E.order c top hij) h0
        linarith
  · obtain ⟨s, rfl⟩ := segmentIndex.surjective s
    refine vertical_thicken h E hvert ?_
    rw [endNode_withLegs] at hs
    rcases hn : legNode Γ s b with v | q <;> rw [hn] at hs
    · cases hs
    · exact congrArg _ (Sum.inr.inj hs)
  · obtain ⟨s, rfl⟩ := segmentIndex.surjective s
    exact framing_thicken h E s
  · obtain ⟨s, rfl⟩ := segmentIndex.surjective s
    obtain ⟨s', rfl⟩ := segmentIndex.surjective s'
    obtain ⟨v, rfl⟩ := cornerIndex.surjective v
    have key {s b} (hs : endNode (withLegs Γ) (segmentIndex s) b = .inl (cornerIndex v)) :
        legNode Γ s b = .inl v := by
      rw [endNode_withLegs] at hs
      rcases hn : legNode Γ s b with w | q <;> rw [hn] at hs
      · exact congrArg _ (cornerIndex.injective (Sum.inl.inj hs))
      · cases hs
    have := turn_thicken h E (key hs) (key hs') ht
    simpa [thicken] using this
  · obtain ⟨s, rfl⟩ := segmentIndex.surjective s
    obtain ⟨s', rfl⟩ := segmentIndex.surjective s'
    obtain ⟨v, b, hv, h1, h2⟩ := inter_thicken h hpoint E (fun h => hs (congrArg _ h)) hq.1 hq.2
    refine ⟨cornerIndex v, b, ?_, ?_, ?_⟩
    · simp [thicken, hv]
    · rw [endNode_withLegs, h1]; rfl
    · rw [endNode_withLegs, h2]; rfl
  · exact (h.disjoint c c' (E.injective.ne hc)).mono (h.coupon c) (h.coupon c')
  · obtain ⟨s, rfl⟩ := segmentIndex.surjective s
    exact inter_coupon_thicken h hpoint E hq.1 hq.2

end

/-- All small numbers are small enough. -/
theorem eventually_isSmall (E : IsPointed L) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ r, IsSmall L δ r := by
  classical
  let f (p : Port Γ.row) : ℝ := ‖(3 : ℝ) • slope L p.1‖ +
    (‖(2 : ℝ) • ((0, (slope L p.1).2.1, sense p.1) : ℝ × ℝ × ℝ)‖ +
      ‖((0, 2 * (slope L p.1).2.1, sense p.1) : ℝ × ℝ × ℝ)‖)
  let K : ℝ := max (width L) 1 + ∑ p, f p
  have hf (p) : f p ≤ K := le_add_of_nonneg_of_le (le_max_of_le_right zero_le_one)
    (Finset.single_le_sum (f := f) (fun _ _ => by positivity) (Finset.mem_univ p))
  have hball {x : ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)} (hU : U ∈ 𝓝 x) :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), Metric.closedBall x (K * δ) ⊆ U := by
    have h : Tendsto (fun δ : ℝ => K * δ) (𝓝[>] 0) (𝓝 0) := by
      have := (continuous_const_mul K).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact h.eventually (eventually_closedBall_subset hU)
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : Port Γ.row, 12 * δ ≤ sense p.1 * (along L p.1).2.2 := by
    refine eventually_all.2 fun p => ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (div_pos (E.rise p.1) (by norm_num :
      (0 : ℝ) < 12)))] with δ hδ
    have := (lt_div_iff₀ (by norm_num)).1 (mem_Iio.1 hδ)
    exact (mul_comm δ 12 ▸ this).le
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c c', L.lower c ≠ L.lower c' →
      Disjoint (Metric.closedBall (L.lower c) (K * δ))
        (Metric.closedBall (L.lower c') (K * δ)) := by
    refine eventually_all.2 fun c => eventually_all.2 fun c' => ?_
    by_cases hc : L.lower c = L.lower c'
    · exact .of_forall fun _ h => absurd hc h
    obtain ⟨U, V, hU, hV, hUV⟩ := t2_separation_nhds hc
    filter_upwards [hball hU, hball hV] with δ h h' _
    exact hUV.mono h h'
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s c,
      L.lower c ∉ segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true)) →
        Disjoint (segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true)))
          (Metric.closedBall (L.lower c) (K * δ)) := by
    refine eventually_all.2 fun s => eventually_all.2 fun c => ?_
    by_cases hc : L.lower c ∈ segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true))
    · exact .of_forall fun _ h => absurd hc h
    have h : IsClosed (segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true))) := by
      rw [segment_eq_image_lineMap]
      exact (isCompact_Icc.image AffineMap.lineMap_continuous).isClosed
    filter_upwards [hball (h.isOpen_compl.mem_nhds hc)] with δ h _
    exact disjoint_left.2 fun q hq hq' => h hq' hq
  have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ c,
      Metric.closedBall (L.lower c) (K * δ) ⊆ {q | q.2.2 ∈ Ioo (0 : ℝ) 1} :=
    eventually_all.2 fun c => hball ((isOpen_Ioo.preimage (by fun_prop)).mem_nhds (E.coupon c))
  have hn (p : Port Γ.row) : thickNormal L 0 (.inr (p, true)) =
      (0, if ((Γ.row p.1.1).get p.1.2).2 then -1 else 1, 0) := by
    simp [thickNormal, flatFrame, p.2]
  have hn' (p : Port Γ.row) : Continuous fun δ => thickNormal L δ (.inr (p, true)) := by
    unfold thickNormal
    exact AffineMap.lineMap_continuous.comp (by fun_prop)
  have hheight (p : Port Γ.row) : (connector L p.1).2.2 = sense p.1 := by
    simp only [connector, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, slope_snd_snd (E.rise p.1)]
    ring
  have h5 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : Port Γ.row, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![connector L p.1, AffineMap.lineMap (1, 0, 0) (thickNormal L δ (.inr (p, true))) t] := by
    refine eventually_all.2 fun p => nhdsWithin_le_nhds (eventually_linearIndependent (f := fun z =>
      ![connector L p.1, AffineMap.lineMap (1, 0, 0) (thickNormal L z.1 (.inr (p, true))) z.2])
      ?_ fun t _ => ?_)
    · refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_const
      · have := hn' p
        simp only [AffineMap.lineMap_apply_module]
        fun_prop
    · rw [hn]
      refine linearIndependent_of_height (hheight p ▸ left_ne_zero_of_mul (E.rise p.1).ne') ?_ ?_
      · simp [AffineMap.lineMap_apply_module]
      · rw [AffineMap.lineMap_apply_module]
        intro h
        have h1 : (1 - t) * 1 + t * 0 = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.1) h
        have h2 : (1 - t) * 0 + t * (if ((Γ.row p.1.1).get p.1.2).2 then -1 else 1) = 0 :=
          congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
        split_ifs at h2 <;> linarith
  have h6 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p : Port Γ.row, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![AffineMap.lineMap (connector L p.1) (slope L p.1) t, thickNormal L δ (.inr (p, true))] := by
    refine eventually_all.2 fun p => nhdsWithin_le_nhds (eventually_linearIndependent (f := fun z =>
      ![AffineMap.lineMap (connector L p.1) (slope L p.1) z.2, thickNormal L z.1 (.inr (p, true))])
      ?_ fun t _ => ?_)
    · refine continuous_pi fun i => ?_
      fin_cases i
      · exact AffineMap.lineMap_continuous.comp continuous_snd
      · exact (hn' p).comp continuous_fst
    · rw [hn]
      refine linearIndependent_of_height ?_ rfl ?_
      · have h : (AffineMap.lineMap (connector L p.1) (slope L p.1) t).2.2 = sense p.1 := by
          simp only [AffineMap.lineMap_apply_module, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
            hheight, slope_snd_snd (E.rise p.1)]
          ring
        exact h ▸ left_ne_zero_of_mul (E.rise p.1).ne'
      · split_ifs <;> simp
  filter_upwards [h1, h2, h3, h4, h5, h6, self_mem_nhdsWithin] with δ h1 h2 h3 h4 h5 h6 h0
  have h0 : 0 < δ := h0
  have hK {x y : ℝ × ℝ × ℝ} (hx : ‖x‖ ≤ K) : y + δ • x ∈ Metric.closedBall y (K * δ) := by
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_of_nonneg h0.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hx h0.le
  refine ⟨K * δ, h0, h1, fun p => ?_, fun p i => ?_, fun c => ?_, h2, h3, h4, h5, h6⟩
  · rw [show thickSpot L δ (.inr p.1) = _ from place_thicken L δ p]
    exact hK ((le_add_of_nonneg_left (by positivity)).trans
      ((le_add_of_nonneg_left (by positivity)).trans (hf p)))
  · cases i
    · have : thickSpot L δ (.inl (.inr (p, false))) =
          L.place p.1 + δ • (2 : ℝ) • (0, (slope L p.1).2.1, sense p.1) := by
        rw [smul_smul, mul_comm]
        rfl
      rw [this]
      exact hK ((le_add_of_nonneg_right (by positivity)).trans
        ((le_add_of_nonneg_left (by positivity)).trans (hf p)))
    · have : thickSpot L δ (.inl (.inr (p, true))) = L.place p.1 + δ • (3 : ℝ) • slope L p.1 := by
        rw [smul_smul, mul_comm]
        rfl
      rw [this]
      exact hK ((le_add_of_nonneg_right (by positivity)).trans (hf p))
  · have hK : width L ≤ K ∧ 1 ≤ K := max_le_iff.1 (le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => by positivity))
    have h7 := mul_le_mul_of_nonneg_left hK.1 h0.le
    have h8 := mul_le_mul_of_nonneg_left hK.2 h0.le
    rintro q ⟨⟨h1, h2, h3⟩, h1', h2', h3'⟩
    change (L.lower c).1 - δ * 0 ≤ _ at h1
    change (L.lower c).2.1 - δ * width L ≤ _ at h2
    change (L.lower c).2.2 - δ * 1 ≤ _ at h3
    change _ ≤ (L.lower c).1 + δ * 0 at h1'
    change _ ≤ (L.lower c).2.1 + δ * width L at h2'
    change _ ≤ (L.lower c).2.2 + δ * 1 at h3'
    rw [Metric.mem_closedBall, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) (max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩)) <;> linarith

end Published2.Links.PolygonalRibbonGraph
