import Canon.Lemmas.Links2.Proofs.PolygonalRibbonGraph.Layout
import Canon.Lemmas.Links2.Proofs.PolygonalRibbonGraph.Legs

/-!
# Ribbon graphs whose coupons are points

In the proof that a ribbon graph has one value in every ribbon category the coupons are points. An
official layout has this form if all places at a coupon are one point. Its strands then leave the
coupon upwards or downwards in directions that increase from left to right, and their framing
vectors point to the left of the strands there, not to the viewer.

## Main definitions

* `Published2.Links.PolygonalRibbonGraph.IsPointed`: the conditions of the proof in the official
  coordinates.

## Main results

* `Published2.Links.PolygonalRibbonGraph.isPointed_of_isAdmissible`,
  `Published2.Links.PolygonalRibbonGraph.isAdmissible_of_isPointed`: these are the conditions of the
  proof.
-/

open CategoryTheory RibbonGraphB Set Filter Canon Canon.Skein.RibbonLevel
  Published2.PolygonalRibbonGraph
open scoped Topology

universe v u

namespace Published2.Links.PolygonalRibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : PolygonalRibbonGraph C}

/-- The ends of a segment with their framings, from the corner or place there. -/
theorem endAt_eq (L : Layout Γ) (s : Fin Γ.segments) (b : Bool) :
    endAt L s b = (endNode Γ s b).elim (fun v => (L.corner v, L.normal v))
      fun p => (L.place p, (1, 0, 0)) := by
  cases b
  · rcases h : Γ.tail s <;> simp only [endAt, endNode, Layout.start, h] <;> rfl
  · rcases h : Γ.head s <;> simp only [endAt, endNode, Layout.stop, h] <;> rfl

/-- A segment begins at a place. -/
theorem endNode_false_eq_inr {s : Fin Γ.segments} {p : Place Γ.row} :
    endNode Γ s false = .inr p ↔ ∃ h, Γ.tail s = .inr ⟨p, h⟩ := by
  rcases h : Γ.tail s with w | q
  · simp [endNode, h]
  · simp only [endNode, h, Sum.map_inr, Sum.inr.injEq]
    exact ⟨fun h => ⟨h ▸ q.2, Subtype.ext h⟩, fun ⟨_, h⟩ => congrArg Subtype.val h⟩

/-- A segment ends at a place. -/
theorem endNode_true_eq_inr {s : Fin Γ.segments} {p : Place Γ.row} :
    endNode Γ s true = .inr p ↔ ∃ h, Γ.head s = .inr ⟨p, h⟩ := by
  rcases h : Γ.head s with w | q
  · simp [endNode, h]
  · simp only [endNode, h, Sum.map_inr, Sum.inr.injEq]
    exact ⟨fun h => ⟨h ▸ q.2, Subtype.ext h⟩, fun ⟨_, h⟩ => congrArg Subtype.val h⟩

/-- The conditions on an embedded ribbon graph with both ends of a segment treated alike. -/
theorem isEmbedded_iff_endNode (L : Layout Γ) : L.IsEmbedded ↔
    (∀ c, (L.lower c).1 = (L.upper c).1 ∧ (L.lower c).2.1 < (L.upper c).2.1 ∧
      0 < (L.lower c).2.2 ∧ (L.lower c).2.2 < (L.upper c).2.2 ∧ (L.upper c).2.2 < 1) ∧
    (∀ v, (L.corner v).2.2 ∈ Ioo (0 : ℝ) 1) ∧
    (∀ s i, L.place ⟨s, i⟩ ∈ L.side s ∧
      ∀ j, i < j → (L.place ⟨s, i⟩).2.1 < (L.place ⟨s, j⟩).2.1) ∧
    (∀ s b p, endNode Γ s b = .inr p → ∃ h > 0,
      (endAt L s !b).1 = L.place p + (0, 0, RibbonGraphB.outward p.1.above * h)) ∧
    (∀ s, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![(endAt L s true).1 - (endAt L s false).1,
      AffineMap.lineMap (endAt L s false).2 (endAt L s true).2 t]) ∧
    (∀ s s' v, endNode Γ s true = .inl v → endNode Γ s' false = .inl v → ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![AffineMap.lineMap ((endAt L s true).1 - (endAt L s false).1)
        ((endAt L s' true).1 - (endAt L s' false).1) t, L.normal v]) ∧
    (∀ s s', s ≠ s' → segment ℝ (endAt L s false).1 (endAt L s true).1 ∩
      segment ℝ (endAt L s' false).1 (endAt L s' true).1 ⊆
        {q | ∃ v b, q = L.corner v ∧ endNode Γ s b = .inl v ∧ endNode Γ s' (!b) = .inl v}) ∧
    (Pairwise fun c c' => Disjoint (Icc (L.lower c) (L.upper c)) (Icc (L.lower c') (L.upper c'))) ∧
    ∀ s c, segment ℝ (endAt L s false).1 (endAt L s true).1 ∩ Icc (L.lower c) (L.upper c) ⊆
      {q | ∃ top i, q = L.place ⟨.base c top, i⟩} := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    refine ⟨h1, h2, h3, fun s b p h => ?_, h6, fun s s' v h h' => ?_, fun s s' h q hq => ?_, h9,
      h10⟩
    · cases b
      · obtain ⟨hp, h⟩ := endNode_false_eq_inr.1 h
        exact h4 s _ h
      · obtain ⟨hp, h⟩ := endNode_true_eq_inr.1 h
        exact h5 s _ h
    · exact h7 s s' v (endNode_true_eq_inl.1 h) (endNode_false_eq_inl.1 h')
    · obtain ⟨v, hv, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := h8 s s' h hq
      · exact ⟨v, true, hv, endNode_true_eq_inl.2 h, endNode_false_eq_inl.2 h'⟩
      · exact ⟨v, false, hv, endNode_false_eq_inl.2 h, endNode_true_eq_inl.2 h'⟩
  · rintro ⟨h1, h2, h3, h4, h6, h7, h8, h9, h10⟩
    refine ⟨h1, h2, h3, fun s p h => ?_, fun s p h => ?_, h6, fun s s' v h h' => ?_,
      fun s s' h q hq => ?_, h9, h10⟩
    · exact h4 s false p.1 (endNode_false_eq_inr.2 ⟨p.2, h⟩)
    · exact h4 s true p.1 (endNode_true_eq_inr.2 ⟨p.2, h⟩)
    · exact h7 s s' v (endNode_true_eq_inl.2 h) (endNode_false_eq_inl.2 h')
    · obtain ⟨v, _ | _, hv, h, h'⟩ := h8 s s' h hq
      · exact ⟨v, hv, .inr ⟨endNode_false_eq_inl.1 h, endNode_true_eq_inl.1 h'⟩⟩
      · exact ⟨v, hv, .inl ⟨endNode_true_eq_inl.1 h, endNode_false_eq_inl.1 h'⟩⟩

open Classical in
/-- The segment at a place and the end of it which is there. -/
noncomputable def strandAt (p : Place Γ.row) : Fin Γ.segments × Bool :=
  if h : p.IsStart then (Γ.tail.symm (.inr ⟨p, h⟩), false) else (Γ.head.symm (.inr ⟨p, h⟩), true)

/-- Each place has one end of a segment. -/
theorem endNode_eq_inr_iff {s : Fin Γ.segments} {b : Bool} {p : Place Γ.row} :
    endNode Γ s b = .inr p ↔ strandAt p = (s, b) := by
  by_cases h : p.IsStart <;> cases b <;>
    simp [endNode_false_eq_inr, endNode_true_eq_inr, strandAt, h, Equiv.symm_apply_eq]
  exacts [eq_comm, eq_comm]

variable (L : Layout Γ)

/-- The point of a corner or a place. -/
def spot : Fin Γ.corners ⊕ Place Γ.row → ℝ × ℝ × ℝ :=
  Sum.elim L.corner L.place

/-- The framing in the form of the proof: at a coupon it points to the left of the strand. -/
def flatFrame : Fin Γ.corners ⊕ Place Γ.row → ℝ × ℝ × ℝ :=
  Sum.elim L.normal fun p =>
    if p.1.isRight then (0, if ((Γ.row p.1).get p.2).2 then -1 else 1, 0) else (1, 0, 0)

/-- The nodes of the proof at the ends of a segment. -/
theorem node_eq (k : Fin Γ.segments) (b : Bool) : (toShape Γ).node k b =
    (endNode Γ k b).elim .inl fun p => (toShape Γ).stopNode (stopEquiv Γ.row Γ.label p) := by
  cases b
  · rcases h : Γ.tail k with v | p <;> simp [Shape.node, endNode, h, tailEquiv]
  · rcases h : Γ.head k with v | p <;> simp [Shape.node, endNode, h, headEquiv]

/-- The framings of the proof at the ends of a segment. -/
theorem frame_eq (k : Fin Γ.segments) (b : Bool) :
    (toLayout L).frame k b = slabVector (flatFrame L (endNode Γ k b)) := by
  have h2 : slabVector (1, 0, 0) = !₂[0, 0, 1] := by simp [slabVector]
  have h3 (x : ℝ) : slabVector (0, x, 0) = !₂[x, 0, 0] := by simp [slabVector]
  cases b
  · rcases h : Γ.tail k with v | ⟨⟨(_ | _) | ⟨c, _ | _⟩, i⟩, hp⟩ <;>
      simp [Layout.frame, endNode, h, tailEquiv, flatFrame, stopEquiv, Layout.stopFrame, toLayout,
        h2, h3] <;> rfl
  · rcases h : Γ.head k with v | ⟨⟨(_ | _) | ⟨c, _ | _⟩, i⟩, hp⟩ <;>
      simp [Layout.frame, endNode, h, headEquiv, flatFrame, stopEquiv, Layout.stopFrame, toLayout,
        h2, h3] <;> rfl

/-- The points of the proof at the ends of a segment, if the coupons are points. -/
theorem pos_eq (hpoint : ∀ c top i, L.place ⟨.base c top, i⟩ = L.lower c)
    (hface : ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top)) (k : Fin Γ.segments) (b : Bool) :
    (toLayout L).pos ((toShape Γ).node k b) = slabPoint (spot L (endNode Γ k b)) := by
  have key (top i) : slabPoint (L.place ⟨.face top, i⟩) = !₂[(L.place ⟨.face top, i⟩).2.1,
      2 * level top - 1, (L.place ⟨.face top, i⟩).1] := by
    rw [← show (L.place ⟨.face top, i⟩).2.2 = level top from hface top i]
    ext j
    fin_cases j <;> simp [slabPoint, slabVector]
  rw [node_eq]
  rcases endNode Γ k b with v | ⟨(_ | _) | ⟨c, _ | _⟩, i⟩
  · rfl
  · refine Eq.trans ?_ (key false i).symm
    rw [show 2 * level false - 1 = -1 by simp [level]]
    rfl
  · refine Eq.trans ?_ (key true i).symm
    rw [show 2 * level true - 1 = 1 by norm_num [level]]
    rfl
  · exact congrArg slabPoint (hpoint c false i).symm
  · exact congrArg slabPoint (hpoint c true i).symm

/-- The vector of the segment at a place, pointing away from it. -/
noncomputable def along (p : Place Γ.row) : ℝ × ℝ × ℝ :=
  spot L (endNode Γ (strandAt p).1 !(strandAt p).2) - L.place p

section

variable (hpoint : ∀ c top i, L.place ⟨.base c top, i⟩ = L.lower c)
  (hface : ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top))
include hpoint hface

/-- The vector of a segment in the proof. -/
theorem dir_eq_slabVector (k : Fin Γ.segments) : (toLayout L).dir k =
    slabVector (spot L (endNode Γ k true) - spot L (endNode Γ k false)) :=
  (congrArg₂ (· - ·) (pos_eq L hpoint hface k true) (pos_eq L hpoint hface k false)).trans
    (slabPoint_sub _ _)

/-- The points of a segment in the proof. -/
theorem point_eq_slabPoint (k : Fin Γ.segments) (t : ℝ) : (toLayout L).point k t =
    slabPoint (AffineMap.lineMap (spot L (endNode Γ k false)) (spot L (endNode Γ k true)) t) := by
  refine (congrArg₂ (fun p q : Point => p + t • q) (pos_eq L hpoint hface k false)
    (dir_eq_slabVector L hpoint hface k)).trans ?_
  rw [slabPoint, slabPoint, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul]
  abel

/-- The vector at a place in the proof. -/
theorem outward_eq_slabVector (p : Place Γ.row) :
    (toLayout L).outward (stopEquiv Γ.row Γ.label p) = slabVector (along L p) := by
  have h0 : endNode Γ (strandAt p).1 (strandAt p).2 = .inr p := endNode_eq_inr_iff.2 rfl
  by_cases hp : p.IsStart
  · have ha := (stopArrives_stopEquiv Γ.label p).2 hp
    have hs : strandAt p = (Γ.tail.symm (.inr ⟨p, hp⟩), false) := dif_pos hp
    have hk : (toShape Γ).tail.symm (.inr ⟨_, ha⟩) = Γ.tail.symm (.inr ⟨p, hp⟩) :=
      (Equiv.symm_apply_eq _).2 (by simp [tailEquiv])
    rw [hs] at h0
    rw [Layout.outward, dif_neg (by rw [ha]; decide), along, hs]
    refine (congrArg _ hk).trans ((dir_eq_slabVector L hpoint hface _).trans ?_)
    rw [h0]
    rfl
  · have ha := Bool.eq_true_of_not_eq_false (mt (stopArrives_stopEquiv Γ.label p).1 hp)
    have hs : strandAt p = (Γ.head.symm (.inr ⟨p, hp⟩), true) := dif_neg hp
    have hk : (toShape Γ).head.symm (.inr ⟨_, ha⟩) = Γ.head.symm (.inr ⟨p, hp⟩) :=
      (Equiv.symm_apply_eq _).2 (by simp [headEquiv])
    rw [hs] at h0
    rw [Layout.outward, dif_pos ha, along, hs]
    refine (congrArg (fun k => -(toLayout L).dir k) hk).trans ?_
    rw [dir_eq_slabVector L hpoint hface, h0, ← map_neg, neg_sub]
    rfl

end

/-- The framing of a segment in the proof. -/
theorem frameAt_eq_slabVector (k : Fin Γ.segments) (t : ℝ) : (toLayout L).frameAt k t =
    slabVector (AffineMap.lineMap (flatFrame L (endNode Γ k false))
      (flatFrame L (endNode Γ k true)) t) := by
  refine (congrArg₂ (fun p q : Point => (1 - t) • p + t • q) (frame_eq L k false)
    (frame_eq L k true)).trans ?_
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]

/-- The vector at a place, divided by its height. -/
noncomputable def slope (p : Place Γ.row) : ℝ × ℝ × ℝ :=
  (RibbonGraphB.outward p.1.above * (along L p).2.2)⁻¹ • along L p

/-- The conditions of the proof on a ribbon graph whose coupons are points, in official
coordinates. -/
structure IsPointed : Prop where
  corner : ∀ v, (L.corner v).2.2 ∈ Ioo (0 : ℝ) 1
  coupon : ∀ c, (L.lower c).2.2 ∈ Ioo (0 : ℝ) 1
  injective : Function.Injective L.lower
  rise : ∀ p, 0 < RibbonGraphB.outward p.1.above * (along L p).2.2
  order : ∀ c top, StrictMono fun i => (slope L ⟨.base c top, i⟩).2.1
  framing : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![spot L (endNode Γ s true) - spot L (endNode Γ s false),
      AffineMap.lineMap (flatFrame L (endNode Γ s false)) (flatFrame L (endNode Γ s true)) t]
  turn : ∀ s s' v, endNode Γ s true = .inl v → endNode Γ s' false = .inl v → ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![AffineMap.lineMap (spot L (endNode Γ s true) - spot L (endNode Γ s false))
      (spot L (endNode Γ s' true) - spot L (endNode Γ s' false)) t, L.normal v]
  inter : ∀ s s', s ≠ s' → segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true)) ∩
    segment ℝ (spot L (endNode Γ s' false)) (spot L (endNode Γ s' true)) ⊆
      {q | (∃ v b, q = L.corner v ∧ endNode Γ s b = .inl v ∧ endNode Γ s' (!b) = .inl v) ∨
        ∃ c, q = L.lower c}
  inter_coupon : ∀ s c, L.lower c ∈
    segment ℝ (spot L (endNode Γ s false)) (spot L (endNode Γ s true)) →
      ∃ b top i, endNode Γ s b = .inr ⟨.base c top, i⟩

/-- The ends of a segment as values of its parametrisation. -/
theorem lineMap_end (s : Fin Γ.segments) (b : Bool) :
    AffineMap.lineMap (spot L (endNode Γ s false)) (spot L (endNode Γ s true))
      (if b then 1 else 0 : ℝ) = spot L (endNode Γ s b) := by
  cases b <;> simp

/-- A node of the proof is a corner exactly when the official one is. -/
theorem node_eq_inl_iff {k : Fin Γ.segments} {b : Bool} {v : Fin Γ.corners} :
    (toShape Γ).node k b = .inl v ↔ endNode Γ k b = .inl v := by
  rw [node_eq]
  rcases endNode Γ k b with w | ⟨(_ | _) | ⟨c, _ | _⟩, i⟩ <;>
    simp [Shape.stopNode, stopEquiv]

/-- A node of the proof is a coupon exactly when the official place is at the coupon. -/
theorem node_eq_coupon_iff {k : Fin Γ.segments} {b : Bool} {c : Fin Γ.coupons} :
    (toShape Γ).node k b = .inr (.inl c) ↔ ∃ top i, endNode Γ k b = .inr ⟨.base c top, i⟩ := by
  rw [node_eq]
  rcases endNode Γ k b with w | ⟨(_ | _) | ⟨c', _ | _⟩, i⟩ <;>
    simp [Shape.stopNode, stopEquiv]
  all_goals rintro rfl; exact ⟨i, .rfl⟩

section

variable {L} (hpoint : ∀ c top i, L.place ⟨.base c top, i⟩ = L.lower c)
  (hface : ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top))
include hpoint hface

/-- The order of the strands below a coupon. -/
theorem order_bottom_iff (c : Fin Γ.coupons) :
    (StrictMono fun i : Fin (Γ.row (.base c false)).length =>
      (toLayout L).outward (.inl ⟨c, .inl i⟩) 0 / -(toLayout L).outward (.inl ⟨c, .inl i⟩) 1) ↔
      StrictMono fun i => (slope L ⟨.base c false, i⟩).2.1 := by
  have h (i) : (slope L ⟨.base c false, i⟩).2.1 = 2 * ((toLayout L).outward (.inl ⟨c, .inl i⟩) 0 /
      -(toLayout L).outward (.inl ⟨c, .inl i⟩) 1) := by
    have h := outward_eq_slabVector L hpoint hface ⟨.base c false, i⟩
    change (toLayout L).outward (.inl ⟨c, .inl i⟩) = _ at h
    simp only [h, slabVector_apply_one, slope, Side.above, RibbonGraphB.outward, Prod.smul_snd,
      Prod.smul_fst, smul_eq_mul, Bool.false_eq_true, if_false]
    simp only [slabVector, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero]
    ring
  simp only [h]
  exact ⟨fun h i j hij => mul_lt_mul_of_pos_left (h hij) two_pos,
    fun h i j hij => lt_of_mul_lt_mul_left (h hij) zero_le_two⟩

/-- The order of the strands above a coupon. -/
theorem order_top_iff (c : Fin Γ.coupons) :
    (StrictMono fun i : Fin (Γ.row (.base c true)).length =>
      (toLayout L).outward (.inl ⟨c, .inr i⟩) 0 / (toLayout L).outward (.inl ⟨c, .inr i⟩) 1) ↔
      StrictMono fun i => (slope L ⟨.base c true, i⟩).2.1 := by
  have h (i) : (slope L ⟨.base c true, i⟩).2.1 = 2 * ((toLayout L).outward (.inl ⟨c, .inr i⟩) 0 /
      (toLayout L).outward (.inl ⟨c, .inr i⟩) 1) := by
    have h := outward_eq_slabVector L hpoint hface ⟨.base c true, i⟩
    change (toLayout L).outward (.inl ⟨c, .inr i⟩) = _ at h
    simp only [h, slabVector_apply_one, slope, Side.above, RibbonGraphB.outward, Prod.smul_snd,
      Prod.smul_fst, smul_eq_mul, if_true]
    simp only [slabVector, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Matrix.cons_val_zero]
    ring
  simp only [h]
  exact ⟨fun h i j hij => mul_lt_mul_of_pos_left (h hij) two_pos,
    fun h i j hij => lt_of_mul_lt_mul_left (h hij) zero_le_two⟩

/-- The conditions of the proof in official coordinates. -/
theorem isPointed_of_isAdmissible (hA : (toLayout L).IsAdmissible) : IsPointed L where
  corner v := by
    have := hA.vertex_mem v
    change slabPoint (L.corner v) 1 ∈ Ioo (-1 : ℝ) 1 at this
    rw [slabPoint_apply_one] at this
    constructor <;> linarith [this.1, this.2]
  coupon c := by
    have := hA.coupon_mem c
    change slabPoint (L.lower c) 1 ∈ Ioo (-1 : ℝ) 1 at this
    rw [slabPoint_apply_one] at this
    constructor <;> linarith [this.1, this.2]
  injective c c' h := by
    have := @hA.pos_injective (.inr (.inl c)) (.inr (.inl c')) (congrArg slabPoint h)
    simpa using this
  rise p := by
    have h := outward_eq_slabVector L hpoint hface p
    have h1 : (toLayout L).outward (stopEquiv Γ.row Γ.label p) 1 = 2 * (along L p).2.2 := by
      rw [h, slabVector_apply_one]
    obtain ⟨(_ | _) | ⟨c, _ | _⟩, i⟩ := p
    · have := h1 ▸ hA.outward_start i
      simpa [Side.above, RibbonGraphB.outward] using this
    · have := h1 ▸ hA.outward_finish i
      simp only [Side.above, RibbonGraphB.outward, Bool.not_true, Bool.false_eq_true, if_false]
      linarith
    · have := h1 ▸ hA.outward_bottom c i
      simp only [Side.above, RibbonGraphB.outward, Bool.false_eq_true, if_false]
      linarith
    · have := h1 ▸ hA.outward_top c i
      simpa [Side.above, RibbonGraphB.outward] using this
  order c top := by
    cases top
    · exact (order_bottom_iff hpoint hface c).1 (hA.order_bottom c)
    · exact (order_top_iff hpoint hface c).1 (hA.order_top c)
  framing s t ht := by
    have := hA.independent s t ht
    rwa [dir_eq_slabVector L hpoint hface, frameAt_eq_slabVector, linearIndependent_slabVector]
      at this
  turn s s' v hs hs' t ht := by
    have := hA.independent_turn v t ht
    rw [Shape.node_eq_inl_iff.1 (node_eq_inl_iff.2 hs),
      Shape.node_eq_inl_iff.1 (node_eq_inl_iff.2 hs'), dir_eq_slabVector L hpoint hface,
      dir_eq_slabVector L hpoint hface, ← map_smul, ← map_smul, ← map_add,
      ← AffineMap.lineMap_apply_module] at this
    exact (linearIndependent_slabVector _ _).1 this
  inter s s' hs := by
    rintro q ⟨hq, hq'⟩
    rw [segment_eq_image_lineMap] at hq hq'
    obtain ⟨t, ht, rfl⟩ := hq
    obtain ⟨t', ht', e⟩ := hq'
    obtain ⟨h, -⟩ | ⟨b, b', rfl, rfl, hn⟩ := hA.embedded s s' t ht t' ht' (by
      rw [point_eq_slabPoint L hpoint hface, point_eq_slabPoint L hpoint hface, e])
    · exact absurd h hs
    rw [lineMap_end]
    rcases hv : endNode Γ s b with v | ⟨top | ⟨c, top⟩, i⟩
    · have h' := hn.symm.trans (node_eq_inl_iff.2 hv)
      obtain rfl : b' = !b := Bool.eq_not.2 fun hb => hs
        ((Shape.node_eq_inl_iff.1 (node_eq_inl_iff.2 hv)).symm.trans
          (Shape.node_eq_inl_iff.1 (hb ▸ h')))
      exact .inl ⟨v, b, rfl, hv, node_eq_inl_iff.1 h'⟩
    · obtain ⟨j, hj⟩ : ∃ j, (toShape Γ).node s b = .inr (.inr j) := by
        rw [node_eq, hv]
        cases top
        exacts [⟨.inl i, rfl⟩, ⟨.inr i, rfl⟩]
      exact absurd (Shape.node_eq_end hj (hn.symm.trans hj)).1 hs
    · exact .inr ⟨c, hpoint c top i⟩
  inter_coupon s c h := by
    rw [segment_eq_image_lineMap] at h
    obtain ⟨t, ht, e⟩ := h
    have key (b) (h : spot L (endNode Γ s b) = L.lower c) :
        ∃ b top i, endNode Γ s b = .inr ⟨.base c top, i⟩ := by
      refine ⟨b, node_eq_coupon_iff.1 (hA.pos_injective ?_)⟩
      rw [pos_eq L hpoint hface, h]
      rfl
    rcases ht.1.eq_or_lt with rfl | h0
    · exact key false (by simpa using e)
    rcases ht.2.eq_or_lt with rfl | h1
    · exact key true (by simpa using e)
    refine absurd ?_ (hA.ne_coupon s c t ⟨h0, h1⟩)
    rw [point_eq_slabPoint L hpoint hface, e]
    rfl

omit hface in
/-- The official conditions on the places at the faces complete those of the proof. -/
theorem isAdmissible_of_isPointed (hplace : ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top) ∧
    ∀ j, i < j → (L.place ⟨.face top, i⟩).2.1 < (L.place ⟨.face top, j⟩).2.1)
    (E : IsPointed L) : (toLayout L).IsAdmissible := by
  have hface top i := (hplace top i).1
  have hinj (top) : Function.Injective fun i => (L.place ⟨.face top, i⟩).2.1 :=
    StrictMono.injective fun i j hij => (hplace top i).2 j hij
  have hline (k) : Function.Injective (AffineMap.lineMap (k := ℝ) (spot L (endNode Γ k false))
      (spot L (endNode Γ k true))) := AffineMap.lineMap_injective ℝ fun hk =>
    (E.framing k 0 ⟨le_rfl, zero_le_one⟩).ne_zero 0 (sub_eq_zero.2 hk.symm)
  have hend {k b} {t : ℝ} (h : AffineMap.lineMap (spot L (endNode Γ k false))
      (spot L (endNode Γ k true)) t = spot L (endNode Γ k b)) : t = if b then 1 else 0 :=
    hline k (h.trans (lineMap_end L k b).symm)
  have hspot {k b c top i} (h : endNode Γ k b = .inr ⟨.base c top, i⟩) :
      spot L (endNode Γ k b) = L.lower c := h ▸ hpoint c top i
  have hout (p) : (toLayout L).outward (stopEquiv Γ.row Γ.label p) 1 = 2 * (along L p).2.2 := by
    rw [outward_eq_slabVector L hpoint hface p, slabVector_apply_one]
  refine ⟨fun k t ht => ?_, fun v α hα => ?_, fun k k' t ht t' ht' e => ?_, ?_,
    fun k c t ht e => ?_, ?_, ?_, fun v => ?_, fun c => ?_, fun c i => ?_, fun c j => ?_,
    fun i => ?_, fun j => ?_, fun c => ?_, fun c => ?_⟩
  · rw [dir_eq_slabVector L hpoint hface, frameAt_eq_slabVector, linearIndependent_slabVector]
    exact E.framing k t ht
  · have := E.turn ((toShape Γ).segmentAt v true) ((toShape Γ).segmentAt v false) v
      (node_eq_inl_iff.1 (Shape.node_segmentAt v true))
      (node_eq_inl_iff.1 (Shape.node_segmentAt v false)) α hα
    rw [← linearIndependent_slabVector, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul,
      ← dir_eq_slabVector L hpoint hface, ← dir_eq_slabVector L hpoint hface] at this
    exact this
  · rw [point_eq_slabPoint L hpoint hface, point_eq_slabPoint L hpoint hface] at e
    have e := slabPoint_injective e
    by_cases hk : k = k'
    · subst hk
      exact .inl ⟨rfl, hline k e⟩
    right
    have hq := E.inter k k' hk ⟨(segment_eq_image_lineMap ℝ _ _).ge ⟨t, ht, rfl⟩,
      (segment_eq_image_lineMap ℝ _ _).ge ⟨t', ht', e.symm⟩⟩
    obtain ⟨v, b, hq, h, h'⟩ | ⟨c, hq⟩ := hq
    · refine ⟨b, !b, hend (hq.trans ?_), hend ((e.symm.trans hq).trans ?_),
        (node_eq_inl_iff.2 h).trans (node_eq_inl_iff.2 h').symm⟩
      · rw [h]; rfl
      · rw [h']; rfl
    · obtain ⟨b, top, i, h⟩ := E.inter_coupon k c
        (hq ▸ (segment_eq_image_lineMap ℝ _ _).ge ⟨t, ht, rfl⟩)
      obtain ⟨b', top', i', h'⟩ := E.inter_coupon k' c
        (hq ▸ (segment_eq_image_lineMap ℝ _ _).ge ⟨t', ht', e.symm⟩)
      exact ⟨b, b', hend (hq.trans (hspot h).symm), hend ((e.symm.trans hq).trans (hspot h').symm),
        (node_eq_coupon_iff.2 ⟨top, i, h⟩).trans (node_eq_coupon_iff.2 ⟨top', i', h'⟩).symm⟩
  · have hne {k b b'} (h : b ≠ b') : spot L (endNode Γ k b) ≠ spot L (endNode Γ k b') := fun e => by
      have := hend ((lineMap_end L k b).trans e)
      cases b <;> cases b' <;> simp at this h
    have hmem (k b) : spot L (endNode Γ k b) ∈
        segment ℝ (spot L (endNode Γ k false)) (spot L (endNode Γ k true)) := by
      cases b
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    have hcoupon {v c} (h : L.corner v = L.lower c) : False := by
      obtain ⟨k, hk⟩ := Γ.head.surjective (.inl v)
      have hk := endNode_true_eq_inl.2 hk
      have e : spot L (endNode Γ k true) = L.corner v := by rw [hk]; rfl
      obtain ⟨b, top, i, hb⟩ := E.inter_coupon k c (h ▸ e ▸ hmem k true)
      refine hne (k := k) (b := true) (b' := b) (fun hbt => ?_) (e.trans (h.trans (hspot hb).symm))
      rw [← hbt, hk] at hb
      cases hb
    have hcorner {v w} (h : L.corner v = L.corner w) : v = w := by
      obtain ⟨k, hk⟩ := Γ.head.surjective (.inl v)
      obtain ⟨k', hk'⟩ := Γ.tail.surjective (.inl w)
      have hk := endNode_true_eq_inl.2 hk
      have hk' := endNode_false_eq_inl.2 hk'
      have e : spot L (endNode Γ k true) = L.corner v := by rw [hk]; rfl
      have e' : spot L (endNode Γ k' false) = L.corner w := by rw [hk']; rfl
      by_cases hkk : k = k'
      · subst hkk
        exact absurd (e.trans (h.trans e'.symm)) (hne (by decide))
      obtain ⟨u, b, hu, h1, h2⟩ | ⟨c, hc⟩ := E.inter k k' hkk
        (show L.corner v ∈ _ from ⟨e ▸ hmem k true, h ▸ e' ▸ hmem k' false⟩)
      · cases b
        · refine absurd ?_ (hne (k := k) (b := true) (b' := false) (by decide))
          rw [e, hu, h1]
          rfl
        · exact (Sum.inl.inj (hk.symm.trans h1)).trans (Sum.inl.inj (hk'.symm.trans h2)).symm
      · exact (hcoupon hc).elim
    have hv (v) : slabPoint (L.corner v) 1 ∈ Ioo (-1 : ℝ) 1 := by
      have := E.corner v
      rw [slabPoint_apply_one]
      constructor <;> linarith [this.1, this.2]
    have hc (c) : slabPoint (L.lower c) 1 ∈ Ioo (-1 : ℝ) 1 := by
      have := E.coupon c
      rw [slabPoint_apply_one]
      constructor <;> linarith [this.1, this.2]
    have hbot i : (toLayout L).pos (.inr (.inr (.inl i))) 1 = -1 := rfl
    have htop i : (toLayout L).pos (.inr (.inr (.inr i))) 1 = 1 := rfl
    rintro (v | c | i | i) (w | c' | j | j) e
    · exact congrArg _ (hcorner (slabPoint_injective e))
    · exact (hcoupon (slabPoint_injective e)).elim
    · exact absurd ((congrArg (fun q : Point => q 1) e).trans (hbot j)) (hv v).1.ne'
    · exact absurd ((congrArg (fun q : Point => q 1) e).trans (htop j)) (hv v).2.ne
    · exact (hcoupon (slabPoint_injective e.symm)).elim
    · exact congrArg _ (congrArg _ (E.injective (slabPoint_injective e)))
    · exact absurd ((congrArg (fun q : Point => q 1) e).trans (hbot j)) (hc c).1.ne'
    · exact absurd ((congrArg (fun q : Point => q 1) e).trans (htop j)) (hc c).2.ne
    · exact absurd ((congrArg (fun q : Point => q 1) e).symm.trans (hbot i)) (hv w).1.ne'
    · exact absurd ((congrArg (fun q : Point => q 1) e).symm.trans (hbot i)) (hc c').1.ne'
    · exact congrArg _ (congrArg _ (congrArg _ (hinj false (congrArg (fun q : Point => q 0) e))))
    · have := (hbot i).symm.trans ((congrArg (fun q : Point => q 1) e).trans (htop j))
      norm_num at this
    · exact absurd ((congrArg (fun q : Point => q 1) e).symm.trans (htop i)) (hv w).2.ne
    · exact absurd ((congrArg (fun q : Point => q 1) e).symm.trans (htop i)) (hc c').2.ne
    · have := (htop i).symm.trans ((congrArg (fun q : Point => q 1) e).trans (hbot j))
      norm_num at this
    · exact congrArg _ (congrArg _ (congrArg _ (hinj true (congrArg (fun q : Point => q 0) e))))
  · rw [point_eq_slabPoint L hpoint hface] at e
    have e : _ = L.lower c := slabPoint_injective e
    obtain ⟨b, top, i, h⟩ := E.inter_coupon k c
      (e ▸ (segment_eq_image_lineMap ℝ _ _).ge ⟨t, Ioo_subset_Icc_self ht, rfl⟩)
    obtain rfl := hend (e.trans (hspot h).symm)
    cases b <;> simp at ht
  · refine ⟨fun i j e => ?_, fun i => by simp [toLayout]⟩
    have := congrArg Prod.fst e
    exact hinj false this
  · refine ⟨fun i j e => ?_, fun i => by simp [toLayout]⟩
    have := congrArg Prod.fst e
    exact hinj true this
  · have := E.corner v
    change slabPoint (L.corner v) 1 ∈ Ioo (-1 : ℝ) 1
    rw [slabPoint_apply_one]
    constructor <;> linarith [this.1, this.2]
  · have := E.coupon c
    change slabPoint (L.lower c) 1 ∈ Ioo (-1 : ℝ) 1
    rw [slabPoint_apply_one]
    constructor <;> linarith [this.1, this.2]
  · have := E.rise ⟨.base c false, i⟩
    simp only [Side.above, RibbonGraphB.outward, Bool.false_eq_true, if_false] at this
    refine (hout ⟨.base c false, i⟩).trans_lt ?_
    linarith
  · have := E.rise ⟨.base c true, j⟩
    simp only [Side.above, RibbonGraphB.outward, if_true] at this
    refine lt_of_lt_of_eq ?_ (hout ⟨.base c true, j⟩).symm
    linarith
  · have := E.rise ⟨.face false, i⟩
    simp only [Side.above, RibbonGraphB.outward, Bool.not_false, if_true] at this
    refine lt_of_lt_of_eq ?_ (hout ⟨.face false, i⟩).symm
    linarith
  · have := E.rise ⟨.face true, j⟩
    simp only [Side.above, RibbonGraphB.outward, Bool.not_true, Bool.false_eq_true, if_false]
      at this
    refine (hout ⟨.face true, j⟩).trans_lt ?_
    linarith
  · exact (order_bottom_iff hpoint hface c).2 (E.order c false)
  · exact (order_top_iff hpoint hface c).2 (E.order c true)

end

end Published2.Links.PolygonalRibbonGraph
