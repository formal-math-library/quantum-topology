import Canon.Lemmas.Links2.Proofs.PolygonalRibbonGraph.Coupons

/-!
# Embedded ribbon graphs with strands inside the coupons

The coupons are points in the proof that a ribbon graph has one value in every ribbon category. An
official embedded ribbon graph takes this form when its strands are continued in straight lines to
the centres of the coupons. On the way there the framing turns by a quarter, from the viewer to the
left of the strand.

## Main definitions

* `Published2.Links.PolygonalRibbonGraph.core`: the layout whose strands run to the centres of the
  coupons.

## Main results

* `Published2.Links.PolygonalRibbonGraph.isAdmissible_core`: it is a ribbon graph of the proof.
* `Published2.Links.PolygonalRibbonGraph.eventually_isEmbedded_core`: with small coupons in the
  place of the centres it is an official embedded ribbon graph again.
-/

open CategoryTheory RibbonGraphB Set Filter Canon Canon.Skein.RibbonLevel
  Published2.PolygonalRibbonGraph
open scoped Topology

universe v u

namespace Published2.Links.PolygonalRibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Γ : PolygonalRibbonGraph C} (L : Layout Γ)

/-- The places at the faces, and the centres of the coupons instead of the places there. -/
noncomputable def corePlace : Place Γ.row → ℝ × ℝ × ℝ
  | ⟨.face top, i⟩ => L.place ⟨.face top, i⟩
  | ⟨.base c _, _⟩ => midpoint ℝ (L.lower c) (L.upper c)

/-- The points of the corners and places when the strands run to the centres of the coupons. -/
noncomputable def coreSpot : LegCorner Γ ⊕ Place Γ.row → ℝ × ℝ × ℝ
  | .inl (.inl v) => L.corner v
  | .inl (.inr (p, true)) => L.place p.1
  | .inl (.inr (p, false)) => midpoint ℝ (corePlace L p.1) (L.place p.1)
  | .inr p => corePlace L p

/-- The ribbon graph whose strands run to the centres of the coupons. -/
noncomputable def core : Layout (withLegs Γ) where
  corner v := coreSpot L (.inl (cornerIndex.symm v))
  normal v := (cornerIndex.symm v).elim L.normal fun _ => (1, 0, 0)
  place p := corePlace L p
  lower c := midpoint ℝ (L.lower c) (L.upper c)
  upper c := midpoint ℝ (L.lower c) (L.upper c)

/-- The ends of the segments. -/
theorem spot_core (s : LegSegment Γ) (b : Bool) :
    spot (core L) (endNode (withLegs Γ) (segmentIndex s) b) = coreSpot L (legNode Γ s b) := by
  rw [endNode_withLegs]
  rcases legNode Γ s b with v | p
  · simp [spot, core]
  · rfl

/-- The old segments stay where they are. -/
theorem coreSpot_old (s : Fin Γ.segments) (b : Bool) :
    coreSpot L (legNode Γ (.inl s) b) = (endAt L s b).1 := by
  rw [endAt_eq]
  rcases h : endNode Γ s b with v | ⟨top | ⟨c, top⟩, i⟩ <;> simp [legNode, h, coreSpot, corePlace]

/-- The framing of the old segments stays the same. -/
theorem flatFrame_core_old (s : Fin Γ.segments) (b : Bool) :
    flatFrame (core L) (endNode (withLegs Γ) (segmentIndex (.inl s)) b) = (endAt L s b).2 := by
  rw [endAt_eq, endNode_withLegs]
  rcases h : endNode Γ s b with v | ⟨top | ⟨c, top⟩, i⟩ <;> simp [legNode, h, flatFrame, core]

/-- The directions of the new segments, away from the coupon. -/
theorem dir_core_new (p : Port Γ.row) (i : Bool) :
    coreSpot L (legNode Γ (.inr (p, i)) !(strandAt p.1).2) -
      coreSpot L (legNode Γ (.inr (p, i)) (strandAt p.1).2) =
        (2⁻¹ : ℝ) • (L.place p.1 - corePlace L p.1) := by
  rw [legNode_near, legNode_far]
  cases i
  · simp only [coreSpot, Bool.false_eq_true, if_false, midpoint_eq_smul_add, invOf_eq_inv]
    module
  · simp only [coreSpot, if_true, midpoint_eq_smul_add, invOf_eq_inv]
    module

/-- The points of a new segment, from its end towards the coupon. -/
theorem mem_core_new {p : Port Γ.row} {i : Bool} {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (coreSpot L (legNode Γ (.inr (p, i)) false))
      (coreSpot L (legNode Γ (.inr (p, i)) true))) :
    ∃ t ∈ Icc (0 : ℝ) 1, (if i then 2⁻¹ ≤ t else t ≤ 2⁻¹) ∧
      q = AffineMap.lineMap (corePlace L p.1) (L.place p.1) t := by
  rw [segment_end (fun b => coreSpot L (legNode Γ (.inr (p, i)) b)) (strandAt p.1).2,
    legNode_near, legNode_far, segment_eq_image_lineMap] at hq
  obtain ⟨t, ht, rfl⟩ := hq
  cases i
  · refine ⟨2⁻¹ * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
    · simp only [Bool.false_eq_true, if_false]
      linarith [ht.2]
    · simp only [coreSpot, Bool.false_eq_true, if_false, midpoint_eq_smul_add, invOf_eq_inv,
        AffineMap.lineMap_apply_module]
      module
  · refine ⟨2⁻¹ + 2⁻¹ * t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
    · simp only [if_true]
      linarith [ht.1]
    · simp only [coreSpot, if_true, midpoint_eq_smul_add, invOf_eq_inv,
        AffineMap.lineMap_apply_module]
      module

/-- The height of a midpoint. -/
theorem midpoint_snd_snd (a b : ℝ × ℝ × ℝ) : (midpoint ℝ a b).2.2 = (a.2.2 + b.2.2) / 2 := by
  rw [midpoint_eq_smul_add, invOf_eq_inv]
  simp
  ring

/-- Boxes are convex. -/
theorem convex_box (a b : ℝ × ℝ × ℝ) : Convex ℝ (Icc a b) := by
  rw [Icc_prod_eq, Icc_prod_eq]
  exact (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

section

variable {L} (D : L.IsEmbedded)
include D

/-- The places at a coupon lie above or below its centre, at half its height. -/
theorem height_port (c : Fin Γ.coupons) (top : Bool) (i : Fin (Γ.row (.base c top)).length) :
    (L.place ⟨.base c top, i⟩ - corePlace L ⟨.base c top, i⟩).2.2 =
      sense (Γ := Γ) ⟨.base c top, i⟩ * (((L.upper c).2.2 - (L.lower c).2.2) / 2) := by
  have h := (D.place (.base c top) i).1.2.2
  rw [Prod.snd_sub, Prod.snd_sub, h, corePlace, midpoint_snd_snd]
  cases top <;> simp [sense, Side.above, RibbonGraphB.outward] <;> ring

/-- The centre of a coupon. -/
theorem midpoint_mem_coupon (c : Fin Γ.coupons) :
    midpoint ℝ (L.lower c) (L.upper c) ∈ Icc (L.lower c) (L.upper c) := by
  obtain ⟨h1, h2, -, h3, -⟩ := D.coupon c
  have h : L.lower c ≤ L.upper c := ⟨h1.le, h2.le, h3.le⟩
  exact (convex_box _ _).segment_subset (left_mem_Icc.2 h) (right_mem_Icc.2 h)
    (midpoint_mem_segment _ _)

/-- The segments from the centre of a coupon to the places lie on the coupon. -/
theorem lineMap_mem_coupon (c : Fin Γ.coupons) (top : Bool) (i : Fin (Γ.row (.base c top)).length)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (corePlace L ⟨.base c top, i⟩) (L.place ⟨.base c top, i⟩) t ∈
      Icc (L.lower c) (L.upper c) := by
  obtain ⟨h1, -, -, h3, -⟩ := D.coupon c
  refine (convex_box _ _).segment_subset (midpoint_mem_coupon D c) ?_
    ((segment_eq_image_lineMap ℝ _ _).ge ⟨t, ht, rfl⟩)
  obtain ⟨h5, h6, h7⟩ := (D.place (.base c top) i).1
  refine ⟨⟨h5.ge, h6.1.le, ?_⟩, (h5.trans h1).le, h6.2.le, ?_⟩ <;>
    cases top <;> simp only [h7, Bool.false_eq_true, if_false, if_true, le_refl, h3.le]

/-- Only the strand at a place passes through it. -/
theorem exists_end_of_mem {s : Fin Γ.segments} {p : Place Γ.row}
    (h : L.place p ∈ segment ℝ (endAt L s false).1 (endAt L s true).1) :
    ∃ b, endNode Γ s b = .inr p := by
  obtain ⟨-, -, -, -, hf, -, hi, -⟩ := (isEmbedded_iff_endNode _).1 D
  have h1 : endNode Γ (strandAt p).1 (strandAt p).2 = .inr p := endNode_eq_inr_iff.2 rfl
  by_cases hs : s = (strandAt p).1
  · exact ⟨_, hs ▸ h1⟩
  have h2 : (endAt L (strandAt p).1 (strandAt p).2).1 = L.place p := by
    rw [endAt_eq, h1]
    rfl
  have h3 : L.place p ∈
      segment ℝ (endAt L (strandAt p).1 false).1 (endAt L (strandAt p).1 true).1 := by
    rw [segment_end (fun b => (endAt L (strandAt p).1 b).1) (strandAt p).2, ← h2]
    exact left_mem_segment ℝ _ _
  obtain ⟨v, b, hv, -, h4⟩ := hi _ _ hs ⟨h, h3⟩
  have h5 : (endAt L (strandAt p).1 !b).1 = L.place p := by
    rw [endAt_eq, h4, hv]
    rfl
  have h6 : (!b) = !(strandAt p).2 := Bool.eq_not.2 fun hb => by
    rw [hb, h1] at h4
    cases h4
  have h7 := (hf (strandAt p).1 0 ⟨le_rfl, zero_le_one⟩).ne_zero 0
  refine absurd ?_ h7
  rw [h6] at h5
  cases hb : (strandAt p).2 <;> rw [hb] at h2 h5
  · exact sub_eq_zero.2 (h5.trans h2.symm)
  · exact sub_eq_zero.2 (h2.trans h5.symm)

end

/-- A new segment leads away from the centre of a coupon. -/
theorem along_core_port (p : Port Γ.row) :
    along (core L) p.1 = (2⁻¹ : ℝ) • (L.place p.1 - corePlace L p.1) := by
  have h1 := legNode_near p false
  have h2 : strandAt (Γ := withLegs Γ) p.1 = (segmentIndex (.inr (p, false)), (strandAt p.1).2) :=
    endNode_eq_inr_iff.1 (by rw [endNode_withLegs, h1]; rfl)
  rw [← dir_core_new L p false, along, h2, spot_core, h1]
  rfl

/-- At the faces the strands are vertical. -/
theorem along_core_face (D : L.IsEmbedded) (top : Bool) (i : Fin (Γ.row (.face top)).length) :
    ∃ k > 0, along (core L) ⟨.face top, i⟩ = (0, 0, sense (Γ := Γ) ⟨.face top, i⟩ * k) := by
  obtain ⟨-, -, -, hv, -⟩ := (isEmbedded_iff_endNode _).1 D
  have h1 : endNode Γ (strandAt ⟨.face top, i⟩).1 (strandAt ⟨.face top, i⟩).2 =
    .inr ⟨.face top, i⟩ := endNode_eq_inr_iff.2 rfl
  obtain ⟨k, hk, e⟩ := hv _ _ _ h1
  have h2 : strandAt (Γ := withLegs Γ) ⟨.face top, i⟩ =
      (segmentIndex (.inl (strandAt (Γ := Γ) ⟨.face top, i⟩).1),
        (strandAt (Γ := Γ) ⟨.face top, i⟩).2) :=
    endNode_eq_inr_iff.1 (by rw [endNode_withLegs, legNode, h1]; simp)
  refine ⟨k, hk, ?_⟩
  rw [along, h2, spot_core, coreSpot_old, e]
  exact add_sub_cancel_left _ _

section

variable {L} (D : L.IsEmbedded)
include D

/-- The height of a new segment. -/
theorem rise_core_base (c : Fin Γ.coupons) (top : Bool) (i : Fin (Γ.row (.base c top)).length) :
    sense (Γ := Γ) ⟨.base c top, i⟩ * (along (core L) ⟨.base c top, i⟩).2.2 =
      ((L.upper c).2.2 - (L.lower c).2.2) / 4 := by
  rw [along_core_port L ⟨⟨.base c top, i⟩, rfl⟩, Prod.smul_snd, Prod.smul_snd, height_port D,
    smul_eq_mul]
  linear_combination ((L.upper c).2.2 - (L.lower c).2.2) / 4 *
    sense_mul_self (Γ := Γ) ⟨.base c top, i⟩

/-- The strands leave the centres of the coupons and the faces upwards or downwards. -/
theorem rise_core (p : Place Γ.row) : 0 < sense p * (along (core L) p).2.2 := by
  obtain ⟨top | ⟨c, top⟩, i⟩ := p
  · obtain ⟨k, hk, e⟩ := along_core_face L D top i
    rw [e, ← mul_assoc, sense_mul_self, one_mul]
    exact hk
  · obtain ⟨-, -, -, h, -⟩ := D.coupon c
    rw [rise_core_base D]
    linarith

/-- The strands leave the centres of the coupons from left to right. -/
theorem order_core (c : Fin Γ.coupons) (top : Bool) :
    StrictMono fun i : Fin (Γ.row (.base c top)).length =>
      (slope (core L) ⟨.base c top, i⟩).2.1 := by
  obtain ⟨-, -, -, h, -⟩ := D.coupon c
  intro i j hij
  have h1 (i : Fin (Γ.row (.base c top)).length) : (slope (core L) ⟨.base c top, i⟩).2.1 =
      (((L.upper c).2.2 - (L.lower c).2.2) / 4)⁻¹ *
        (2⁻¹ * ((L.place ⟨.base c top, i⟩).2.1 - (midpoint ℝ (L.lower c) (L.upper c)).2.1)) := by
    rw [← rise_core_base D c top i]
    exact congrArg (fun q : ℝ × ℝ × ℝ => _ * q.2.1) (along_core_port L ⟨⟨.base c top, i⟩, rfl⟩)
  have h2 := (D.place (.base c top) i).2 j hij
  simp only [h1]
  gcongr

/-- The framing is not tangent to the segments. -/
theorem framing_core (s : LegSegment Γ) : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![coreSpot L (legNode Γ s true) - coreSpot L (legNode Γ s false),
      AffineMap.lineMap (flatFrame (core L) (endNode (withLegs Γ) (segmentIndex s) false))
        (flatFrame (core L) (endNode (withLegs Γ) (segmentIndex s) true)) t] := by
  obtain ⟨-, -, -, -, hf, -⟩ := (isEmbedded_iff_endNode _).1 D
  obtain s | ⟨p, i⟩ := s
  · rw [coreSpot_old, coreSpot_old, flatFrame_core_old, flatFrame_core_old]
    exact hf s
  · refine linearIndependent_end (fun b => (coreSpot L (legNode Γ (.inr (p, i)) b),
      flatFrame (core L) (endNode (withLegs Γ) (segmentIndex (.inr (p, i))) b)))
      (strandAt p.1).2 fun t _ => ?_
    dsimp only
    rw [dir_core_new, ← along_core_port, endNode_withLegs, endNode_withLegs, legNode_near,
      legNode_far]
    have h0 := right_ne_zero_of_mul (rise_core D p.1).ne'
    have h1 : flatFrame (core L) (Sum.map cornerIndex id (.inl (.inr (p, i)))) = (1, 0, 0) := by
      simp [flatFrame, core]
    rw [h1]
    cases i
    · have h2 : flatFrame (core L) (Sum.map cornerIndex id (.inr p.1)) =
          (0, if ((Γ.row p.1.1).get p.1.2).2 then -1 else 1, 0) := by
        simp [flatFrame, p.2]
      simp only [Bool.false_eq_true, if_false, h2]
      refine linearIndependent_of_height h0 (by simp [AffineMap.lineMap_apply_module]) fun h => ?_
      rw [AffineMap.lineMap_apply_module] at h
      have h3 : (1 - t) * 0 + t * 1 = 0 := congrArg (fun q : ℝ × ℝ × ℝ => q.1) h
      have h4 : (1 - t) * (if ((Γ.row p.1.1).get p.1.2).2 then -1 else 1) + t * 0 = 0 :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
      split_ifs at h4 <;> linarith
    · have h2 : flatFrame (core L) (Sum.map cornerIndex id (.inl (.inr (p, false)))) =
          (1, 0, 0) := by
        simp [flatFrame, core]
      simp only [if_true, h2]
      refine linearIndependent_of_height h0 (by simp) ?_
      rw [show AffineMap.lineMap ((1, 0, 0) : ℝ × ℝ × ℝ) (1, 0, 0) t = (1, 0, 0) from
        AffineMap.lineMap_same_apply _ _]
      simp

/-- The segments at a new corner both go up or both go down. -/
theorem dir_core_corner {s : LegSegment Γ} {b i : Bool} {p : Port Γ.row}
    (hs : legNode Γ s b = .inl (.inr (p, i))) :
    0 < sense p.1 * (coreSpot L (legNode Γ s !(strandAt p.1).2) -
      coreSpot L (legNode Γ s (strandAt p.1).2)).2.2 := by
  have hnew (i) := dir_core_new L p i ▸ (along_core_port L p ▸ rise_core D p.1)
  rw [eq_of_legNode hs]
  split_ifs
  · obtain ⟨-, -, -, hv, -⟩ := (isEmbedded_iff_endNode _).1 D
    have h1 : endNode Γ (strandAt p.1).1 (strandAt p.1).2 = .inr p.1 := endNode_eq_inr_iff.2 rfl
    obtain ⟨k, hk, e⟩ := hv _ _ _ h1
    have h2 : (endAt L (strandAt p.1).1 (strandAt p.1).2).1 = L.place p.1 := by
      rw [endAt_eq, h1]
      rfl
    rw [coreSpot_old, coreSpot_old, e, h2, add_sub_cancel_left]
    change 0 < sense p.1 * (sense p.1 * k)
    rw [← mul_assoc, sense_mul_self, one_mul]
    exact hk
  · exact hnew true
  · exact hnew i

/-- The framing is not tangent where strands turn at a corner. -/
theorem turn_core {s s' : LegSegment Γ} {v : LegCorner Γ} (hs : legNode Γ s true = .inl v)
    (hs' : legNode Γ s' false = .inl v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : LinearIndependent ℝ
      ![AffineMap.lineMap (coreSpot L (legNode Γ s true) - coreSpot L (legNode Γ s false))
        (coreSpot L (legNode Γ s' true) - coreSpot L (legNode Γ s' false)) t,
        v.elim L.normal fun _ => (1, 0, 0)] := by
  obtain v | ⟨p, i⟩ := v
  · obtain ⟨-, -, -, -, -, h, -⟩ := (isEmbedded_iff_endNode _).1 D
    obtain ⟨s, rfl, h1⟩ := exists_of_legNode_eq Γ hs
    obtain ⟨s', rfl, h2⟩ := exists_of_legNode_eq Γ hs'
    simp only [coreSpot_old]
    exact h s s' v h1 h2 t ht
  · have h1 := dir_core_corner D hs
    have h2 := dir_core_corner D hs'
    have key {x y : ℝ × ℝ × ℝ} {a : ℝ} (hx : 0 < a * x.2.2) (hy : 0 < a * y.2.2) :
        LinearIndependent ℝ ![AffineMap.lineMap x y t, (1, 0, 0)] := by
      refine linearIndependent_of_height (fun h => ?_) rfl (by simp)
      rw [AffineMap.lineMap_apply_module] at h
      have h : (1 - t) * x.2.2 + t * y.2.2 = 0 := h
      have h3 : (1 - t) * (a * x.2.2) + t * (a * y.2.2) = 0 := by linear_combination a * h
      rcases ht.1.eq_or_lt with rfl | h0
      · linarith
      · have := mul_pos h0 hy
        have := mul_nonneg (sub_nonneg.2 ht.2) hx.le
        linarith
    cases hb : (strandAt p.1).2 <;> rw [hb] at h1 h2
    · exact key h1 h2
    · have h3 (x y : ℝ × ℝ × ℝ) : sense p.1 * (x - y).2.2 = -sense p.1 * (y - x).2.2 := by
        simp only [Prod.snd_sub]
        ring
      exact key (h3 _ _ ▸ h1) (h3 _ _ ▸ h2)

/-- New segments at different places have only the centre of a coupon in common. -/
theorem eq_of_lineMap_eq {p p' : Port Γ.row} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : AffineMap.lineMap (corePlace L p.1) (L.place p.1) t =
      AffineMap.lineMap (corePlace L p'.1) (L.place p'.1) t') : t = t' ∧ (t = 0 ∨ p = p') := by
  obtain ⟨⟨_ | ⟨c, top⟩, i⟩, hi⟩ := p
  · cases hi
  obtain ⟨⟨_ | ⟨c', top'⟩, i'⟩, hi'⟩ := p'
  · cases hi'
  obtain rfl : c = c' := by
    by_contra hc
    exact disjoint_left.1 (D.disjoint hc) (lineMap_mem_coupon D c top i ht)
      (h ▸ lineMap_mem_coupon D c' top' i' ht')
  obtain ⟨-, -, -, h0, -⟩ := D.coupon c
  rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply, vsub_eq_sub, vsub_eq_sub, vadd_eq_add,
    vadd_eq_add] at h
  have h := add_right_cancel h
  have h1 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  simp only [Prod.smul_snd, height_port D, smul_eq_mul, ← mul_assoc] at h1
  have h1 := mul_right_cancel₀ (by linarith) h1
  by_cases htop : top = top'
  · subst htop
    have h2 : sense (Γ := Γ) ⟨.base c top, i⟩ ≠ 0 := left_ne_zero_of_mul (rise_core D _).ne'
    obtain rfl : t = t' := mul_right_cancel₀ h2 h1
    refine ⟨rfl, or_iff_not_imp_left.2 fun h3 => ?_⟩
    have h4 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) (smul_right_injective _ h3 h)
    have h5 : StrictMono fun i => (L.place ⟨.base c top, i⟩).2.1 :=
      fun i j hij => (D.place (.base c top) i).2 j hij
    obtain rfl : i = i' := h5.injective (sub_left_injective h4)
    rfl
  · have h2 : t = -t' := by
      cases top <;> cases top' <;> simp [sense, Side.above, RibbonGraphB.outward] at h1 htop ⊢ <;>
        linarith
    have h3 : t = 0 := by linarith [ht.1, ht'.1]
    exact ⟨by linarith, .inl h3⟩

/-- An old segment meets a coupon only at its end there. -/
theorem eq_of_mem_coupon {s : Fin Γ.segments} {p : Port Γ.row} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : AffineMap.lineMap (corePlace L p.1) (L.place p.1) t ∈
      segment ℝ (endAt L s false).1 (endAt L s true).1) :
    t = 1 ∧ ∃ b, endNode Γ s b = .inr p.1 := by
  obtain ⟨c, hc⟩ : ∃ c, AffineMap.lineMap (corePlace L p.1) (L.place p.1) t ∈
      Icc (L.lower c) (L.upper c) := by
    obtain ⟨⟨_ | ⟨c, top⟩, i⟩, hi⟩ := p
    · cases hi
    · exact ⟨c, lineMap_mem_coupon D c top i ht⟩
  obtain ⟨-, -, -, -, -, -, -, -, hic⟩ := (isEmbedded_iff_endNode _).1 D
  obtain ⟨top, i, e⟩ := hic s c ⟨h, hc⟩
  obtain ⟨h1, h2⟩ := eq_of_lineMap_eq D (p' := ⟨⟨.base c top, i⟩, rfl⟩) ht
    (right_mem_Icc.2 zero_le_one) (e.trans (AffineMap.lineMap_apply_one _ _).symm)
  obtain rfl := h2.resolve_left (by rw [h1]; exact one_ne_zero)
  exact ⟨h1, exists_end_of_mem D (e ▸ h)⟩

/-- The segments meet only in corners and in the centres of coupons. -/
theorem inter_core {s s' : LegSegment Γ} (hs : s ≠ s') {q : ℝ × ℝ × ℝ}
    (hq : q ∈ segment ℝ (coreSpot L (legNode Γ s false)) (coreSpot L (legNode Γ s true)))
    (hq' : q ∈ segment ℝ (coreSpot L (legNode Γ s' false)) (coreSpot L (legNode Γ s' true))) :
    (∃ v b, q = coreSpot L (.inl v) ∧ legNode Γ s b = .inl v ∧ legNode Γ s' (!b) = .inl v) ∨
      ∃ p : Port Γ.row, q = corePlace L p.1 := by
  have key {s : Fin Γ.segments} {p : Port Γ.row} {i : Bool}
      (hq : q ∈ segment ℝ (coreSpot L (legNode Γ (.inl s) false))
        (coreSpot L (legNode Γ (.inl s) true)))
      (hq' : q ∈ segment ℝ (coreSpot L (legNode Γ (.inr (p, i)) false))
        (coreSpot L (legNode Γ (.inr (p, i)) true))) :
      i = true ∧ q = L.place p.1 ∧ ∃ b, endNode Γ s b = .inr p.1 := by
    obtain ⟨t, ht, hi, rfl⟩ := mem_core_new L hq'
    rw [coreSpot_old, coreSpot_old] at hq
    obtain ⟨rfl, hb⟩ := eq_of_mem_coupon D ht hq
    refine ⟨?_, AffineMap.lineMap_apply_one _ _, hb⟩
    by_contra h
    rw [if_neg h] at hi
    linarith
  obtain s | ⟨p, i⟩ := s <;> obtain s' | ⟨p', i'⟩ := s'
  · obtain ⟨-, -, -, -, -, -, hi, -⟩ := (isEmbedded_iff_endNode _).1 D
    simp only [coreSpot_old] at hq hq'
    obtain ⟨v, b, hv, h1, h2⟩ := hi s s' (fun h => hs (congrArg _ h)) ⟨hq, hq'⟩
    exact .inl ⟨.inl v, b, hv, by simp [legNode, h1], by simp [legNode, h2]⟩
  · obtain ⟨rfl, hv, b, hb⟩ := key hq hq'
    exact .inl ⟨.inr (p', true), b, hv, (legNode_outer hb).1, (legNode_outer hb).2⟩
  · obtain ⟨rfl, hv, b, hb⟩ := key hq' hq
    exact .inl ⟨.inr (p, true), !b, hv, (legNode_outer hb).2,
      (congrArg _ (Bool.not_not b)).trans (legNode_outer hb).1⟩
  · obtain ⟨t, ht, hi, rfl⟩ := mem_core_new L hq
    obtain ⟨t', ht', hi', e⟩ := mem_core_new L hq'
    obtain ⟨rfl, rfl | rfl⟩ := eq_of_lineMap_eq D ht ht' e
    · exact .inr ⟨p, AffineMap.lineMap_apply_zero _ _⟩
    left
    obtain rfl : i' = !i := Bool.eq_not.2 fun h => hs (h ▸ rfl)
    obtain rfl : t = 2⁻¹ := by
      cases i
      exacts [le_antisymm hi hi', le_antisymm hi' hi]
    have h1 := legNode_near p true
    have h2 := legNode_far p false
    have hv : AffineMap.lineMap (corePlace L p.1) (L.place p.1) (2⁻¹ : ℝ) =
        coreSpot L (.inl (.inr (p, false))) := by
      rw [coreSpot, midpoint, invOf_eq_inv]
    cases i
    · exact ⟨.inr (p, false), !(strandAt p.1).2, hv, h2, by rw [Bool.not_not]; exact h1⟩
    · exact ⟨.inr (p, false), (strandAt p.1).2, hv, h1, h2⟩

/-- Only the segments that end at a coupon reach its centre. -/
theorem inter_coupon_core {s : LegSegment Γ} {c : Fin Γ.coupons}
    (hs : midpoint ℝ (L.lower c) (L.upper c) ∈
      segment ℝ (coreSpot L (legNode Γ s false)) (coreSpot L (legNode Γ s true))) :
    ∃ b top i, legNode Γ s b = .inr ⟨.base c top, i⟩ := by
  have hne (c top i) : (L.place ⟨.base c top, i⟩ - midpoint ℝ (L.lower c) (L.upper c)).2.2 ≠ 0 := by
    have h := along_core_port L ⟨⟨.base c top, i⟩, rfl⟩ ▸ rise_core D ⟨.base c top, i⟩
    exact right_ne_zero_of_mul (right_ne_zero_of_mul h.ne')
  have hc := midpoint_mem_coupon D c
  obtain s | ⟨⟨⟨_ | ⟨c', top⟩, i⟩, hi⟩, j⟩ := s
  · obtain ⟨-, -, -, -, -, -, -, -, hic⟩ := (isEmbedded_iff_endNode _).1 D
    rw [coreSpot_old, coreSpot_old] at hs
    obtain ⟨top, i, e⟩ := hic s c ⟨hs, hc⟩
    exact absurd (by rw [← e, sub_self]; rfl) (hne c top i)
  · cases hi
  · obtain ⟨t, ht, hj, e⟩ := mem_core_new L hs
    obtain rfl : c' = c := by
      by_contra hcc
      exact disjoint_left.1 (D.disjoint hcc) (lineMap_mem_coupon D c' top i ht) (e ▸ hc)
    have h1 : t * (L.place ⟨.base c' top, i⟩ - midpoint ℝ (L.lower c') (L.upper c')).2.2 = 0 := by
      have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (sub_eq_zero.2 e.symm)
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] at this
      exact (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (add_sub_cancel_right _ _)).symm.trans this
    obtain rfl := (mul_eq_zero.1 h1).resolve_right (hne c' top i)
    obtain rfl : j = false := by
      by_contra h
      rw [if_pos (Bool.eq_true_of_not_eq_false h)] at hj
      norm_num at hj
    exact ⟨_, top, i, legNode_near ⟨⟨.base c' top, i⟩, rfl⟩ false⟩

/-- The strands that run to the centres of the coupons satisfy the conditions of the proof. -/
theorem isPointed_core : IsPointed (core L) := by
  have hbox {c} {q : ℝ × ℝ × ℝ} (hq : q ∈ Icc (L.lower c) (L.upper c)) : q.2.2 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨-, -, h1, -, h2⟩ := D.coupon c
    exact ⟨h1.trans_le hq.1.2.2, hq.2.2.2.trans_lt h2⟩
  have hc := midpoint_mem_coupon D
  refine ⟨fun v => ?_, fun c => hbox (hc c), fun c c' h => ?_, fun p => rise_core D p,
    fun c top => order_core D c top, fun s => ?_, fun s s' v hs hs' t ht => ?_,
    fun s s' hs q hq => ?_, fun s c hs => ?_⟩
  · obtain ⟨v, rfl⟩ := cornerIndex.surjective v
    change (coreSpot L (.inl (cornerIndex.symm (cornerIndex v)))).2.2 ∈ _
    rw [Equiv.symm_apply_apply]
    obtain v | ⟨⟨⟨_ | ⟨c, top⟩, i⟩, hi⟩, j⟩ := v
    · exact D.corner v
    · cases hi
    cases j
    · exact hbox (lineMap_mem_coupon D c top i (t := ⅟2) (by simp; norm_num))
    · exact hbox (AffineMap.lineMap_apply_one (k := ℝ) (corePlace L ⟨.base c top, i⟩)
        (L.place ⟨.base c top, i⟩) ▸ lineMap_mem_coupon D c top i (right_mem_Icc.2 zero_le_one))
  · have h : midpoint ℝ (L.lower c) (L.upper c) = midpoint ℝ (L.lower c') (L.upper c') := h
    by_contra hcc
    exact disjoint_left.1 (D.disjoint hcc) (hc c) (h ▸ hc c')
  · obtain ⟨s, rfl⟩ := segmentIndex.surjective s
    rw [spot_core, spot_core]
    exact framing_core D s
  · obtain ⟨s, rfl⟩ := segmentIndex.surjective s
    obtain ⟨s', rfl⟩ := segmentIndex.surjective s'
    obtain ⟨v, rfl⟩ := cornerIndex.surjective v
    have := turn_core D ((endNode_withLegs_eq_inl Γ).1 hs) ((endNode_withLegs_eq_inl Γ).1 hs') ht
    rw [spot_core, spot_core, spot_core, spot_core]
    simpa only [core, Equiv.symm_apply_apply] using this
  · obtain ⟨s, rfl⟩ := segmentIndex.surjective s
    obtain ⟨s', rfl⟩ := segmentIndex.surjective s'
    rw [spot_core, spot_core, spot_core, spot_core] at hq
    obtain ⟨v, b, hv, h1, h2⟩ | ⟨⟨⟨_ | ⟨c, top⟩, i⟩, hi⟩, hp⟩ :=
      inter_core D (fun h => hs (congrArg _ h)) hq.1 hq.2
    · refine .inl ⟨cornerIndex v, b, ?_, (endNode_withLegs_eq_inl Γ).2 h1,
        (endNode_withLegs_eq_inl Γ).2 h2⟩
      simp [core, hv]
    · cases hi
    · exact .inr ⟨c, hp⟩
  · obtain ⟨s, rfl⟩ := segmentIndex.surjective s
    rw [spot_core, spot_core] at hs
    obtain ⟨b, top, i, h⟩ := inter_coupon_core D hs
    exact ⟨b, top, i, by rw [endNode_withLegs, h]; rfl⟩

/-- **Official ribbon graphs in the proof.** An official embedded ribbon graph becomes one of the
proof when its strands are continued to the centres of the coupons. -/
theorem isAdmissible_core : (toLayout (core L)).IsAdmissible :=
  isAdmissible_of_isPointed (fun _ _ _ => rfl) (fun top i => D.place (.face top) i)
    (isPointed_core D)

/-- Small coupons in the place of the centres give official embedded ribbon graphs again. -/
theorem eventually_isEmbedded_core : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (thicken (core L) δ).IsEmbedded := by
  refine (eventually_isEmbedded_iff (L := core L) (fun _ _ _ => rfl)
    fun top i => (D.place (.face top) i).1).2
    ⟨isAdmissible_core D, fun top i => (D.place (.face top) i).2, fun top i => ?_⟩
  obtain ⟨k, -, e⟩ := along_core_face L D top i
  simp [e]

end

end Published2.Links.PolygonalRibbonGraph
