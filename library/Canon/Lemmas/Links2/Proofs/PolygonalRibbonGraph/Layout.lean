import Canon.Lemmas.Links2.Proofs.PolygonalRibbonGraph.Shape
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SegmentLevel

/-!
# Embedded polygonal ribbon graphs

The proof that a ribbon graph has one value in every ribbon category works with polygonal ribbon
graphs in a slab of height two, whose coupons are points and whose ends have any framings. Without
coupons these are the official embedded ribbon graphs, up to the coordinates of the slab, if the
strands meet the faces vertically, from left to right in the order of the ends, and with their
framings towards the viewer. The ribbon graphs with coupons are compared in the modules `Coupons`
and `Core` next to this one.

## Main definitions

* `Published2.Links.PolygonalRibbonGraph.toLayout`: official layouts as layouts of the proof.

## Main results

* `Published2.Links.PolygonalRibbonGraph.isEmbedded_iff`: the comparison of the conditions.
-/

open CategoryTheory RibbonGraphB Set Canon Canon.Skein.RibbonLevel Published2.PolygonalRibbonGraph

universe v u

namespace Published2.Links.PolygonalRibbonGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The official coordinates of a vector in the order of the proof, where the slab is twice as
high. -/
def slabVector : (ℝ × ℝ × ℝ) →ₗ[ℝ] Point where
  toFun q := !₂[q.2.1, 2 * q.2.2, q.1]
  map_add' _ _ := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' _ _ := by ext i; fin_cases i <;> simp [mul_left_comm]

/-- The official coordinates of a point in those of the proof. -/
def slabPoint (q : ℝ × ℝ × ℝ) : Point := slabVector q - !₂[0, 1, 0]

/-- No coordinate is lost. -/
theorem slabVector_injective : Function.Injective slabVector := by
  rintro ⟨x, y, z⟩ ⟨x', y', z'⟩ h
  have h0 := congrArg (fun p : Point => p 0) h
  have h1 := congrArg (fun p : Point => p 1) h
  have h2 := congrArg (fun p : Point => p 2) h
  simp [slabVector] at h0 h1 h2
  simp [h0, h1, h2]

/-- Vectors are differences of points. -/
theorem slabPoint_sub (p q : ℝ × ℝ × ℝ) : slabPoint p - slabPoint q = slabVector (p - q) := by
  simp [slabPoint]

/-- Different points stay different. -/
theorem slabPoint_injective : Function.Injective slabPoint := fun _ _ h =>
  slabVector_injective (sub_left_injective h)

/-- The height of a point. -/
theorem slabPoint_apply_one (q : ℝ × ℝ × ℝ) : slabPoint q 1 = 2 * q.2.2 - 1 := by
  simp [slabPoint, slabVector]

/-- The height of a vector. -/
theorem slabVector_apply_one (q : ℝ × ℝ × ℝ) : slabVector q 1 = 2 * q.2.2 := by
  simp [slabVector]

/-- Independence does not depend on the coordinates. -/
theorem linearIndependent_slabVector (p q : ℝ × ℝ × ℝ) :
    LinearIndependent ℝ ![slabVector p, slabVector q] ↔ LinearIndependent ℝ ![p, q] := by
  have h : ![slabVector p, slabVector q] = slabVector ∘ ![p, q] := by
    funext i; fin_cases i <;> rfl
  rw [h, LinearMap.linearIndependent_iff _ (LinearMap.ker_eq_bot.2 slabVector_injective)]

variable {Γ : PolygonalRibbonGraph C} (L : Layout Γ)

/-- An official layout as a layout of the proof, with the same corners and framings and the same
places on the faces, and with a point of each coupon. -/
def toLayout : Canon.Skein.RibbonLevel.Layout (toShape Γ) where
  vertex v := (slabPoint (L.corner v), slabVector (L.normal v))
  coupon c := slabPoint (L.lower c)
  bottom i := (((L.place ⟨.face false, i⟩).2.1, (L.place ⟨.face false, i⟩).1), (0, 1))
  top i := (((L.place ⟨.face true, i⟩).2.1, (L.place ⟨.face true, i⟩).1), (0, 1))

/-- The ends of a segment with their framings. -/
def endAt (k : Fin Γ.segments) (b : Bool) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  bif b then L.stop k else L.start k

/-- The places on the faces in the proof are the official ones. -/
theorem pos_stopNode (h0 : Γ.coupons = 0)
    (h : ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top)) (p : Place Γ.row) :
    (toLayout L).pos ((toShape Γ).stopNode (stopEquiv Γ.row Γ.label p)) = slabPoint (L.place p) ∧
      (toLayout L).stopFrame (stopEquiv Γ.row Γ.label p) = slabVector (1, 0, 0) := by
  obtain ⟨top | ⟨c, _⟩, i⟩ := p
  · have h1 : (L.place ⟨.face top, i⟩).2.2 = level top := h top i
    have h2 : slabVector (1, 0, 0) = !₂[0, 0, 1] := by simp [slabVector]
    have h3 : slabPoint (L.place ⟨.face top, i⟩) = !₂[(L.place ⟨.face top, i⟩).2.1,
        2 * level top - 1, (L.place ⟨.face top, i⟩).1] := by
      rw [← h1]
      ext j
      fin_cases j <;> simp [slabPoint, slabVector]
    rw [h2, h3]
    cases top
    · rw [show 2 * level false - 1 = -1 by simp [level]]
      exact ⟨rfl, rfl⟩
    · rw [show 2 * level true - 1 = 1 by norm_num [level]]
      exact ⟨rfl, rfl⟩
  · exact absurd c.2 (by omega)

/-- The ends of a segment in the proof are the official ones. -/
theorem pos_node (h0 : Γ.coupons = 0)
    (h : ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top)) (k : Fin Γ.segments) (b : Bool) :
    (toLayout L).pos ((toShape Γ).node k b) = slabPoint (endAt L k b).1 ∧
      (toLayout L).frame k b = slabVector (endAt L k b).2 := by
  cases b
  · simp only [endAt, cond_false, Layout.start]
    rcases hk : Γ.tail k with v | p
    · have e : (toShape Γ).tail k = .inl v := congrArg (tailEquiv Γ.label Γ.corners) hk
      simp only [Shape.node, Layout.frame, e]
      exact ⟨rfl, rfl⟩
    · have e : (toShape Γ).tail k = tailEquiv Γ.label Γ.corners (.inr p) := congrArg _ hk
      simp only [Shape.node, Layout.frame, e]
      exact pos_stopNode L h0 h p.1
  · simp only [endAt, cond_true, Layout.stop]
    rcases hk : Γ.head k with v | p
    · have e : (toShape Γ).head k = .inl v := congrArg (headEquiv Γ.label Γ.corners) hk
      simp only [Shape.node, Layout.frame, e]
      exact ⟨rfl, rfl⟩
    · have e : (toShape Γ).head k = headEquiv Γ.label Γ.corners (.inr p) := congrArg _ hk
      simp only [Shape.node, Layout.frame, e]
      exact pos_stopNode L h0 h p.1

/-- A segment that starts in a corner. -/
theorem start_of_tail {k : Fin Γ.segments} {v : Fin Γ.corners} (h : Γ.tail k = .inl v) :
    L.start k = (L.corner v, L.normal v) := by
  rw [Layout.start, h]
  rfl

/-- A segment that ends in a corner. -/
theorem stop_of_head {k : Fin Γ.segments} {v : Fin Γ.corners} (h : Γ.head k = .inl v) :
    L.stop k = (L.corner v, L.normal v) := by
  rw [Layout.stop, h]
  rfl

/-- A segment starts in a corner exactly when it does so officially. -/
theorem node_false_eq_inl_iff {k : Fin Γ.segments} {v : Fin Γ.corners} :
    (toShape Γ).node k false = .inl v ↔ Γ.tail k = .inl v :=
  (Shape.node_eq_inl_iff (S := toShape Γ)).trans ((Equiv.symm_apply_eq _).trans
    ⟨fun h => ((tailEquiv Γ.label Γ.corners).injective h).symm,
      fun h => (congrArg (tailEquiv Γ.label Γ.corners) h).symm⟩)

/-- A segment ends in a corner exactly when it does so officially. -/
theorem node_true_eq_inl_iff {k : Fin Γ.segments} {v : Fin Γ.corners} :
    (toShape Γ).node k true = .inl v ↔ Γ.head k = .inl v :=
  (Shape.node_eq_inl_iff (S := toShape Γ)).trans ((Equiv.symm_apply_eq _).trans
    ⟨fun h => ((headEquiv Γ.label Γ.corners).injective h).symm,
      fun h => (congrArg (headEquiv Γ.label Γ.corners) h).symm⟩)

variable (h0 : Γ.coupons = 0) (h : ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top))

include h0 h

/-- The vector of a segment. -/
theorem dir_eq (k : Fin (toShape Γ).numSegments) :
    (toLayout L).dir k = slabVector ((L.stop k).1 - (L.start k).1) :=
  (congrArg₂ (· - ·) (pos_node L h0 h k true).1 (pos_node L h0 h k false).1).trans
    (slabPoint_sub _ _)

/-- The points of a segment. -/
theorem point_eq (k : Fin (toShape Γ).numSegments) (t : ℝ) :
    (toLayout L).point k t = slabPoint (AffineMap.lineMap (L.start k).1 (L.stop k).1 t) := by
  refine (congrArg₂ (fun p q : Point => p + t • q) (pos_node L h0 h k false).1
    (dir_eq L h0 h k)).trans ?_
  rw [slabPoint, slabPoint, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul]
  simp only [endAt, cond_false]
  abel

/-- The framing of a segment. -/
theorem frameAt_eq (k : Fin (toShape Γ).numSegments) (t : ℝ) :
    (toLayout L).frameAt k t = slabVector (AffineMap.lineMap (L.start k).2 (L.stop k).2 t) := by
  refine (congrArg₂ (fun p q : Point => (1 - t) • p + t • q) (pos_node L h0 h k false).2
    (pos_node L h0 h k true).2).trans ?_
  rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]
  rfl

/-- The segment at a place on a face, pointing away from it. -/
theorem exists_outward_eq
    (htail : ∀ s p, Γ.tail s = .inr p → ∃ h > 0, (L.stop s).1 =
      L.place p + (0, 0, RibbonGraphB.outward p.1.1.above * h))
    (hhead : ∀ s p, Γ.head s = .inr p → ∃ h > 0, (L.start s).1 =
      L.place p + (0, 0, RibbonGraphB.outward p.1.1.above * h)) (p : Place Γ.row) :
    ∃ r > 0, (toLayout L).outward (stopEquiv Γ.row Γ.label p) =
      slabVector (0, 0, RibbonGraphB.outward p.1.above * r) := by
  by_cases hp : p.IsStart
  · obtain ⟨k, hk⟩ := Γ.tail.surjective (.inr ⟨p, hp⟩)
    obtain ⟨r, hr, e⟩ := htail k _ hk
    have ha : stopArrives (toShape Γ).bottom (toShape Γ).top (stopEquiv Γ.row Γ.label p) = false :=
      (stopArrives_stopEquiv Γ.label p).2 hp
    have hk' : (toShape Γ).tail.symm (.inr ⟨_, ha⟩) = k :=
      (Equiv.symm_apply_eq _).2 (congrArg (tailEquiv Γ.label Γ.corners) hk).symm
    have hs : L.start k = (L.place p, (1, 0, 0)) := by rw [Layout.start, hk]; rfl
    refine ⟨r, hr, (dif_neg (by rw [ha]; decide)).trans ((congrArg _ hk').trans ?_)⟩
    rw [dir_eq L h0 h, e, hs, add_sub_cancel_left]
  · obtain ⟨k, hk⟩ := Γ.head.surjective (.inr ⟨p, hp⟩)
    obtain ⟨r, hr, e⟩ := hhead k _ hk
    have ha : stopArrives (toShape Γ).bottom (toShape Γ).top (stopEquiv Γ.row Γ.label p) = true :=
      Bool.eq_true_of_not_eq_false fun ha => hp ((stopArrives_stopEquiv Γ.label p).1 ha)
    have hk' : (toShape Γ).head.symm (.inr ⟨_, ha⟩) = k :=
      (Equiv.symm_apply_eq _).2 (congrArg (headEquiv Γ.label Γ.corners) hk).symm
    have hs : L.stop k = (L.place p, (1, 0, 0)) := by rw [Layout.stop, hk]; rfl
    refine ⟨r, hr, (dif_pos ha).trans ((congrArg (fun q => -(toLayout L).dir q) hk').trans ?_)⟩
    show -(toLayout L).dir k = _
    rw [dir_eq L h0 h, e, hs, ← map_neg, neg_sub, add_sub_cancel_left]

omit h

/-- An official ribbon graph without coupons is admissible in the sense of the proof. -/
theorem isAdmissible (E : L.IsEmbedded) : (toLayout L).IsAdmissible := by
  have h : ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top) := fun top i => (E.place _ i).1
  have hc : ∀ c : Fin Γ.coupons, False := fun c => absurd c.2 (by omega)
  have hd : ∀ k, (L.start k).1 ≠ (L.stop k).1 := fun k hk =>
    (E.framing k 0 ⟨le_rfl, zero_le_one⟩).ne_zero 0 (sub_eq_zero.2 hk.symm)
  have hline : ∀ k, Function.Injective (AffineMap.lineMap (k := ℝ) (L.start k).1 (L.stop k).1) :=
    fun k => AffineMap.lineMap_injective ℝ (hd k)
  have hv : ∀ v : Fin Γ.corners, slabPoint (L.corner v) 1 ∈ Ioo (-1 : ℝ) 1 := fun v => by
    have := E.corner v
    rw [slabPoint_apply_one]
    constructor <;> linarith [this.1, this.2]
  have hinj : ∀ top, Function.Injective fun i => (L.place ⟨.face top, i⟩).2.1 :=
    fun top => StrictMono.injective fun i j hij => (E.place _ i).2 j hij
  refine ⟨fun k t ht => ?_, fun v α hα => ?_, fun k k' t ht t' ht' hkk => ?_, ?_,
    fun k c => (hc c).elim, ?_, ?_, fun v => ?_, fun c => (hc c).elim, fun c => (hc c).elim,
    fun c => (hc c).elim, fun i => ?_, fun j => ?_, fun c => (hc c).elim, fun c => (hc c).elim⟩
  · rw [dir_eq L h0 h, frameAt_eq L h0 h, linearIndependent_slabVector]
    exact E.framing k t ht
  · set s := (toShape Γ).segmentAt v true with hs
    set s' := (toShape Γ).segmentAt v false with hs'
    have e : (1 - α) • (toLayout L).dir s + α • (toLayout L).dir s' =
        slabVector (AffineMap.lineMap ((L.stop s).1 - (L.start s).1)
          ((L.stop s').1 - (L.start s').1) α) := by
      rw [dir_eq L h0 h, dir_eq L h0 h, AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]
    rw [e]
    exact (linearIndependent_slabVector _ _).2 (E.turn s s' v (node_true_eq_inl_iff.1
      (Shape.node_segmentAt v true)) (node_false_eq_inl_iff.1 (Shape.node_segmentAt v false)) α hα)
  · have hkk : AffineMap.lineMap (L.start k).1 (L.stop k).1 t =
        AffineMap.lineMap (L.start k').1 (L.stop k').1 t' :=
      slabPoint_injective ((point_eq L h0 h k t).symm.trans (hkk.trans (point_eq L h0 h k' t')))
    by_cases hk : k = k'
    · subst hk
      exact .inl ⟨rfl, hline k hkk⟩
    · right
      have hq : AffineMap.lineMap (L.start k).1 (L.stop k).1 t ∈
          segment ℝ (L.start k).1 (L.stop k).1 ∩ segment ℝ (L.start k').1 (L.stop k').1 := by
        rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
        exact ⟨⟨t, ht, rfl⟩, t', ht', hkk.symm⟩
      obtain ⟨v, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := E.inter k k' hk hq
      · refine ⟨true, false, hline k ?_, hline k' ?_, ?_⟩
        · rw [hv, if_pos rfl, AffineMap.lineMap_apply_one, stop_of_head L h1]
        · rw [← hkk, hv, if_neg (by decide), AffineMap.lineMap_apply_zero, start_of_tail L h2]
        · exact (node_true_eq_inl_iff.2 h1).trans (node_false_eq_inl_iff.2 h2).symm
      · refine ⟨false, true, hline k ?_, hline k' ?_, ?_⟩
        · rw [hv, if_neg (by decide), AffineMap.lineMap_apply_zero, start_of_tail L h1]
        · rw [← hkk, hv, if_pos rfl, AffineMap.lineMap_apply_one, stop_of_head L h2]
        · exact (node_false_eq_inl_iff.2 h1).trans (node_true_eq_inl_iff.2 h2).symm
  · have hcorner : ∀ {v w}, L.corner v = L.corner w → v = w := fun {v w} hvw => by
      obtain ⟨k, hk⟩ := Γ.head.surjective (.inl v)
      obtain ⟨k', hk'⟩ := Γ.tail.surjective (.inl w)
      have e1 : (L.stop k).1 = L.corner v := congrArg Prod.fst (stop_of_head L hk)
      have e2 : (L.start k').1 = L.corner w := congrArg Prod.fst (start_of_tail L hk')
      by_cases hkk : k = k'
      · subst hkk
        exact absurd (e2.trans (hvw.symm.trans e1.symm)) (hd k)
      obtain ⟨u, hu, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := E.inter k k' hkk
        (show L.corner v ∈ _ from ⟨e1 ▸ right_mem_segment ℝ _ _, hvw ▸ e2 ▸ left_mem_segment ℝ _ _⟩)
      · exact (Sum.inl.inj (hk.symm.trans h1)).trans (Sum.inl.inj (hk'.symm.trans h2)).symm
      · have e3 : (L.start k).1 = L.corner u := congrArg Prod.fst (start_of_tail L h1)
        exact absurd (e3.trans (hu.symm.trans e1.symm)) (hd k)
    have hbot : ∀ i, (toLayout L).pos (.inr (.inr (.inl i))) 1 = -1 := fun i => rfl
    have htop : ∀ i, (toLayout L).pos (.inr (.inr (.inr i))) 1 = 1 := fun i => rfl
    rintro (v | c | i | i) (w | c | j | j) e
    all_goals first | exact (hc ‹Fin Γ.coupons›).elim | skip
    · exact congrArg _ (hcorner (slabPoint_injective e))
    · exact absurd ((congrArg (fun q : Point => q 1) e).trans (hbot j)) (hv v).1.ne'
    · exact absurd ((congrArg (fun q : Point => q 1) e).trans (htop j)) (hv v).2.ne
    · exact absurd ((congrArg (fun q : Point => q 1) e).symm.trans (hbot i)) (hv w).1.ne'
    · exact congrArg _ (congrArg _ (congrArg _ (hinj false (congrArg (fun q : Point => q 0) e))))
    · have := (hbot i).symm.trans ((congrArg (fun q : Point => q 1) e).trans (htop j))
      norm_num at this
    · exact absurd ((congrArg (fun q : Point => q 1) e).symm.trans (htop i)) (hv w).2.ne
    · have := (htop i).symm.trans ((congrArg (fun q : Point => q 1) e).trans (hbot j))
      norm_num at this
    · exact congrArg _ (congrArg _ (congrArg _ (hinj true (congrArg (fun q : Point => q 0) e))))
  · refine ⟨fun i j e => ?_, fun i => by simp [toLayout]⟩
    have := congrArg Prod.fst e
    exact hinj false this
  · refine ⟨fun i j e => ?_, fun i => by simp [toLayout]⟩
    have := congrArg Prod.fst e
    exact hinj true this
  · exact hv v
  · obtain ⟨r, hr, e⟩ := exists_outward_eq L h0 h E.tail E.head ⟨.face false, i⟩
    show 0 < (toLayout L).outward (stopEquiv Γ.row Γ.label ⟨.face false, i⟩) 1
    rw [e, slabVector_apply_one]
    simp [Side.above, RibbonGraphB.outward, hr]
  · obtain ⟨r, hr, e⟩ := exists_outward_eq L h0 h E.tail E.head ⟨.face true, j⟩
    show (toLayout L).outward (stopEquiv Γ.row Γ.label ⟨.face true, j⟩) 1 < 0
    rw [e, slabVector_apply_one]
    simp [Side.above, RibbonGraphB.outward, hr]

/-- **Embedded polygonal ribbon graphs.** For a pattern without coupons, a layout is an official
embedded ribbon graph if and only if it is admissible in the sense of the proof and the strands are
attached to the faces from left to right and vertically. -/
theorem isEmbedded_iff : L.IsEmbedded ↔ (toLayout L).IsAdmissible ∧
    (∀ s i, L.place ⟨s, i⟩ ∈ L.side s ∧
      ∀ j, i < j → (L.place ⟨s, i⟩).2.1 < (L.place ⟨s, j⟩).2.1) ∧
    (∀ s p, Γ.tail s = .inr p → ∃ h > 0, (L.stop s).1 =
      L.place p + (0, 0, RibbonGraphB.outward p.1.1.above * h)) ∧
    ∀ s p, Γ.head s = .inr p → ∃ h > 0, (L.start s).1 =
      L.place p + (0, 0, RibbonGraphB.outward p.1.1.above * h) := by
  refine ⟨fun E => ⟨isAdmissible L h0 E, E.place, E.tail, E.head⟩,
    fun ⟨E, hplace, htail, hhead⟩ => ?_⟩
  have h : ∀ top i, L.place ⟨.face top, i⟩ ∈ L.side (.face top) := fun top i => (hplace _ i).1
  have hc : ∀ c : Fin Γ.coupons, False := fun c => absurd c.2 (by omega)
  refine ⟨fun c => (hc c).elim, fun v => ?_, hplace, htail, hhead, fun k t ht => ?_,
    fun k k' v hk hk' t ht => ?_, fun k k' hk => ?_, fun c => (hc c).elim, fun _ c => (hc c).elim⟩
  · have := E.vertex_mem v
    change slabPoint (L.corner v) 1 ∈ Ioo (-1 : ℝ) 1 at this
    rw [slabPoint_apply_one] at this
    constructor <;> linarith [this.1, this.2]
  · have := E.independent k t ht
    rwa [dir_eq L h0 h, frameAt_eq L h0 h, linearIndependent_slabVector] at this
  · have := E.independent_turn v t ht
    rw [Shape.node_eq_inl_iff.1 (node_true_eq_inl_iff.2 hk),
      Shape.node_eq_inl_iff.1 (node_false_eq_inl_iff.2 hk'), dir_eq L h0 h, dir_eq L h0 h,
      ← map_smul, ← map_smul, ← map_add, ← AffineMap.lineMap_apply_module] at this
    exact (linearIndependent_slabVector _ _).1 this
  · rw [segment_eq_image_lineMap, segment_eq_image_lineMap]
    rintro _ ⟨⟨t, ht, rfl⟩, t', ht', e⟩
    obtain ⟨rfl, -⟩ | ⟨b, b', rfl, rfl, hb⟩ := E.embedded k k' t ht t' ht' (by
      rw [point_eq L h0 h, point_eq L h0 h, e])
    · exact absurd rfl hk
    obtain ⟨v, hv⟩ : ∃ v, (toShape Γ).node k b = .inl v := by
      by_contra! hne
      obtain ⟨a, ha, hk1, -⟩ := Shape.exists_stop_of_node hne
      obtain ⟨a', ha', hk2, -⟩ := Shape.exists_stop_of_node fun v => hb ▸ hne v
      refine hk (hk1.symm.trans ((congrArg _ ?_).trans hk2))
      obtain ⟨c, -⟩ | a := a
      · exact (hc c).elim
      obtain ⟨c, -⟩ | a' := a'
      · exact (hc c).elim
      exact congrArg _ (Sum.inr.inj (Sum.inr.inj (ha.trans (hb.trans ha'.symm))))
    have hv' := hb.symm.trans hv
    refine ⟨v, ?_⟩
    cases b <;> cases b'
    · exact absurd (Γ.tail.injective ((node_false_eq_inl_iff.1 hv).trans
        (node_false_eq_inl_iff.1 hv').symm)) hk
    · have h1 := node_false_eq_inl_iff.1 hv
      refine ⟨?_, .inr ⟨h1, node_true_eq_inl_iff.1 hv'⟩⟩
      rw [if_neg (by decide), AffineMap.lineMap_apply_zero, start_of_tail L h1]
    · have h1 := node_true_eq_inl_iff.1 hv
      refine ⟨?_, .inl ⟨h1, node_false_eq_inl_iff.1 hv'⟩⟩
      rw [if_pos rfl, AffineMap.lineMap_apply_one, stop_of_head L h1]
    · exact absurd (Γ.head.injective ((node_true_eq_inl_iff.1 hv).trans
        (node_true_eq_inl_iff.1 hv').symm)) hk

end Published2.Links.PolygonalRibbonGraph
