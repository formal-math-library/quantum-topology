import Canon.DefectTQFT.AGS.FatGraph
import Canon.Lemmas.FurtherTheory.FatGraph.ProductLoop

/-!
# A simple loop through the handle and the annulus of a torus with two punctures

A loop on the surface of a pattern is put together from arcs, each down one leg of a band, along
its bar and up the other leg, and from chords of the disc.  Arcs of different bands never meet,
as they are kept apart by the height; chords with the same ends are homotopic.  For a handle and
an annulus this gives a simple loop with the class `a b l`.

## Main definitions

* `FurtherTheory.FatGraph.HandleArcs.handleArc`: an arc round one band.
* `FurtherTheory.FatGraph.HandleArcs.chord`: a straight piece in the disc.

## Main results

* `FurtherTheory.FatGraph.isSimpleLoopWord_loop`: the loop of a band is simple.
* `FurtherTheory.FatGraph.isSimpleLoopWord_mul_puncturedTorus`
-/

open scoped unitInterval
open Set Function FactorizationHomology
open FundamentalGroup (Concat)

noncomputable section

namespace FurtherTheory.FatGraph

open DefectTQFT.AGS

namespace HandleArcs

variable {n : ℕ} {P : Surface.GluingPattern n}

/-- Where a point of the surface lies in the plane. -/
def planeOf (m : GluingPattern.Carrier.{0} P) : Plane := m.down.1.1

/-- A point of the surface lies on the sheet of the band `i`. -/
def OnSheet (i : Fin n) (m : GluingPattern.Carrier.{0} P) : Prop :=
  m.down.1.2 = ((i : ℕ) + 1 : ℝ) * min (planeOf m 1) 0

theorem continuous_planeOf : Continuous (planeOf : GluingPattern.Carrier.{0} P → Plane) :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)

theorem eq_of_onSheet {i : Fin n} {a b : GluingPattern.Carrier.{0} P} (ha : OnSheet i a)
    (hb : OnSheet i b) (h0 : planeOf a 0 = planeOf b 0) (h1 : planeOf a 1 = planeOf b 1) :
    a = b := by
  have h : planeOf a = planeOf b := PiLp.ext fun j => by fin_cases j <;> assumption
  exact ULift.ext _ _ (Subtype.ext (Prod.ext h (ha.trans ((congrArg (fun q : Plane =>
    ((i : ℕ) + 1 : ℝ) * min (q 1) 0) h).trans hb.symm))))

theorem onSheet_of_nonneg (i : Fin n) {m : GluingPattern.Carrier.{0} P}
    (h : 0 ≤ planeOf m 1) : OnSheet i m := by
  have hz : ∀ k : Fin n, ((k : ℕ) + 1 : ℝ) * min (planeOf m 1) 0 = 0 := fun k => by
    rw [min_eq_right h, mul_zero]
  rcases m.down.2 with hd | ⟨j, -, hj⟩
  · exact hd.2.2.trans (hz i).symm
  · exact hj.trans ((hz j).trans (hz i).symm)

theorem sheet_planeOf {i : Fin n} {m : GluingPattern.Carrier.{0} P} (h : planeOf m ∈ sheetSet P i)
    (hm : OnSheet i m) : sheet P i ⟨planeOf m, h⟩ = m :=
  ULift.ext _ _ (Subtype.ext (Prod.ext rfl hm.symm))

/-- **Two paths in a convex part of one sheet with the same ends are homotopic.** -/
theorem homotopic_of_sheet (i : Fin n) {K : Set Plane} (hc : Convex ℝ K) (hK : K ⊆ sheetSet P i)
    {a b : GluingPattern.Carrier.{0} P} (p q : Path a b)
    (hp : ∀ t, planeOf (p t) ∈ K ∧ OnSheet i (p t))
    (hq : ∀ t, planeOf (q t) ∈ K ∧ OnSheet i (q t)) : p.Homotopic q := by
  have hmem : ∀ s t : I,
      (1 - (s : ℝ)) • planeOf (p t) + (s : ℝ) • planeOf (q t) ∈ sheetSet P i := fun s t =>
    hK (hc (hp t).1 (hq t).1 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _))
  refine ⟨⟨⟨⟨fun x => sheet P i ⟨_, hmem x.1 x.2⟩,
    (sheet P i).continuous.comp (Continuous.subtype_mk ?_ _)⟩, fun t => ?_, fun t => ?_⟩, ?_⟩⟩
  · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_planeOf.comp (p.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_planeOf.comp (q.continuous.comp continuous_snd)))
  · exact (congrArg (sheet P i) (Subtype.ext (by simp))).trans
      (sheet_planeOf (hK (hp t).1) (hp t).2)
  · exact (congrArg (sheet P i) (Subtype.ext (by simp))).trans
      (sheet_planeOf (hK (hq t).1) (hq t).2)
  · rintro s t (rfl | rfl)
    · refine (congrArg (sheet P i) (Subtype.ext ?_)).trans (sheet_planeOf (hK (hp 0).1) (hp 0).2)
      show (1 - (s : ℝ)) • planeOf (p 0) + (s : ℝ) • planeOf (q 0) = planeOf (p 0)
      rw [p.source, q.source, ← add_smul, sub_add_cancel, one_smul]
    · refine (congrArg (sheet P i) (Subtype.ext ?_)).trans (sheet_planeOf (hK (hp 1).1) (hp 1).2)
      show (1 - (s : ℝ)) • planeOf (p 1) + (s : ℝ) • planeOf (q 1) = planeOf (p 1)
      rw [p.target, q.target, ← add_smul, sub_add_cancel, one_smul]

/-- The straight piece between two points in a convex part of the sheet of the band `i`. -/
def sheetLine (i : Fin n) {K : Set Plane} (hc : Convex ℝ K) (hK : K ⊆ sheetSet P i)
    (a b : GluingPattern.Carrier.{0} P) (ha : planeOf a ∈ K ∧ OnSheet i a)
    (hb : planeOf b ∈ K ∧ OnSheet i b) : Path a b where
  toFun t := sheet P i ⟨Path.segment (planeOf a) (planeOf b) t, hK (hc.segment_subset ha.1 hb.1
    (by rw [← Path.range_segment]; exact mem_range_self t))⟩
  continuous_toFun :=
    (sheet P i).continuous.comp ((Path.segment (planeOf a) (planeOf b)).continuous.subtype_mk _)
  source' := (congrArg (sheet P i) (Subtype.ext (Path.segment _ _).source)).trans
    (sheet_planeOf (hK ha.1) ha.2)
  target' := (congrArg (sheet P i) (Subtype.ext (Path.segment _ _).target)).trans
    (sheet_planeOf (hK hb.1) hb.2)

section

variable {i : Fin n} {K : Set Plane} {hc : Convex ℝ K} {hK : K ⊆ sheetSet P i}
  {a b : GluingPattern.Carrier.{0} P} {ha : planeOf a ∈ K ∧ OnSheet i a}
  {hb : planeOf b ∈ K ∧ OnSheet i b}

theorem sheetLine_mem (t : I) :
    planeOf (sheetLine i hc hK a b ha hb t) ∈ K ∧ OnSheet i (sheetLine i hc hK a b ha hb t) :=
  ⟨hc.segment_subset ha.1 hb.1 (by rw [← Path.range_segment]; exact mem_range_self t), rfl⟩

theorem sheetLine_injective (h : planeOf a ≠ planeOf b) :
    Injective (sheetLine i hc hK a b ha hb) := fun s t e => by
  have e' : Path.segment (planeOf a) (planeOf b) s = Path.segment (planeOf a) (planeOf b) t :=
    congrArg planeOf e
  rw [Path.segment_apply, Path.segment_apply] at e'
  exact Subtype.ext (AffineMap.lineMap_injective ℝ h e')

theorem sheetLine_coord {m : GluingPattern.Carrier.{0} P}
    (h : m ∈ range (sheetLine i hc hK a b ha hb)) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ (∀ j, planeOf m j = planeOf a j + u * (planeOf b j - planeOf a j)) ∧
      OnSheet i m := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t, t.2.1, t.2.2, fun j => ?_, rfl⟩
  show Path.segment (planeOf a) (planeOf b) t j = _
  simp [Path.segment_apply, AffineMap.lineMap_apply_module']
  ring

end

/-- The disc, in the plane. -/
def discStrip : Set Plane := {q | 0 < q 1 ∧ q 1 < 1}

theorem isLinearMap_coord (j : Fin 2) : IsLinearMap ℝ fun q : Plane => q j :=
  IsLinearMap.mk (fun _ _ => rfl) (fun _ _ => rfl)

theorem convex_discStrip : Convex ℝ discStrip :=
  (convex_halfSpace_gt (isLinearMap_coord 1) 0).inter (convex_halfSpace_lt (isLinearMap_coord 1) 1)

theorem discStrip_subset (i : Fin n) : discStrip ⊆ sheetSet P i := fun _ hq => Or.inl hq

theorem basePoint_mem : planeOf (basePoint P) ∈ discStrip := by
  show baseVec ∈ discStrip
  norm_num [baseVec, discStrip]

/-- The straight piece between two points of the disc. -/
def chord (i : Fin n) (a b : GluingPattern.Carrier.{0} P) (ha : planeOf a ∈ discStrip)
    (hb : planeOf b ∈ discStrip) : Path a b :=
  sheetLine i convex_discStrip (discStrip_subset i) a b ⟨ha, onSheet_of_nonneg i ha.1.le⟩
    ⟨hb, onSheet_of_nonneg i hb.1.le⟩

theorem chord_mem {i : Fin n} {a b : GluingPattern.Carrier.{0} P} {ha : planeOf a ∈ discStrip}
    {hb : planeOf b ∈ discStrip} (t : I) : planeOf (chord i a b ha hb t) ∈ discStrip :=
  (sheetLine_mem t).1

/-- Paths of the disc with the same ends are homotopic. -/
theorem mk_eq_of_discStrip (i : Fin n) {a b : GluingPattern.Carrier.{0} P} {p q : Path a b}
    (hp : ∀ t, planeOf (p t) ∈ discStrip) (hq : ∀ t, planeOf (q t) ∈ discStrip) :
    Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q :=
  Path.Homotopic.Quotient.eq.2 (homotopic_of_sheet i convex_discStrip (discStrip_subset i) p q
    (fun t => ⟨hp t, onSheet_of_nonneg i (hp t).1.le⟩)
    fun t => ⟨hq t, onSheet_of_nonneg i (hq t).1.le⟩)

variable (P) in
/-- The interval under which the first (`false`) or second (`true`) leg of a band starts. -/
def leg (i : Fin n) : Bool → Fin (2 * n)
  | false => P.toEquiv (.inl i)
  | true => P.toEquiv (.inr i)

theorem leg_lt (i : Fin n) : ((leg P i false : ℕ) : ℝ) < (leg P i true : ℕ) :=
  Nat.cast_lt.2 (Fin.lt_def.1 (P.lt' i))

theorem leg_injective {i j : Fin n} {b b' : Bool} (h : leg P i b = leg P j b') : i = j := by
  cases b <;> cases b' <;> simp_all [leg]

variable (P) in
/-- The middle line of a leg. -/
def legSet (i : Fin n) (b : Bool) : Set Plane :=
  {q | q 0 = (leg P i b : ℕ) + 1 / 2 ∧ -2 < q 1 ∧ q 1 < 1}

variable (P) in
/-- The middle line of a bar. -/
def barSet (i : Fin n) : Set Plane :=
  {q | q 1 = -3 / 2 ∧ ((leg P i false : ℕ) : ℝ) + 1 / 2 ≤ q 0 ∧
    q 0 ≤ (leg P i true : ℕ) + 1 / 2}

theorem convex_legSet (i : Fin n) (b : Bool) : Convex ℝ (legSet P i b) :=
  (convex_hyperplane (isLinearMap_coord 0) _).inter
    ((convex_halfSpace_gt (isLinearMap_coord 1) _).inter
      (convex_halfSpace_lt (isLinearMap_coord 1) _))

theorem convex_barSet (i : Fin n) : Convex ℝ (barSet P i) :=
  (convex_hyperplane (isLinearMap_coord 1) _).inter
    ((convex_halfSpace_ge (isLinearMap_coord 0) _).inter
      (convex_halfSpace_le (isLinearMap_coord 0) _))

theorem legSet_subset (i : Fin n) (b : Bool) : legSet P i b ⊆ sheetSet P i := by
  rintro q ⟨h0, h1, h1'⟩
  refine Or.inr ⟨h1, Or.inl ⟨h1', ?_⟩⟩
  cases b <;> simp only [leg] at h0
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr ⟨by linarith, by linarith⟩

theorem barSet_subset (i : Fin n) : barSet P i ⊆ sheetSet P i := by
  rintro q ⟨h1, h0, h0'⟩
  simp only [leg] at h0 h0'
  exact Or.inr ⟨by linarith, Or.inr ⟨by linarith, by linarith, by linarith⟩⟩

variable (P) in
/-- The point at the height `y` of the middle line of a leg. -/
def legPoint (i : Fin n) (b : Bool) (y : ℝ) (h : -2 < y ∧ y < 1) : GluingPattern.Carrier.{0} P :=
  sheet P i ⟨footVec (leg P i b) y, legSet_subset i b
    ⟨by simp [footVec], by simp [footVec, h.1, h.2]⟩⟩

theorem planeOf_legPoint {i : Fin n} {b : Bool} {y : ℝ} {h : -2 < y ∧ y < 1} :
    planeOf (legPoint P i b y h) 0 = (leg P i b : ℕ) + 1 / 2 ∧
      planeOf (legPoint P i b y h) 1 = y :=
  ⟨(rfl : (footVec (leg P i b) y) 0 = _).trans (by simp [footVec]),
    (rfl : (footVec (leg P i b) y) 1 = _).trans (by simp [footVec])⟩

theorem legPoint_mem_legSet {i : Fin n} {b : Bool} {y : ℝ} {h : -2 < y ∧ y < 1} :
    planeOf (legPoint P i b y h) ∈ legSet P i b ∧ OnSheet i (legPoint P i b y h) :=
  ⟨⟨planeOf_legPoint.1, by rw [planeOf_legPoint.2]; exact h⟩, rfl⟩

theorem legPoint_mem_discStrip {i : Fin n} {b : Bool} {y : ℝ} {h : -2 < y ∧ y < 1}
    (hy : 0 < y) : planeOf (legPoint P i b y h) ∈ discStrip :=
  ⟨by rw [planeOf_legPoint.2]; exact hy, by rw [planeOf_legPoint.2]; exact h.2⟩

/-- A piece of a leg. -/
def legLine (i : Fin n) (b : Bool) {y y' : ℝ} (h : -2 < y ∧ y < 1) (h' : -2 < y' ∧ y' < 1) :
    Path (legPoint P i b y h) (legPoint P i b y' h') :=
  sheetLine i (convex_legSet i b) (legSet_subset i b) _ _ legPoint_mem_legSet legPoint_mem_legSet

theorem bottom_mem : (-2 : ℝ) < -3 / 2 ∧ (-3 / 2 : ℝ) < 1 := by norm_num

theorem top_mem {y : ℝ} (h : y ∈ Ioo (0 : ℝ) 1) : -2 < y ∧ y < 1 := ⟨by linarith [h.1], h.2⟩

theorem half_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num

theorem legLine_mem {i : Fin n} {b : Bool} {y y' : ℝ} {h : -2 < y ∧ y < 1}
    {h' : -2 < y' ∧ y' < 1} (t : I) :
    planeOf (legLine (P := P) i b h h' t) ∈ legSet P i b ∧
      OnSheet i (legLine (P := P) i b h h' t) :=
  sheetLine_mem t

/-- The bar of a band. -/
def barLine (i : Fin n) :
    Path (legPoint P i false (-3 / 2) bottom_mem) (legPoint P i true (-3 / 2) bottom_mem) :=
  sheetLine i (convex_barSet i) (barSet_subset i) _ _
    ⟨⟨planeOf_legPoint.2, planeOf_legPoint.1.ge,
      by rw [planeOf_legPoint.1]; linarith [leg_lt (P := P) i]⟩, rfl⟩
    ⟨⟨planeOf_legPoint.2, by rw [planeOf_legPoint.1]; linarith [leg_lt (P := P) i],
      planeOf_legPoint.1.le⟩, rfl⟩

theorem barLine_mem {i : Fin n} (t : I) :
    planeOf (barLine (P := P) i t) ∈ barSet P i ∧ OnSheet i (barLine (P := P) i t) :=
  sheetLine_mem t

/-- The arc round the band `i` from the height `y` of its first leg to the height `y'` of its
second. -/
def handleArc (i : Fin n) {y y' : ℝ} (h : y ∈ Ioo (0 : ℝ) 1) (h' : y' ∈ Ioo (0 : ℝ) 1) :
    Path (legPoint P i false y (top_mem h)) (legPoint P i true y' (top_mem h')) :=
  ((legLine i false (top_mem h) bottom_mem).trans (barLine i)).trans
    (legLine i true bottom_mem (top_mem h'))

theorem handleArc_range {i : Fin n} {y y' : ℝ} {h : y ∈ Ioo (0 : ℝ) 1} {h' : y' ∈ Ioo (0 : ℝ) 1}
    {m : GluingPattern.Carrier.{0} P} (hm : m ∈ range (handleArc i h h')) : OnSheet i m ∧
      ((planeOf m 0 = (leg P i false : ℕ) + 1 / 2 ∧ planeOf m 1 ≤ y) ∨
        planeOf m ∈ barSet P i ∨
        (planeOf m 0 = (leg P i true : ℕ) + 1 / 2 ∧ planeOf m 1 ≤ y')) := by
  rw [handleArc, Path.trans_range, Path.trans_range] at hm
  rcases hm with (⟨t, rfl⟩ | ⟨t, rfl⟩) | hm
  · obtain ⟨u, hu0, hu1, hu, hs⟩ := sheetLine_coord
      (mem_range_self (f := legLine (P := P) i false (top_mem h) bottom_mem) t)
    refine ⟨hs, Or.inl ⟨(legLine_mem t).1.1, ?_⟩⟩
    rw [hu 1, planeOf_legPoint.2, planeOf_legPoint.2]
    nlinarith [h.1]
  · exact ⟨rfl, Or.inr (Or.inl (sheetLine_mem t).1)⟩
  · obtain ⟨u, hu0, hu1, hu, hs⟩ := sheetLine_coord hm
    refine ⟨hs, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
    · rw [hu 0, planeOf_legPoint.1, planeOf_legPoint.1]; ring
    · rw [hu 1, planeOf_legPoint.2, planeOf_legPoint.2]
      nlinarith [h'.1]

/-- Arcs round different bands do not meet. -/
theorem disjoint_handleArc {i j : Fin n} (hij : i ≠ j) {y y' z z' : ℝ} {h : y ∈ Ioo (0 : ℝ) 1}
    {h' : y' ∈ Ioo (0 : ℝ) 1} {k : z ∈ Ioo (0 : ℝ) 1} {k' : z' ∈ Ioo (0 : ℝ) 1}
    {m : GluingPattern.Carrier.{0} P} (hm : m ∈ range (handleArc i h h'))
    (hm' : m ∈ range (handleArc j k k')) : False := by
  obtain ⟨hi, hi'⟩ := handleArc_range hm
  obtain ⟨hj, hj'⟩ := handleArc_range hm'
  rcases le_or_gt 0 (planeOf m 1) with hy | hy
  · have eq : ∀ {b b' : Bool}, planeOf m 0 = (leg P i b : ℕ) + 1 / 2 →
        planeOf m 0 = (leg P j b' : ℕ) + 1 / 2 → False := fun e e' =>
      hij (leg_injective (Fin.ext (Nat.cast_injective (R := ℝ)
        (add_right_cancel (e.symm.trans e')))))
    rcases hi' with ⟨e, -⟩ | e | ⟨e, -⟩ <;> rcases hj' with ⟨e', -⟩ | e' | ⟨e', -⟩
    all_goals first
      | exact eq e e'
      | linarith [e.1]
      | linarith [e'.1]
  · rw [OnSheet, min_eq_left hy.le] at hi hj
    exact hij (Fin.ext (Nat.cast_injective (R := ℝ)
      (add_right_cancel (mul_right_cancel₀ hy.ne (hi.symm.trans hj)))))

/-- An arc round a band is simple. -/
theorem handleArc_injective (i : Fin n) {y y' : ℝ} (h : y ∈ Ioo (0 : ℝ) 1)
    (h' : y' ∈ Ioo (0 : ℝ) 1) : Injective (handleArc (P := P) i h h') := by
  have ne : ∀ {a b : GluingPattern.Carrier.{0} P},
      planeOf a 0 ≠ planeOf b 0 ∨ planeOf a 1 ≠ planeOf b 1 → planeOf a ≠ planeOf b :=
    fun h e => by rw [e] at h; simp at h
  refine injective_trans_of_inter (injective_trans_of_inter (sheetLine_injective (ne (Or.inr ?_)))
    (sheetLine_injective (ne (Or.inl ?_))) ?_) (sheetLine_injective (ne (Or.inr ?_))) ?_
  · rw [planeOf_legPoint.2, planeOf_legPoint.2]; linarith [h.1]
  · rw [planeOf_legPoint.1, planeOf_legPoint.1]; linarith [leg_lt (P := P) i]
  · rintro _ ⟨⟨s, rfl⟩, hm⟩
    obtain ⟨t, ht⟩ := hm
    have hb := (barLine_mem (P := P) (i := i) t).1
    exact eq_of_onSheet (legLine_mem s).2 rfl
      ((legLine_mem s).1.1.trans planeOf_legPoint.1.symm)
      (by rw [← ht, planeOf_legPoint.2]; exact hb.1)
  · rw [planeOf_legPoint.2, planeOf_legPoint.2]; linarith [h'.1]
  · rintro _ ⟨hm, ⟨t, rfl⟩⟩
    rw [Path.trans_range] at hm
    have hx : planeOf (legLine (P := P) i true bottom_mem (top_mem h') t) 0 = _ :=
      (legLine_mem t).1.1
    rcases hm with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hx' : planeOf (legLine (P := P) i false (top_mem h) bottom_mem s) 0 = _ :=
        (legLine_mem s).1.1
      rw [← hs] at hx
      exact absurd (hx'.symm.trans hx) (by linarith [leg_lt (P := P) i])
    · exact eq_of_onSheet (legLine_mem t).2 rfl (hx.trans planeOf_legPoint.1.symm)
        (by rw [← hs, planeOf_legPoint.2]; exact (barLine_mem s).1.1)

variable (P) in
/-- The class of the arc round a band between the middles of the intervals. -/
def handleArcClass (i : Fin n) : Path.Homotopic.Quotient
    (legPoint P i false (1 / 2) (top_mem half_mem))
    (legPoint P i true (1 / 2) (top_mem half_mem)) :=
  Path.Homotopic.Quotient.mk (handleArc i half_mem half_mem)

/-- The way to the vertex through the disc. -/
def toVertex (i : Fin n) (a : GluingPattern.Carrier.{0} P) (ha : planeOf a ∈ discStrip) :
    Path.Homotopic.Quotient a (basePoint P) :=
  Path.Homotopic.Quotient.mk (chord i a _ ha basePoint_mem)

theorem toVertex_basePoint (i : Fin n) :
    toVertex i (basePoint P) basePoint_mem = Path.Homotopic.Quotient.refl _ := by
  rw [toVertex, ← Path.Homotopic.Quotient.mk_refl]
  exact mk_eq_of_discStrip i chord_mem fun _ => basePoint_mem

theorem quotient_symm_refl {X : Type*} [TopologicalSpace X] (x : X) :
    (Path.Homotopic.Quotient.refl x).symm = Path.Homotopic.Quotient.refl x := by
  rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]

theorem mk_chord (i₀ i : Fin n) {a b : GluingPattern.Carrier.{0} P}
    (ha : planeOf a ∈ discStrip) (hb : planeOf b ∈ discStrip) :
    Path.Homotopic.Quotient.mk (chord i a b ha hb) =
      (toVertex i₀ a ha).trans (toVertex i₀ b hb).symm := by
  rw [toVertex, toVertex, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_of_discStrip i chord_mem fun t => ?_
  rw [Path.trans_apply]
  split_ifs
  · exact chord_mem _
  · exact (chord_mem (i := i₀) (ha := hb) (hb := basePoint_mem) (σ _) :)

theorem mk_chord_vertex (i₀ i : Fin n) {a : GluingPattern.Carrier.{0} P}
    (ha : planeOf a ∈ discStrip) :
    Path.Homotopic.Quotient.mk (chord i (basePoint P) a basePoint_mem ha) =
        (toVertex i₀ a ha).symm ∧
      Path.Homotopic.Quotient.mk (chord i a (basePoint P) ha basePoint_mem) =
        toVertex i₀ a ha := by
  constructor <;>
    simp [mk_chord i₀, toVertex_basePoint, quotient_symm_refl]

/-- An arc round a band between other heights differs by chords only. -/
theorem mk_handleArc (i₀ i : Fin n) {y y' : ℝ} (h : y ∈ Ioo (0 : ℝ) 1) (h' : y' ∈ Ioo (0 : ℝ) 1) :
    Path.Homotopic.Quotient.mk (handleArc (P := P) i h h') =
      (((toVertex i₀ _ (legPoint_mem_discStrip h.1)).trans
        (toVertex i₀ _ (legPoint_mem_discStrip half_mem.1)).symm).trans (handleArcClass P i)).trans
        ((toVertex i₀ _ (legPoint_mem_discStrip half_mem.1)).trans
          (toVertex i₀ _ (legPoint_mem_discStrip h'.1)).symm) := by
  have two : ∀ (b : Bool) {u v w : ℝ} (hu : -2 < u ∧ u < 1) (hv : -2 < v ∧ v < 1)
      (hw : -2 < w ∧ w < 1), Path.Homotopic.Quotient.mk (legLine (P := P) i b hu hw) =
        (Path.Homotopic.Quotient.mk (legLine i b hu hv)).trans
          (Path.Homotopic.Quotient.mk (legLine i b hv hw)) := fun b u v w hu hv hw => by
    rw [← Path.Homotopic.Quotient.mk_trans]
    refine Path.Homotopic.Quotient.eq.2 (homotopic_of_sheet i (convex_legSet i b)
      (legSet_subset i b) _ _ sheetLine_mem fun t => ?_)
    rw [Path.trans_apply]
    split_ifs
    exacts [sheetLine_mem _, sheetLine_mem _]
  have e1 : legLine (P := P) i false (top_mem h) (top_mem half_mem) =
      chord i _ _ (legPoint_mem_discStrip h.1) (legPoint_mem_discStrip half_mem.1) := rfl
  have e2 : legLine (P := P) i true (top_mem half_mem) (top_mem h') =
      chord i _ _ (legPoint_mem_discStrip half_mem.1) (legPoint_mem_discStrip h'.1) := rfl
  simp only [handleArcClass, handleArc, Path.Homotopic.Quotient.mk_trans]
  rw [two false (top_mem h) (top_mem half_mem) bottom_mem,
    two true bottom_mem (top_mem half_mem) (top_mem h'), e1, e2, mk_chord i₀, mk_chord i₀]
  simp only [Path.Homotopic.Quotient.trans_assoc]

/-- The class of the loop of a handle. -/
theorem mk_handleLoop (i₀ i : Fin n) : Path.Homotopic.Quotient.mk (handleLoop P i) =
    ((toVertex i₀ _ (legPoint_mem_discStrip half_mem.1)).symm.trans (handleArcClass P i)).trans
      (toVertex i₀ _ (legPoint_mem_discStrip half_mem.1)) := by
  have e : handleLoop P i =
      ((((chord i _ _ basePoint_mem (legPoint_mem_discStrip half_mem.1)).trans
        (legLine i false (top_mem half_mem) bottom_mem)).trans (barLine i)).trans
        (legLine i true bottom_mem (top_mem half_mem))).trans
        (chord i _ _ (legPoint_mem_discStrip half_mem.1) basePoint_mem) := by
    refine Path.ext (funext fun t => ?_)
    show sheet P i ⟨planeLoop P i t, _⟩ = _
    simp only [planeLoop, Path.trans_apply]
    split_ifs <;> rfl
  rw [e]
  simp only [Path.Homotopic.Quotient.mk_trans, handleArcClass, handleArc, mk_chord i₀,
    Path.Homotopic.Quotient.trans_assoc, toVertex_basePoint, quotient_symm_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]

end HandleArcs

open HandleArcs in
/-- The loop of every band is simple: a loop round the band at low height, joined to the vertex. -/
theorem isSimpleLoopWord_loop {n : ℕ} (P : Surface.GluingPattern n) (i : Fin n) :
    IsSimpleLoopWord P (FreeGroup.of i) := by
  have q4 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let c₀ := chord (P := P) i (basePoint P) _ basePoint_mem
    (legPoint_mem_discStrip (i := i) (b := false) (h := top_mem q4) q4.1)
  let A := handleArc (P := P) i q4 q4
  let c₁ := chord (P := P) i _ (basePoint P)
    (legPoint_mem_discStrip (i := i) (b := true) (h := top_mem q4) q4.1) basePoint_mem
  let γ := (c₀.trans A).trans c₁
  have xB : planeOf (basePoint P) 0 = 0 ∧ planeOf (basePoint P) 1 = 1 / 2 :=
    ⟨by simp [planeOf, basePoint, baseVec], by simp [planeOf, basePoint, baseVec]⟩
  have hlt := leg_lt (P := P) i
  have h0 : (0 : ℝ) ≤ (leg P i false : ℕ) := Nat.cast_nonneg _
  have hc₀ : ∀ {m}, m ∈ range c₀ → ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
      planeOf m 0 = u * ((leg P i false : ℕ) + 1 / 2) ∧ planeOf m 1 = 1 / 2 - u / 4 ∧
      OnSheet i m := fun hm => by
    obtain ⟨u, hu0, hu1, hu, hs⟩ := sheetLine_coord hm
    refine ⟨u, hu0, hu1, ?_, ?_, hs⟩
    · rw [hu 0, planeOf_legPoint.1, xB.1]; ring
    · rw [hu 1, planeOf_legPoint.2, xB.2]; ring
  have hc₁ : ∀ {m}, m ∈ range c₁ → ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧
      planeOf m 0 = u * ((leg P i true : ℕ) + 1 / 2) ∧ planeOf m 1 = 1 / 2 - u / 4 ∧
      OnSheet i m := fun hm => by
    obtain ⟨u, hu0, hu1, hu, hs⟩ := sheetLine_coord hm
    refine ⟨1 - u, by linarith, by linarith, ?_, ?_, hs⟩
    · rw [hu 0, planeOf_legPoint.1, xB.1]; ring
    · rw [hu 1, planeOf_legPoint.2, xB.2]; ring
  have hinj : InjOn γ (Ico 0 1) := by
    have ne : ∀ {a b : GluingPattern.Carrier.{0} P},
        planeOf a 0 ≠ planeOf b 0 → planeOf a ≠ planeOf b := fun h e => h (by rw [e])
    refine injOn_trans_of_inter (injective_trans_of_inter (sheetLine_injective (ne ?_))
      (handleArc_injective _ _ _) ?_) (sheetLine_injective (ne ?_)) ?_
    · rw [planeOf_legPoint.1, xB.1]; linarith
    · rintro m ⟨h, h'⟩
      obtain ⟨u, hu0, hu1, e0, e1, hs⟩ := hc₀ h
      obtain ⟨hs', ⟨g, g'⟩ | g | ⟨g, g'⟩⟩ := handleArc_range h'
      · exact eq_of_onSheet hs rfl (g.trans planeOf_legPoint.1.symm)
          (by rw [planeOf_legPoint.2]; linarith)
      · linarith [g.1]
      · nlinarith
    · rw [planeOf_legPoint.1, xB.1]; linarith
    · rintro m ⟨h, h'⟩
      obtain ⟨u, hu0, hu1, e0, e1, hs⟩ := hc₁ h'
      rw [Path.trans_range] at h
      rcases h with h | h
      · obtain ⟨v, hv0, hv1, g0, g1, -⟩ := hc₀ h
        have huv : u = v := by linarith
        subst huv
        have hu : u = 0 := by
          by_contra hu
          exact hlt.ne (by linarith [mul_left_cancel₀ hu (g0.symm.trans e0)])
        subst hu
        exact Or.inl (eq_of_onSheet hs (onSheet_of_nonneg _ (by rw [xB.2]; norm_num))
          (by rw [e0, xB.1]; ring) (by rw [e1, xB.2]; ring))
      · obtain ⟨hs', ⟨g, g'⟩ | g | ⟨g, g'⟩⟩ := handleArc_range h
        · nlinarith
        · linarith [g.1]
        · exact Or.inr (eq_of_onSheet hs rfl (g.trans planeOf_legPoint.1.symm)
            (by rw [planeOf_legPoint.2]; linarith))
  refine ⟨γ, ?_, hinj, fun t ht => ?_⟩
  · rw [graphClassHom, FreeGroup.lift_apply_of]
    refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
    have cl : ∀ {a b c : GluingPattern.Carrier.{0} P} (p : Path.Homotopic.Quotient a b)
        (q : Path.Homotopic.Quotient b c), p.symm.trans (p.trans q) = q := fun p q => by
      rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    simp only [γ, c₀, c₁, A, Path.Homotopic.Quotient.mk_trans]
    rw [(mk_chord_vertex i i _).1, (mk_chord_vertex i i _).2]
    simp only [mk_handleLoop i, mk_handleArc i, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl, cl]
  · have hγ : γ t = basePoint P := by
      have hm : γ t ∈ range γ := mem_range_self t
      generalize γ t = m at ht hm ⊢
      have hx : planeOf m 0 = 0 := ht.2
      simp only [γ, Path.trans_range, Set.mem_union] at hm
      rcases hm with (h | h) | h
      · obtain ⟨u, hu0, -, e0, e1, hs⟩ := hc₀ h
        have hu : u = 0 := by nlinarith
        subst hu
        exact eq_of_onSheet hs (onSheet_of_nonneg _ (by rw [xB.2]; norm_num))
          (hx.trans xB.1.symm) (e1.trans (by rw [xB.2]; ring))
      · obtain ⟨-, ⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩⟩ := handleArc_range h <;> linarith
      · obtain ⟨u, hu0, -, e0, e1, hs⟩ := hc₁ h
        have hu : u = 0 := by nlinarith
        subst hu
        exact eq_of_onSheet hs (onSheet_of_nonneg _ (by rw [xB.2]; norm_num))
          (hx.trans xB.1.symm) (e1.trans (by rw [xB.2]; ring))
    by_contra hne
    rw [not_or] at hne
    exact hne.1 (hinj ⟨t.2.1, lt_of_le_of_ne t.2.2 hne.2⟩ ⟨le_rfl, zero_lt_one⟩
      (hγ.trans γ.source.symm))

open HandleArcs in
/-- On the torus with two punctures the loop round all three bands is simple and has the class
`a b l`, a product running through its left factor first. -/
theorem isSimpleLoopWord_mul_puncturedTorus :
    IsSimpleLoopWord (standardPattern 1 1)
      (FreeGroup.of (0 : Fin (2 * 1 + 1)) * FreeGroup.of 1 * FreeGroup.of 2) := by
  let P := standardPattern 1 1
  have hp : (∀ b, (leg P (0 : Fin (2 * 1 + 1)) b : ℕ) = bif b then 2 else 0) ∧
      (∀ b, (leg P (1 : Fin (2 * 1 + 1)) b : ℕ) = bif b then 3 else 1) ∧
      (∀ b, (leg P (2 : Fin (2 * 1 + 1)) b : ℕ) = bif b then 5 else 4) := by decide
  obtain ⟨p0, p1, p2⟩ := hp
  have q4 : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have t4 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  let c₀ := chord (P := P) (0 : Fin (2 * 1 + 1)) (basePoint P) _ basePoint_mem
    (legPoint_mem_discStrip (i := (0 : Fin (2 * 1 + 1))) (b := false) (h := top_mem half_mem)
      half_mem.1)
  let A₀ := handleArc (P := P) (0 : Fin (2 * 1 + 1)) half_mem q4
  let c₁ := chord (P := P) (0 : Fin (2 * 1 + 1)) _ _
    (legPoint_mem_discStrip (i := (0 : Fin (2 * 1 + 1))) (b := true) (h := top_mem q4) q4.1)
    (legPoint_mem_discStrip (i := (1 : Fin (2 * 1 + 1))) (b := false) (h := top_mem q4) q4.1)
  let A₁ := handleArc (P := P) (1 : Fin (2 * 1 + 1)) q4 q4
  let c₂ := chord (P := P) (0 : Fin (2 * 1 + 1)) _ _
    (legPoint_mem_discStrip (i := (1 : Fin (2 * 1 + 1))) (b := true) (h := top_mem q4) q4.1)
    (legPoint_mem_discStrip (i := (2 : Fin (2 * 1 + 1))) (b := false) (h := top_mem q4) q4.1)
  let A₂ := handleArc (P := P) (2 : Fin (2 * 1 + 1)) q4 t4
  let c₃ := chord (P := P) (0 : Fin (2 * 1 + 1)) _ (basePoint P)
    (legPoint_mem_discStrip (i := (2 : Fin (2 * 1 + 1))) (b := true) (h := top_mem t4) t4.1)
    basePoint_mem
  let γ := (((((c₀.trans A₀).trans c₁).trans A₁).trans c₂).trans A₂).trans c₃
  have cl : ∀ {a b c : GluingPattern.Carrier.{0} P} (p : Path.Homotopic.Quotient a b)
      (q : Path.Homotopic.Quotient b c), p.symm.trans (p.trans q) = q := fun p q => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have xB : planeOf (basePoint P) 0 = 0 ∧ planeOf (basePoint P) 1 = 1 / 2 :=
    ⟨by simp [planeOf, basePoint, baseVec], by simp [planeOf, basePoint, baseVec]⟩
  -- where the pieces lie
  have hc₀ : ∀ {m}, m ∈ range c₀ → (planeOf m 1 = 1 / 2 ∧ 0 ≤ planeOf m 0 ∧
      planeOf m 0 ≤ 1 / 2) ∧ OnSheet (0 : Fin (2 * 1 + 1)) m := fun hm => by
    obtain ⟨u, hu0, hu1, hu, hs⟩ := sheetLine_coord hm
    rw [hu 0, hu 1, planeOf_legPoint.1, planeOf_legPoint.2, xB.1, xB.2, p0]
    exact ⟨⟨by ring, by norm_num; linarith, by norm_num; linarith⟩, hs⟩
  have hc₁ : ∀ {m}, m ∈ range c₁ → (planeOf m 1 = 1 / 4 ∧ 3 / 2 ≤ planeOf m 0 ∧
      planeOf m 0 ≤ 5 / 2) ∧ OnSheet (0 : Fin (2 * 1 + 1)) m := fun hm => by
    obtain ⟨u, hu0, hu1, hu, hs⟩ := sheetLine_coord hm
    rw [hu 0, hu 1, planeOf_legPoint.1, planeOf_legPoint.2, planeOf_legPoint.1,
      planeOf_legPoint.2, p0, p1]
    exact ⟨⟨by ring, by norm_num; linarith, by norm_num; linarith⟩, hs⟩
  have hc₂ : ∀ {m}, m ∈ range c₂ → (planeOf m 1 = 1 / 4 ∧ 7 / 2 ≤ planeOf m 0 ∧
      planeOf m 0 ≤ 9 / 2) ∧ OnSheet (0 : Fin (2 * 1 + 1)) m := fun hm => by
    obtain ⟨u, hu0, hu1, hu, hs⟩ := sheetLine_coord hm
    rw [hu 0, hu 1, planeOf_legPoint.1, planeOf_legPoint.2, planeOf_legPoint.1,
      planeOf_legPoint.2, p1, p2]
    exact ⟨⟨by ring, by norm_num; linarith, by norm_num; linarith⟩, hs⟩
  have hc₃ : ∀ {m}, m ∈ range c₃ → (planeOf m 1 = 1 / 2 + planeOf m 0 / 22 ∧
      0 ≤ planeOf m 0 ∧ planeOf m 0 ≤ 11 / 2) ∧ OnSheet (0 : Fin (2 * 1 + 1)) m := fun hm => by
    obtain ⟨u, hu0, hu1, hu, hs⟩ := sheetLine_coord hm
    rw [hu 0, hu 1, planeOf_legPoint.1, planeOf_legPoint.2, xB.1, xB.2, p2]
    exact ⟨⟨by norm_num; ring, by norm_num; linarith, by norm_num; linarith⟩, hs⟩
  have hA₀ : ∀ {m}, m ∈ range A₀ → ((planeOf m 0 = 1 / 2 ∧ planeOf m 1 ≤ 1 / 2) ∨
      (planeOf m 1 = -3 / 2 ∧ 1 / 2 ≤ planeOf m 0 ∧ planeOf m 0 ≤ 5 / 2) ∨
      (planeOf m 0 = 5 / 2 ∧ planeOf m 1 ≤ 1 / 4)) ∧ OnSheet (0 : Fin (2 * 1 + 1)) m :=
    fun hm => by
      have h := handleArc_range hm
      norm_num [barSet, p0] at h
      norm_num
      exact h.symm
  have hA₁ : ∀ {m}, m ∈ range A₁ → ((planeOf m 0 = 3 / 2 ∧ planeOf m 1 ≤ 1 / 4) ∨
      (planeOf m 1 = -3 / 2 ∧ 3 / 2 ≤ planeOf m 0 ∧ planeOf m 0 ≤ 7 / 2) ∨
      (planeOf m 0 = 7 / 2 ∧ planeOf m 1 ≤ 1 / 4)) ∧ OnSheet (1 : Fin (2 * 1 + 1)) m :=
    fun hm => by
      have h := handleArc_range hm
      norm_num [barSet, p1] at h
      norm_num
      exact h.symm
  have hA₂ : ∀ {m}, m ∈ range A₂ → ((planeOf m 0 = 9 / 2 ∧ planeOf m 1 ≤ 1 / 4) ∨
      (planeOf m 1 = -3 / 2 ∧ 9 / 2 ≤ planeOf m 0 ∧ planeOf m 0 ≤ 11 / 2) ∨
      (planeOf m 0 = 11 / 2 ∧ planeOf m 1 ≤ 3 / 4)) ∧ OnSheet (2 : Fin (2 * 1 + 1)) m :=
    fun hm => by
      have h := handleArc_range hm
      norm_num [barSet, p2] at h
      norm_num
      exact h.symm
  have hinj : InjOn γ (Ico 0 1) := by
    have ne : ∀ {a b : GluingPattern.Carrier.{0} P},
        planeOf a 0 ≠ planeOf b 0 → planeOf a ≠ planeOf b := fun h e => h (by rw [e])
    have eq : ∀ {m a : GluingPattern.Carrier.{0} P} {i : Fin (2 * 1 + 1)}, OnSheet i m →
        OnSheet i a → ∀ {x y : ℝ}, planeOf a 0 = x ∧ planeOf a 1 = y → planeOf m 0 = x →
          planeOf m 1 = y → m = a := fun hm ha _ _ h h0 h1 =>
      eq_of_onSheet hm ha (h0.trans h.1.symm) (h1.trans h.2.symm)
    have eL : ∀ {i : Fin (2 * 1 + 1)} {b : Bool} {y : ℝ} {h : -2 < y ∧ y < 1} {x : ℝ},
        ((leg P i b : ℕ) : ℝ) + 1 / 2 = x →
          planeOf (legPoint P i b y h) 0 = x ∧ planeOf (legPoint P i b y h) 1 = y :=
      fun hx => ⟨planeOf_legPoint.1.trans hx, planeOf_legPoint.2⟩
    refine injOn_trans_of_inter
      (injective_trans_of_inter (injective_trans_of_inter (injective_trans_of_inter
      (injective_trans_of_inter (injective_trans_of_inter (sheetLine_injective (ne ?_))
        (handleArc_injective _ _ _) ?_) (sheetLine_injective (ne ?_)) ?_)
        (handleArc_injective _ _ _) ?_) (sheetLine_injective (ne ?_)) ?_)
        (handleArc_injective _ _ _) ?_) (sheetLine_injective (ne ?_)) ?_
    · rw [planeOf_legPoint.1, xB.1, p0]; norm_num
    · rintro m ⟨h, h'⟩
      obtain ⟨⟨e, e0, e1⟩, hs⟩ := hc₀ h
      obtain ⟨⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩, hs'⟩ := hA₀ h'
      · exact eq hs' rfl (eL (by rw [p0]; norm_num)) g e
      all_goals linarith
    · rw [planeOf_legPoint.1, planeOf_legPoint.1, p0, p1]; norm_num
    · rintro m ⟨h, h'⟩
      obtain ⟨⟨e, e0, e1⟩, hs⟩ := hc₁ h'
      simp only [Path.trans_range] at h
      rcases h with h | h
      · linarith [(hc₀ h).1.1]
      · obtain ⟨⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩, hs'⟩ := hA₀ h
        · linarith
        · linarith
        · exact eq hs rfl (eL (by rw [p0]; norm_num)) g e
    · rintro m ⟨h, h'⟩
      simp only [Path.trans_range] at h
      rcases h with (h | h) | h
      · obtain ⟨⟨e, e0, e1⟩, -⟩ := hc₀ h
        obtain ⟨⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩, -⟩ := hA₁ h' <;> linarith
      · exact (disjoint_handleArc (by decide) h h').elim
      · obtain ⟨⟨e, e0, e1⟩, -⟩ := hc₁ h
        obtain ⟨⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩, hs'⟩ := hA₁ h'
        · exact eq hs' rfl (eL (by rw [p1]; norm_num)) g e
        all_goals linarith
    · rw [planeOf_legPoint.1, planeOf_legPoint.1, p1, p2]; norm_num
    · rintro m ⟨h, h'⟩
      obtain ⟨⟨e, e0, e1⟩, hs⟩ := hc₂ h'
      simp only [Path.trans_range] at h
      rcases h with ((h | h) | h) | h
      · linarith [(hc₀ h).1.1]
      · obtain ⟨⟨g, g'⟩ | ⟨g, g', g''⟩ | ⟨g, g'⟩, -⟩ := hA₀ h <;> linarith
      · linarith [(hc₁ h).1.2.2]
      · obtain ⟨⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩, hs'⟩ := hA₁ h
        · linarith
        · linarith
        · exact eq hs' rfl (eL (by rw [p1]; norm_num)) g e
    · rintro m ⟨h, h'⟩
      simp only [Path.trans_range] at h
      rcases h with (((h | h) | h) | h) | h
      · obtain ⟨⟨e, e0, e1⟩, -⟩ := hc₀ h
        obtain ⟨⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩, -⟩ := hA₂ h' <;> linarith
      · exact (disjoint_handleArc (by decide) h h').elim
      · obtain ⟨⟨e, e0, e1⟩, -⟩ := hc₁ h
        obtain ⟨⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩, -⟩ := hA₂ h' <;> linarith
      · exact (disjoint_handleArc (by decide) h h').elim
      · obtain ⟨⟨e, e0, e1⟩, -⟩ := hc₂ h
        obtain ⟨⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩, hs'⟩ := hA₂ h'
        · exact eq hs' rfl (eL (by rw [p2]; norm_num)) g e
        all_goals linarith
    · rw [planeOf_legPoint.1, xB.1, p2]; norm_num
    · rintro m ⟨h, h'⟩
      obtain ⟨⟨e, e0, e1⟩, hs⟩ := hc₃ h'
      simp only [Path.trans_range] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · obtain ⟨⟨g, g0, g1⟩, -⟩ := hc₀ h
        exact Or.inl (eq hs (onSheet_of_nonneg _ (by rw [xB.2]; norm_num)) xB (by linarith) g)
      · obtain ⟨⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩, -⟩ := hA₀ h <;> linarith
      · linarith [(hc₁ h).1.1]
      · obtain ⟨⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩, -⟩ := hA₁ h <;> linarith
      · linarith [(hc₂ h).1.1]
      · obtain ⟨⟨g, g'⟩ | ⟨g, g'⟩ | ⟨g, g'⟩, hs'⟩ := hA₂ h
        · linarith
        · linarith
        · exact Or.inr (eq hs' rfl (eL (by rw [p2]; norm_num)) g (by linarith))
  refine ⟨γ, ?_, hinj, fun t ht => ?_⟩
  · rw [map_mul, map_mul, graphClassHom, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, Concat.mk_mul_mk, Concat.mk_mul_mk]
    refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
    simp only [γ, c₀, c₁, c₂, c₃, A₀, A₁, A₂, Path.Homotopic.Quotient.mk_trans]
    rw [(mk_chord_vertex (0 : Fin (2 * 1 + 1)) (0 : Fin (2 * 1 + 1)) _).1,
      (mk_chord_vertex (0 : Fin (2 * 1 + 1)) (0 : Fin (2 * 1 + 1)) _).2]
    simp only [mk_handleLoop (0 : Fin (2 * 1 + 1)), mk_handleArc (0 : Fin (2 * 1 + 1)),
      mk_chord (0 : Fin (2 * 1 + 1)), Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl, cl]
    rfl
  · -- only the vertex lies on the line of the cilium
    have hγ : γ t = basePoint P := by
      have hm : γ t ∈ range γ := mem_range_self t
      generalize γ t = m at ht hm ⊢
      have hx : planeOf m 0 = 0 := ht.2
      simp only [γ, Path.trans_range, Set.mem_union] at hm
      rcases hm with (((((h | h) | h) | h) | h) | h) | h
      · obtain ⟨⟨e, e0, e1⟩, hs⟩ := hc₀ h
        exact eq_of_onSheet hs (onSheet_of_nonneg _ (by rw [xB.2]; norm_num))
          (hx.trans xB.1.symm) (e.trans xB.2.symm)
      · obtain ⟨⟨g, g'⟩ | ⟨g, g', g''⟩ | ⟨g, g'⟩, -⟩ := hA₀ h <;> linarith
      · linarith [(hc₁ h).1.2.1]
      · obtain ⟨⟨g, g'⟩ | ⟨g, g', g''⟩ | ⟨g, g'⟩, -⟩ := hA₁ h <;> linarith
      · linarith [(hc₂ h).1.2.1]
      · obtain ⟨⟨g, g'⟩ | ⟨g, g', g''⟩ | ⟨g, g'⟩, -⟩ := hA₂ h <;> linarith
      · obtain ⟨⟨e, e0, e1⟩, hs⟩ := hc₃ h
        exact eq_of_onSheet hs (onSheet_of_nonneg _ (by rw [xB.2]; norm_num))
          (hx.trans xB.1.symm) ((by linarith : planeOf m 1 = 1 / 2).trans xB.2.symm)
    by_contra hne
    rw [not_or] at hne
    exact hne.1 (hinj ⟨t.2.1, lt_of_le_of_ne t.2.2 hne.2⟩ ⟨le_rfl, zero_lt_one⟩
      (hγ.trans γ.source.symm))

end FurtherTheory.FatGraph
