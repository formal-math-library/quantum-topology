/-
Two drawings of two bands that rise from one coupon.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Column.GridPieces
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripShape
import Canon.Lemmas.ModifiedTrace.Ribbon

/-!
# A coupon with two bands on top, and a coupon on one leg of a cup

Two bands leave the cube through its top face.  In the first drawing both start on the top base of
a wide coupon; in the second they are the legs of a cup, with a small coupon on the left leg.  If
the wide coupon is coloured by the coevaluation followed by the colour of the small one, then the
two drawings have the same value.

## Main definitions

* `FurtherNotions.SurfaceGluing.prongDrawing f`: both bands on one coupon.
* `FurtherNotions.SurfaceGluing.hookDrawing h`: a coupon on the left leg of a cup.

## Main results

* `FurtherNotions.SurfaceGluing.presentedVal_hookDrawing`: the two values.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB TangleB.RibbonCat Autonomous
open DefectTQFT.FRS (placeBoundary colWord_placeBoundary isCentred_placeBoundary
  pointList_placeBoundary)
open DefectTQFT.FrobeniusNetwork (IsPiece planarValue planarValue_glue)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace FurtherNotions.SurfaceGluing

/-! ### The two ends -/

/-- The places of the two bands on the top face. -/
def feet : Fin 2 → ℝ :=
  ![1 / 5, 4 / 5]

theorem strictMono_feet : StrictMono feet := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  norm_num [feet]

theorem feet_mem (i : Fin 2) : feet i ∈ Ioo (0 : ℝ) 1 := by
  fin_cases i <;> norm_num [feet]

variable {C : Type u}

/-- The two ends on the top face. -/
def feetEnds (U U' : C) : Boundary C :=
  placeBoundary strictMono_feet.injective feet_mem ![U, U'] fun _ => true

theorem colWord_feetEnds (U U' : C) : (feetEnds U U').colWord = [(U, true), (U', true)] := by
  rw [feetEnds, colWord_placeBoundary _ _ _ _ strictMono_feet]
  rfl

theorem isCentred_feetEnds (U U' : C) : (feetEnds U U').IsCentred :=
  isCentred_placeBoundary _ _ _ _

theorem isCentred_empty : (Boundary.empty : Boundary C).IsCentred :=
  fun _ h => h.elim

theorem colWord_empty : (Boundary.empty : Boundary C).colWord = [] := by
  rw [Boundary.colWord, ← Boundary.eq_pointList (l := []) _ List.Pairwise.nil fun p => by
    simp [Boundary.empty]]
  rfl

/-! ### Both bands on one coupon -/

/-- The graph of two bands on the top base of one coupon. -/
def prongGraph : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := bif top then [((0 : Fin 2), false), ((1 : Fin 2), false)] else []
  legs_nodup _ top := by cases top <;> simp
  legs_disjoint c top c' top' h := by
    cases top <;> cases top' <;> simp_all [Subsingleton.elim c c']
  annular_not_leg _ _ _ _ h := by simp at h

theorem prong_isFree_iff (b : Fin 2 × Bool) : prongGraph.IsFree b ↔ b.2 = true := by
  have key : ∀ b : Fin 2 × Bool, (∀ (c : Fin 1) (top : Bool), b ∉ (bif top then
      [((0 : Fin 2), false), ((1 : Fin 2), false)] else [])) ↔ b.2 = true := by decide
  exact (and_iff_right rfl).trans (key b)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {U U' : C}

/-- The colours of the drawing. -/
def prongColouring (f : 𝟙_ C ⟶ U ⊗ U') : prongGraph.Colouring C where
  ribbon := ![U, U']
  coupon := fun ⟨c, hc⟩ => match c, hc with
    | 0, _ => f

/-- The rectangle of the coupon. -/
def prongBox : Fin 1 → GridBox :=
  fun _ => ⟨2, 10, 36, 20⟩

/-- The curves and the square. -/
def prongCurves : PlanarCurves prongGraph :=
  gridCurves prongGraph (fun r _ => 40 * feet r) (fun _ => quadHeight 30 10 0) prongBox

theorem prongCurves_isGood (f : 𝟙_ C ⟶ U ⊗ U') :
    prongCurves.IsGood (prongColouring f) Boundary.empty (feetEnds U U') := by
  have hw : ∀ s, quadHeight 30 10 0 s = 30 + 10 * s := fun s => by simp [quadHeight]
  refine isGood_gridCurves (fun _ => rfl) (fun _ => contDiff_const)
    (fun _ => contDiff_quadHeight _ _ _) (fun r s _ h => ?_) (fun r r' s hs s' hs' e1 e2 => ?_)
    (fun c => by norm_num [prongBox])
    (fun c c' hne => absurd (Subsingleton.elim (α := Fin 1) c c') hne)
    (fun r c s hs hu hh => ?_) (fun c top => ?_) (fun r s hs => ?_) (fun b hb => ?_)
    fun top a ha => ?_
  · norm_num [deriv_quadHeight] at h
  · rw [hw, hw] at e2
    exact ⟨strictMono_feet.injective (by linarith), by linarith⟩
  · have h1 := hh.2
    rw [hw] at h1
    simp only [prongBox] at h1
    obtain rfl : s = 0 := by linarith [hs.1]
    have key : ∀ r : Fin 2, (r, false) ∈ [((0 : Fin 2), false), ((1 : Fin 2), false)] := by decide
    exact ⟨false, true, key r, by simp [level],
      by norm_num [quadHeight, prongBox, GridBox.base, level]⟩
  · cases top
    · exact ⟨[], List.Pairwise.nil.sortedLT, by simp, .nil⟩
    · refine ⟨[8, 32], List.Pairwise.sortedLT (by norm_num), by norm_num [prongBox],
        .cons ⟨?_, ?_, ?_⟩ (.cons ⟨?_, ?_, ?_⟩ .nil)⟩ <;>
        norm_num [feet, quadHeight, prongBox, GridBox.base, level, outward, deriv_quadHeight]
  · refine ⟨?_, ?_⟩
    · have := feet_mem r
      constructor <;> linarith [this.1, this.2]
    · rw [hw]
      rcases eq_or_lt_of_le hs.2 with rfl | h
      · exact Or.inr ⟨true, (prong_isFree_iff _).2 rfl, rfl⟩
      · exact Or.inl ⟨by linarith [hs.1], by linarith⟩
  · obtain ⟨r, e⟩ := b
    obtain rfl : e = true := (prong_isFree_iff _).1 hb
    exact ⟨true, _, ⟨r, rfl⟩, rfl, rfl, rfl, by norm_num [quadHeight, level],
      Filter.Eventually.of_forall fun _ => rfl⟩
  · cases top
    · exact ha.elim
    · obtain ⟨r, rfl⟩ := ha
      exact ⟨(r, true), (prong_isFree_iff _).2 rfl, rfl, by norm_num [quadHeight, level]⟩

/-- **Both bands start on one coupon.** -/
def prongDrawing (f : 𝟙_ C ⟶ U ⊗ U') : Diagram Boundary.empty (feetEnds U U') :=
  ((prongCurves_isGood f).exists_diagram isCentred_empty (isCentred_feetEnds U U')).choose.ofShape _
    ((prongCurves_isGood f).exists_diagram isCentred_empty (isCentred_feetEnds U U')).choose_spec

theorem prongDrawing_isGridDrawing (f : 𝟙_ C ⟶ U ⊗ U') :
    (prongDrawing f).IsGridDrawing (fun r _ => 40 * feet r) (fun _ => quadHeight 30 10 0)
      prongBox where
  isFlat := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  strand_eq _ _ := rfl
  contDiff_height _ := contDiff_quadHeight _ _ _
  plaque_eq c _ := Prod.ext rfl (square_gridCurves c _)
  box_pos _ := by norm_num [prongBox]

/-! ### A coupon on one leg of a cup -/

/-- The legs of the coupon: one band on each base. -/
def hookLegs : Fin 1 → Bool → List (Fin 2 × Bool) :=
  ![fun top => bif top then [(0, false)] else [(1, false)]]

/-- The graph of a coupon with one band on each base. -/
def hookGraph : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir _ := true
  annular _ := false
  legs := hookLegs
  legs_nodup := by decide
  legs_disjoint c top c' top' h b hb hb' := by
    have key : ∀ c top c' top', (c, top) ≠ (c', top') →
        ∀ b ∈ hookLegs c top, b ∉ hookLegs c' top' := by decide
    exact key c top c' top' h b hb hb'
  annular_not_leg _ _ _ _ h := by simp at h

theorem hook_isFree_iff (b : Fin 2 × Bool) : hookGraph.IsFree b ↔ b.2 = true := by
  have key : ∀ b : Fin 2 × Bool, (∀ c top, b ∉ hookLegs c top) ↔ b.2 = true := by decide
  exact (and_iff_right rfl).trans (key b)

/-- The colours of the drawing. -/
def hookColouring (h : (U'ᘁ : C) ⟶ U) : hookGraph.Colouring C where
  ribbon := ![U, U']
  coupon := fun ⟨c, hc⟩ => match c, hc with
    | 0, _ => h

/-- The sideways coordinates along the bands. -/
def hookAcross : Fin 2 → ℝ → ℝ
  | 0 => fun _ => 8
  | 1 => fun s => 8 + 24 * smoothStep (1 / 12) (1 / 4) s

/-- The heights along the bands. -/
def hookHeight : Fin 2 → ℝ → ℝ
  | 0 => quadHeight 20 20 0
  | 1 => quadHeight 10 (-15) 45

/-- The rectangle of the coupon. -/
def hookBox : Fin 1 → GridBox :=
  fun _ => ⟨29 / 4, 10, 3 / 2, 10⟩

/-- The curves and the square. -/
def hookCurves : PlanarCurves hookGraph :=
  gridCurves hookGraph hookAcross hookHeight hookBox

/-- The band which turns. -/
theorem hook_turn_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    hookHeight 1 s ∈ Icc (35 / 4 : ℝ) 40 ∧ hookAcross 1 s ∈ Icc (8 : ℝ) 32 ∧
      (s = 0 ∨ hookAcross 1 s = 32 ∨ hookHeight 1 s < 10) ∧ (hookHeight 1 s = 40 → s = 1) := by
  simp only [hookHeight, hookAcross, quadHeight, mem_Icc]
  obtain ⟨h0, h1⟩ := hs
  have a := smoothStep_nonneg (1 / 12) (1 / 4) s
  have a' := smoothStep_le_one (1 / 12) (1 / 4) s
  refine ⟨⟨by nlinarith [sq_nonneg (6 * s - 1)], by nlinarith⟩, ⟨by linarith, by linarith⟩, ?_,
    fun h => ?_⟩
  · rcases h0.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases lt_or_ge s (1 / 4) with h' | h'
    · exact Or.inr (Or.inr (by nlinarith))
    · refine Or.inr (Or.inl ?_)
      rw [smoothStep_of_ge (by norm_num) h']
      norm_num
  · have h2 : (s - 1) * (3 * s + 2) = 0 := by linarith
    linarith [(mul_eq_zero.1 h2).resolve_right (by linarith)]

theorem contDiff_hookAcross (r : Fin 2) : ContDiff ℝ ∞ (hookAcross r) := by
  fin_cases r
  · exact contDiff_const
  · exact contDiff_const.add (contDiff_const.mul (contDiff_smoothStep _ _))

theorem contDiff_hookHeight (r : Fin 2) : ContDiff ℝ ∞ (hookHeight r) := by
  fin_cases r <;> exact contDiff_quadHeight _ _ _

/-- Only one band turns. -/
theorem hook_critical {r : Fin 2} {s : ℝ} (h : deriv (hookHeight r) s = 0) :
    r = 1 ∧ s = 1 / 6 ∧ hookHeight r s = 35 / 4 := by
  fin_cases r <;> simp only [hookHeight, deriv_quadHeight] at h ⊢
  · norm_num at h
  · obtain rfl : s = 1 / 6 := by linarith
    exact ⟨rfl, rfl, by norm_num [quadHeight]⟩

theorem hook_regular (r : Fin 2) {s : ℝ} (h : deriv (hookHeight r) s = 0) :
    deriv (hookAcross r) s ≠ 0 := by
  obtain ⟨rfl, rfl, -⟩ := hook_critical h
  show deriv (fun s => 8 + 24 * smoothStep (1 / 12) (1 / 4) s) (1 / 6) ≠ 0
  rw [deriv_const_add, deriv_const_mul _ ((contDiff_smoothStep _ _).differentiable (by simp) _)]
  exact mul_ne_zero (by norm_num) (deriv_smoothStep_pos (by norm_num) (by norm_num)).ne'

theorem hook_injective (r r' : Fin 2) {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (e1 : hookAcross r s = hookAcross r' s')
    (e2 : hookHeight r s = hookHeight r' s') : r = r' ∧ s = s' := by
  have hw : ∀ s, hookHeight 0 s = 20 + 20 * s := fun s => by simp [hookHeight, quadHeight]
  have key : ∀ t t' : ℝ, t < t' → hookHeight 1 t = hookHeight 1 t' →
      hookAcross 1 t < hookAcross 1 t' := by
    intro t t' hlt h
    simp only [hookHeight, quadHeight] at h
    have hsum : t + t' = 1 / 3 := by
      have : (t - t') * (3 * (t + t') - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with e | e <;> linarith
    have := smoothStep_lt (a := 1 / 12) (b := 1 / 4) (c := 1 / 6) (s := t) (t := t')
      (by norm_num) (by norm_num) (by linarith) (by linarith)
    simp only [hookAcross]
    linarith
  have key' : ∀ t t' : ℝ, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 →
      hookAcross 0 t = hookAcross 1 t' → hookHeight 0 t ≠ hookHeight 1 t' := by
    intro t t' ht ht' h1 h2
    rw [hw] at h2
    obtain ⟨-, -, h3, -⟩ := hook_turn_bounds ht'
    rcases h3 with rfl | h3 | h3
    · simp only [hookHeight, quadHeight] at h2
      linarith [ht.1]
    · rw [h3] at h1
      norm_num [hookAcross] at h1
    · linarith [ht.1]
  fin_cases r <;> fin_cases r' <;> simp only [Fin.mk_zero, Fin.mk_one] at e1 e2 ⊢
  · rw [hw, hw] at e2
    exact ⟨trivial, by linarith⟩
  · exact absurd e2 (key' _ _ hs hs' e1)
  · exact absurd e2.symm (key' _ _ hs' hs e1.symm)
  · refine ⟨trivial, ?_⟩
    rcases lt_trichotomy s s' with h | h | h
    · exact absurd e1 (key s s' h e2).ne
    · exact h
    · exact absurd e1.symm (key s' s h e2.symm).ne

/-- A band which ends on the top face stands still over its place near the end. -/
theorem hookAcross_end (r : Fin 2) : hookAcross r 1 = 40 * feet r ∧
    ∀ᶠ s in 𝓝 (1 : ℝ), hookAcross r s = 40 * feet r := by
  have h : ∀ s : ℝ, 1 / 4 ≤ s → hookAcross r s = 40 * feet r := fun s hs => by
    have e := smoothStep_of_ge (show (1 / 12 : ℝ) < 1 / 4 by norm_num) hs
    fin_cases r
    · norm_num [hookAcross, feet]
    · show 8 + 24 * smoothStep (1 / 12) (1 / 4) s = 40 * (4 / 5)
      rw [e]
      norm_num
  exact ⟨h 1 (by norm_num),
    (eventually_ge_nhds (show (1 / 4 : ℝ) < 1 by norm_num)).mono fun s hs => h s hs⟩

theorem hookHeight_one (r : Fin 2) : hookHeight r 1 = 40 := by
  fin_cases r <;> norm_num [hookHeight, quadHeight]

theorem hookCurves_isGood (h : (U'ᘁ : C) ⟶ U) :
    hookCurves.IsGood (hookColouring h) Boundary.empty (feetEnds U U') := by
  have hw : ∀ s, hookHeight 0 s = 20 + 20 * s := fun s => by simp [hookHeight, quadHeight]
  refine isGood_gridCurves (fun _ => rfl) contDiff_hookAcross contDiff_hookHeight
    (fun r s _ => hook_regular r) (fun r r' s hs s' hs' => hook_injective r r' hs hs')
    (fun c => by norm_num [hookBox])
    (fun c c' hne => absurd (Subsingleton.elim (α := Fin 1) c c') hne) ?_ ?_ ?_ (fun b hb => ?_)
    fun top a ha => ?_
  · show ∀ (r : Fin 2) (c : Fin 1), _
    intro r c s hs hu hh
    have h1 := hh.1
    have h2 := hh.2
    simp only [hookBox] at h1 h2
    obtain ⟨-, -, h3, -⟩ := hook_turn_bounds hs
    fin_cases c
    fin_cases r <;> simp only [Fin.mk_zero, Fin.mk_one] at h1 h2 hu ⊢
    · rw [hw] at h2 ⊢
      obtain rfl : s = 0 := by linarith [hs.1]
      exact ⟨false, true, by decide, by simp [level], by norm_num [hookBox, GridBox.base, level]⟩
    · rcases h3 with rfl | h3 | h3
      · exact ⟨false, false, by decide, by simp [level],
          by norm_num [hookHeight, quadHeight, hookBox, GridBox.base, level]⟩
      · exfalso
        have := hu.2
        rw [h3] at this
        norm_num [hookBox] at this
      · linarith
  · show ∀ (c : Fin 1) (top : Bool), _
    intro c top
    have e : hookAcross 1 0 = 8 := by
      simp only [hookAcross, smoothStep_of_le (show (1 / 12 : ℝ) < 1 / 4 by norm_num)
        (show (0 : ℝ) ≤ 1 / 12 by norm_num), mul_zero, add_zero]
    fin_cases c
    cases top <;>
      refine ⟨[8], List.Pairwise.sortedLT (by simp), by norm_num [hookBox], .cons ⟨?_, ?_, ?_⟩ .nil⟩
    all_goals first
      | exact e
      | rfl
      | norm_num [hookBox, hookHeight, GridBox.base, level, outward, deriv_quadHeight, quadHeight]
  · show ∀ (r : Fin 2), _
    intro r s hs
    obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩, -, h4⟩ := hook_turn_bounds hs
    rcases eq_or_lt_of_le hs.2 with rfl | h
    · refine ⟨?_, Or.inr ⟨true, (hook_isFree_iff _).2 rfl, rfl⟩⟩
      rw [(hookAcross_end r).1]
      have := feet_mem r
      constructor <;> linarith [this.1, this.2]
    · fin_cases r
      · refine ⟨by norm_num [hookAcross], Or.inl ?_⟩
        show hookHeight 0 s ∈ _
        rw [hw]
        exact ⟨by linarith [hs.1], by linarith⟩
      · exact ⟨⟨by show 0 < hookAcross 1 s; linarith, by show hookAcross 1 s < 40; linarith⟩,
          Or.inl ⟨by show 0 < hookHeight 1 s; linarith,
            lt_of_le_of_ne h1' fun h5 => h.ne (h4 h5)⟩⟩
  · obtain ⟨r, e⟩ := b
    obtain rfl : e = true := (hook_isFree_iff _).1 hb
    exact ⟨true, _, ⟨r, rfl⟩, rfl, rfl, (hookAcross_end r).1,
      (hookHeight_one r).trans (by norm_num [level]),
      mem_nhdsWithin_of_mem_nhds (hookAcross_end r).2⟩
  · cases top
    · exact ha.elim
    · obtain ⟨r, rfl⟩ := ha
      exact ⟨(r, true), (hook_isFree_iff _).2 rfl, (hookAcross_end r).1,
        (hookHeight_one r).trans (by norm_num [level])⟩

/-- **A coupon on the left leg of a cup.** -/
def hookDrawing (h : (U'ᘁ : C) ⟶ U) : Diagram Boundary.empty (feetEnds U U') :=
  ((hookCurves_isGood h).exists_diagram isCentred_empty (isCentred_feetEnds U U')).choose.ofShape _
    ((hookCurves_isGood h).exists_diagram isCentred_empty (isCentred_feetEnds U U')).choose_spec

theorem hookDrawing_isGridDrawing (h : (U'ᘁ : C) ⟶ U) :
    (hookDrawing h).IsGridDrawing hookAcross hookHeight hookBox where
  isFlat := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  strand_eq _ _ := rfl
  contDiff_height := contDiff_hookHeight
  plaque_eq c _ := Prod.ext rfl (square_gridCurves c _)
  box_pos _ := by norm_num [hookBox]

/-! ### The values -/

/-- The crossings of the top of a drawing whose two bands end over the feet. -/
theorem isCrossingList_top {D : Diagram Boundary.empty (feetEnds U U')}
    {u w : Fin D.graph.ribbons → ℝ → ℝ} {box : Fin D.graph.coupons → GridBox}
    (G : D.IsGridDrawing u w box) (e : Fin 2 → Fin D.graph.ribbons) (he : Function.Surjective e)
    (hu : ∀ r, ∀ᶠ s in 𝓝 (1 : ℝ), u (e r) s = 40 * feet r)
    (hw : ∀ r, w (e r) 1 = 40 ∧ ∀ s ∈ Icc (0 : ℝ) 1, w (e r) s = 40 → s = 1)
    (hd : ∀ r, 0 < deriv (w (e r)) 1) (hc : ∀ r, D.colouring.ribbon (e r) = ![U, U'] r)
    (hbox : ∀ c, (box c).bottom + (box c).height < 40) :
    D.IsCrossingList 1 [(e 0, 1), (e 1, 1)] ∧
      (feetEnds U U').pointList = [(e 0, (1 : ℝ)), (e 1, 1)].map fun p =>
        (((1 / 2 : ℝ), (D.strand p.1 p.2).2.1), ((1 : ℝ), (0 : ℝ)), D.crossEnd p) := by
  have hs : ∀ r, (D.strand (e r) 1).2.1 = feet r := fun r => by
    rw [G.strand_eq, (hu r).self_of_nhds]
    exact mul_div_cancel_left₀ _ (by norm_num)
  have hlt : feet 0 < feet 1 := strictMono_feet (by decide)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · have key : ∀ r, (1 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (D.strand (e r) 1).2.2 = 1 ∧
        (deriv (D.strand (e r)) 1).2.2 ≠ 0 ∧
        ∀ᶠ s in 𝓝[Icc 0 1] (1 : ℝ), (D.strand (e r) s).2.1 = (D.strand (e r) 1).2.1 := fun r => by
      refine ⟨⟨zero_le_one, le_rfl⟩, ?_, ?_, mem_nhdsWithin_of_mem_nhds ((hu r).mono fun s h => ?_)⟩
      · rw [G.strand_eq, (hw r).1]
        norm_num
      · rw [G.deriv_height]
        exact (div_pos (hd r) (by norm_num)).ne'
      · rw [hs, G.strand_eq, h]
        exact mul_div_cancel_left₀ _ (by norm_num)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> exact key _
  · intro r s hs1 h
    obtain ⟨r, rfl⟩ := he r
    rw [G.strand_eq, div_eq_iff (by norm_num), one_mul] at h
    obtain rfl := (hw r).2 s hs1 h
    fin_cases r <;> simp
  · simp [hs, hlt]
  · intro c q hq
    have := G.avoid (a := 40) (fun c => Or.inr (hbox c)) c q hq
    simpa using this
  · refine (pointList_placeBoundary strictMono_feet.injective feet_mem ![U, U'] (fun _ => true)
      strictMono_feet).trans ?_
    have key : ∀ r, D.crossEnd (e r, 1) = (![U, U'] r, true) := fun r => by
      refine Prod.ext (hc r) (decide_eq_true ?_)
      rw [G.deriv_height]
      exact div_pos (hd r) (by norm_num)
    simp [List.ofFn_succ, hs, key]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The band of the wide coupon. -/
theorem prong_band (f : 𝟙_ C ⟶ U ⊗ U') :
    listWhiskerLeft signedObj [] ((appIso signedObj [] []).hom ≫
      ((tensorListIso (C := C) signedObj []).inv ≫ f ≫
        (tensorListIso signedObj [(U, true), (U', true)]).hom) ▷ listObj signedObj [] ≫
          (appIso signedObj [(U, true), (U', true)] []).inv) =
      f ≫ U ◁ (ρ_ U').inv := by
  have e2 : ∀ p q : C × Bool, (tensorListIso signedObj [p, q]).hom =
      signedObj p ◁ (ρ_ (signedObj q)).inv := fun p q => by
    have h : tensorListIso signedObj [p, q] =
        whiskerLeftIso (signedObj p) (ρ_ (signedObj q)).symm := Iso.ext_inv (by
      show (signedObj p ◁ (signedObj q ◁ 𝟙 (𝟙_ C) ≫ (ρ_ (signedObj q)).hom)) ≫ 𝟙 _ = _
      simp)
    rw [h]
    rfl
  have e0 : (tensorListIso (C := C) signedObj []).inv = 𝟙 (𝟙_ C) := rfl
  rw [e2, e0]
  simp only [listWhiskerLeft, appIso_cons, appIso_nil, Iso.trans_inv, whiskerLeftIso_inv,
    Iso.symm_hom, Iso.symm_inv]
  dsimp only [signedObj, valuationObj, listObj, List.nil_append, List.cons_append]
  monoidal

/-- The value of the wide coupon between the words of the ends. -/
theorem planarValue_prongDrawing (hθ : TensorCat.IsRibbon θ) (f : 𝟙_ C ⟶ U ⊗ U') :
    planarValue hθ (prongDrawing f) isCentred_empty (isCentred_feetEnds U U') =
      (castIso signedObj colWord_empty).hom ≫
        (f ≫ U ◁ (ρ_ U').inv : 𝟙_ C ⟶ U ⊗ (U' ⊗ 𝟙_ C)) ≫
          (castIso signedObj (colWord_feetEnds U U')).inv := by
  set D := prongDrawing f
  have G := prongDrawing_isGridDrawing f
  have hw : ∀ s, quadHeight 30 10 0 s = 30 + 10 * s := fun s => by simp [quadHeight]
  obtain ⟨htop, hlist⟩ := isCrossingList_top G id Function.surjective_id
    (fun r => Filter.Eventually.of_forall fun _ => rfl)
    (fun r => ⟨by norm_num [quadHeight], fun s _ h => by rw [hw] at h; linarith⟩)
    (fun r => by norm_num [deriv_quadHeight]) (fun r => rfl) (fun c => by norm_num [prongBox])
  have hD : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  have v := G.value_coupon hθ (T := D) (a := 0) (b := 40) (by simpa using hD)
    (fun r s _ _ hd => by norm_num [deriv_quadHeight] at hd) (0 : Fin 1) (by norm_num [prongBox])
    (fun c => Or.inl (Subsingleton.elim (α := Fin 1) _ _)) isCentred_empty (isCentred_feetEnds U U')
    true (by simpa using htop) hlist rfl (p₀ := ((0 : Fin 2), false))
    (ps := [((1 : Fin 2), false)]) rfl [] [] [(U, true), (U', true)] []
    (Diagram.index_of_label (l := [(0 : Fin 2), 1]) (x := 0) (n := 0) (by decide)) rfl rfl
    colWord_empty (colWord_feetEnds U U') f rfl
  refine v.trans (congrArg (fun x => (castIso signedObj colWord_empty).hom ≫ x ≫
    (castIso signedObj (colWord_feetEnds U U')).inv) ?_)
  exact prong_band f

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The section above the turn of the cup. -/
theorem exists_hook_section (h : (U'ᘁ : C) ⟶ U) :
    (hookDrawing h).toSurface.IsCut (19 / 2 / 40) ∧
      ∃ Z, (hookDrawing h).IsLevelSection (19 / 2 / 40) Z [(1 : Fin 2), (1 : Fin 2)]
        [(U', false), (U', true)] := by
  obtain ⟨a, ha, ea⟩ := exists_quadHeight_eq (a := 10) (b := -15) (c := 45) (v := 19 / 2)
    (l := 1 / 50) (r := 1 / 15) (by norm_num) (Or.inr (by norm_num [quadHeight]))
  obtain ⟨b, hb, eb⟩ := exists_quadHeight_eq (a := 10) (b := -15) (c := 45) (v := 19 / 2)
    (l := 7 / 24) (r := 3 / 10) (by norm_num) (Or.inl (by norm_num [quadHeight]))
  simp only [mem_Ioo] at ha hb
  refine (hookDrawing_isGridDrawing h).exists_section ⟨by norm_num, by norm_num⟩ ?_
    [((1 : Fin 2), a, 8, false), ((1 : Fin 2), b, 32, true)] ?_ ?_ ?_
  · show ∀ c : Fin 1, _
    intro c
    exact Or.inl (by norm_num [hookBox])
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨⟨by linarith, by linarith⟩, ea, by
        simp [hookHeight, deriv_quadHeight]; linarith, ?_⟩
      filter_upwards [eventually_le_nhds (show a < 1 / 12 by linarith)] with s hs
      simp only [hookAcross, smoothStep_of_le (show (1 / 12 : ℝ) < 1 / 4 by norm_num) hs, mul_zero,
        add_zero]
    · refine ⟨⟨by linarith, by linarith⟩, eb, by
        simp [hookHeight, deriv_quadHeight]; linarith, ?_⟩
      filter_upwards [eventually_ge_nhds (show 1 / 4 < b by linarith)] with s hs
      simp only [hookAcross, smoothStep_of_ge (show (1 / 12 : ℝ) < 1 / 4 by norm_num) hs]
      norm_num
  · norm_num
  · show ∀ r : Fin 2, _
    intro r s hs e
    fin_cases r
    · simp only [hookHeight, quadHeight] at e
      linarith [hs.1]
    · rcases eq_or_eq_of_quadHeight (by norm_num) (show a ≠ b by linarith) ea eb e with rfl | rfl
        <;> simp

omit [Preadditive C] [MonoidalPreadditive C] in
variable (θ) in
/-- The bands of the cup and of the coupon on its leg. -/
theorem hook_bands (h : (U'ᘁ : C) ⟶ U) :
    listWhiskerLeft signedObj [] ((appIso signedObj [] []).hom ≫
      (valuation θ U').gen (.cup false) ▷ listObj signedObj [] ≫
        (appIso signedObj [(U', false), (U', true)] []).inv) ≫
    listWhiskerLeft signedObj []
      ((appIso signedObj [(U', false)] [(U', true)]).hom ≫
        ((tensorListIso signedObj [(U', false)]).inv ≫ h ≫
          (tensorListIso signedObj [(U, true)]).hom) ▷ listObj signedObj [(U', true)] ≫
          (appIso signedObj [(U, true)] [(U', true)]).inv) =
      ((TensorCat.twistedPairing θ U').coevaluation' ≫ h ▷ U') ≫ U ◁ (ρ_ U').inv := by
  have hc : (valuation θ U').gen (.cup false) =
      (TensorCat.twistedPairing θ U').coevaluation' ≫ (U'ᘁ : C) ◁ (ρ_ _).inv := rfl
  rw [hc, tensorListIso_singleton_hom]
  have e1 : ∀ p : C × Bool,
      (tensorListIso signedObj [p]).inv = (ρ_ (signedObj p)).hom := fun p => by
    have h1 : tensorListIso signedObj [p] = (ρ_ (signedObj p)).symm :=
      Iso.ext (tensorListIso_singleton_hom _ p)
    rw [h1]
    rfl
  rw [e1]
  simp only [listWhiskerLeft, appIso_cons, appIso_nil, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  dsimp only [signedObj, valuationObj, listObj, List.nil_append, List.cons_append]
  monoidal

/-- The value of the coupon on the leg of a cup between the words of the ends. -/
theorem planarValue_hookDrawing (hθ : TensorCat.IsRibbon θ) (h : (U'ᘁ : C) ⟶ U) :
    planarValue hθ (hookDrawing h) isCentred_empty (isCentred_feetEnds U U') =
      (castIso signedObj colWord_empty).hom ≫
        (((TensorCat.twistedPairing θ U').coevaluation' ≫ h ▷ U') ≫ U ◁ (ρ_ U').inv :
          𝟙_ C ⟶ U ⊗ (U' ⊗ 𝟙_ C)) ≫ (castIso signedObj (colWord_feetEnds U U')).inv := by
  set D := hookDrawing h
  have G := hookDrawing_isGridDrawing h
  have hA := isCentred_empty (C := C)
  have hB := isCentred_feetEnds U U'
  obtain ⟨cut, Z, hZ⟩ := exists_hook_section h
  have cut0 : D.toSurface.IsCut 0 := by simpa [level] using D.toSurface.isCut_level false
  have cut1 : D.toSurface.IsCut 1 := by simpa [level] using D.toSurface.isCut_level true
  have sec0 : (Boundary.empty : Boundary C).toSurface.IsSection D.toSurface.figure 0 := by
    simpa [level] using D.toSurface.isSection_level false
  have sec1 : (feetEnds U U').toSurface.IsSection D.toSurface.figure 1 := by
    simpa [level] using D.toSurface.isSection_level true
  have hD : IsPiece D D 0 1 := by
    rw [IsPiece, ← D.figure_toSurface, SurfaceDiagram.slabPart_figure]
  obtain ⟨T₀, hT₀⟩ := D.exists_piece cut0 cut le_rfl (by norm_num) (by norm_num) sec0 hZ.2.1
  obtain ⟨T₁, hT₁⟩ := D.exists_piece cut cut1 (by norm_num) (by norm_num) le_rfl hZ.2.1 sec1
  have w := hZ.2.2.choose_spec.2.2.2
  have v₀ := G.value_cup hθ (a := 0) (b := 19 / 2) (T := T₀) (by simpa using hT₀) (by norm_num)
    (show ∀ c : Fin 1, _ from fun c => Or.inl (by norm_num [hookBox]))
    (G.hasOneHorizontal (r₀ := (1 : Fin 2)) (s₀ := 1 / 6) rfl (by norm_num)
      (by norm_num [quadHeight])
      (by
        show ∀ r : Fin 2, _
        intro r s _ _ hd
        exact ⟨(hook_critical hd).1, (hook_critical hd).2.1⟩))
    hA hZ [] [] U' false colWord_empty w
    (Diagram.index_of_pair (l := [(1 : Fin 2), 1]) (n := 0) (by decide))
  obtain ⟨htop, hlist⟩ := isCrossingList_top G id Function.surjective_id
    (fun r => (hookAcross_end r).2) (fun r => ⟨hookHeight_one r, fun s hs h => by
      fin_cases r
      · simp only [Fin.mk_zero, id, hookHeight, quadHeight] at h
        linarith
      · exact (hook_turn_bounds hs).2.2.2 h⟩)
    (fun r => by fin_cases r <;> norm_num [hookHeight, deriv_quadHeight]) (fun r => rfl)
    (fun c => by norm_num [hookBox])
  have v₁ := G.value_coupon hθ (T := T₁) (a := 19 / 2) (b := 40) (by simpa using hT₁)
    (by
      show ∀ r : Fin 2, _
      intro r s _ hab hd
      linarith [hab.1, (hook_critical hd).2.2])
    (0 : Fin 1) (by norm_num [hookBox])
    (show ∀ c : Fin 1, _ from fun c => Or.inl (Subsingleton.elim (α := Fin 1) _ _))
    hZ.1 hB true (by simpa using htop) hlist rfl (p₀ := ((0 : Fin 2), false)) (ps := []) rfl
    [] [(U', false)] [(U, true)] [(U', true)]
    (Diagram.index_of_label (l := [(0 : Fin 2), 1]) (x := 0) (n := 0) (by decide))
    rfl rfl w (colWord_feetEnds U U') h rfl
  rw [planarValue_glue hθ (b := 19 / 2 / 40) (by norm_num) (by norm_num) hT₀ hT₁ hD hA hZ.1 hB,
    v₀, v₁]
  have key : ∀ {a b c a' b' c' : C} (i : a ≅ a') (j : b ≅ b') (l : c ≅ c') (x : a' ⟶ b')
      (y : b' ⟶ c'), (i.hom ≫ x ≫ j.inv) ≫ j.hom ≫ y ≫ l.inv = i.hom ≫ (x ≫ y) ≫ l.inv := by
    intros
    simp
  exact (key _ _ _ _ _).trans (congrArg (fun x => (castIso signedObj _).hom ≫ x ≫
    (castIso signedObj _).inv) (hook_bands θ h))

/-- **The two drawings have one value** if the wide coupon is the coevaluation followed by the
small one. -/
theorem presentedVal_hookDrawing (hθ : TensorCat.IsRibbon θ) (h : (U'ᘁ : C) ⟶ U) :
    (hookDrawing h).presentedVal hθ isCentred_empty (isCentred_feetEnds U U') =
      (prongDrawing (ModifiedTrace.twistedCoevaluation θ U' ≫ h ▷ U')).presentedVal hθ
        isCentred_empty (isCentred_feetEnds U U') := by
  have hc : ModifiedTrace.twistedCoevaluation θ U' =
      (TensorCat.twistedPairing θ U').coevaluation' :=
    ModifiedTrace.twistedCoevaluation_eq_coevaluation hθ U'
  have h1 := planarValue_hookDrawing hθ h
  rw [← hc, ← planarValue_prongDrawing hθ] at h1
  simpa [planarValue] using h1

end FurtherNotions.SurfaceGluing

end
