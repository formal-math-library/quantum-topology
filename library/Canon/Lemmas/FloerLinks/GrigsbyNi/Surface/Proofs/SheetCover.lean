/-
Lemmas only: the rounded surface of a square complex as pieces and bands.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.CircleMap
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.SquareChart
import Canon.Lemmas.FloerLinks.GrigsbyNi.Surface.SquareFrame
import Mathlib.Analysis.Convex.Contractible

/-!
# The pieces and bands of a rounded surface of squares

The rounded surface of a square complex is covered by one piece for each square, which reaches one
sixth past the inner sides.  Straightened, a piece is a star-shaped set of the plane and the band
in which it meets the piece across an inner side is convex, so both are contractible.

## Main results

* `FloerLinks.GrigsbyNi.SquareComplex.exists_sheetCover`: the pieces and bands.
-/

noncomputable section

open Set Grid.Cubical
open scoped RealInnerProductSpace

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection

/-- A set with a chart onto a contractible set of the plane is contractible. -/
theorem contractibleSpace_of_chart {X : Type*} [TopologicalSpace X] {S : Set X} {D : Set (ℝ × ℝ)}
    [ContractibleSpace D] (f : X → ℝ × ℝ) (g : ℝ × ℝ → X) (hf : Continuous f) (hg : Continuous g)
    (hfS : MapsTo f S D) (hgD : MapsTo g D S) (hgf : ∀ x ∈ S, g (f x) = x)
    (hfg : ∀ q ∈ D, f (g q) = q) : ContractibleSpace S :=
  Homeomorph.contractibleSpace (Y := D)
    { toFun := fun x => ⟨f x, hfS x.2⟩
      invFun := fun q => ⟨g q, hgD q.2⟩
      left_inv := fun x => Subtype.ext (hgf x x.2)
      right_inv := fun q => Subtype.ext (hfg q q.2)
      continuous_toFun := (hf.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (hg.comp continuous_subtype_val).subtype_mk _ }

namespace SquareComplex

variable {κ : Type} (C : SquareComplex κ) {δ r : ℝ}

/-- A bend is minus one, zero or one, at every side. -/
theorem bend_cases (t : κ) (k : Fin 4) :
    C.bend t k = -1 ∨ C.bend t k = 0 ∨ C.bend t k = 1 := by
  by_cases h : C.IsInner t k
  · exact (C.bend_spec h).1
  · refine .inr (.inl ?_)
    rw [bend, partner, dif_neg h]
    exact (C.frame t k).2.2.2.2.2

/-- The distance from a side is continuous. -/
theorem continuous_sideDist (t : κ) (k : Fin 4) : Continuous (C.sideDist t k) := by
  unfold sideDist
  fun_prop

/-- The height over a square is continuous. -/
theorem continuous_squareHeight (t : κ) : Continuous (C.squareHeight t) := by
  unfold squareHeight
  fun_prop

/-- The straightened distance from a side is continuous. -/
theorem continuous_bentDist (t : κ) (k : Fin 4) :
    Continuous fun x => C.sideDist t k x - C.bend t k * C.squareHeight t x :=
  (C.continuous_sideDist t k).sub ((C.continuous_squareHeight t).const_mul _)

/-- **Across an inner side** the functions are the same. -/
theorem across_eq (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t : κ} {k : Fin 4} (hi : C.IsInner t k)
    {x : PolyLink.R3} (hg : 0 < C.level δ t x) (hy : C.sideDist t k x ≤ 1 / 2)
    (hy' : C.sideDist (C.partner t k).1 (C.partner t k).2 x ≤ 1 / 2)
    (hz : |C.squareHeight t x| ≤ 1 / 3) (hz' : |C.squareHeight (C.partner t k).1 x| ≤ 1 / 3) :
    C.level δ (C.partner t k).1 x = C.level δ t x ∧
      C.height δ (C.partner t k).1 x = C.height δ t x := by
  have hA : decide (C.IsInner t k) = true := decide_eq_true hi
  have hA' : decide (C.IsInner (C.partner t k).1 (C.partner t k).2) = true :=
    decide_eq_true (C.isInner_partner hi)
  obtain ⟨e₁, e₂, e₃⟩ := C.coordinates_partner hi x
  obtain ⟨-, ⟨ha, ha'⟩, -, hlev⟩ := side_of_pos_level hδ hδ' (C.isSideDistances t x) hg hy
  have hl : C.level δ (C.partner t k).1 x = C.level δ t x := by
    rw [level, sheetLevel_eq_side hδ hδ' (C.isSideDistances _ x) hA' hy'
      (by simp only [e₃]; linarith) (by simp only [e₃]; linarith), level, hlev]
    simp only [e₃]
    rw [min_comm]
    congr 2 <;> ring
  refine ⟨hl, ?_⟩
  have hε : ∀ u i, |C.bend u i| ≤ 1 := fun u i => by
    rcases C.bend_cases u i with h | h | h <;> simp [h]
  rw [height, height, sheetHeight_eq_side hδ hδ' (C.isSideDistances t x) (hε t) hz hA hy
    (show -(1 / 8) ≤ C.level δ t x by linarith),
    sheetHeight_eq_side hδ hδ' (C.isSideDistances _ x) (hε _) hz' hA' hy'
      (show -(1 / 8) ≤ C.level δ _ x by linarith)]
  simp only [C.bend_partner hi, e₁, e₂]
  exact sheetHeight_across (C.bend_cases t k) δ _ _

/-- Two squares near one point of positive level are neighbours there. -/
theorem exists_side_of_mem (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) {t s : κ} (hne : t ≠ s)
    {x : PolyLink.R3} (ht : x ∈ C.closedBox t) (hs : x ∈ C.closedBox s)
    (hg : 0 < C.level δ t x) :
    ∃ k, C.IsInner t k ∧ (C.partner t k).1 = s ∧ C.sideDist t k x ≤ 1 / 3 ∧
      C.sideDist s (C.partner t k).2 x ≤ 1 / 3 ∧ C.level δ s x = C.level δ t x ∧
      C.height δ s x = C.height δ t x := by
  obtain ⟨k, hi, hk⟩ | ⟨hlow, -⟩ := C.adjacent_or_low hδ hδ' hne ht hs
  swap; · linarith
  subst hk
  obtain ⟨e₁, e₂, -⟩ := C.coordinates_partner hi x
  have hy := hs.1 (C.partner t k).2
  obtain ⟨hz₁, hz₂⟩ := abs_le.1 ht.2
  obtain ⟨hz₁', hz₂'⟩ := abs_le.1 hs.2
  have hk := ht.1 k
  rw [e₁] at hy
  rw [e₂] at hz₁' hz₂'
  have key : C.sideDist t k x ≤ 1 / 3 ∧
      C.sideDist (C.partner t k).1 (C.partner t k).2 x ≤ 1 / 3 := by
    rw [e₁]
    rcases C.bend_cases t k with h | h | h <;> rw [h] at hy hz₁' hz₂' ⊢ <;>
      norm_num at hy hz₁' hz₂' ⊢ <;> constructor <;> linarith
  obtain ⟨hl, hh⟩ := C.across_eq hδ hδ' hi hg (by linarith [key.1]) (by linarith [key.2]) ht.2 hs.2
  exact ⟨k, hi, rfl, key.1, key.2, hl, hh⟩

/-- At every square near it a point of the rounded surface satisfies its equations. -/
theorem eqs_of_mem_sheet (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r) {x : PolyLink.R3} {s : κ}
    (h : ∃ t, x ∈ C.box t ∧ C.height δ t x = 0 ∧ r ≤ C.level δ t x) (hs : x ∈ C.closedBox s) :
    C.height δ s x = 0 ∧ r ≤ C.level δ s x := by
  obtain ⟨t, ht, hh, hl⟩ := h
  rcases eq_or_ne t s with rfl | hne
  · exact ⟨hh, hl⟩
  · obtain ⟨k, -, -, -, -, el, eh⟩ :=
      C.exists_side_of_mem hδ hδ' hne (C.box_subset_closedBox t ht) hs (by linarith)
    exact ⟨eh.trans hh, el ▸ hl⟩

/-- The piece of the rounded surface at a square: up to one sixth past its inner sides. -/
def sheetPiece (δ r : ℝ) (t : κ) : Set PolyLink.R3 :=
  {x | x ∈ C.box t ∧ C.height δ t x = 0 ∧ r ≤ C.level δ t x ∧
    ∀ k, C.IsInner t k → -(1 / 6) < C.sideDist t k x - C.bend t k * C.squareHeight t x}

/-- The band of the rounded surface at a side: up to one sixth to both sides of it. -/
def sheetBand (δ r : ℝ) (t : κ) (k : Fin 4) : Set PolyLink.R3 :=
  {x | x ∈ C.box t ∧ C.height δ t x = 0 ∧ r ≤ C.level δ t x ∧ C.sideDist t k x < 1 / 2 ∧
    |C.sideDist t k x - C.bend t k * C.squareHeight t x| < 1 / 6}

/-- A band lies in the piece of its square. -/
theorem sheetBand_subset_piece (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r) (t : κ) (k : Fin 4) :
    C.sheetBand δ r t k ⊆ C.sheetPiece δ r t := by
  rintro x ⟨hb, hh, hl, hy, hw⟩
  refine ⟨hb, hh, hl, fun i _ => ?_⟩
  rcases eq_or_ne i k with rfl | hne
  · exact (abs_lt.1 hw).1
  · have := (side_of_pos_level hδ hδ' (C.isSideDistances t x) (hr.trans_le hl) hy.le).2.2.1 i hne
    have hε : ∀ i, |C.bend t i| ≤ 1 := fun i => by
      rcases C.bend_cases t i with h | h | h <;> simp [h]
    have := le_sub_mul (y := fun i => C.sideDist t i x) hε hδ' hb.2 (i := i)
      (by linarith)
    linarith

/-- A band lies in the band across. -/
theorem sheetBand_subset_partner (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r) {t : κ} {k : Fin 4}
    (hi : C.IsInner t k) : C.sheetBand δ r t k ⊆
      C.sheetBand δ r (C.partner t k).1 (C.partner t k).2 := by
  rintro x ⟨hb, hh, hl, hy, hw⟩
  have hg : 0 < C.level δ t x := hr.trans_le hl
  obtain ⟨e₁, e₂, e₃⟩ := C.coordinates_partner hi x
  obtain ⟨hw₁, hw₂⟩ := abs_lt.1 hw
  have hε : ∀ i, |C.bend t i| ≤ 1 := fun i => by
    rcases C.bend_cases t i with h | h | h <;> simp [h]
  have hA : decide (C.IsInner t k) = true := decide_eq_true hi
  have heq : C.squareHeight t x = C.bend t k *
      bendProfile δ (C.sideDist t k x - C.bend t k * C.squareHeight t x) := by
    have := hh
    rw [height, sheetHeight_eq_side hδ hδ' (C.isSideDistances t x) hε hb.2.le hA hy.le
      (show -(1 / 8) ≤ C.level δ t x by linarith)] at this
    linarith
  set e := C.bend t k
  set y := C.sideDist t k x
  set z := C.squareHeight t x
  set b := bendProfile δ (y - e * z) with hbdef
  obtain ⟨hb₀, hb₁, hb₂⟩ := bendProfile_bounds hδ (y - e * z)
  rw [← hbdef] at hb₀ hb₁ hb₂
  have hsum : y - e * z + b < 1 / 6 + 1 / 16 := by
    rcases le_or_gt δ (y - e * z) with h | h
    · rw [hbdef, bendProfile_of_le hδ h]; linarith
    · rcases abs_cases (y - e * z) with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] at hb₂ <;> linarith
  have hb₃ : b < 1 / 4 := by linarith
  have hy' : -(1 / 6) - 1 / 100 < C.sideDist (C.partner t k).1 (C.partner t k).2 x ∧
      C.sideDist (C.partner t k).1 (C.partner t k).2 x < 1 / 4 ∧
      |C.squareHeight (C.partner t k).1 x| < 1 / 3 ∧
      C.sideDist (C.partner t k).1 (C.partner t k).2 x - e * C.squareHeight (C.partner t k).1 x =
        -(y - e * z) := by
    rw [e₁, e₂, abs_lt]
    rcases C.bend_cases t k with h | h | h <;> rw [show e = _ from h] at * <;>
      norm_num at heq hb₀ hb₁ hw₁ hw₂ hsum hb₃ ⊢ <;>
      (repeat' apply And.intro) <;> linarith
  obtain ⟨-, ⟨ha, ha'⟩, -⟩ := side_of_pos_level hδ hδ' (C.isSideDistances t x) hg hy.le
  obtain ⟨hl', hh'⟩ := C.across_eq hδ hδ' hi hg hy.le (by linarith [hy'.2.1]) hb.2.le hy'.2.2.1.le
  obtain ⟨h₁, h₂⟩ := (C.isSideDistances (C.partner t k).1 x).around (C.partner t k).2
  refine ⟨⟨fun i => ?_, hy'.2.2.1⟩, hh'.trans hh, hl' ▸ hl, by linarith [hy'.2.1], ?_⟩
  · obtain rfl | rfl | rfl | rfl := fin_four_cases (C.partner t k).2 i <;> linarith [hy'.1]
  · rw [C.bend_partner hi, hy'.2.2.2, abs_neg]
    exact hw

/-- A band is the band across. -/
theorem sheetBand_partner (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r) {t : κ} {k : Fin 4}
    (hi : C.IsInner t k) :
    C.sheetBand δ r (C.partner t k).1 (C.partner t k).2 = C.sheetBand δ r t k := by
  refine Subset.antisymm ?_ (C.sheetBand_subset_partner hδ hδ' hr hi)
  have := C.sheetBand_subset_partner hδ hδ' hr (C.isInner_partner hi)
  rwa [C.partner_partner hi] at this

/-- **Two pieces meet in bands.** -/
theorem exists_band_of_mem_pieces (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r) {t s : κ}
    (hne : t ≠ s) {x : PolyLink.R3} (ht : x ∈ C.sheetPiece δ r t) (hs : x ∈ C.sheetPiece δ r s) :
    ∃ k, C.IsInner t k ∧ (C.partner t k).1 = s ∧ x ∈ C.sheetBand δ r t k := by
  obtain ⟨k, hi, hk, hy, hy', -, -⟩ := C.exists_side_of_mem hδ hδ' hne
    (C.box_subset_closedBox t ht.1) (C.box_subset_closedBox s hs.1) (hr.trans_le ht.2.2.1)
  subst hk
  refine ⟨k, hi, rfl, ht.1, ht.2.1, ht.2.2.1, by linarith, abs_lt.2 ⟨ht.2.2.2 k hi, ?_⟩⟩
  obtain ⟨e₁, e₂, -⟩ := C.coordinates_partner hi x
  have := hs.2.2.2 _ (C.isInner_partner hi)
  rw [C.bend_partner hi, e₁, e₂] at this
  rcases C.bend_cases t k with h | h | h <;> rw [h] at this ⊢ <;> norm_num at this ⊢ <;> linarith

/-- Bands at different sides are apart, unless these are across from each other. -/
theorem sheetBand_disjoint (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r) {t s : κ} {k l : Fin 4}
    (hl : C.IsInner s l) (hne : (t, k) ≠ (s, l)) (hne' : C.partner t k ≠ (s, l)) :
    Disjoint (C.sheetBand δ r t k) (C.sheetBand δ r s l) := by
  rw [Set.disjoint_left]
  rintro x ⟨hb, -, hg, hy, -⟩ ⟨hb', -, hg', hy', -⟩
  have huniq : ∀ {u : κ} {i j : Fin 4}, r ≤ C.level δ u x → C.sideDist u i x ≤ 1 / 2 →
      C.sideDist u j x ≤ 1 / 2 → j = i := fun {u i j} h h₁ h₂ => by
    by_contra hji
    linarith [(side_of_pos_level hδ hδ' (C.isSideDistances u x) (hr.trans_le h) h₁).2.2.1 j hji]
  rcases eq_or_ne t s with rfl | hts
  · exact hne (by rw [huniq hg hy.le hy'.le])
  · obtain ⟨j, -, hj, hyj, hyj', -⟩ := C.exists_side_of_mem hδ hδ' hts
      (C.box_subset_closedBox t hb) (C.box_subset_closedBox s hb') (hr.trans_le hg)
    obtain rfl := huniq hg hy.le (show C.sideDist t j x ≤ 1 / 2 by linarith)
    exact hne' (Prod.ext hj (huniq hg' hy'.le (by linarith)))

/-- The straightened plane coordinates at a square. -/
def flatChart (δ : ℝ) (t : κ) (x : PolyLink.R3) : ℝ × ℝ :=
  let c := flatSide δ (fun k => decide (C.IsInner t k)) (C.bend t)
    (fun k => C.sideDist t k x) (C.squareHeight t x)
  (c 3, c 0)

/-- The point of the sheet at a square over plane coordinates. -/
def sheetPoint (δ : ℝ) (t : κ) (q : ℝ × ℝ) : PolyLink.R3 :=
  let y := bentSide δ (fun k => decide (C.IsInner t k)) (C.bend t) (planeDist q)
  (3 : ℝ) • latticePoint (C.corner t 0) + y 3 • C.along t 0 + y 0 • C.inward t 0 +
    bentHeight δ (fun k => decide (C.IsInner t k)) (C.bend t) (planeDist q) • C.normal t

/-- The straightened coordinates are continuous. -/
theorem continuous_flatChart (δ : ℝ) (t : κ) : Continuous (C.flatChart δ t) := by
  have h₁ := (contDiff_bendProfile δ).continuous
  have h₂ := C.continuous_squareHeight t
  have h₃ := C.continuous_sideDist t
  have hS : ∀ i, Continuous fun x => sideShift δ (fun k => decide (C.IsInner t k)) (C.bend t)
      (fun j => C.sideDist t j x - C.bend t j * C.squareHeight t x) i := fun i => by
    by_cases h : C.IsInner t i <;> simp only [sideShift, h, decide_true, decide_false,
      cond_true, cond_false]
    · exact continuous_const.mul (h₁.comp (C.continuous_bentDist t i))
    · exact continuous_const
  unfold flatChart flatSide
  exact (((h₃ 3).sub (hS 3)).add (hS _)).prodMk (((h₃ 0).sub (hS 0)).add (hS _))

/-- The point over plane coordinates depends on them continuously. -/
theorem continuous_sheetPoint (δ : ℝ) (t : κ) : Continuous (C.sheetPoint δ t) := by
  have h₁ := (contDiff_bendProfile δ).continuous
  have hp : ∀ i, Continuous fun q : ℝ × ℝ => planeDist q i := fun i => by
    fin_cases i <;> simp only [planeDist] <;> fun_prop
  have hS : ∀ i, Continuous fun q =>
      sideShift δ (fun k => decide (C.IsInner t k)) (C.bend t) (planeDist q) i := fun i => by
    by_cases h : C.IsInner t i <;> simp only [sideShift, h, decide_true, decide_false,
      cond_true, cond_false]
    · exact continuous_const.mul (h₁.comp (hp i))
    · exact continuous_const
  have hy : ∀ i, Continuous fun q =>
      bentSide δ (fun k => decide (C.IsInner t k)) (C.bend t) (planeDist q) i :=
    fun i => ((hp i).add (hS i)).sub (hS _)
  have hz : Continuous fun q =>
      bentHeight δ (fun k => decide (C.IsInner t k)) (C.bend t) (planeDist q) := by
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases h : C.IsInner t i <;> simp only [h, decide_true, decide_false, cond_true, cond_false]
    · exact continuous_const.mul (h₁.comp (hp i))
    · exact continuous_const
  exact ((continuous_const.add ((hy 3).smul continuous_const)).add
    ((hy 0).smul continuous_const)).add (hz.smul continuous_const)

/-- The coordinates of the point over plane coordinates. -/
theorem coordinates_sheetPoint (δ : ℝ) (t : κ) (q : ℝ × ℝ) :
    (fun i => C.sideDist t i (C.sheetPoint δ t q)) =
        bentSide δ (fun k => decide (C.IsInner t k)) (C.bend t) (planeDist q) ∧
      C.squareHeight t (C.sheetPoint δ t q) =
        bentHeight δ (fun k => decide (C.IsInner t k)) (C.bend t) (planeDist q) := by
  obtain ⟨h₃, h₀, hz⟩ := C.coordinates_eq t 0 (x := C.sheetPoint δ t q) rfl
  refine ⟨(C.isSideDistances t _).ext (fun i => ?_) h₀ h₃, hz⟩
  simp only [bentSide, (fin_four_add i).2.2.2.2.2.1, isSideDistances_planeDist q i]
  ring

/-- The point over a point of the flattened sheet lies on the piece. -/
theorem sheetPoint_mem (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r) {t : κ} {q : ℝ × ℝ}
    (hq : r ≤ sheetLevel δ (fun k => decide (C.IsInner t k)) (planeDist q) ∧
      ∀ i, decide (C.IsInner t i) = true → -(1 / 6) < planeDist q i) :
    C.sheetPoint δ t q ∈ C.sheetPiece δ r t ∧ C.flatChart δ t (C.sheetPoint δ t q) = q ∧
      C.level δ t (C.sheetPoint δ t q) =
        sheetLevel δ (fun k => decide (C.IsInner t k)) (planeDist q) ∧
      ∀ k, planeDist q k < 1 / 6 → C.sideDist t k (C.sheetPoint δ t q) < 1 / 2 ∧
        C.sideDist t k (C.sheetPoint δ t q) -
          C.bend t k * C.squareHeight t (C.sheetPoint δ t q) = planeDist q k := by
  obtain ⟨ey, ez⟩ := C.coordinates_sheetPoint δ t q
  obtain ⟨-, hbox, hz, hh, hl, hflat, hlow, hside⟩ := bentSide_spec hδ hδ'
    (isSideDistances_planeDist q) (C.bend_cases t) hq.2 (hr.trans_le hq.1)
  rw [← ey, ← ez] at hflat hlow hside hh
  rw [← ey] at hbox hl
  rw [← ez] at hz
  refine ⟨⟨⟨hbox, hz⟩, hh, hq.1.trans_eq hl.symm, fun k hk => hlow k (decide_eq_true hk)⟩, ?_, hl,
    fun k hk => ⟨(hside k hk).2, (hside k hk).1⟩⟩
  simp only [flatChart, hflat]
  simp [planeDist]

/-- The straightened coordinates of a point of the piece are on the flattened sheet. -/
theorem flatChart_mem (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r) {t : κ} {x : PolyLink.R3}
    (hx : x ∈ C.sheetPiece δ r t) :
    (r ≤ sheetLevel δ (fun k => decide (C.IsInner t k)) (planeDist (C.flatChart δ t x)) ∧
      ∀ i, decide (C.IsInner t i) = true → -(1 / 6) < planeDist (C.flatChart δ t x) i) ∧
      C.sheetPoint δ t (C.flatChart δ t x) = x ∧
      ∀ k, C.sideDist t k x ≤ 1 / 2 → planeDist (C.flatChart δ t x) k =
        C.sideDist t k x - C.bend t k * C.squareHeight t x := by
  obtain ⟨hb, hh, hl, hlow⟩ := hx
  obtain ⟨hcd, hlev, hbent, hzz, hnear, hfar⟩ := flatSide_spec hδ hδ' (C.isSideDistances t x)
    (C.bend_cases t) hb.2 hh (hr.trans_le hl)
  have hplane : planeDist (C.flatChart δ t x) = flatSide δ (fun k => decide (C.IsInner t k))
      (C.bend t) (fun k => C.sideDist t k x) (C.squareHeight t x) :=
    (isSideDistances_planeDist _).ext hcd rfl rfl
  rw [hplane]
  refine ⟨⟨hl.trans_eq hlev.symm, fun i hi => ?_⟩, ?_, fun k hk => hnear k hk⟩
  · rcases le_or_gt (C.sideDist t i x) (1 / 2) with h | h
    · rw [hnear i h]
      exact hlow i (of_decide_eq_true hi)
    · exact hfar i h
  · rw [sheetPoint, hplane, hbent, hzz]
    exact (C.eq_coordinates t 0 x).symm

/-- **A piece is contractible.** -/
theorem contractibleSpace_sheetPiece (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r)
    (hr' : r ≤ 1 / 4) (t : κ) : ContractibleSpace (C.sheetPiece δ r t) := by
  set A := fun k => decide (C.IsInner t k)
  set D := {q : ℝ × ℝ | r ≤ sheetLevel δ A (planeDist q) ∧
    ∀ i, A i = true → -(1 / 6) < planeDist q i}
  have : ContractibleSpace D :=
    (starConvex_flatSheet hδ hδ' A r).contractibleSpace ⟨_, middle_mem_flatSheet hδ hδ' A hr'⟩
  exact contractibleSpace_of_chart (D := D) (C.flatChart δ t) (C.sheetPoint δ t)
    (C.continuous_flatChart δ t)
    (C.continuous_sheetPoint δ t) (fun x hx => (C.flatChart_mem hδ hδ' hr hx).1)
    (fun q hq => (C.sheetPoint_mem hδ hδ' hr hq).1)
    (fun x hx => (C.flatChart_mem hδ hδ' hr hx).2.1)
    (fun q hq => (C.sheetPoint_mem hδ hδ' hr hq).2.1)

/-- **A band is contractible.** -/
theorem contractibleSpace_sheetBand (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r)
    (hr' : r ≤ 3 / 16) {t : κ} {k : Fin 4} (hi : C.IsInner t k) :
    ContractibleSpace (C.sheetBand δ r t k) := by
  set A := fun i => decide (C.IsInner t i) with hAdef
  have hA : A k = true := decide_eq_true hi
  set D := {q : ℝ × ℝ | r ≤ sheetLevel δ A (planeDist q) ∧ |planeDist q k| < 1 / 6}
  have := (convex_flatBand hδ hδ' hA hr).contractibleSpace (nonempty_flatBand hδ hδ' hA hr')
  have hD : ∀ q ∈ D, r ≤ sheetLevel δ A (planeDist q) ∧
      ∀ i, A i = true → -(1 / 6) < planeDist q i := fun q hq => by
    refine ⟨hq.1, fun i _ => ?_⟩
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hq.2
    rcases eq_or_ne i k with rfl | hne
    · exact h₁
    · linarith [(side_of_pos_level hδ hδ' (isSideDistances_planeDist q) (hr.trans_le hq.1)
        (show planeDist q k ≤ 1 / 2 by linarith)).2.2.1 i hne]
  refine contractibleSpace_of_chart (D := D) (C.flatChart δ t) (C.sheetPoint δ t)
    (C.continuous_flatChart δ t) (C.continuous_sheetPoint δ t) (fun x hx => ?_) (fun q hq => ?_)
    (fun x hx => (C.flatChart_mem hδ hδ' hr (C.sheetBand_subset_piece hδ hδ' hr t k hx)).2.1)
    (fun q hq => (C.sheetPoint_mem hδ hδ' hr (hD q hq)).2.1)
  · obtain ⟨⟨h₁, -⟩, -, h₂⟩ :=
      C.flatChart_mem hδ hδ' hr (C.sheetBand_subset_piece hδ hδ' hr t k hx)
    refine ⟨h₁, ?_⟩
    rw [h₂ k hx.2.2.2.1.le]
    exact hx.2.2.2.2
  · obtain ⟨⟨hb, hh, hl, -⟩, -, -, hside⟩ := C.sheetPoint_mem hδ hδ' hr (hD q hq)
    obtain ⟨hy, hw⟩ := hside k (abs_lt.1 hq.2).2
    exact ⟨hb, hh, hl, hy, hw.symm ▸ hq.2⟩

/-- Every point of the rounded surface is on a piece. -/
theorem exists_mem_sheetPiece (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r) {x : PolyLink.R3}
    (h : ∃ t, x ∈ C.box t ∧ C.height δ t x = 0 ∧ r ≤ C.level δ t x) :
    ∃ t, x ∈ C.sheetPiece δ r t := by
  obtain ⟨t, hb, hh, hl⟩ := h
  by_cases hall : ∀ k, C.IsInner t k →
      -(1 / 6) < C.sideDist t k x - C.bend t k * C.squareHeight t x
  · exact ⟨t, hb, hh, hl, hall⟩
  push Not at hall
  obtain ⟨k, hi, hw⟩ := hall
  have hg : 0 < C.level δ t x := hr.trans_le hl
  obtain ⟨hz₁, hz₂⟩ := abs_lt.1 hb.2
  have hyk := hb.1 k
  have hy : C.sideDist t k x ≤ 1 / 2 := by
    rcases C.bend_cases t k with h | h | h <;> rw [h] at hw <;> linarith
  have hε : ∀ i, |C.bend t i| ≤ 1 := fun i => by
    rcases C.bend_cases t i with h | h | h <;> simp [h]
  have hh' := hh
  rw [height, sheetHeight_eq_side hδ hδ' (C.isSideDistances t x) hε hb.2.le (decide_eq_true hi) hy
    (show -(1 / 8) ≤ C.level δ t x by linarith), bendProfile_of_le_neg hδ (by linarith)] at hh'
  obtain ⟨e₁, e₂, e₃⟩ := C.coordinates_partner hi x
  have hs : 1 / 6 ≤ C.sideDist (C.partner t k).1 (C.partner t k).2 x ∧
      C.sideDist (C.partner t k).1 (C.partner t k).2 x < 1 / 3 ∧
      C.squareHeight (C.partner t k).1 x = 0 := by
    rw [e₁, e₂]
    rcases C.bend_cases t k with h | h | h <;> rw [h] at hw hh' ⊢ <;> norm_num at hw hh' ⊢ <;>
      refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨-, ⟨ha, ha'⟩, -⟩ := side_of_pos_level hδ hδ' (C.isSideDistances t x) hg hy
  obtain ⟨hl', hheq⟩ := C.across_eq hδ hδ' hi hg hy (by linarith) hb.2.le
    (by rw [hs.2.2]; norm_num)
  obtain ⟨h₁, h₂⟩ := (C.isSideDistances (C.partner t k).1 x).around (C.partner t k).2
  have hpos : ∀ i, 0 < C.sideDist (C.partner t k).1 i x := fun i => by
    obtain rfl | rfl | rfl | rfl := fin_four_cases (C.partner t k).2 i <;> linarith [hs.1, hs.2.1]
  refine ⟨_, ⟨fun i => by linarith [hpos i], by rw [hs.2.2]; norm_num⟩, hheq.trans hh, hl' ▸ hl,
    fun i _ => ?_⟩
  rw [hs.2.2, mul_zero, sub_zero]
  linarith [hpos i]

variable [Fintype κ]

open Classical in
/-- **The pieces and bands of the rounded surface** of a square complex: all that the bound on
its Euler characteristic needs, except maps to the circle without lifts. -/
theorem exists_sheetCover (hδ : 0 < δ) (hδ' : δ ≤ 1 / 32) (hr : 0 < r) (hr' : r ≤ 1 / 16) :
    let X := {x | ∃ t, x ∈ C.box t ∧ C.height δ t x = 0 ∧ r ≤ C.level δ t x}
    ∃ (I : Type) (_ : Fintype I) (O : κ → Set PolyLink.R3) (M : I → Set PolyLink.R3)
      (u v : I → κ),
      (∀ t, ∃ W, IsOpen W ∧ O t = X ∩ W) ∧ (∀ x ∈ X, ∃ t, x ∈ O t) ∧
      (∀ t, ContractibleSpace (O t)) ∧ (∀ e, ∃ W, IsOpen W ∧ M e = X ∩ W) ∧
      (Pairwise fun e e' => Disjoint (M e) (M e')) ∧ (∀ e, ContractibleSpace (M e)) ∧
      (∀ e, u e ≠ v e) ∧ (∀ e, M e ⊆ O (u e) ∩ O (v e)) ∧
      (∀ i j x, i ≠ j → x ∈ O i → x ∈ O j →
        ∃ e, x ∈ M e ∧ (u e = i ∧ v e = j ∨ u e = j ∧ v e = i)) ∧
      2 * Fintype.card I = (Finset.univ.filter fun p : κ × Fin 4 => C.IsInner p.1 p.2).card ∧
      ∀ t, ∃ x ∈ O t, x ∈ C.box t ∧ C.level δ t x = r := by
  intro X
  let n := Fintype.equivFin κ
  let I := {p : κ × Fin 4 // C.IsInner p.1 p.2 ∧ n p.1 < n (C.partner p.1 p.2).1}
  refine ⟨I, inferInstance, C.sheetPiece δ r, fun e => C.sheetBand δ r e.1.1 e.1.2,
    fun e => e.1.1, fun e => (C.partner e.1.1 e.1.2).1, fun t => ?_,
    fun x hx => C.exists_mem_sheetPiece hδ hδ' hr hx,
    fun t => C.contractibleSpace_sheetPiece hδ hδ' hr (by linarith) t, fun e => ?_, ?_,
    fun e => C.contractibleSpace_sheetBand hδ hδ' hr (by linarith) e.2.1,
    fun e => (C.partner_spec e.2.1).1.symm,
    fun e => subset_inter (C.sheetBand_subset_piece hδ hδ' hr _ _)
      ((C.sheetBand_partner hδ hδ' hr e.2.1).symm.subset.trans
        (C.sheetBand_subset_piece hδ hδ' hr _ _)),
    ?_, ?_, fun t => ?_⟩
  · refine ⟨C.box t ∩ ⋂ k, {x | C.IsInner t k →
      -(1 / 6) < C.sideDist t k x - C.bend t k * C.squareHeight t x},
      (C.isOpen_box t).inter (isOpen_iInter_of_finite fun k => ?_), Set.ext fun x => ⟨?_, ?_⟩⟩
    · by_cases hk : C.IsInner t k
      · simp only [hk, forall_true_left]
        exact isOpen_lt continuous_const (C.continuous_bentDist t k)
      · simp [hk]
    · rintro ⟨hb, hh, hl, hw⟩
      exact ⟨⟨t, hb, hh, hl⟩, hb, mem_iInter.2 hw⟩
    · rintro ⟨hx, hb, hw⟩
      obtain ⟨hh, hl⟩ := C.eqs_of_mem_sheet hδ hδ' hr hx (C.box_subset_closedBox t hb)
      exact ⟨hb, hh, hl, mem_iInter.1 hw⟩
  · obtain ⟨⟨t, k⟩, -⟩ := e
    refine ⟨C.box t ∩ ({x | C.sideDist t k x < 1 / 2} ∩
      {x | |C.sideDist t k x - C.bend t k * C.squareHeight t x| < 1 / 6}),
      (C.isOpen_box t).inter ((isOpen_lt (C.continuous_sideDist t k) continuous_const).inter
        (isOpen_lt (C.continuous_bentDist t k).abs continuous_const)), Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨hb, hh, hl, hy, hw⟩
      exact ⟨⟨t, hb, hh, hl⟩, hb, hy, hw⟩
    · rintro ⟨hx, hb, hy, hw⟩
      obtain ⟨hh, hl⟩ := C.eqs_of_mem_sheet hδ hδ' hr hx (C.box_subset_closedBox t hb)
      exact ⟨hb, hh, hl, hy, hw⟩
  · intro e e' hne
    refine C.sheetBand_disjoint hδ hδ' hr e'.2.1 (fun h => hne (Subtype.ext h)) fun h => ?_
    have h' := C.partner_partner e.2.1
    rw [h] at h'
    have h₁ := e.2.2
    have h₂ := e'.2.2
    rw [h] at h₁
    rw [h'] at h₂
    exact lt_asymm h₁ h₂
  · intro t s x hts ht hs
    obtain ⟨k, hi, hk, hx⟩ := C.exists_band_of_mem_pieces hδ hδ' hr hts ht hs
    subst hk
    rcases lt_or_gt_of_ne (n.injective.ne hts) with h | h
    · exact ⟨⟨(t, k), hi, h⟩, hx, .inl ⟨rfl, rfl⟩⟩
    · refine ⟨⟨C.partner t k, C.isInner_partner hi, by rwa [C.partner_partner hi]⟩,
        (C.sheetBand_partner hδ hδ' hr hi).symm.subset hx,
        .inr ⟨rfl, by simp only [C.partner_partner hi]⟩⟩
  · set P := Finset.univ.filter fun p : κ × Fin 4 => C.IsInner p.1 p.2
    set Q := P.filter fun p => n p.1 < n (C.partner p.1 p.2).1
    have hI : Fintype.card I = Q.card := by
      rw [Fintype.card_subtype]
      exact congrArg Finset.card (by ext p; simp [Q, P])
    have hQ : Q.card = (P.filter fun p => ¬n p.1 < n (C.partner p.1 p.2).1).card := by
      refine Finset.card_bij' (fun p _ => C.partner p.1 p.2) (fun p _ => C.partner p.1 p.2)
        (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_)
      all_goals simp only [Q, P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      · exact ⟨C.isInner_partner hp.1, by rw [C.partner_partner hp.1]; exact hp.2.not_gt⟩
      · refine ⟨C.isInner_partner hp.1, ?_⟩
        rw [C.partner_partner hp.1]
        exact (not_lt.1 hp.2).lt_of_ne (n.injective.ne (C.partner_spec hp.1).1)
      all_goals exact C.partner_partner hp.1
    rw [hI, ← Finset.card_filter_add_card_filter_not (s := P)
      (fun p => n p.1 < n (C.partner p.1 p.2).1), ← hQ]
    ring
  · obtain ⟨q, hq, hq'⟩ := exists_flatSheet_level_eq hδ hδ'
      (fun k => decide (C.IsInner t k)) hr (by linarith)
    obtain ⟨hmem, -, hl, -⟩ := C.sheetPoint_mem hδ hδ' hr ⟨hq.ge, hq'⟩
    exact ⟨_, hmem, hmem.1, hl.trans hq⟩

end SquareComplex

end FloerLinks.GrigsbyNi

end
