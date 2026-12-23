import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LevelCells
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.CrossingRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.MoveNaturality
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.Slots

/-!
# The cells of the webs where the first columns of the square blocks are split off

On the web where the first columns of the square blocks are split off the strands on both sides,
the minors for these columns are defined. The elimination maps the open substack where they are
invertible to the web for given levels.

## Main definitions

* `WebsterWilliamson.Web.IsCut.cellMap`: maps of webs restrict to the cells.
* `WebsterWilliamson.crossingMap I k`: the map from the cell to the web for given levels.
* `WebsterWilliamson.cellToCrossing I k`: the map from the cell where all strands are divided.

## Main results

* `WebsterWilliamson.isEquivalence_crossingToLevel`: the elimination gives the web for the levels.
* `WebsterWilliamson.crossingMap_comp_cellToCrossing`: the maps to the web for the levels agree.
-/

noncomputable section

namespace WebsterWilliamson

open QuotientStack Soergel Braid.BraidGroup

namespace Web.IsCut

variable {N : ℕ} {V V' : Web N} {D : V.Vertex → Set (Fin N)} {D' : V'.Vertex → Set (Fin N)}
  [Fintype V.Vertex] [Fintype V'.Vertex] (h : V.IsCut D) (h' : V'.IsCut D') (f : V'.Hom V)
  (hD : ∀ a, D' (f.vertex a) = D a) {k A : Type} [CommRing k] [CommRing A] [Algebra k A]

theorem mem_openPart_iff (x : (V.stack k).Points A) : x ∈ (h.entry k).openPart.1 A ↔
    ∀ a, IsUnit (corner (coordinateProjector (D a) A) (V.points A x a).1.1) :=
  IsUnit.prod_univ_iff.trans (forall_congr' fun _ ↦ (Matrix.isUnit_iff_isUnit_det _).symm)

include hD in
theorem onPoints_mem_openPart {x : (V'.stack k).Points A} (hx : x ∈ (h'.entry k).openPart.1 A) :
    (f.map k).onPoints x ∈ (h.entry k).openPart.1 A :=
  (h.mem_openPart_iff _).2 fun a ↦ hD a ▸ (h'.mem_openPart_iff x).1 hx (f.vertex a)

variable (k) in
/-- The map of the open substacks where the minors are invertible. -/
def cellMap : Map (h'.cell k) (h.cell k) :=
  (f.map k).restrict fun _ _ _ _ hx ↦ h.onPoints_mem_openPart h' f hD hx

theorem coe_eliminated (x : (h.cell k).Points A) (a : V.Vertex) : (h.eliminated x a).1 =
    eliminateBlock (coordinateProjector (D a) A) (V.points A x.1 a).1.1 :=
  IsUnit.unit_spec _

theorem eliminated_cellMap (x : (h'.cell k).Points A) (a : V.Vertex) :
    h.eliminated ((h.cellMap h' f hD k).onPoints x) a = h'.eliminated x (f.vertex a) := by
  refine Units.ext ((h.coe_eliminated _ a).trans (.trans ?_ (h'.coe_eliminated x _).symm))
  rw [hD]
  rfl

end Web.IsCut

namespace Web

variable {N : ℕ} {W : Web N} {ι : Type} {m : ι → ℕ} {κ : ∀ t, W.Corner (m t)} {I : ι → ℕ}

theorem kernelRows_left (h : Function.Injective W.left) (a : W.Vertex) :
    kernelRows κ I (W.left a) = levelColumns κ I a :=
  Set.ext fun _ ↦ exists_congr fun _ ↦ and_congr_left fun _ ↦ h.eq_iff

theorem kernelColumns_right (h : Function.Injective W.right) (a : W.Vertex) :
    kernelColumns κ I (W.right a) = levelColumns κ I a :=
  Set.ext fun _ ↦ exists_congr fun _ ↦ and_congr_left fun _ ↦ h.eq_iff

theorem crossingWeb_edge_eq_iff {x : W.Edge} {i j : Fin N} :
    (crossingWeb κ I).edge x i = (crossingWeb κ I).edge x j ↔
      (W.edge x i = W.edge x j ∧ (i ∈ kernelColumns κ I x ↔ j ∈ kernelColumns κ I x)) ∧
        (i ∈ kernelRows κ I x ↔ j ∈ kernelRows κ I x) :=
  (refinedBlocks_eq_iff _ _).trans (and_congr_left fun _ ↦ refinedBlocks_eq_iff _ _)

theorem isCut_crossingWeb (hl : Function.Injective W.left) (hr : Function.Injective W.right) :
    (crossingWeb κ I).IsCut (levelColumns (W := W) κ I) where
  left {a i j} h := by
    have h' := (crossingWeb_edge_eq_iff.1 h).2
    exact kernelRows_left (κ := κ) (I := I) hl a ▸ h'
  right {a i j} h := by
    have h' := (crossingWeb_edge_eq_iff.1 h).1.2
    exact kernelColumns_right (κ := κ) (I := I) hr a ▸ h'

theorem ofIntervals_edge_eq_iff {V E : Type} {l r : V → E} {K : V → Set ℕ} {x : E} {i j : Fin N} :
    (ofIntervals l r K).edge x i = (ofIntervals l r K).edge x j ↔
      ∀ a, l a = x ∨ r a = x →
        (ofIntervals l r K).vertex a i = (ofIntervals l r K).vertex a j := by
  refine intervals_eq_iff.trans ⟨fun h a ha ↦ intervals_eq_iff.2 fun c hc ↦ h c ⟨a, ha, hc⟩, ?_⟩
  rintro h c ⟨a, ha, hc⟩
  exact intervals_eq_iff.1 (h a ha) c hc

end Web

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

theorem wordWeb_edge_eq_iff {I : Fin w.length → ℕ} (hI : ∀ t, I t ≤ maxLevel μ w t)
    {x : Fin (2 * w.length + 1)} {i j : Fin (∑ r, μ r)} :
    (wordWeb μ w I).edge x i = (wordWeb μ w I).edge x j ↔
      (Web.crossingWeb (letterCorner μ w) I).edge x i =
        (Web.crossingWeb (letterCorner μ w) I).edge x j := by
  have hl : Function.Injective (colouredWeb μ w).left := Function.injective_id
  have hr : Function.Injective (colouredWeb μ w).right :=
    add_left_injective (1 : Fin (2 * w.length + 1))
  let a : Fin (2 * w.length + 1) := x - 1
  have ha : (colouredWeb μ w).right a = x := sub_add_cancel x 1
  have h₁ : Web.kernelRows (letterCorner μ w) I x = Web.levelColumns (letterCorner μ w) I x :=
    Web.kernelRows_left hl x
  have h₂ : Web.kernelColumns (letterCorner μ w) I x = Web.levelColumns (letterCorner μ w) I a := by
    rw [← ha]
    exact Web.kernelColumns_right hr a
  have h₃ (b : Fin (2 * w.length + 1)) : id b = x ∨ b + 1 = x ↔ b = x ∨ b = a :=
    or_congr Iff.rfl eq_sub_iff_add_eq.symm
  refine Web.ofIntervals_edge_eq_iff.trans (.trans ?_ Web.crossingWeb_edge_eq_iff.symm)
  rw [h₁, h₂]
  have h₄ : (colouredWeb μ w).edge x i = (colouredWeb μ w).edge x j ↔ _ :=
    Web.ofIntervals_edge_eq_iff
  rw [h₄]
  have h₅ := fun b ↦ wordWeb_vertex_eq_iff hI (a := b) (i := i) (j := j)
  change (∀ b, id b = x ∨ b + 1 = x → (wordWeb μ w I).vertex b i = (wordWeb μ w I).vertex b j) ↔
    ((∀ b, id b = x ∨ b + 1 = x →
      (colouredWeb μ w).vertex b i = (colouredWeb μ w).vertex b j) ∧ _) ∧ _
  simp only [h₃, h₅]
  grind

theorem letterStart_ne_letterMiddle (s : Fin (w.length + 1)) (t : Fin w.length) :
    letterStart w s ≠ letterMiddle w t := fun h ↦ by
  have := congrArg Fin.val h
  simp only [letterStart, letterMiddle] at this
  lia

theorem letterCorner_left_ne_right (s t : Fin w.length) :
    (colouredWeb μ w).left (letterCorner μ w s).vertex ≠
      (colouredWeb μ w).right (letterCorner μ w t).vertex := fun h ↦
  letterStart_ne_letterMiddle t.succ s ((letterMiddle_add_one t).symm.trans h.symm)

theorem letterCorner_col_notMem (t : Fin w.length) (j : Fin _) (hj : (j : ℕ) < maxLevel μ w t) :
    (letterCorner μ w t).col j ∉ Set.range (letterCorner μ w t).row := by
  let ν := Singular.endColours (w.take t) μ
  let l := w[t].1
  rintro ⟨i, h⟩
  have hs : ∑ r ∈ Finset.Iio (lo n l), (ν ∘ adjSwap n l) r = ∑ r ∈ Finset.Iio (lo n l), ν r :=
    sum_Iio_lo l fun _ hr hr' ↦ congrArg ν (Singular.adjSwap_apply_of_ne l hr hr')
  have h' : ∑ r ∈ Finset.Iio (hi n l), ν r + (i : ℕ) =
    ∑ r ∈ Finset.Iio (lo n l), (ν ∘ adjSwap n l) r + j := congrArg Fin.val h
  have h₁ : (j : ℕ) < ν (lo n l) := hj.trans_le (min_le_left _ _)
  rw [hs, sum_Iio_hi] at h'
  lia

theorem letterCorner_vertex_eq_iff (t : Fin w.length) (j : Fin _) (hj : (j : ℕ) < maxLevel μ w t)
    (q : Fin (∑ r, μ r)) :
    (colouredWeb μ w).vertex (letterCorner μ w t).vertex q =
        (colouredWeb μ w).vertex (letterCorner μ w t).vertex ((letterCorner μ w t).col j) ↔
      q ∈ Set.range (letterCorner μ w t).row ∨
        (colouredWeb μ w).edge ((colouredWeb μ w).left (letterCorner μ w t).vertex) q =
          (colouredWeb μ w).edge ((colouredWeb μ w).left (letterCorner μ w t).vertex)
            ((letterCorner μ w t).col j) := by
  let ν := Singular.endColours (w.take t) μ
  let l := w[t].1
  have hN : ∑ r, ν r = ∑ r, μ r := Singular.sum_endColours μ rfl _
  have hs : ∑ r ∈ Finset.Iio (lo n l), (ν ∘ adjSwap n l) r = ∑ r ∈ Finset.Iio (lo n l), ν r :=
    sum_Iio_lo l fun _ hr hr' ↦ congrArg ν (Singular.adjSwap_apply_of_ne l hr hr')
  have hc : ((letterCorner μ w t).col j : ℕ) = ∑ r ∈ Finset.Iio (lo n l), ν r + j :=
    congrArg (· + (j : ℕ)) hs
  have h₁ : (j : ℕ) < ν (lo n l) := hj.trans_le (min_le_left _ _)
  have hl (q : ℕ) : InStrand (levelColours ν l 0) (hi n l) q ↔
      InStrand ν (hi n l) q ∨ InStrand ν (lo n l) q := by
    have h : ∑ r ∈ Finset.Iio (lo n l), levelColours ν l 0 r = ∑ r ∈ Finset.Iio (lo n l), ν r :=
      sum_Iio_lo l fun _ ↦ levelColours_of_ne ν l 0
    simp only [InStrand, sum_Iic, sum_Iio_hi, h, levelColours_lo, levelColours_hi]
    lia
  have h₂ : InStrand ν (lo n l) ((letterCorner μ w t).col j) := by
    rw [InStrand, sum_Iic, hc]
    lia
  have h₃ : colourStarts (levelColours ν l 0) ⊆ colourStarts ν := by
    rw [colourStarts_levelColours (Nat.zero_le _)]
    rintro d (rfl | ⟨r, -, rfl⟩)
    exacts [⟨lo n l, rfl⟩, ⟨r, rfl⟩]
  have hN' : ∑ r, levelColours ν l 0 r = ∑ r, μ r :=
    sum_univ_levelColours hN (Nat.zero_le _)
  have h₄ : wordColours μ w 0 (letterMiddle w t) = levelColours ν l 0 :=
    wordColours_letterMiddle μ w 0 t
  have h₅ : wordColours μ w 0 (letterStart w t.castSucc) = ν :=
    wordColours_letterStart μ w 0 t.castSucc
  change intervals (colourStarts (wordColours μ w 0 (letterMiddle w t))) q =
    intervals (colourStarts (wordColours μ w 0 (letterMiddle w t))) _ ↔ _
  rw [h₄]
  have h₆ : intervals (colourStarts (levelColours ν l 0)) q =
      intervals (colourStarts (levelColours ν l 0)) ((letterCorner μ w t).col j) ↔
        InStrand (levelColours ν l 0) (hi n l) q :=
    ⟨fun h ↦ .of_intervals_eq subset_rfl hN' ((hl _).2 (.inr h₂)) h.symm,
      fun h ↦ intervals_eq_of_inStrand h ((hl _).2 (.inr h₂))⟩
  rw [h₆, hl]
  refine or_congr (inStrand_iff rfl hN q) ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine intervals_eq_iff.2 ?_
    rintro c ⟨a, ha, hca⟩
    refine intervals_eq_iff.1 (intervals_eq_of_inStrand h h₂) c ?_
    obtain ha | ha := ha
    · obtain rfl : a = letterMiddle w t := ha
      exact h₃ (h₄ ▸ hca)
    · obtain rfl : a = letterStart w t.castSucc :=
        add_right_cancel (ha.trans (letterStart_add_one t).symm)
      exact h₅ ▸ hca
  · refine .of_intervals_eq ?_ hN h₂ h.symm
    rintro c hc
    exact ⟨letterStart w t.castSucc, .inr (letterStart_add_one t),
      (congrArg colourStarts h₅).symm.subset hc⟩

variable (μ w) in
theorem injective_left_colouredWeb : Function.Injective (colouredWeb μ w).left :=
  Function.injective_id

variable (μ w) in
theorem injective_right_colouredWeb : Function.Injective (colouredWeb μ w).right :=
  add_left_injective (1 : Fin (2 * w.length + 1))

variable (I : Levels μ w)

/-- The web in which the first columns of the square blocks are split off both sides. -/
abbrev levelCrossing : Web (∑ r, μ r) :=
  Web.crossingWeb (letterCorner μ w) fun t ↦ (I t : ℕ)

instance : Fintype (levelCrossing I).Vertex := inferInstanceAs (Fintype (Fin _))

theorem crossingCut : (levelCrossing I).IsCut
    (Web.levelColumns (W := colouredWeb μ w) (letterCorner μ w) fun t ↦ (I t : ℕ)) :=
  Web.isCut_crossingWeb (injective_left_colouredWeb μ w) (injective_right_colouredWeb μ w)

/-- The strands for given levels. -/
def crossingToLevel : (crossingCut I).web.Hom (LevelWebs.closed.web I) where
  vertex := id
  edge := id
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ h := (wordWeb_vertex_eq_iff fun t ↦ Nat.lt_succ_iff.1 (I t).2).2
    ((refinedBlocks_eq_iff _ _).1 h)
  edge_eq _ _ _ h := (wordWeb_edge_eq_iff fun t ↦ Nat.lt_succ_iff.1 (I t).2).2 h

variable (k : Type) [CommRing k]

theorem isEquivalence_crossingToLevel : ((crossingToLevel I).map k).IsEquivalence :=
  (crossingToLevel I).isEquivalence_map_of_bijective k Function.bijective_id Function.bijective_id
    (fun _ _ _ h ↦ (refinedBlocks_eq_iff _ _).2
      ((wordWeb_vertex_eq_iff fun t ↦ Nat.lt_succ_iff.1 (I t).2).1 h))
    fun _ _ _ h ↦ (wordWeb_edge_eq_iff fun t ↦ Nat.lt_succ_iff.1 (I t).2).1 h

/-- The map from the open substack. -/
def crossingMap : Map ((crossingCut I).cell k) ((LevelWebs.closed.web I).stack k) :=
  ((crossingToLevel I).map k).comp ((crossingCut I).elimination k)

/-- All strands are divided. -/
def toCrossing : (colouredWeb μ w).flags.Hom (levelCrossing I) :=
  (toKernelWeb I).toRefined fun _ _ _ h ↦ iff_of_eq (congrArg (· ∈ _) h)

/-- The map of the cells. -/
def cellToCrossing : Map ((levelCut I).cell k) ((crossingCut I).cell k) :=
  (crossingCut I).cellMap (levelCut I) (toCrossing I) (fun _ ↦ rfl) k

theorem crossingMap_comp_cellToCrossing :
    (crossingMap I k).comp (cellToCrossing I k) = levelMap I k := by
  refine Map.ext (fun A _ _ g ↦ rfl) fun A _ _ x ↦ ?_
  refine ((LevelWebs.closed.web I).points A).injective (funext fun a ↦ Subtype.ext ?_)
  exact (crossingCut I).eliminated_cellMap (levelCut I) (toCrossing I) (fun _ ↦ rfl) x a

end WebsterWilliamson
