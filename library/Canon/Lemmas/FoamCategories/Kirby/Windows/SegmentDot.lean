/-
A dot at the tail of a segment is a sign times the dot at its head.
-/
import Canon.Lemmas.FoamCategories.Kirby.CrossingParity
import Canon.Lemmas.FoamCategories.Kirby.Windows.LayerPlaces
import Canon.Lemmas.FoamCategories.Kirby.Windows.StageShift
import Canon.Lemmas.FoamCategories.Kirby.Windows.Through

/-!
# Dots at the two ends of a segment

The parallels of a segment are counted from the left along the segment.  In the stage of a cabled
layer the dot on the parallel `a` where a segment begins is the dot on the same parallel where it
ends, times the sign of the number of parallels crossed.  Modulo two this number is the weight
of the component crossed, so along a whole circuit the signs multiply to one.

## Main definitions

* `FoamCat.endPlace`: the place of a parallel at an end of a segment.

## Main results

* `FoamCat.slidesPlaces_segment`: slides along segments.
* `FoamCat.crossedWeight_mod_two`: the parity of the crossings.
* `FoamCat.SlidesPlaces.exists_stageDot`: slides read in a stage.
* `FoamCat.prod_segmentSign`: along a circuit the signs multiply to one.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- The place at the end `Q` of the segment `t` of the layer `l` above the level `j` of its
parallel `a`, counted from the left along the segment. -/
def endPlace (ν : ℕ → ℕ) (l : TangleLayer r) (j t : ℕ) (σ : Segment r) (a : ℕ) (Q : ℕ × ℕ) :
    ℕ ⊕ ℕ :=
  if Q.1 = j then .inl (slotOffset ν (bottomSlots l) Q.2 + if σ.tail = Q then a else ν t - 1 - a)
  else .inr (slotOffset ν (topSlots l) Q.2 + if σ.head = Q then a else ν t - 1 - a)

variable {k : Type} [CommRing k] {ν : ℕ → ℕ} {l : TangleLayer r} {j t a : ℕ} {σ : Segment r}

/-- A segment with two ends on one side crosses nothing. -/
theorem crossedSlot_eq_zero {P P' : ℕ} (hne : P ≠ P')
    (h : (bottomSlots l)[P]? = some t ∧ (bottomSlots l)[P']? = some t ∨
      (topSlots l)[P]? = some t ∧ (topSlots l)[P']? = some t) : crossedSlot ν l t = 0 := by
  obtain ⟨pw, piece, qw⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · rfl
  · rfl
  · rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp only [bottomSlots, getElem?_crossBottom] at h h'
      omega
    · simp only [topSlots, getElem?_crossTop] at h h'
      split_ifs at h h' <;> omega

/-- **A dot slides along every segment**, with the sign of the parallels it crosses. -/
theorem slidesPlaces_segment {e : ℕ → List (TangleStrand r)}
    (he : ∀ s < segmentCount l, (e s).length = ν s) (hσ : (layerSegments l j)[t]? = some σ)
    (ha : a < ν t) :
    SlidesPlaces (wordComplex k ((bottomSlots l).map ν).sum
        ((cableLayer e l).map PlanarPiece.ofLayer))
      (endPlace ν l j t σ a σ.tail) (endPlace ν l j t σ a σ.head) (crossedSlot ν l t) := by
  obtain ⟨hend, hne⟩ := isEnd_layerSegments hσ
  have hT := (hend σ.tail).1 (Or.inl rfl)
  have hH := (hend σ.head).1 (Or.inr rfl)
  have hm : ν t - 1 - (ν t - 1 - a) = a := by omega
  rcases hT with ⟨eT, hT⟩ | ⟨eT, hT⟩ <;> rcases hH with ⟨eH, hH⟩ | ⟨eH, hH⟩ <;>
    simp only [endPlace, eT, eH, if_true, if_neg hne, if_neg hne.symm,
      if_neg (show j + 1 ≠ j by omega)]
  · have hP : σ.tail.2 ≠ σ.head.2 := fun e => hne (Prod.ext (eT.trans eH.symm) e)
    rw [crossedSlot_eq_zero hP (Or.inl ⟨hT, hH⟩)]
    rcases Nat.lt_or_gt_of_ne hP with h | h
    · exact slidesPlaces_layer_below he hT hH h ha
    · have hs := slidesPlaces_layer_below (k := k) he hH hT h (a := ν t - 1 - a) (by omega)
      rw [hm] at hs
      exact hs.symm
  · exact slidesPlaces_layer_up he hT hH ha
  · exact (slidesPlaces_layer_up he hH hT (by omega)).symm
  · have hP : σ.tail.2 ≠ σ.head.2 := fun e => hne (Prod.ext (eT.trans eH.symm) e)
    rw [crossedSlot_eq_zero hP (Or.inr ⟨hT, hH⟩)]
    rcases Nat.lt_or_gt_of_ne hP with h | h
    · have hs := slidesPlaces_layer_above (k := k) he hT hH h (a := ν t - 1 - a) (by omega)
      rw [hm] at hs
      exact hs
    · exact (slidesPlaces_layer_above he hH hT h ha).symm

/-- **The parallels crossed have the parity of the component crossed.** -/
theorem crossedWeight_mod_two {ls : List (TangleLayer r)} (hl : ls[j]? = some l)
    {b : Option (Fin r) → ℕ}
    (hb : ∀ s ρ, (layerSegments l j)[s]? = some ρ → ν s % 2 = b ρ.strand.1 % 2) :
    crossedWeight ls b (j, t) % 2 = crossedSlot ν l t % 2 := by
  obtain ⟨pw, piece, qw⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · simp [crossedWeight, crossedSlot, hl]
  · simp [crossedWeight, crossedSlot, hl]
  · obtain ⟨⟨σ, hσ, rfl⟩, τ, hτ, rfl⟩ := segmentAt_cross (o := o) hl
    simp only [segmentAt, hl, Option.bind_some] at hσ hτ
    simp only [crossedWeight, crossedSlot, hl, Option.elim_some]
    split_ifs
    exacts [(hb _ _ hτ).symm, (hb _ _ hσ).symm, rfl]

variable {h q : ℤ} {n b : ℕ} {w : List PlanarPiece} {hw : wordAfter n w = b} {u v : ℕ ⊕ ℕ}

/-- A slide of a word between places is one of the dots of its stage. -/
theorem SlidesPlaces.exists_stageDot {e : ℕ} (hd : SlidesPlaces (wordComplex k n w) u v e) :
    ∃ x y : Fin n ⊕ Fin b, Sum.map Fin.val Fin.val x = u ∧ Sum.map Fin.val Fin.val y = v ∧
      stageDot (k := k) h q w hw (boundaryEquiv n b x) =
        ((-1 : ℤ) ^ e) • stageDot h q w hw (boundaryEquiv n b y) := by
  subst hw
  obtain ⟨x, y, hx, hy, hd⟩ := hd
  refine ⟨x, y, hx, hy, (congrArg
    (fun g => (stageShiftIso h q w rfl).hom ≫ g ≫ (stageShiftIso h (q + 2) w rfl).inv)
    (hd h q)).trans ?_⟩
  exact (congrArg (_ ≫ ·) (Preadditive.zsmul_comp _ _ _)).trans (Preadditive.comp_zsmul _ _ _)

/-- **Along a circuit the signs multiply to one.** -/
theorem prod_segmentSign {u v : List Bool} (T : FramedTangle r u v) {i : Fin r}
    {path : List (ℕ × ℕ)} (hc : IsCircuit T.layers i path) (B : Option (Fin r) → ℕ) :
    (path.map fun s => (-1 : ℤ) ^ crossedWeight T.layers B s).prod = 1 := by
  suffices h : ∀ L : List (ℕ × ℕ), (L.map fun s => (-1 : ℤ) ^ crossedWeight T.layers B s).prod =
      (-1) ^ (L.map (crossedWeight T.layers B)).sum from
    (h path).trans (even_sum_crossedWeight T hc B).neg_one_pow
  intro L
  induction L with
  | nil => simp
  | cons s L ih => simp [pow_add, ih]

end FoamCat

end
