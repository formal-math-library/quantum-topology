/-
Maps made of pieces in a disc keep the crossings and dots outside.
-/
import Canon.Lemmas.FloerLinks.RootValue.Flow
import Canon.Lemmas.FloerLinks.Sweep.DiagramSlides

/-!
# Local maps along a movie with marked crossings

A chain map made of pieces in a disc joins only resolutions that agree at the crossings outside,
so it lowers the degree at none of them.  The pigments on pieces outside the disc are the same at
the two ends of each of its entries, so it carries their dots exactly.

* `FloerLinks.Sweep.mapEntries_smul`: entries of a multiple.
* `FloerLinks.Sweep.isMarkedMap_of_isLocalMapWith`: crossings outside are kept.
* `FloerLinks.Sweep.IsThinPiece`, `FloerLinks.Sweep.IsOuterPair`: pieces of thickness one
  outside the disc, with the same ends.
* `FloerLinks.Sweep.slidesTo_of_isLocalMapWith`: their dots are carried.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.FoamBetween FoamCat FloerLinks.RootValue

noncomputable section

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram} {d : ℤ} {U : Set (ℝ × ℝ)} {k : ℕ}
  {tf : (ℕ → ℕ) → (ℕ → ℕ) → List (LocalTerm N)} {f : GradedChainMap N D D' d}
  {α : Type*} {m : α → Fin D.numCrossings} {m' : α → Fin D'.numCrossings}

/-- The entries of a multiple by a symmetric polynomial. -/
theorem mapEntries_smul {r : D.State} {r' : D'.State} (a : SymPoly N ℤ)
    (φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r')) :
    mapEntries (a • φ) = algebraMap (SymPoly N ℤ) (RatFunInt N) a • mapEntries φ :=
  mapEntries_eq fun v γ' => by
    simp only [LinearMap.smul_apply, map_smul, Pi.smul_apply, stateVector_map, Matrix.smul_apply,
      Algebra.smul_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => mul_left_comm _ _ _

/-- Crossings outside the disc that agree have one degree in states that agree outside. -/
theorem crossingDegree_eq_of_sameOuter (hA : AgreeOutside D D' U k) {r : D.State} {r' : D'.State}
    (h : SameOuter D D' k r r') {c : Fin D.numCrossings} {c' : Fin D'.numCrossings}
    (e : (c : ℕ) = c') (hc : (c : ℕ) < k) : crossingDegree D c r = crossingDegree D' c' r' := by
  obtain ⟨-, -, -, -, -, -, -, -, hcorner⟩ := hA
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hcorner c c' e hc
  have hp : D.IsPositive c ↔ D'.IsPositive c' := by
    simp only [DrawnDiagram.IsPositive, h₁, h₂, h₃, h₄]
  rw [crossingDegree, crossingDegree, DrawnDiagram.crossingSign, DrawnDiagram.crossingSign,
    h c c' e hc]
  by_cases hpos : D.IsPositive c
  · rw [if_pos hpos, if_pos (hp.1 hpos)]
  · rw [if_neg hpos, if_neg fun h' => hpos (hp.2 h')]

/-- **A map made of pieces keeps the crossings outside.** -/
theorem isMarkedMap_of_isLocalMapWith (hA : AgreeOutside D D' U k)
    (hf : IsLocalMapWith U k tf f) (hm : ∀ a, (m a : ℕ) = m' a ∧ (m a : ℕ) < k) :
    IsMarkedMap (markedDiagram N D m) (markedDiagram N D' m') (componentEntries f) :=
  isMarkedMap_componentEntries f fun a r r' hlt => by
    refine (hf r r').1 fun h => ?_
    rw [crossingDegree_eq_of_sameOuter hA h (hm a).1 (hm a).2] at hlt
    exact lt_irrefl _ hlt

/-- A piece of thickness one in every resolution. -/
def IsThinPiece (D : DrawnDiagram) (p : D.Piece) : Prop := ∀ r, D.pieceThickness r p = 1

/-- Two such pieces with the same ends, one of them off the disc. -/
def IsOuterPair (D D' : DrawnDiagram) (U : Set (ℝ × ℝ)) (p : D.Piece) (p' : D'.Piece) : Prop :=
  IsThinPiece D p ∧ IsThinPiece D' p' ∧ D'.pieceTail p' = D.pieceTail p ∧
    D'.pieceHead p' = D.pieceHead p ∧ (D.pieceTail p ∉ U ∨ D.pieceHead p ∉ U)

/-- **The pigments outside are the same at the ends of each entry.** -/
theorem pigments_eq_of_componentEntries_ne_zero (hA : AgreeOutside D D' U k)
    (hf : IsLocalMapWith U k tf f) {x : Coloured N D} {y : Coloured N D'}
    (hne : componentEntries f x y ≠ 0) {p : D.Piece} {p' : D'.Piece}
    (h : IsOuterPair D D' U p p') : pigments x p = pigments y p' := by
  classical
  obtain ⟨hp, hp', ht, hh, hout⟩ := h
  by_cases hs : SameOuter D D' k x.1 y.1
  swap
  · exact absurd ((hf x.1 y.1).1 hs) (component_ne_zero hne)
  obtain ⟨W, hW, hcomp⟩ := (hf x.1 y.1).2 hs
  rw [componentEntries, hcomp, mapEntries_sum, Matrix.sum_apply] at hne
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [mapEntries_smul, mapEntries_foamMap] at hj
  obtain ⟨Y, hY, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show colourMatrix N (W j) x.2.1 y.2.1 ≠ 0 from fun h0 => hj (mul_eq_zero_of_right _ h0))
  obtain ⟨-, hb, htop⟩ := Finset.mem_filter.1 hY
  obtain ⟨e, rfl⟩ := D.exists_pieceAt (r := x.1) (x := p) (by rw [hp x.1]; omega)
  obtain ⟨e₁, rfl⟩ := D'.exists_pieceAt (r := y.1) (x := p') (by rw [hp' y.1]; omega)
  refine (D.pieceColour_pieceAt x.2.1 e).trans
    (Eq.trans ?_ (D'.pieceColour_pieceAt y.2.1 e₁).symm)
  rw [← hb, ← htop]
  exact bottomPigments_eq_topPigments hA.1 hA.2.1.isClosed (hW j) Y (e := e) (e₁ := e₁) ht hh hout

/-- **A map made of pieces carries the dots outside.** -/
theorem slidesTo_of_isLocalMapWith (hA : AgreeOutside D D' U k) (hf : IsLocalMapWith U k tf f)
    {p : D.Piece} {p' : D'.Piece} (h : IsOuterPair D D' U p p') :
    SlidesTo (markedDiagram N D m) (markedDiagram N D' m') (componentEntries f)
      (fun x => dotValue x p) fun y => dotValue y p' :=
  slidesTo_of_agree fun x y hne => by
    show dotValue x p = dotValue y p'
    rw [dotValue, dotValue, pigments_eq_of_componentEntries_ne_zero hA hf hne h]

end FloerLinks.Sweep
