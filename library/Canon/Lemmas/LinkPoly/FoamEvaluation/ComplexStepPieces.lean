/-
The colourings of the foam of a step as pigments on pieces.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamColouringBalance
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsWeb

/-!
# Steps of a diagram, coloured

A colouring of a membrane foam is one of its two webs and a pigment of the membrane, subject to
the step of the flows.  Between two resolutions of a diagram the step says, piece by piece, that
the pigment of the membrane takes on the change of thickness.

* `GlFoam.exists_membraneColouring`, `GlFoam.membraneColouring_ext`: the colourings.
* `GlFoam.DrawnDiagram.isColourStep_of_membrane`: their steps on the pieces.
* `GlFoam.DrawnDiagram.exists_stepColouring`: colourings from steps on the pieces.
-/

namespace GlFoam

open Triangulation

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ} {N : ℕ} (h : IsSquareStep Γ Γ' P)

/-- A colouring of a membrane foam is determined by those of its webs and its pigment. -/
theorem membraneColouring_ext {c c' : Colouring N (membraneFoam h)}
    (hb : (FoamBetween.membrane h).bottomPigments c = (FoamBetween.membrane h).bottomPigments c')
    (ht : (FoamBetween.membrane h).topPigments c = (FoamBetween.membrane h).topPigments c')
    (hm : c.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0) =
      c'.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0)) : c = c' := by
  refine Subtype.ext (funext fun f => ?_)
  induction f using Quot.ind with
  | _ t =>
    show c.pigments t = c'.pigments t
    obtain ⟨f, k, rfl⟩ := membraneFan_surjective t
    rw [pigments_membraneFan, pigments_membraneFan h c']
    rcases f with e | e | u
    · rw [← bottomPigments_membrane, ← bottomPigments_membrane h c', hb]
    · rw [← topPigments_membrane, ← topPigments_membrane h c', ht]
    · exact hm

/-- Colourings of the two webs and a pigment whose flows differ by the step give a colouring of
the membrane foam. -/
theorem exists_membraneColouring {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {a : Fin N} (hγ : Γ.IsColouring γ)
    (hγ' : Γ'.IsColouring γ') (hstep : IsPigmentStep γ γ' {a} P) :
    ∃ c : Colouring N (membraneFoam h), (FoamBetween.membrane h).bottomPigments c = γ ∧
      (FoamBetween.membrane h).topPigments c = γ' ∧
      c.pigments (membraneFan Γ Γ' (Sum.inr (Sum.inr ())) 0) = {a} := by
  have hcard : ∀ t, (polygonPigments γ γ' {a} 4 t).card = membraneLabel Γ Γ' t := by
    intro t
    obtain ⟨f, k, rfl⟩ := membraneFan_surjective t
    refine Eq.trans ?_ (membraneLabel_membraneFan f k).symm
    rcases f with e | e | u
    · exact (congrArg Finset.card (polygonPigments_lower γ γ' {a} (e, k))).trans (hγ.1 e)
    · exact (congrArg Finset.card (polygonPigments_upper γ γ' {a} (e, k))).trans (hγ'.1 e)
    · exact (congrArg Finset.card (polygonPigments_membrane γ γ' {a} k)).trans
        (Finset.card_singleton a)
  obtain ⟨c, hc⟩ := exists_colouring_of_balance (F := membraneFoam h)
    (polygonPigments γ γ' {a} 4) hcard fun s hs i =>
      pigmentBalance_polygon γ γ' {a} h.isPolygonStep.toFlowStep.isFanTriangulation hγ hγ' hstep i s hs
  refine ⟨c, funext fun e => ?_, funext fun e => ?_, ?_⟩
  · rw [bottomPigments_membrane, hc]
    exact polygonPigments_lower γ γ' {a} (e, 0)
  · rw [topPigments_membrane, hc]
    exact polygonPigments_upper γ γ' {a} (e, 0)
  · rw [hc]
    exact polygonPigments_membrane γ γ' {a} 0

/-- A membrane foam has no decorations. -/
theorem numerator_membrane (c : Colouring N (membraneFoam h)) :
    (FoamBetween.membrane h).numerator c = 1 := by
  unfold DecoratedFoam.numerator
  exact Finset.prod_eq_one fun f _ => map_one (MvPolynomial.rename _)

namespace DrawnDiagram

variable (D : DrawnDiagram) {r r' : D.State}

open Classical in
/-- The pairs of ends of the sums over pieces, in the two directions. -/
noncomputable def pieceSign (x : D.Piece) (p q : ℝ × ℝ) : ℤ :=
  (if D.pieceTail x = p ∧ D.pieceHead x = q then 1 else 0) -
    if D.pieceTail x = q ∧ D.pieceHead x = p then 1 else 0

/-- A piece that can be present: a segment of the diagram takes part in no crossing. -/
def IsValidPiece (x : D.Piece) : Prop :=
  ∀ e, x = .inl e → D.IsPlain e

/-- A piece present in a resolution can be present. -/
theorem isValidPiece_of_present {x : D.Piece} (hx : D.pieceThickness r x ≠ 0) :
    D.IsValidPiece x := fun e he => D.isPlain_of_present r (e := e) (he ▸ hx)

/-- Pieces with the same ends are one. -/
theorem piece_eq_of_ends {x y : D.Piece} (hx : D.IsValidPiece x) (hy : D.IsValidPiece y)
    (he : s(D.pieceTail x, D.pieceHead x) = s(D.pieceTail y, D.pieceHead y)) : x = y := by
  by_contra hxy
  obtain ⟨m, hm, hm1, hm2⟩ : ∃ m, m ∈ segment ℝ (D.pieceTail x) (D.pieceHead x) ∧
      m ≠ D.pieceTail x ∧ m ≠ D.pieceHead x := by
    have hne := D.pieceTail_ne_pieceHead x
    refine ⟨(1 / 2 : ℝ) • D.pieceTail x + (1 / 2 : ℝ) • D.pieceHead x,
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩, fun e => hne ?_,
        fun e => hne ?_⟩ <;> refine smul_right_injective _ (show (1 / 2 : ℝ) ≠ 0 by norm_num) ?_
    · linear_combination (norm := module) -e
    · linear_combination (norm := module) e
  have hm' : m ∈ segment ℝ (D.pieceTail y) (D.pieceHead y) := by
    rcases Sym2.eq_iff.1 he with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · rwa [← e₁, ← e₂]
    · rw [← e₁, ← e₂, segment_symm]
      exact hm
  rcases (D.piece_meet_of_isPlain hxy hx hy ⟨hm, hm'⟩).1 with h | h
  exacts [hm1 h, hm2 h]

/-- Along a piece a sum over pieces that live where they can is the value there. -/
theorem sum_pieceSign {f : D.Piece → ℤ} (hf : ∀ y, ¬ D.IsValidPiece y → f y = 0) {x : D.Piece}
    (hx : D.IsValidPiece x) :
    ∑ y, f y * D.pieceSign y (D.pieceTail x) (D.pieceHead x) = f x := by
  classical
  rw [Finset.sum_eq_single x]
  · have : ¬ (D.pieceTail x = D.pieceHead x ∧ D.pieceHead x = D.pieceTail x) :=
      fun e => D.pieceTail_ne_pieceHead x e.1
    simp [pieceSign, this]
  · intro y _ hyx
    by_cases hy : D.IsValidPiece y
    · unfold pieceSign
      rw [if_neg, if_neg, sub_self, mul_zero]
      · exact fun e => hyx (D.piece_eq_of_ends hy hx (Sym2.eq_iff.2 (Or.inr e)))
      · exact fun e => hyx (D.piece_eq_of_ends hy hx (Sym2.eq_iff.2 (Or.inl e)))
    · rw [hf y hy, zero_mul]
  · simp

open Classical in
/-- The flow of a pigment in a resolution is that of the pieces that carry it. -/
theorem pigmentFlow_pieces (γ : Fin (D.resolution r).numEdges → Finset (Fin N)) (i : Fin N)
    (p q : ℝ × ℝ) : (D.resolution r).pigmentFlow γ i p q =
      ∑ x, (if i ∈ D.pieceColour r γ x then (1 : ℤ) else 0) * D.pieceSign x p q := by
  rw [← D.sum_segments (r := r) (fun x =>
    (if i ∈ D.pieceColour r γ x then (1 : ℤ) else 0) * D.pieceSign x p q) fun x hx => by
      simp [D.pieceColour_of_absent γ hx]]
  simp only [D.pieceColour_pieceAt, pieceSign, mul_sub, Finset.sum_sub_distrib,
    PlaneWeb.pigmentFlow, Finset.sum_filter]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_ <;>
    simp only [mul_ite, mul_one, mul_zero] <;> rfl

open Classical in
/-- The turns of a square between two resolutions are the changes of thickness. -/
theorem turns_resolution (hs : IsSquareStep (D.resolution r) (D.resolution r') P) (p q : ℝ × ℝ) :
    ((Finset.univ.filter fun j => P j = p ∧ P (j + 1) = q).card : ℤ) -
        (Finset.univ.filter fun j => P j = q ∧ P (j + 1) = p).card =
      ∑ x, ((D.pieceThickness r' x : ℤ) - D.pieceThickness r x) * D.pieceSign x p q := by
  have e := hs.step p q
  rw [D.netFlow_resolution, D.netFlow_resolution] at e
  simp only [sub_mul, Finset.sum_sub_distrib]
  unfold pieceSign
  linarith

/-- A piece that cannot be present has neither thickness nor pigment. -/
theorem pieceThickness_of_not_valid {x : D.Piece} (hx : ¬ D.IsValidPiece x) :
    D.pieceThickness r x = 0 :=
  not_not.1 fun h => hx (D.isValidPiece_of_present h)

variable {hs : IsSquareStep (D.resolution r) (D.resolution r') P}

open Classical in
/-- The pigments of a coloured step on the pieces. -/
theorem isColourStep_of_membrane (c : Colouring N (membraneFoam hs)) {a : Fin N}
    (ha : c.pigments (membraneFan _ _ (Sum.inr (Sum.inr ())) 0) = {a}) :
    D.IsColourStep a r r' (D.pieceColour r ((FoamBetween.membrane hs).bottomPigments c))
      (D.pieceColour r' ((FoamBetween.membrane hs).topPigments c)) := by
  intro x i
  set γ := (FoamBetween.membrane hs).bottomPigments c
  set γ' := (FoamBetween.membrane hs).topPigments c
  by_cases hx : D.IsValidPiece x
  · have e := pigmentFlow_membrane hs c i (D.pieceTail x) (D.pieceHead x)
    rw [ha, D.turns_resolution hs, D.pigmentFlow_pieces, D.pigmentFlow_pieces,
      D.sum_pieceSign (fun y hy => by
        simp [D.pieceColour_of_absent _ (D.pieceThickness_of_not_valid hy)]) hx,
      D.sum_pieceSign (fun y hy => by
        simp [D.pieceColour_of_absent _ (D.pieceThickness_of_not_valid hy)]) hx,
      D.sum_pieceSign (fun y hy => by simp [D.pieceThickness_of_not_valid hy]) hx] at e
    refine e.trans ?_
    by_cases hi : a = i
    · simp [hi, γ]
    · simp [hi, Ne.symm hi, γ]
  · simp [D.pieceColour_of_absent _ (D.pieceThickness_of_not_valid hx),
      D.pieceThickness_of_not_valid hx]

open Classical in
/-- A step on the pieces between colourings gives a colouring of the membrane foam. -/
theorem exists_stepColouring {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin (D.resolution r').numEdges → Finset (Fin N)} {a : Fin N}
    (hγ : (D.resolution r).IsColouring γ) (hγ' : (D.resolution r').IsColouring γ')
    (hstep : D.IsColourStep a r r' (D.pieceColour r γ) (D.pieceColour r' γ')) :
    ∃ c : Colouring N (membraneFoam hs), (FoamBetween.membrane hs).bottomPigments c = γ ∧
      (FoamBetween.membrane hs).topPigments c = γ' ∧
      c.pigments (membraneFan _ _ (Sum.inr (Sum.inr ())) 0) = {a} := by
  refine exists_membraneColouring hs hγ hγ' fun i p q => ?_
  have hturn : polygonTurns P p q =
      ∑ x, ((D.pieceThickness r' x : ℤ) - D.pieceThickness r x) * D.pieceSign x p q := by
    rw [polygonTurns, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    exact D.turns_resolution hs p q
  rw [D.pigmentFlow_pieces, D.pigmentFlow_pieces]
  by_cases hi : a = i
  · rw [if_pos (by simp [hi]), hturn, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hstep x i, if_pos hi, add_mul]
  · rw [if_neg (by simp [Ne.symm hi]), add_zero]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hstep x i, if_neg hi, add_zero]

end DrawnDiagram

end GlFoam
