/-
The zip at a positive curl acts by a map that is not zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickMovesFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.StateSpaceGrading
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionValues
import Canon.LinkPoly.FoamEvaluation.FoamMap

/-!
# A foam map that is not zero

A foam between webs with dual families whose colour matrix is not zero acts by a map that is not
zero.  For `gl_2` this is so for the membrane between the two resolutions of a positive curl.

* `GlFoam.StateSpace.foamMap_ne_zero_of_colourMatrix`: the criterion.
* `GlFoam.CurlZip.foamMap_membrane_ne_zero`: the membrane at a curl.
* `GlFoam.StateSpace.exists_homogeneous_ne_zero`: a map that is not zero leaves a class of a foam
  with homogeneous decorations that is not zero.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open FoamBetween

variable {N : ℕ} {Γ Γ' : PlaneWeb}

/-- The rows and columns of dual families separate the functions on colourings. -/
theorem separates_of_det_ne_zero {n : ℕ} {d : Fin n → ℤ}
    {u : Fin n → (FoamBetween PlaneWeb.empty Γ →₀ SymPoly N ℚ)}
    {v : Fin n → (FoamBetween Γ PlaneWeb.empty →₀ SymPoly N ℚ)}
    (hdet : (Matrix.of fun a b => foamPairing N ℚ Γ (u a) (v b)).det ≠ 0)
    (hmoy : Γ.moyEvaluation N = ∑ a, LaurentPolynomial.T (d a)) :
    (∀ x, (∀ a, colourRow N (u a) ⬝ᵥ x = 0) → x = 0) ∧
      ∀ x, (∀ b, x ⬝ᵥ colourColumn N (v b) = 0) → x = 0 := by
  classical
  let e : {γ // γ ∈ Γ.colourings N} ≃ Fin n := Fintype.equivFinOfCardEq (card_colourings_eq hmoy)
  set P : Matrix (Fin n) (Fin n) (SymPoly N ℚ) :=
    Matrix.of fun a b => foamPairing N ℚ Γ (u a) (v b)
  set U : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin N) ℚ)) :=
    Matrix.of fun a i => colourRow N (u a) (e.symm i)
  set V : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial (Fin N) ℚ)) :=
    Matrix.of fun i b => colourColumn N (v b) (e.symm i)
  have hUV : U.det * V.det ≠ 0 := by
    have hP : P.map (symPolyMap N) = U * V := by
      ext a b
      rw [Matrix.map_apply, Matrix.mul_apply]
      exact (foamPairing_colour (u a) (v b)).trans
        (e.symm.sum_comp fun γ => colourRow N (u a) γ * colourColumn N (v b) γ).symm
    rw [← Matrix.det_mul, ← hP, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h0 => hdet (symPolyMap_injective N (h0.trans (map_zero _).symm))
  obtain ⟨hU, hV⟩ := mul_ne_zero_iff.1 hUV
  constructor <;> intro x hx
  · have := Matrix.eq_zero_of_mulVec_eq_zero hU (v := x ∘ e.symm) (funext fun a =>
      (e.symm.sum_comp fun γ => colourRow N (u a) γ * x γ).trans (hx a))
    exact funext fun γ => by simpa using congrFun this (e γ)
  · have := Matrix.eq_zero_of_vecMul_eq_zero hV (v := x ∘ e.symm) (funext fun b =>
      (e.symm.sum_comp fun γ => x γ * colourColumn N (v b) γ).trans (hx b))
    exact funext fun γ => by simpa using congrFun this (e γ)

/-- The row of a foam followed by another is carried by the colour matrix. -/
theorem colourRow_stack (F : FoamBetween PlaneWeb.empty Γ) (W : FoamBetween Γ Γ')
    (p : SymPoly N ℚ) : colourRow N (Finsupp.single (F.stack W) p) =
      Matrix.vecMul (colourRow N (Finsupp.single F p))
        (combinationMatrix N (Finsupp.single W 1)) := by
  rw [colourRow_single, colourRow_single, combinationMatrix_single]
  funext γ'
  simp only [Matrix.vecMul, dotProduct, colourVector_stack, map_one, one_mul]
  rw [map_sum, sum_labelling_eq_sum_colourings, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun γ _ => by rw [map_mul, mul_assoc]
  · intro γ hγ
    rw [colourVector_eq_zero F fun h => hγ h.isColouring, zero_mul, map_zero]

namespace StateSpace

/-- A foam with a colour matrix that is not zero acts by a map that is not zero, if both webs
have dual families. -/
theorem foamMap_ne_zero_of_colourMatrix (hΓ : HasDualFamilies N Γ) (hΓ' : HasDualFamilies N Γ')
    (W : FoamBetween Γ Γ') (γ : {γ // γ ∈ Γ.colourings N}) (γ' : {γ // γ ∈ Γ'.colourings N})
    (hne : colourMatrix N W γ.1 γ'.1 ≠ 0) : foamMap N ℚ W ≠ 0 := by
  classical
  intro h0
  set M := combinationMatrix N (Finsupp.single W (1 : SymPoly N ℚ)) with hM
  have key : ∀ u v, colourRow (Γ := Γ) N u ⬝ᵥ Matrix.mulVec M (colourColumn (Γ := Γ') N v) = 0 := by
    intro u v
    rw [Matrix.dotProduct_mulVec]
    induction u using Finsupp.induction_linear with
    | zero => rw [colourRow_zero, Matrix.zero_vecMul, zero_dotProduct]
    | add u u' hu hu' => rw [colourRow_add, Matrix.add_vecMul, add_dotProduct, hu, hu', add_zero]
    | single F p =>
      rw [hM, ← colourRow_stack, ← foamPairing_colour]
      have hc : foamClass N ℚ (F.stack W) = 0 := by
        rw [← foamMap_foamClass, h0, LinearMap.zero_apply]
      have hs : foamPairing N ℚ Γ' (Finsupp.single (F.stack W) p) = 0 := by
        rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
          LinearMap.mem_ker.1 ((Submodule.Quotient.mk_eq_zero _).1 hc), smul_zero]
      rw [hs, LinearMap.zero_apply, map_zero]
  obtain ⟨n, d, u, _, -, -, hdet, hmoy⟩ := hΓ
  obtain ⟨n', d', _, v, -, -, hdet', hmoy'⟩ := hΓ'
  have hrow : ∀ γ₁, M γ₁ = 0 := fun γ₁ => (separates_of_det_ne_zero hdet' hmoy').2 _ fun b =>
    congrFun ((separates_of_det_ne_zero hdet hmoy).1 (Matrix.mulVec M (colourColumn N (v b)))
      fun a => key (u a) (v b)) γ₁
  have h1 := congrFun (hrow γ) γ'
  rw [hM, combinationMatrix_single] at h1
  simp only [map_one, one_mul, Pi.zero_apply] at h1
  exact hne ((map_eq_zero _).1 h1)

/-- Where some foam acts by a map that is not zero some foam with homogeneous decorations has a
class that is not zero. -/
theorem exists_homogeneous_ne_zero (k : Type) [CommRing k] {W : FoamBetween Γ Γ'}
    (h : foamMap N k W ≠ 0) : ∃ F : FoamBetween PlaneWeb.empty Γ,
      F.toDecoratedFoam.IsHomogeneous ∧ foamMap N k W (foamClass N k F) ≠ 0 := by
  by_contra hno
  refine h (Submodule.linearMap_qext _ (Finsupp.lhom_ext fun F a => ?_))
  have ha : Finsupp.single F a = a • Finsupp.single F (1 : SymPoly N k) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  obtain ⟨s, hs⟩ := exists_foamClass_eq_sum N k F
  show foamMap N k W (Submodule.Quotient.mk (Finsupp.single F a)) = 0
  rw [ha, Submodule.Quotient.mk_smul, map_smul, ← foamClass, hs, map_sum,
    Finset.sum_eq_zero, smul_zero]
  intro i _
  by_contra hi
  exact hno ⟨_, F.componentFoam_isHomogeneous i, hi⟩

end StateSpace

namespace CurlZip

open Witness DrawnDiagram IntegerWebs ResolutionValues

/-- The colourings of the resolution with a thick edge, on the pieces, by the colour `b` of the
strand from the lower left. -/
def thickColour (b : Fin 2) : Fin 6 ⊕ Fin 1 × Fin 8 → Finset (Fin 2) :=
  Sum.elim ![∅, {b}, {b}, ∅, {b + 1}, {b + 1}] fun x =>
    ![{b + 1}, {b}, {0, 1}, ∅, {b}, {b}, {b}, {b + 1}] x.2

/-- The colouring of the smoothing that follows from it by the step of the colour `b`. -/
def smoothColour (b : Fin 2) : Fin 6 ⊕ Fin 1 × Fin 8 → Finset (Fin 2) :=
  Sum.elim ![∅, {b}, {b}, ∅, {b + 1}, {b + 1}] fun x =>
    ![{b + 1}, {b}, {b + 1}, {b}, ∅, ∅, {b}, {b + 1}] x.2

/-- Conservation at all points, from a computation. -/
theorem conserved (g : Fin 6 ⊕ Fin 1 × Fin 8 → Finset (Fin 2))
    (h : ∀ y i, ∑ x, (if i ∈ g x then (1 : ℤ) else 0) *
      ((if curlEnd x = curlStart y then 1 else 0) - if curlStart x = curlStart y then 1 else 0) = 0)
    (h' : ∀ y i, ∑ x, (if i ∈ g x then (1 : ℤ) else 0) *
      ((if curlEnd x = curlEnd y then 1 else 0) - if curlStart x = curlEnd y then 1 else 0) = 0)
    (p : ℝ × ℝ) (i : Fin 2) :
    ∑ x, (if i ∈ g x then (1 : ℤ) else 0) *
      ((if (curl true 1 one_pos).pieceHead x = p then 1 else 0) -
        if (curl true 1 one_pos).pieceTail x = p then 1 else 0) = 0 := by
  by_cases hp : ∃ y, (curl true 1 one_pos).pieceTail y = p
  · obtain ⟨y, rfl⟩ := hp
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (h y i)
    simp only [(curl_piece_ends x).1, (curl_piece_ends x).2, (curl_piece_ends y).1,
      halfPoint_injective.eq_iff]
  by_cases hp' : ∃ y, (curl true 1 one_pos).pieceHead y = p
  · obtain ⟨y, rfl⟩ := hp'
    refine (Finset.sum_congr rfl fun x _ => ?_).trans (h' y i)
    simp only [(curl_piece_ends x).1, (curl_piece_ends x).2, (curl_piece_ends y).2,
      halfPoint_injective.eq_iff]
  simp only [not_exists] at hp hp'
  exact Finset.sum_eq_zero fun x _ => by simp [hp x, hp' x]

variable {r r' : (curl true 1 one_pos).State} (hr : (r 0 : ℕ) = 1) (hr' : (r' 0 : ℕ) = 0)
include hr hr'

/-- The two colourings for each colour of the strand, in the resolutions. -/
theorem exists_colourings (b : Fin 2) : ∃ γ γ',
    (((curl true 1 one_pos).resolution r).IsColouring γ ∧
      (curl true 1 one_pos).pieceColour r γ = thickColour b) ∧
    ((curl true 1 one_pos).resolution r').IsColouring γ' ∧
      (curl true 1 one_pos).pieceColour r' γ' = smoothColour b := by
  let D := curl true 1 one_pos
  have hgt : ∀ x, (thickColour b x).card = D.pieceThickness r x :=
    fun x => by rw [curl_piece_thickness, hr]; revert x b; decide
  have hgs : ∀ x, (smoothColour b x).card = D.pieceThickness r' x :=
    fun x => by rw [curl_piece_thickness, hr']; clear hgt; revert x b; decide
  exact ⟨_, _, ⟨(D.isColouring_pieces_iff hgt).2 (conserved (thickColour b)
      (by clear hgt hgs; revert b; decide +kernel) (by clear hgt hgs; revert b; decide +kernel)),
      D.pieceColour_comp hgt⟩,
    (D.isColouring_pieces_iff hgs).2 (conserved (smoothColour b)
      (by clear hgt hgs; revert b; decide +kernel) (by clear hgt hgs; revert b; decide +kernel)),
      D.pieceColour_comp hgs⟩

/-- The membrane takes each colouring with a thick edge to that of the smoothing. -/
theorem colourMatrix_ne_zero {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep ((curl true 1 one_pos).resolution r) ((curl true 1 one_pos).resolution r') P)
    (b : Fin 2) {γ γ'} (hγ : ((curl true 1 one_pos).resolution r).IsColouring γ)
    (hb : (curl true 1 one_pos).pieceColour r γ = thickColour b)
    (hγ' : ((curl true 1 one_pos).resolution r').IsColouring γ')
    (hb' : (curl true 1 one_pos).pieceColour r' γ' = smoothColour b) :
    FoamBetween.colourMatrix 2 (FoamBetween.membrane hs) γ γ' ≠ 0 := by
  refine DrawnDiagram.colourMatrix_membrane_ne_zero hs (x := .inr (0, 3))
    (by rw [curl_piece_thickness, curl_piece_thickness, hr, hr']; decide) hγ hγ' (a := b) ?_
  rw [hb, hb']
  intro x i
  rw [curl_piece_thickness, curl_piece_thickness, hr, hr']
  clear hb hb'
  revert b x i
  decide +kernel

/-- For `gl_2` the membrane from the resolution with a thick edge of a positive curl to the
smoothing acts by a map that is not zero. -/
theorem foamMap_membrane_ne_zero {P : Fin 4 → ℝ × ℝ}
    (hs : IsSquareStep ((curl true 1 one_pos).resolution r)
      ((curl true 1 one_pos).resolution r') P) :
    StateSpace.foamMap 2 ℚ (FoamBetween.membrane hs) ≠ 0 := by
  classical
  have hd : ∀ s, HasDualFamilies 2 ((curl true 1 one_pos).resolution s) :=
    (curl true 1 one_pos).hasDualFamilies_resolution_of_moves 2 (isTraceInvariant_hasDualFamilies 2)
      (Brick.brickMoves_hasDualFamilies 2)
  obtain ⟨γ, γ', ⟨hγ, hb⟩, hγ', hb'⟩ := exists_colourings hr hr' 0
  exact StateSpace.foamMap_ne_zero_of_colourMatrix (hd r) (hd r') _
    ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
    ⟨γ', Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ'⟩⟩
    (colourMatrix_ne_zero hr hr' hs 0 hγ hb hγ' hb')

end CurlZip

end GlFoam
