/-
The second reduction of the square face.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareFace
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareFaceRelation
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamComposite
import Canon.Lemmas.LinkPoly.FoamEvaluation.LatticeCriterion
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexSteps

/-!
# The second reduction of a square face

A second unit of flow round the middle square turns the web with the square face into one circle:
two of its sides then have thickness three, which for three pigments carries all of them, and the
two others thickness two.  The foams from one reduction of the square face through it to the
other are successive membranes round one square, so they compose to zero.

* `GlFoam.Witness.outerCircle`: the second reduction.
* `GlFoam.colourBlock_eq_zero_of_pairing`: a matrix that pairs everything to zero vanishes on
  colourings.
* `GlFoam.colourBlock_membrane_comp`: so do two successive membranes.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace Witness

/-- The second reduction of the square face. -/
noncomputable def outerCircle : PlaneWeb where
  numEdges := 10
  tail := facePoint ∘ faceTail
  head := facePoint ∘ faceHead
  thickness := ![1, 3, 1, 1, 1, 1, 1, 3, 2, 2]
  thickness_pos e := by fin_cases e <;> decide
  tail_ne_head := squareFace.tail_ne_head
  meet := faceSegments_meet
  degree := squareFace.degree
  flow p := by
    by_cases hp : ∃ v, facePoint v = p
    · obtain ⟨v, rfl⟩ := hp
      simp only [Function.comp_apply, facePoint_injective.eq_iff]
      revert v
      decide
    · push Not at hp
      simp only [Function.comp_apply, sum_filter_facePoint _ _ _ hp]

open Classical in
/-- The square face and the second reduction differ by a unit of flow round the middle square. -/
theorem isSquareStep_outerCircle :
    IsSquareStep squareFace outerCircle (facePoint ∘ faceCorner) := by
  refine isSquareStep_of_faceSegments (fun x => ?_) fun p q => ?_
  · rcases x with e | e <;> exact ⟨e, rfl, rfl⟩
  by_cases hp : ∃ v, facePoint v = p
  · by_cases hq : ∃ v, facePoint v = q
    · obtain ⟨v, rfl⟩ := hp
      obtain ⟨w, rfl⟩ := hq
      simp only [PlaneWeb.netFlow, outerCircle, squareFace, Function.comp_apply,
        facePoint_injective.eq_iff]
      revert v w
      decide
    · push Not at hq
      simp [PlaneWeb.netFlow, outerCircle, squareFace, hq]
  · push Not at hp
    simp [PlaneWeb.netFlow, outerCircle, squareFace, hp]

/-- No segment of either reduction runs against one of the other. -/
theorem not_against_outerCircle (a : Fin twoSquares.numEdges) (b : Fin outerCircle.numEdges) :
    ¬ (twoSquares.tail a = outerCircle.head b ∧ twoSquares.head a = outerCircle.tail b) := by
  change Fin 8 at a
  change Fin 10 at b
  change ¬ (facePoint (faceTail (Fin.castAdd 2 a)) = facePoint (faceHead b) ∧
    facePoint (faceHead (Fin.castAdd 2 a)) = facePoint (faceTail b))
  rw [facePoint_injective.eq_iff, facePoint_injective.eq_iff]
  revert a b
  decide

end Witness

variable {N : ℕ} {Γ Γ₁ Γ' : PlaneWeb}

/-- A matrix that pairs every colour vector and covector to zero is zero on colourings, between
webs with integral splittings. -/
theorem colourBlock_eq_zero_of_pairing (hs : HasIntegralSplitting N Γ)
    (hs' : HasIntegralSplitting N Γ')
    {M : Matrix (Fin Γ.numEdges → Finset (Fin N)) (Fin Γ'.numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (h : ∀ (F : FoamBetween PlaneWeb.empty Γ) (G : FoamBetween Γ' PlaneWeb.empty),
      Matrix.vecMul (FoamBetween.colourVector N F) M ⬝ᵥ FoamBetween.colourCovector N G = 0) :
    colourBlock M = 0 := by
  classical
  have key : ∀ a b, ∀ x ∈ rowPart N Γ a, ∀ y ∈ columnPart N Γ' b,
      Matrix.vecMul x (colourBlock M) ⬝ᵥ y = 0 := by
    intro a b x hx y hy
    induction hx using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [Matrix.add_vecMul, add_dotProduct, hu, hv, add_zero]
    | smul c u _ hu =>
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, zsmul_eq_mul, mul_assoc, ← Finset.mul_sum] at hu ⊢
      rw [hu, mul_zero]
    | mem x hx =>
      obtain ⟨p, n, F, -, -, -, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | zero => simp
      | add u v _ _ hu hv => rw [dotProduct_add, hu, hv, add_zero]
      | smul c u _ hu =>
        simp only [dotProduct, Pi.smul_apply, zsmul_eq_mul, mul_left_comm _ (c : RatFunInt N),
          ← Finset.mul_sum] at hu ⊢
        rw [hu, mul_zero]
      | mem y hy =>
        obtain ⟨q, m, G, -, -, -, rfl⟩ := hy
        have e' := h F G
        calc _ = algebraMap (SymPoly N ℤ) (RatFunInt N) p * algebraMap (SymPoly N ℤ) (RatFunInt N) q *
              (Matrix.vecMul (FoamBetween.colourVector N F) M ⬝ᵥ
                FoamBetween.colourCovector N G) := by
              simp only [colourBlock, Matrix.vecMul, dotProduct, Matrix.submatrix_apply]
              rw [sum_labelling_eq_sum_colourings (N := N) (fun γ' => (∑ γ,
                FoamBetween.colourVector N F γ * M γ γ') *
                  FoamBetween.colourCovector N G γ') fun γ' hγ' => by
                    rw [FoamBetween.colourCovector_eq_zero G fun h' => hγ' h'.isColouring,
                      mul_zero],
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ' _ => ?_
              rw [sum_labelling_eq_sum_colourings (N := N) (fun γ =>
                FoamBetween.colourVector N F γ * M γ γ'.1) fun γ hγ => by
                  rw [FoamBetween.colourVector_eq_zero F fun h' => hγ h'.isColouring, zero_mul]]
              simp only [Finset.sum_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun γ _ => by ring
          _ = 0 := by rw [e', mul_zero]
  obtain ⟨n, d, C, X, hC, hX, hCX⟩ := id hs
  obtain ⟨n', d', C', X', hC', hX', hCX'⟩ := id hs'
  have hXMC : X * colourBlock M * C' = 0 :=
    Matrix.ext fun a b => key _ _ _ (hX a) _ (hC' b)
  calc colourBlock M
      = C * (X * colourBlock M * C') * X' := by
        rw [Matrix.mul_assoc X, ← Matrix.mul_assoc C, hCX, Matrix.one_mul, Matrix.mul_assoc, hCX',
          Matrix.mul_one]
    _ = 0 := by rw [hXMC, Matrix.mul_zero, Matrix.zero_mul]

/-- **Two successive membranes round one quadrilateral are zero on colourings.** -/
theorem colourBlock_membrane_comp {P : Fin 4 → ℝ × ℝ} (hs : HasIntegralSplitting N Γ)
    (hm : HasIntegralSplitting N Γ₁) (hs' : HasIntegralSplitting N Γ') (h₁ : IsSquareStep Γ Γ₁ P)
    (h₂ : IsSquareStep Γ₁ Γ' P)
    (hdir : ∀ a b, ¬ (Γ.tail a = Γ'.head b ∧ Γ.head a = Γ'.tail b)) :
    colourBlock (FoamBetween.colourMatrix N
      ((FoamBetween.membrane h₁).stack (FoamBetween.membrane h₂))) = 0 := by
  have hG := fun γ (hγ : Γ.IsColouring γ) => hs.isFillable hγ
  have hr := fun γ (hγ : Γ₁.IsColouring γ) => hm.isFillable hγ
  have hG' := fun γ (hγ : Γ'.IsColouring γ) => hs'.isFillable hγ
  rw [← SlabFoam.colourMatrix_toSlab _ hG hG', SlabFoam.toSlab_stack,
    SlabFoam.colourMatrix_stack _ _ hr, SlabFoam.colourMatrix_toSlab _ hG hr,
    SlabFoam.colourMatrix_toSlab _ hr hG']
  refine colourBlock_eq_zero_of_pairing hs hs' fun F G => ?_
  have e := SlabFoam.evaluation_stack_stack (F.stack (FoamBetween.membrane h₁))
    (FoamBetween.membrane h₂).toSlab G hr hG'
  rw [SlabFoam.colourMatrix_toSlab _ hr hG', FoamBetween.colourVector_stack] at e
  rw [← Matrix.vecMul_vecMul]
  exact e.symm.trans (evaluation_twoStepFoam h₁ h₂ F G hdir)

namespace SquareFace

open Witness

/-- The colourings of the second reduction can be filled, and have an integral splitting. -/
theorem hasIntegralSplitting_outerCircle : HasIntegralSplitting 3 outerCircle :=
  hasIntegralSplitting outerCircle (by unfold PlaneWeb.IsGl; decide) faceTail faceHead rfl rfl
    (by decide) (by decide)

/-- **Relation (9) for three pigments**: from the first reduction through the square face to the
second is zero on colourings. -/
theorem firstToSecond_eq_zero :
    colourBlock (FoamBetween.colourMatrix 3
      ((FoamBetween.membrane isSquareStep_squareFace).stack
        (FoamBetween.membrane isSquareStep_outerCircle))) = 0 :=
  colourBlock_membrane_comp hasIntegralSplitting_twoSquares hasIntegralSplitting_squareFace
    hasIntegralSplitting_outerCircle _ _ not_against_outerCircle

/-- **Relation (10) for three pigments**: from the second reduction through the square face to
the first is zero on colourings. -/
theorem secondToFirst_eq_zero :
    colourBlock (FoamBetween.colourMatrix 3
      ((FoamBetween.membrane isSquareStep_outerCircle.symm).stack
        (FoamBetween.membrane isSquareStep_squareFace.symm))) = 0 :=
  colourBlock_membrane_comp hasIntegralSplitting_outerCircle hasIntegralSplitting_squareFace
    hasIntegralSplitting_twoSquares _ _ fun a b h => not_against_outerCircle b a ⟨h.2.symm, h.1.symm⟩

end SquareFace

end GlFoam
