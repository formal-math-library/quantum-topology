import Canon.Lemmas.LanglandsTheory.UnitAssociative.MoveQuasiIsos
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.OffUnitVanishing
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TripleFirstMoves

/-!
# The moves at steps left alone

For the image of the trivial representations in the crystals on the local Hecke spaces the move of
an operator at an output with one input is a quasi-isomorphism.  So when the first two of three
steps are joined the move at the last is one, and the selection of the first two moves by
quasi-isomorphisms at single inputs.  These are two hypotheses of the first moves at a point of
three steps.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.moveQuasiIso_joinFirstSteps`: the last step;
* `LanglandsTheory.UnitAssociative.firstMoveQuasiIso_selectedSteps`: selections of steps;
* `LanglandsTheory.UnitAssociative.firstMoveQuasiIso_firstPairSteps`: the first two.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Koszul
  ClassicalLanglands LanglandsStatement LanglandsStatement.FactorisationOperad LanglandsSpectral

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  (hH : HopfAlgebra.IsReductive k H)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

include hH in
/-- **At the last of three steps, left alone, the move is a quasi-isomorphism.** -/
theorem moveQuasiIso_joinFirstSteps
    (b : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (hb : (spaceOperations k H X).app _ b = ComposableArrows.mk₀
      ((SubOperation.toOperation joinFirstSteps.{u}).obj (partAtLevel toFinPtd _ (i := 0) (l := 0)
        (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) (1 : Fin 2)))) :
    MoveQuasiIso (unitImage S) (unitImage_proj hS) (σ := joinFirstSteps.{u}) (1 : Fin 2) b hb :=
  fun _ _ hc => isQuasiIsoAt_moveEdge_of_uniqueInputs hH (σ := joinFirstSteps.{u})
    (r := (1 : Fin 2))
    (fun p q hp hq => eq_of_joinFirst_eq_one p q (Option.some_injective _ hp)
      (Option.some_injective _ hq))
    (isCorrespondenceSection_sectionAt (unitImage S) (unitImage_proj hS) joinFirstSteps.{u})
    (isUniversalValue_unitImage hH hS joinFirstSteps.{u} (1 : Fin 2)) b hb hc

include hH in
/-- **The selection of some steps moves by quasi-isomorphisms.** -/
theorem firstMoveQuasiIso_selectedSteps {p m : ℕ} (ι : Fin (m + 1) →o Fin p) (hι : StrictMono ι)
    (hW : SSet.leftFibrations (lift (spaceOperations k H X) (spaceAlgebras k H X)))
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (selectedSteps.{u} ι hι)).obj (partAtLevel toFinPtd _ (i := 0)
        (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1)))) :
    FirstMoveQuasiIso (unitImage S) (unitImage_proj hS) (σ := selectedSteps.{u} ι hι) (0 : Fin 1)
      a ha := by
  let τ : ComposableArrows FactorisationOperad.{u + 1} 1 :=
    ComposableArrows.mk₁ (selectSteps ι hι.injective)
  have hτ : (selectedSteps.{u} ι hι).whiskerLeft
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor = τ :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine firstMoveQuasiIso_of_restrictions (unitImage S) (unitImage_proj hS)
    (σ := selectedSteps.{u} ι hι) (r := (0 : Fin 1)) hW (fun (r₁ : Fin (m + 1)) _ => ?_) ?_ a ha
  · exact ⟨ι r₁, (positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).2 rfl, fun x hx =>
        ((positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).1 hx).symm⟩
  intro (r₁ : Fin (m + 1)) _ b hb
  refine isQuasiIsoAt_move_restrict (unitImage S) (unitImage_proj hS) (σ := selectedSteps.{u} ι hι)
    (τ := τ) hτ (i := (0 : Fin 3)) (j := 1) rfl rfl (Fin.zero_le 1) (r₀ := r₁) HEq.rfl b hb
    fun hb₀ _ _ hc => ?_
  exact isQuasiIsoAt_moveEdge_of_uniqueInputs hH (σ := τ) (r := r₁)
    (fun p q hp hq =>
      ((positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).1 hp).symm.trans
      ((positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).1 hq))
    (isCorrespondenceSection_sectionAt (unitImage S) (unitImage_proj hS) τ)
    (isUniversalValue_unitImage hH hS τ r₁) b hb₀ hc

include hH in
/-- **The selection of the first two of three steps moves by quasi-isomorphisms.** -/
theorem firstMoveQuasiIso_firstPairSteps
    (hW : SSet.leftFibrations (lift (spaceOperations k H X) (spaceAlgebras k H X)))
    (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation firstPairSteps.{u}).obj (partAtLevel toFinPtd _ (i := 0) (l := 0)
        (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1)))) :
    FirstMoveQuasiIso (unitImage S) (unitImage_proj hS) (σ := firstPairSteps.{u}) (0 : Fin 1)
      a ha :=
  firstMoveQuasiIso_selectedSteps hH hS firstPair strictMono_firstPair hW a ha

end LanglandsTheory.UnitAssociative

end
