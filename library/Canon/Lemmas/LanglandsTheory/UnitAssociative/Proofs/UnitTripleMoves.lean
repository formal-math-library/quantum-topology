import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitStepMoves

/-!
# Points of three steps with tensor moves over the unit

For the image of the trivial representations of a reductive group, a point of three steps over a
point of the unit locus, each step that point, with a restriction to the second operator of the
left bracketing whose two steps are that point too, has moves that are tensor products on
homology, as soon as the move of two steps is one wherever both steps are that point.  So such
points give the supply of three steps with tensor moves.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main results

* `LanglandsTheory.UnitAssociative.forall_isHomologyTensor_tripleMoves`: the three moves;
* `LanglandsTheory.UnitAssociative.hasUnitTriples_of_pairMoves`: the supply.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry DerivedGeometry.Koszul
  ClassicalLanglands LanglandsStatement LanglandsSpectral
open LanglandsStatement.FactorisationOperad (toFinPtd)

namespace LanglandsTheory.UnitAssociative

/-- With the first two of three steps joined each output has one step or two. -/
theorem joinFirst_cases (b₀ : Fin 2) :
    (∀ x y, joinFirst x = b₀ → joinFirst y = b₀ → x = y) ∨
      ∃ ι : Fin 2 →o Fin 3, StrictMono ι ∧ ∀ a, joinFirst a = b₀ ↔ ∃ c, ι c = a := by
  obtain rfl | rfl : b₀ = 0 ∨ b₀ = 1 := by omega
  · exact Or.inr ⟨firstPair, strictMono_firstPair, joinFirst_eq_zero_iff⟩
  · exact Or.inl eq_of_joinFirst_eq_one

/-- The selection of the last two of three steps. -/
def lastPair : Fin 2 →o Fin 3 := ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.2 h⟩

/-- With the last two of three steps joined each output has one step or two. -/
theorem joinLast_cases (b₀ : Fin 2) :
    (∀ x y, joinLast x = b₀ → joinLast y = b₀ → x = y) ∨
      ∃ ι : Fin 2 →o Fin 3, StrictMono ι ∧ ∀ a, joinLast a = b₀ ↔ ∃ c, ι c = a := by
  obtain rfl | rfl : b₀ = 0 ∨ b₀ = 1 := by omega
  · exact Or.inl eq_of_joinLast_eq_zero
  · exact Or.inr ⟨lastPair, fun _ _ h => Fin.succ_lt_succ_iff.2 h, joinLast_eq_one_iff⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  (hH : HopfAlgebra.IsReductive k H)
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)

include hH in
/-- **The moves at a point of three steps that are one chain.**  Both first moves, and the last
move at a restriction to the second operator on the left whose two steps are that chain, are
tensor products on homology if that of two steps is one at such points. -/
theorem forall_isHomologyTensor_tripleMoves {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (hR : IsFieldAlgebra R) {P : RootedChainPoint.{u, u + 1} k H X}
    (hpair : PairMovesTensor (unitImage S) (unitImage_proj hS) (algebraVertex R) P)
    {a b : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌}
    {Y C : RootedChainPoint.{u, u + 1} k H X} (hY : chainsOf a = ComposableArrows.mk₀ Y)
    (haR : algebrasOf a = algebraVertex R) (hsteps : ∀ i : Fin 3, IsStep i Y P)
    (hC : chainsOf b = ComposableArrows.mk₀ C) (hbR : algebrasOf b = algebraVertex R)
    (hsteps' : ∀ i : Fin 2, IsStep i C P)
    (ha₀ : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation leftSteps).obj (partAtLevel toFinPtd leftSteps (i := 0) (l := 0)
        (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (ha₀' : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation rightSteps).obj (partAtLevel toFinPtd rightSteps (i := 0)
        (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (hb : (spaceOperations k H X).app _ b = ComposableArrows.mk₀
      ((SubOperation.toOperation leftSteps).obj (partAtLevel toFinPtd leftSteps (i := 1) (l := 1)
        (j := 2) le_rfl (Fin.le_last _) (0 : Fin 1)))) :
    (∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1)
        (0 : Fin 1) a ha₀).map (sectionAt (unitImage S) (unitImage_proj hS) leftSteps))) i) ∧
    (∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1)
        (0 : Fin 1) a ha₀').map (sectionAt (unitImage S) (unitImage_proj hS) rightSteps))) i) ∧
    ∀ i, IsHomologyTensor (levelEdgeMap ((moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2)
        (0 : Fin 1) b hb).map (sectionAt (unitImage S) (unitImage_proj hS) leftSteps))) i := by
  refine ⟨forall_isHomologyTensor_firstMove_steps hH hS joinFirst surjective_joinFirst
      joinFirst_cases hR hpair hY haR hsteps ha₀,
    forall_isHomologyTensor_firstMove_steps hH hS joinLast surjective_joinLast joinLast_cases hR
      hpair hY haR hsteps ha₀', ?_⟩
  have hb₁ := hb.trans (congrArg ComposableArrows.mk₀ (toOperation_obj_eq
    whiskerLeft_secondSteps.1 (x := partAtLevel toFinPtd pairSteps (i := 0) (l := 0)
      (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) (0 : Fin 1)) rfl rfl rfl HEq.rfl))
  exact (forall_isHomologyTensor_move_restrict (unitImage S) (unitImage_proj hS)
    whiskerLeft_secondSteps.1 (i := (1 : Fin 3)) (j := 2) rfl rfl (Fin.le_last 1) HEq.rfl b hb
    hb₁).2 (hpair b hb₁ C hC hbR hsteps')

include hH in
/-- **The supply of three steps with tensor moves at the image of the trivial representations**,
from such points with a restriction whose two steps are the point, if the move of two steps is a
tensor product on homology wherever both steps are one point of the unit locus. -/
theorem hasUnitTriples_of_pairMoves
    (hgeometry :
    ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
      ∀ (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L],
        (CommAlgCat.of k L ≅
          (grassmannianGerbe k H X 0).p.obj (ClassicalPrestack.classicalPointAt y)) →
      ClassicalPrestack.classicalPointAt y ∈ UnitLocus.unitLocus k H X 0 →
      ∃ (a z b b' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
        (ρz : SSet.Edge a z) (ρ : SSet.Edge a b) (ρ' : SSet.Edge a b') (j : SSet.Edge b' b)
        (t t' s : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋2⦌)
        (_ : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
          ((SubOperation.toOperation leftSteps).obj (partAtLevel toFinPtd leftSteps (i := 0)
            (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
        (_ : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
          ((SubOperation.toOperation rightSteps).obj (partAtLevel toFinPtd rightSteps (i := 0)
            (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
        (_ : (spaceOperations k H X).app _ b = ComposableArrows.mk₀
          ((SubOperation.toOperation leftSteps).obj (partAtLevel toFinPtd leftSteps (i := 1)
            (l := 1) (j := 2) le_rfl (Fin.le_last _) (0 : Fin 1))))
        (Y : RootedChainPoint.{u, u + 1} k H X),
        chainsOf a = ComposableArrows.mk₀ Y ∧
        algebrasOf a = algebraVertex R ∧
        (∀ i : Fin 3, IsStep i Y (deRhamPointObject _ y).obj.point) ∧
        algebrasOf ρz.edge = (DGAlgebra k).σ 0 (algebrasOf a) ∧
        IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
          leftSteps (0 : Fin 1) a b z ρ ρz t ∧
        IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
          rightSteps (0 : Fin 1) a b' z ρ' ρz t' ∧
        ((spaceOperations k H X).app _ s = ComposableArrows.mk₂
            (𝟙 (Translations.stepsOperation.{u} 1))
            (Hecke.toOutputPart (Translations.stepsOperation.{u} 1)) ∧
          algebrasOf s = (DGAlgebra k).σ 1 ((DGAlgebra k).σ 0 (algebrasOf a)) ∧
          (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 2 s = j.edge ∧
          (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 s =
            (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t' ∧
          (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 s =
            (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t) ∧
        ∃ C : RootedChainPoint.{u, u + 1} k H X, chainsOf b = ComposableArrows.mk₀ C ∧
          ∀ i : Fin 2, IsStep i C (deRhamPointObject _ y).obj.point)
    (hpair : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
      ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
        SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex R →
      ClassicalPrestack.classicalPointAt y ∈ UnitLocus.unitLocus k H X 0 →
      PairMovesTensor (unitImage S) (unitImage_proj hS) (algebraVertex R)
        (deRhamPointObject _ y).obj.point) :
    HasUnitTriples (unitImage S) (unitImage_proj hS) := by
  intro R hR y hy L _ _ _ e hu
  obtain ⟨a, z, b, b', ρz, ρ, ρ', j, t, t', s, ha₀, ha₀', hb, Y, hY, haR, hstep, hρz, ht, ht', hq,
    C, hC, hstep'⟩ := hgeometry R hR y hy L e hu
  have hbR : algebrasOf b = algebraVertex R :=
    algebrasOf_tgt ρ (ht.algebra_ρ.trans (congrArg ((DGAlgebra k).σ 0) haR))
  obtain ⟨G, G₁, G'⟩ := forall_isHomologyTensor_tripleMoves hH hS hR (hpair R hR y hy hu) hY haR
    hstep hC hbR hstep' ha₀ ha₀' hb
  exact ⟨a, z, b, b', ρz, ρ, ρ', j, t, t', s, ha₀, ha₀', hb, Y, hY, haR, hstep, hρz, ht, ht', hq,
    G, G₁, G'⟩

end LanglandsTheory.UnitAssociative

end
