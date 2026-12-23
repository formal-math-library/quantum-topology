import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.LeafValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.TensorValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.Proofs.UnitBounds
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursLeft
import Canon.Lemmas.LanglandsTheory.UnitAssociative.ThreeStepVanishing

/-!
# The top degree vanishes off position zero

A perverse value of a section on the Grassmannian of one point that is the delta crystal at the
unit over rational points has no homology in degree `-⟨2ρ, l⟩` at the field points of shape
`l ≠ 0`, once over every such point with an algebraically closed field and non-rational label
there is a point of three steps of that shape and label, all over that field, at whose
restrictions the moves are injective in that degree: by associativity one of the three steps then
has no class.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.2.

## Main definitions and results

* `LanglandsTheory.UnitAssociative.HasInjectiveTriples`: the supply of points of three steps;
* `LanglandsTheory.UnitAssociative.forall_homologyVanishes_top`: the vanishing.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory SSet DerivedGeometry DerivedGeometry.Koszul InfinityCat
  ClassicalLanglands LanglandsStatement CommDGAlgCat

namespace LanglandsTheory.UnitAssociative

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)
  (F : nerve FactorisationOperad.{u + 1} ⟶
    correspondenceFamily (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj (spaceOperations k H X) (spaceAlgebras k H X)
    (moduleFamilyProj k) = 𝟙 _)

/-- Over every dg point of the Grassmannian over an algebraically closed field, of the shape of a
dominant `l ≠ 0` and with a label that is not rational, there is a point of three steps over the
same algebra whose steps have that shape and that label, with slot injective first moves and
jointly injective last moves in degree `-⟨2ρ, l⟩` at its restrictions. -/
def HasInjectiveTriples : Prop :=
  ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra S →
    ∀ (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌), (Prestack.dgPoints.algebra _).app _ y = algebraVertex S →
    ∀ (L : Type u) [Field L] [Algebra k L] [IsAlgClosed L],
      (CommAlgCat.of k L ≅ (grassmannianGerbe k H X 0).p.obj
        (ClassicalPrestack.classicalPointAt y)) →
    ∀ (l : Λ →+ ℤ), P.IsDominant l → l ≠ 0 →
      HasPositionShape (ClassicalPrestack.classicalPointAt y).obj P l →
      (∀ x, ¬ RootedGrassmannianPoint.IsAt x (ClassicalPrestack.classicalPointAt y)) →
      ∃ (Q : PartPoint (spaceOperations k H X) (stepsChain.{u} (p := 2)) stepsWhole)
        (Y : RootedChainPoint.{u, u + 1} k H X),
        chainsOf Q.val = ComposableArrows.mk₀ Y ∧ algebrasOf Q.val = algebraVertex S ∧
        (∀ i : Fin 3, ∃ G : (grassmannianGerbe k H X 0).obj,
          ∃ h : G.obj.point.chain.algebra =
              (ClassicalPrestack.classicalPointAt y).obj.point.chain.algebra,
          G.obj.point.chain.algebra = reducedAlgebraOf (algebraVertex S) ∧
          IsStep i Y G.obj.point ∧ HasPositionShape G.obj P l ∧
          ∀ a b, G.obj.point.chain.points a =
            LanglandsStatement.testHom (eqToHom h.symm) ≫
              (ClassicalPrestack.classicalPointAt y).obj.point.chain.points b) ∧
        (∀ (i : Fin 2) (b₁ : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
          (hb₁ : (spaceOperations k H X).app _ b₁ = ComposableArrows.mk₀
            ((SubOperation.toOperation leftSteps).obj (partAtLevel _ leftSteps (i := 0) (l := 0)
              (j := 1) le_rfl (Fin.zero_le _) i)))
          (g : partAtLevel _ leftSteps (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
              (0 : Fin 1) ⟶
            partAtLevel _ leftSteps (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) i)
          (ρ₁ : SSet.Edge Q.val b₁), (spaceOperations k H X).app _ ρ₁.edge =
            ComposableArrows.mk₁ ((SubOperation.toOperation leftSteps).map g) →
          (spaceAlgebras k H X).app _ ρ₁.edge =
            (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ Q.val) → ∀ z,
          IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) i b₁
            hb₁).map (sectionAt F hF leftSteps))) z fun _ => -(l P.twoRho)) ∧
        ∀ (z : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
          (ρz : SSet.Edge Q.val z)
          (b b' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
          (ρ : SSet.Edge Q.val b) (ρ' : SSet.Edge Q.val b')
          (t t' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋2⦌) (ha₀ hz ha₀' hz')
          (hT : IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
            leftSteps (0 : Fin 1) Q.val b z ρ ρz t)
          (hT' : IsRestrictedTriangle (ω := spaceOperations k H X) (β := spaceAlgebras k H X)
            rightSteps (0 : Fin 1) Q.val b' z ρ' ρz t'),
          (spaceAlgebras k H X).app _ ρz.edge =
            (DGAlgebra k).σ 0 ((spaceAlgebras k H X).app _ Q.val) →
          SmallMovesJointlyInjective (σ := leftSteps) F hF (σ' := rightSteps) (0 : Fin 1)
            (0 : Fin 1) Q.val z ha₀ hz ha₀' hz' b hT.operation_b ρ
            ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t) b' hT'.operation_b ρ'
            ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 t') (-(l P.twoRho))

variable {M : (localHeckeSheaves k H X) _⦋0⦌}
  {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))}

/-- **The top degree vanishes off position zero**, by associativity at three steps. -/
theorem forall_homologyVanishes_top (hH : HopfAlgebra.IsReductive k H)
    (hdelta : ∀ x, IsDeltaAtUnit P M hM x)
    (hFM : F.app (op ⦋0⦌) (ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))) = M)
    (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase.{u} k H X)))
    (hinert : ∀ (i : Fin 3) (a : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
      (ha : (spaceOperations k H X).app _ a = ComposableArrows.mk₀
        ((SubOperation.toOperation (inertChain.{u} i)).obj (inertPart i 0))),
      ∀ c j, Koszul.fibre (levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).indexHom j = {c} →
        ((levelEdgeMap ((inertMove i a ha).map
          (sectionAt F hF (inertChain.{u} i)))).maps j).IsQuasiIsoAt c)
    (htriples : HasInjectiveTriples P F hF)
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (hR : IsFieldAlgebra R)
    (y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌)
    (hy : (Prestack.dgPoints.algebra _).app _ y = algebraVertex R)
    (c : (grassmannianGerbe k H X 0).obj) (m : ClassicalPrestack.classicalPointAt y ⟶ c)
    (l : Λ →+ ℤ) (hc : IsField ((grassmannianGerbe k H X 0).p.obj c)) (hl : P.IsDominant l)
    (hl₀ : l ≠ 0) (hs : HasPositionShape c.obj P l) :
    ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y).obj i
      ).toDGModule.HomologyVanishes (-(l P.twoRho)) := by
  by_contra hne
  let _ : Field ((grassmannianGerbe k H X 0).p.obj c) := hc.toField
  let Ω := AlgebraicClosure ((grassmannianGerbe k H X 0).p.obj c : Type u)
  let f : (grassmannianGerbe k H X 0).p.obj c →ₐ[k] Ω := IsScalarTower.toAlgHom k _ Ω
  obtain ⟨S, ε, y', -, d, -, ψ, -, e, -, hS, hy', -, -, -⟩ :=
    exists_common_fieldExtension hy hy m m Ω f f
  have hne' : ¬ ∀ i, ((Prestack.valueTuple _ (grassmannianRestriction M hM) y').obj i
      ).toDGModule.HomologyVanishes (-(l P.twoRho)) := fun h =>
    hne ((forall_homologyVanishes_iff_of_fieldEdge (grassmannianRestriction M hM) d hy hy' hR hS
      _).2 h)
  have hs' : HasPositionShape (ClassicalPrestack.classicalPointAt y').obj P l :=
    hasPositionShape_of_hom ψ.hom hs
  have hc' := isField_classicalPointAt hS hy'
  have hnr : ∀ x, ¬ RootedGrassmannianPoint.IsAt x
      (ClassicalPrestack.classicalPointAt y') := fun x hx =>
    hne' (forall_homologyVanishes_of_isDeltaAtUnit hH (hdelta x) hS hy' (𝟙 _) hc' hx hl hs'
      (Or.inl hl₀))
  obtain ⟨Q, Y, hY, hQR, hsteps, H₁, H₂⟩ :=
    htriples S hS y' hy' Ω (ε ≪≫ eqToIso e) l hl hl₀ hs' hnr
  obtain ⟨p, hp⟩ := exists_forall_mem_boundaries_of_point F hF
    (LanglandsSpectral.leftFibrations_localOperations hL) Q.val Q.ω_val (-(l P.twoRho)) H₁ H₂
  have hs₃ := isCorrespondenceSection_sectionAt F hF (stepsChain.{u} (p := 2))
  obtain ⟨d₀, rfl⟩ := (leafPosition hs₃
    (pointOf (stepsWhole.{u} (p := 2)) Q.val Q.ω_val)).surjective p
  let i : Fin 3 := (stepsWhole.{u} (p := 2)).leaves.orderEmbOfFin rfl d₀
  obtain ⟨G, hGy, hGR, hstep, hsG, hlabel⟩ := hsteps i
  obtain ⟨z, hz, hzG, hzc⟩ := exists_grassmannianPoint X (algebraVertex S) G hGR
  have hz' : (Prestack.dgPoints.algebra _).app _ z =
      algebrasOf (pointOf (stepsWhole.{u} (p := 2)) Q.val Q.ω_val).val :=
    hz.trans (hQR.symm.trans (congrArg algebrasOf (val_pointOf ..).symm))
  have hzv : ∀ j, ((Prestack.valueTuple _ (grassmannianRestriction M hM) z).obj j
      ).toDGModule.HomologyVanishes (-(l P.twoRho)) := by
    have key : ∀ j, ((vertexTuple (Prestack.sectionValue _ (grassmannianRestriction M hM) z)).obj
        j).HomologyVanishes (-(l P.twoRho)) := fun j =>
      (homologyVanishes_leaf_iff_of_isStep i F hF hFM (hinert i)
        (pointOf (stepsWhole.{u} (p := 2)) Q.val Q.ω_val)
        ((congrArg chainsOf (val_pointOf ..)).trans hY) hz'
        ((congrArg (fun w => IsStep i Y w.obj.point) hzG).mpr hstep) d₀ rfl j
        (-(l P.twoRho))).1 fun x hx => hp ⟨x, hx⟩
    rw [← tupleOf_sectionValue]
    exact fun j => homologyVanishes_level_iff.1 (key j)
  refine hne' ?_
  let _ : Field ((grassmannianGerbe k H X 0).p.obj (ClassicalPrestack.classicalPointAt y')) :=
    hc'.toField
  let Ω' := AlgebraicClosure
    ((grassmannianGerbe k H X 0).p.obj (ClassicalPrestack.classicalPointAt y') : Type u)
  let f' : (grassmannianGerbe k H X 0).p.obj (ClassicalPrestack.classicalPointAt y') →ₐ[k] Ω' :=
    IsScalarTower.toAlgHom k _ Ω'
  let g : (grassmannianGerbe k H X 0).p.obj G →ₐ[k] Ω' :=
    f'.comp (CommAlgCat.algEquivOfIso (eqToIso hGy)).toAlgHom
  refine forall_homologyVanishes_of_common_label hH M hM hS hS hz hy' (eqToHom hzc) (𝟙 _) Ω' g f'
    (fun a b => ?_) hsG hs' hzv
  refine (congrArg (fun w => LanglandsStatement.testHom (CommAlgCat.ofHom g) ≫ w)
    (hlabel a b)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine (PuncturedDiscData.testHom_comp _ _).symm.trans
    (congrArg LanglandsStatement.testHom ?_)
  ext t
  change f' ((eqToHom hGy.symm ≫ eqToHom hGy).hom t) = f' t
  rw [eqToHom_trans]
  rfl

end LanglandsTheory.UnitAssociative

end
