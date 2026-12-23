import Canon.Lemmas.LanglandsTheory.Grassmannian.GluedChain
import Canon.Lemmas.LanglandsTheory.Tori.PositionFrames

/-!
# Every cocharacter is the position of a point of the Grassmannian

At a point of the curve with values in a field the disc is that of power series in a variable `ϖ`.
Trivial bundles at all nodes, glued off the point by left translation with `l(ϖ)` for every step
made, form a point of the Beilinson–Drinfeld Grassmannian of position `l`; its roots are free, as
relative determinants over a field are.

## Main results

* `LanglandsTheory.Grassmannian.gluedPoint`: the bundles glued by `l(ϖ)`.
* `LanglandsTheory.Grassmannian.exists_hasPosition`: the point exists.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  ClassicalLanglands InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation
open scoped MonObj TensorProduct LaurentPolynomial PowerSeries LaurentSeries

namespace LanglandsTheory.Grassmannian

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ) (l : Λ →+ ℤ)

/-- The value of a cocharacter is natural in the algebra. -/
theorem testHom_comp_cocharacterPoint {R R' : CommAlgCat.{u} k} (φ : R ⟶ R') (v : (R : Type u)ˣ) :
    testHom φ ≫ GrassmannianPoint.cocharacterPoint P l v =
      GrassmannianPoint.cocharacterPoint P l (Units.map (φ.hom : (R : Type u) →* R') v) :=
  testHom_comp_liftPoint (P.cocharacterHom l : H →ₐ[k] k[T;T⁻¹]) φ v

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Chain

variable (R : Type u) [Field R] [Algebra k R] (x : testScheme (CommAlgCat.of k R) ⟶ X)
  (ϖ : discRing (pointDisc R x).tuple)

/-- The value of the cocharacter at a node. -/
abbrev pointAt (n : ChainNode oneStep.{u}) :
    testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc (tupleOf R x))) ⟶ hopfGroup k H :=
  valuePointAt (fun v => GrassmannianPoint.cocharacterPoint P l v) R x ϖ n

variable [Flat (hopfGroup k H).hom] [LocallyOfFinitePresentation (hopfGroup k H).hom]

/-- The restriction of trivial bundles along nodes, moved by the cocharacter. -/
abbrev positionMap {n n' : ChainNode oneStep.{u}} (h : n ≤ n') :
    SchemeTorsor.MapOver (functionsTestHom X (nodeHom R x h))
      (SchemeTorsor.trivial (hopfGroup k H) _) (SchemeTorsor.trivial (hopfGroup k H) _) :=
  glueMap (fun v => GrassmannianPoint.cocharacterPoint P l v) R x ϖ h

/-- Trivial bundles glued off the point by the cocharacter. -/
abbrev positionChain
    (hϖ : ∃ w : (PuncturedDiscData.functionsFunctor.obj (offDisc R x) : Type u)ˣ,
      w.val = (toPuncturedAt (offDisc R x).tuple (offDisc R x).puncturedLabels).hom ϖ) :
    ChainPoint.{u, u + 1} X (hopfGroup k H) :=
  glueChain (fun v => GrassmannianPoint.cocharacterPoint P l v)
    (fun φ v => testHom_comp_cocharacterPoint P l φ v) R x ϖ hϖ

end Chain

section GluedPoint

variable [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [LocallyOfFinitePresentation (hopfGroup k H).hom] (hH : HopfAlgebra.IsReductive k H)
  (x : testScheme (CommAlgCat.of k k) ⟶ X) (ϖ : discRing (pointDisc k x).tuple)
  (hϖ : ∃ w : (PuncturedDiscData.functionsFunctor.obj (offDisc k x) : Type u)ˣ,
    w.val = (toPuncturedAt (offDisc k x).tuple (offDisc k x).puncturedLabels).hom ϖ)

include hH in
/-- The relative determinants of runs of the glued chain are free. -/
theorem nonempty_runDet_positionChain (D : RootSet (positionChain P l k x ϖ hϖ).operation) :
    Nonempty ((positionChain P l k x ϖ hϖ).RunDet D ≃ₗ[(positionChain P l k x ϖ hϖ).algebra]
      (positionChain P l k x ϖ hϖ).algebra) :=
  haveI := LanglandsSpectral.invertible_runDet_chainPoint hH (positionChain P l k x ϖ hϖ) D
  haveI : IsLocalRing (positionChain P l k x ϖ hϖ).algebra := inferInstanceAs (IsLocalRing k)
  nonempty_linearEquiv_self _ _

/-- The point of the bundles glued by `l(ϖ)`, trivialised by the unit section, with free roots. -/
def gluedPoint : RootedGrassmannianPoint k H X 0 where
  point :=
    { chain := positionChain P l k x ϖ hϖ
      root := fun _ => ModuleCat.of (positionChain P l k x ϖ hϖ).algebra
        (positionChain P l k x ϖ hϖ).algebra
      invertible := fun _ => inferInstanceAs (Module.Invertible
        (positionChain P l k x ϖ hϖ).algebra (positionChain P l k x ϖ hϖ).algebra)
      square := fun D => (nonempty_runDet_positionChain P l hH x ϖ hϖ D).some.symm.toLinearMap ∘ₗ
        (TensorProduct.lid _ _).toLinearMap
      square_bijective := fun D => ((TensorProduct.lid _ _).trans
        (nonempty_runDet_positionChain P l hH x ϖ hϖ D).some.symm).bijective
      mul := fun h => absurd h not_isSplit_oneStep
      mul_bijective := fun h => absurd h not_isSplit_oneStep
      square_mul := fun h => absurd h not_isSplit_oneStep
      mul_mul := fun h => absurd h not_isSplit_oneStep
      mul_swap := fun h => absurd h not_isSplit_oneStep }
  operation_eq := rfl
  frame := lift (𝟙 _) 1
  frame_proj := lift_fst _ _

/-- The glued point has position `l`, for a generator `ϖ`. -/
theorem hasPosition_gluedPoint
    (hgen : ∀ i, pointDiscIdeal (offDisc k x).tuple i = Ideal.span {ϖ}) :
    (gluedPoint P l hH x ϖ hϖ).HasPosition P l := by
  let N : ChainNode oneStep.{u} := (ChainPoint.endNode rfl).offPoints Set.univ
  let N₀ : ChainNode oneStep.{u} := (ChainPoint.startNode rfl).around Set.univ
  let N₁ : ChainNode oneStep.{u} := (ChainPoint.endNode rfl).around Set.univ
  let T := pointAt P l k x ϖ N
  have h₀ : N₀ ≤ N := ⟨subset_rfl, fun _ hj => hj.elim, fun _ _ _ _ _ => trivial⟩
  have hstart : stepsAt N₀ = 0 := if_neg fun h => h.elim
  have hend : stepsAt N = 1 := if_pos ⟨rfl, rfl⟩
  have hend₁ : stepsAt N₁ = 1 := if_pos ⟨rfl, rfl⟩
  have hu : IsUnit (valueAt k x ϖ N) := isUnit_valueAt k x ϖ hϖ subset_rfl
  let A := gluedPoint P l hH x ϖ hϖ
  have hF := ChainMoves.eq_sectionAt (C := A.point.chain) h₀ A.frame A.frame_proj
    (F := lift (𝟙 _) T⁻¹) (lift_fst _ _) (lift_comp_translateMap _
      ((congrArg (fun z : ℤ => T ^ z * T⁻¹) (show stepsAt N - stepsAt N₀ = 1 by omega)).trans
        (by rw [zpow_one, mul_inv_cancel]; rfl)))
  have hE := ChainMoves.eq_sectionAt (C := A.point.chain) (n := N₁) (N := N)
    ((ChainPoint.endNode rfl).around_le_offPoints Set.univ) (lift (𝟙 _) 1) (lift_fst _ _)
    (F := lift (𝟙 _) 1) (lift_fst _ _) (lift_comp_translateMap _
      ((congrArg (fun z : ℤ => T ^ z * 1) (show stepsAt N - stepsAt N₁ = 0 by omega)).trans
        (by rw [zpow_zero, mul_one]; rfl)))
  refine hasPosition_iff_shape.2 ⟨⟨Iso.refl _⟩, lift (𝟙 _) 1, lift_fst _ _, 1, ϖ, unitAt k x ϖ N,
    hgen, ?_, (congrArg (lift · _ ≫ _) hF.symm).trans (Eq.trans ?_ hE)⟩
  · refine (unitAt_val k x ϖ hu).trans ?_
    exact map_toPuncturedAt_eq (fromPoint k x N) rfl ϖ
  · rw [MonObj.comp_one, one_mul]
    exact (lift_act _ _).trans (congrArg (lift (𝟙 _)) (inv_mul_cancel T))

end GluedPoint

/-- **Every cocharacter is the position of a point of the Grassmannian** at every rational point
of the curve. -/
theorem exists_hasPosition [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ A : RootedGrassmannianPoint k H X 0,
      (∃ e : CommAlgCat.of k k ≅ A.point.chain.algebra,
        ∀ i, testHom e.hom ≫ x = A.point.chain.points i) ∧ A.HasPosition P l := by
  have : LocallyOfFinitePresentation (hopfGroup k H).hom :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
      (RingHom.finitePresentation_algebraMap.2
        (Algebra.FinitePresentation.of_finiteType.1 inferInstance))
  obtain ⟨ϖ, w, hgen, hw⟩ := exists_generator k x
  refine ⟨gluedPoint P l hH x ϖ ⟨w, hw⟩, ⟨Iso.refl _, fun _ => ?_⟩,
    hasPosition_gluedPoint P l hH x ϖ ⟨w, hw⟩ hgen⟩
  exact (congrArg (· ≫ x) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp _)

end LanglandsTheory.Grassmannian
