import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.LanglandsStatement.ModuleChainFibre

/-!
# The points of the global spaces over an operation with the module as output

Over an operation with the module as output the points over animated algebras are those of the de
Rham prestack of the chains on the curve.

## Main definitions

* `LanglandsStatement.ModuleChainFibre.toGlobalPoints`: the point of a chain.

## Main results

* `LanglandsStatement.ModuleChainFibre.isPullback_toGlobalPoints`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory.Hecke SSet

namespace LanglandsStatement.ModuleChainFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) (ρ : ModuleOperation.{u + 1})

/-- The chains on the curve over an operation among all chains. -/
abbrev inclusion : (rootedCurveFibre L ρ).obj ⥤ HeckeChain χ hχ :=
  ofCurve χ hχ ρ ⋙ Functor.Fiber.fiberInclusion

/-- They lie over the operation and their algebras. -/
theorem inclusion_toBase : inclusion χ hχ ρ ⋙ HeckeChain.toBase χ hχ =
    ((Functor.const _).obj ρ.toOperationObj).prod' (rootedCurveFibre L ρ).p := by
  have h : inclusion χ hχ ρ ⋙ operation χ hχ = (Functor.const _).obj ρ.toOperationObj :=
    congrArg (ofCurve χ hχ ρ ⋙ ·) Functor.Fiber.fiberInclusion_comp_eq_const
  exact congrArg (fun F : (rootedCurveFibre L ρ).obj ⥤ HeckeOperation.{u} =>
    F.prod' (rootedCurveFibre L ρ).p) h

/-- The point of the global spaces of a chain on the curve over the reduced algebra. -/
def toGlobalPoints : (rootedCurveFibre L ρ).deRham.points ⟶ (globalAutomorphicPoints χ hχ).left :=
  pullback.lift
    (lift (SSet.const (nerveEquiv.symm ρ.toOperationObj)) (rootedCurveFibre L ρ).deRham.proj)
    (ClassicalPrestack.deRhamPoints _ ≫ nerveMap (inclusion χ hχ ρ)) (by
      ext d ⟨⟨c, a⟩, h⟩
      refine (congrArg (fun b : ComposableArrows (CommAlgCat.{u} k) _ =>
        Functor.prod' ((Functor.const _).obj ρ.toOperationObj) b) h.symm).trans ?_
      exact (congrArg (fun F : (rootedCurveFibre L ρ).obj ⥤ HeckeOperationWithAlgebra k => c ⋙ F)
        (inclusion_toBase χ hχ ρ)).symm)

/-- It has the algebra of the point of the de Rham prestack. -/
theorem toGlobalPoints_toAlgebras :
    toGlobalPoints χ hχ ρ ≫ globalAutomorphicPoints.toAlgebras χ hχ =
      (rootedCurveFibre L ρ).deRham.proj :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

/-- It has the chain of the point of the de Rham prestack. -/
theorem toGlobalPoints_toChains :
    toGlobalPoints χ hχ ρ ≫ globalAutomorphicPoints.toChains χ hχ =
      ClassicalPrestack.deRhamPoints _ ≫ nerveMap (inclusion χ hχ ρ) :=
  pullback.lift_snd _ _ _

/-- **The points of the global spaces over an operation with the module as output** are those of the
de Rham prestack of the chains on the curve over it. -/
theorem isPullback_toGlobalPoints :
    IsPullback (toGlobalPoints χ hχ ρ) (stdSimplex.isTerminalObj₀.from _)
      (globalAutomorphicPoints.toOperation χ hχ)
      (SSet.const (nerveEquiv.symm ρ.toOperationObj) : Δ[0] ⟶ nerve HeckeOperation.{u}) := by
  let F := rootedCurveFibre L ρ
  obtain ⟨K, hK, hK'⟩ := exists_toCurve χ hχ ρ
  have sq := isPullback_nerveMap_fiberInclusion (operation χ hχ) ρ.toOperationObj
  have sq' := isPullback_fibreProduct F.pointsProjection (animatedAlgebras.reducedPiZero k)
  have hc : globalAutomorphicPoints.toChains χ hχ ≫ smallNerveMap (operation χ hχ) =
      globalAutomorphicPoints.toOperation χ hχ := by
    ext d x
    exact (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
      z ⋙ CategoryTheory.Prod.fst _ _) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := reducedHeckeChains (k := k))
          (g := nerveMap (HeckeChain.toBase χ hχ))) d) x)).symm
  have hc' : globalAutomorphicPoints.toChains χ hχ ≫
      nerveMap (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _) =
        globalAutomorphicPoints.toAlgebras χ hχ ≫ animatedAlgebras.reducedPiZero k := by
    ext d x
    exact (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
      z ⋙ CategoryTheory.Prod.snd _ _) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := reducedHeckeChains (k := k))
          (g := nerveMap (HeckeChain.toBase χ hχ))) d) x)).symm
  let I : F.points ⟶ nerve ((operation χ hχ).Fiber ρ.toOperationObj) := nerveMap (ofCurve χ hχ ρ)
  let J : nerve ((operation χ hχ).Fiber ρ.toOperationObj) ⟶ F.points := nerveMap K
  let i : nerve ((operation χ hχ).Fiber ρ.toOperationObj) ⟶ nerve (HeckeChain χ hχ) :=
    nerveMap Functor.Fiber.fiberInclusion
  have hIJ : I ≫ J = 𝟙 _ := congrArg nerveMap hK
  have hJI : J ≫ I = 𝟙 _ := congrArg nerveMap hK'
  have hd : toGlobalPoints χ hχ ρ ≫ globalAutomorphicPoints.toChains χ hχ =
      ClassicalPrestack.deRhamPoints F ≫ I ≫ i := toGlobalPoints_toChains χ hχ ρ
  have hF : F.pointsProjection =
      I ≫ i ≫ nerveMap (HeckeChain.toBase χ hχ ⋙ CategoryTheory.Prod.snd _ _) := rfl
  refine IsPullback.mk' ?_ (fun T φ φ' h _ => ?_) fun T a b h => ?_
  · exact (pullback.lift_fst_assoc _ _ _ _).trans ((lift_fst _ _).trans (SSet.comp_const _ _).symm)
  · have hp : φ ≫ F.deRham.proj = φ' ≫ F.deRham.proj := by
      rw [← toGlobalPoints_toAlgebras χ hχ ρ, ← Category.assoc, h, Category.assoc]
    have he : φ ≫ ClassicalPrestack.deRhamPoints F ≫ I =
        φ' ≫ ClassicalPrestack.deRhamPoints F ≫ I := by
      refine sq.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      change (φ ≫ ClassicalPrestack.deRhamPoints F ≫ I) ≫ i =
        (φ' ≫ ClassicalPrestack.deRhamPoints F ≫ I) ≫ i
      simp only [Category.assoc]
      rw [← hd, ← Category.assoc, h, Category.assoc]
    have hq : φ ≫ ClassicalPrestack.deRhamPoints F = φ' ≫ ClassicalPrestack.deRhamPoints F := by
      have := congrArg (· ≫ J) he
      simpa only [Category.assoc, hIJ, Category.comp_id] using this
    exact sq'.hom_ext hq hp
  · let c₁ : T ⟶ nerve ((operation χ hχ).Fiber ρ.toOperationObj) :=
      sq.lift (a ≫ globalAutomorphicPoints.toChains χ hχ) b
        ((Category.assoc _ _ _).trans ((congrArg (a ≫ ·) hc).trans h))
    have h₁ : c₁ ≫ i = a ≫ globalAutomorphicPoints.toChains χ hχ := sq.lift_fst _ _ _
    have h₂ : (c₁ ≫ J) ≫ I = c₁ := by rw [Category.assoc, hJI, Category.comp_id]
    let d : T ⟶ F.deRham.points := sq'.lift (c₁ ≫ J) (a ≫ globalAutomorphicPoints.toAlgebras χ hχ)
      (by
        rw [hF, ← Category.assoc, h₂, ← Category.assoc, h₁, Category.assoc, hc']
        exact (Category.assoc _ _ _).symm)
    have hd₁ : d ≫ ClassicalPrestack.deRhamPoints F = c₁ ≫ J := sq'.lift_fst _ _ _
    have hd₂ : d ≫ F.deRham.proj = a ≫ globalAutomorphicPoints.toAlgebras χ hχ := sq'.lift_snd _ _ _
    refine ⟨d, pullback.hom_ext ?_ ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · have e : toGlobalPoints χ hχ ρ ≫ globalAutomorphicPoints.toOperation χ hχ =
            SSet.const (nerveEquiv.symm ρ.toOperationObj) :=
          (pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)
        exact (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) e).trans
          ((SSet.comp_const _ _).trans (h.trans (SSet.comp_const _ _)).symm))
      · exact (Category.assoc _ _ _).trans
          ((congrArg (d ≫ ·) (toGlobalPoints_toAlgebras χ hχ ρ)).trans hd₂)
    · change (d ≫ toGlobalPoints χ hχ ρ) ≫ globalAutomorphicPoints.toChains χ hχ = _
      rw [Category.assoc, hd, ← Category.assoc, hd₁, ← Category.assoc, h₂]
      exact h₁

end LanglandsStatement.ModuleChainFibre

end
