import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.Proofs.FiniteType
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsSpectral.LS.PointClasses
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.Proofs.FieldPointsEquivalence

/-!
# The field points of local systems for an affine algebraic group

For an affine group of finite type, reductive or not, the points over fields of the stack of local
systems are the bundles with connection: every point over a field is joined to that of a bundle
by an invertible edge over the identity of the field.

## Main results

* `LanglandsSpectral.exists_fieldPoints_of_finiteType`: the classifying family.
* `LanglandsSpectral.exists_fieldPoint_edge`: essential surjectivity, fibre by fibre.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry ClassicalLanglands DerivedGeometry InfinityCat InfinityCat.mappingFibration
open InfinityCat.LeftLocalization SSet.ArrowRetraction LanglandsStatement

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {BG : Prestack k}

/-- **The bundles with connection over fields of an affine algebraic group are classified** in
local systems with values in its classifying stack, and are all the points over fields. -/
theorem exists_fieldPoints_of_finiteType {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η)
    (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
    (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
    (hρc : constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
      pullback.fst (schemeDeRham X).obj.hom (𝟙 _)) :
    ∃ (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
      (f : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
          animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj)
      (e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
        pullback (localSystems X BG).proj
          (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
            animatedAlgebras.ofSimplicialAlgebraFunctor k)),
      AreNaturallyEquivalentOver BG.obj.hom
          (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
      IsEquivalenceOver (nerveMap (toField X H)) (pullback.snd _ _) e ∧
        AreNaturallyEquivalent f.left (e ≫ pullback.fst _ _) ∧
        IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X) ψ ρ hρ
          (classicalPointsMap X) (propertyTorsors (fieldBundles X H)) f := by
  obtain ⟨ψ, hψη, hψ⟩ := exists_torsorsMap_fibrewise (isEquivalence_toAnimated k) hη
    (isInitialOver_torsorArrows_of_finiteType hη)
  obtain ⟨f, e, h⟩ := exists_isEquivalenceOver_fieldPoints ψ hψ ρ hρ hρc
  exact ⟨ψ, f, e, hψη, h⟩

omit [IsAlgClosed k] [Algebra.FiniteType k H] [CharZero k] in
/-- **Every point over a field is that of a bundle with connection**, up to an invertible edge
over the identity of the field. -/
theorem exists_fieldPoint_edge
    {e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
      pullback (localSystems X BG).proj
        (nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
          animatedAlgebras.ofSimplicialAlgebraFunctor k)}
    (he : IsEquivalenceOver (nerveMap (toField X H)) (pullback.snd _ _) e)
    {K : CommAlgCat.{u} k} (hK : IsField K) {τ : (localSystems X BG).points _⦋0⦌}
    (hτ : (localSystems X BG).proj.app _ τ = constantVertex K) :
    ∃ (A : (fieldBundles X H).FullSubcategory) (_ : A.1.toBunPoint.algebra = K)
      (g : SSet.Edge ((e ≫ pullback.fst _ _).app (op ⦋0⦌) (ComposableArrows.mk₀ A)) τ),
      IsInvertibleEdge g ∧
        (localSystems X BG).proj.app _ g.edge =
          (animatedAlgebras k).σ 0 (constantVertex K) := by
  obtain ⟨he₁, r, hr, -, hre⟩ := he
  let b : (fieldAlgebras k).FullSubcategory := ⟨K, hK⟩
  let d := nerveMap ((fieldAlgebras k).ι ⋙ Functor.const SimplexCategoryᵒᵖ) ≫
    animatedAlgebras.ofSimplicialAlgebraFunctor k
  have hb : d.app (op ⦋0⦌) (ComposableArrows.mk₀ b) = constantVertex K :=
    congrArg ((animatedAlgebras.ofSimplicialAlgebraFunctor k).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  let L : (Δ[0] : SSet.{u + 1}) ⟶ pullback (localSystems X BG).proj d :=
    pullback.lift (SSet.const τ) (SSet.const (ComposableArrows.mk₀ b))
      ((SSet.const_comp _ _).trans ((congrArg SSet.const (hτ.trans hb.symm)).trans
        (SSet.const_comp _ _).symm))
  let v := SSet.yonedaEquiv L
  have hv₁ : (pullback.fst (localSystems X BG).proj d).app _ v = τ :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ _)).trans (SSet.yonedaEquiv_const _))
  have hv₂ : (pullback.snd (localSystems X BG).proj d).app _ v = ComposableArrows.mk₀ b :=
    (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ _)).trans (SSet.yonedaEquiv_const _))
  obtain ⟨h, h₀, h₁, hq, hh⟩ := hre.exists_invertibleTransformation
  let A : (fieldBundles X H).FullSubcategory := nerveEquiv (r.app _ v)
  have hA : ComposableArrows.mk₀ A = r.app _ v := nerveEquiv.symm_apply_apply _
  have hAb : (toField X H).obj A = b := by
    refine Eq.trans ?_ (congrArg nerveEquiv ((congrArg (fun z => z.app _ v) hr).trans hv₂))
    rfl
  let g₀ := MapEdge.component h h₀ h₁ v
  let g₁ := g₀.map (pullback.fst (localSystems X BG).proj d)
  refine ⟨A, congrArg ObjectProperty.FullSubcategory.obj hAb, g₁.ofEq ?_ hv₁, ?_, ?_⟩
  · rw [hA]
    rfl
  · exact isInvertibleEdge_of_edge_eq (f := (SSet.Edge.mk' (SSet.yonedaEquiv
      (lift (SSet.const v) (𝟙 Δ[1]) ≫ h))).map (pullback.fst (localSystems X BG).proj d)) rfl
      (IsInvertibleEdge.map (hh v) _)
  · have hc : (pullback.snd (localSystems X BG).proj d).app _ g₀.edge =
        (nerve (fieldAlgebras k).FullSubcategory : SSet.{u + 1}).σ 0 (ComposableArrows.mk₀ b) := by
      refine (app_component_eq hq v).trans (congrArg _ ?_)
      exact (congrArg (fun z => z.app _ v) ((Category.assoc _ _ _).trans
        ((congrArg (r ≫ ·) he₁).trans hr))).trans hv₂
    refine (congrArg (fun z : pullback (localSystems X BG).proj d ⟶ animatedAlgebras k =>
      z.app _ g₀.edge) pullback.condition).trans ?_
    refine (congrArg (d.app _) hc).trans ?_
    refine (SSet.σ_naturality_apply d 0 _).trans ?_
    exact congrArg _ hb

end LanglandsSpectral

end
