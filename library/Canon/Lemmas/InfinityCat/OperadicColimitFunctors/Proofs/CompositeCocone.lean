import Canon.Lemmas.InfinityCat.CatElements.ApexRetraction
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.CoconeFunctor

/-!
# Triangles of cocones of infinity-categories

A triangle whose last vertex is one infinity-category is a natural transformation of diagrams and a
cocone under each of them.  The functor of the first cocone is the transformation, followed by the
functor of the second.

## Main results

* `InfinityCat.IsFunctorOfCocone.areNaturallyEquivalent_of_triangle`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

open FurtherTheory (partOf)

variable {K : SSet.{u}}

variable (K) in
/-- The cylinder on a simplicial set, from one universe to the next. -/
abbrev loweredTime : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶
    SSet.uliftFunctor.{u + 1, u}.obj K ⊗ (Δ[1] : SSet.{u + 1}) :=
  (LeftStraighten.Family.uliftTensorIso K ⦋1⦌).inv

/-- The two maps between the cylinders are inverse to each other. -/
theorem loweredTime_liftedTime : loweredTime K ≫ liftedTime K = 𝟙 _ :=
  rfl

/-- The square onto the triangle that collapses the side at the time `1`. -/
def collapsedSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] :=
  mapOfPair ⟨fun x => if x.2 = 1 then 2 else x.1.castSucc, by decide⟩

variable (K) in
/-- The cylinder on a cylinder onto the product with the triangle. -/
def toTriangle : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
    SSet.uliftFunctor.{u + 1, u}.obj K ⊗ (Δ[2] : SSet.{u + 1}) :=
  loweredTime K ▷ Δ[1] ≫ (α_ _ _ _).hom ≫ _ ◁ collapsedSquare

/-- The sides of the collapsed square. -/
theorem ι₀_collapsedSquare :
    ι₀ ≫ collapsedSquare = (stdSimplex.δ 2 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
  refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => ?_)
  fin_cases i <;> rfl

theorem ι₁_collapsedSquare : ι₁ ≫ collapsedSquare =
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm (2 : Fin 3) : (Δ[2] : SSet.{u}) _⦋0⦌) := by
  refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => ?_)
  fin_cases i <;> rfl

theorem lift_const_zero_collapsedSquare :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)) (𝟙 _) ≫
      collapsedSquare = (stdSimplex.δ 1 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
  refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => ?_)
  fin_cases i <;> rfl

theorem lift_const_one_collapsedSquare :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) : (Δ[1] : SSet.{u}) _⦋0⦌)) (𝟙 _) ≫
      collapsedSquare = (stdSimplex.δ 0 : (Δ[1] : SSet.{u}) ⟶ Δ[2]) := by
  refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => ?_)
  fin_cases i <;> rfl

theorem ι₀_toTriangle : ι₀ ≫ toTriangle K = loweredTime K ≫ _ ◁ stdSimplex.δ 2 := by
  rw [← ι₀_collapsedSquare]
  rfl

theorem ι₁_toTriangle : ι₁ ≫ toTriangle K = loweredTime K ≫ fst _ _ ≫ ι₁ ≫ _ ◁ stdSimplex.δ 1 := by
  refine Eq.trans (b := loweredTime K ≫ _ ◁ (ι₁ ≫ collapsedSquare)) rfl ?_
  refine congrArg (loweredTime K ≫ ·) (CartesianMonoidalCategory.hom_ext _ _ rfl ?_)
  rw [ι₁_collapsedSquare]
  refine SSet.hom_ext fun d => ?_
  ext z
  refine SSet.stdSimplex.ext _ _ fun i => ?_
  rfl

theorem ι₀_whiskerRight_toTriangle :
    SSet.uliftFunctor.{u + 1, u}.map (ι₀ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ toTriangle K =
      _ ◁ stdSimplex.δ 1 := by
  rw [← lift_const_zero_collapsedSquare]
  rfl

theorem ι₁_whiskerRight_toTriangle :
    SSet.uliftFunctor.{u + 1, u}.map (ι₁ : K ⟶ K ⊗ Δ[1]) ▷ Δ[1] ≫ toTriangle K =
      _ ◁ stdSimplex.δ 0 := by
  rw [← lift_const_one_collapsedSquare]
  rfl

variable {D : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ (Δ[2] : SSet.{u + 1}) ⟶ CatInfty.{u}}
  {α : SSet.uliftFunctor.{u + 1, u}.obj (K ⊗ Δ[1]) ⟶ CatInfty.{u}} {T : CatObj.{u}}
  {q₀ q₁ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}}

/-- **The functor of a composite cocone**: in a triangle with last vertex `T` the functor of the
cocone under the first diagram is the transport from the first diagram to the second, followed by
the functor of the cocone under the second. -/
theorem IsFunctorOfCocone.areNaturallyEquivalent_of_triangle
    (hα : loweredTime K ≫ _ ◁ stdSimplex.δ 2 ≫ D = α)
    (hq₀ : q₀ = SSet.uliftFunctor.{u + 1, u}.map ι₀ ≫ α)
    (hq₁ : q₁ = SSet.uliftFunctor.{u + 1, u}.map ι₁ ≫ α) {i₀ : catElements q₀ ⟶ T.carrier}
    (h₀ : IsFunctorOfCocone (_ ◁ stdSimplex.δ 1 ≫ D) i₀) {i₁ : catElements q₁ ⟶ T.carrier}
    (h₁ : IsFunctorOfCocone (_ ◁ stdSimplex.δ 0 ≫ D) i₁)
    {V : catElements q₀ ⊗ Δ[1] ⟶ catElements α} (hV₀ : ι₀ ≫ V = partOf hq₀)
    {θ : catElements q₀ ⟶ catElements q₁} (hV₁ : ι₁ ≫ V = θ ≫ partOf hq₁)
    (hV : ∀ x, IsCoCartesianEdge (catElements.proj α)
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 _) ≫ V))) :
    AreNaturallyEquivalent i₀ (θ ≫ i₁) := by
  obtain ⟨-, -, hT, -⟩ := id h₀
  obtain ⟨R, hR⟩ := exists_isFunctorOfCocone (q := α) (T := T) (toTriangle K ≫ D)
    (by rw [← hα, reassoc_of% (ι₀_toTriangle (K := K))])
    (by
      rw [reassoc_of% (ι₁_toTriangle (K := K)), hT]
      exact (congrArg (_ ≫ ·) (comp_const _ _)).trans (comp_const _ _))
  have e₀ := hR.restrict hq₀
  have e₁ := hR.restrict hq₁
  rw [reassoc_of% (ι₀_whiskerRight_toTriangle (K := K))] at e₀
  rw [reassoc_of% (ι₁_whiskerRight_toTriangle (K := K))] at e₁
  have key := hR.1.areNaturallyEquivalent_of_homotopy V fun x =>
    (isCoCartesianEdge_iff_isTransportEdge α).1 (hV x)
  rw [hV₀, hV₁, Category.assoc] at key
  exact (h₀.areNaturallyEquivalent e₀).trans
    (key.trans ((e₁.areNaturallyEquivalent h₁).comp_left θ))

end InfinityCat
