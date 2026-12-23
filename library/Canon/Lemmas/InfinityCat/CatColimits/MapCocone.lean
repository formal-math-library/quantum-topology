import Canon.Lemmas.InfinityCat.CatColimits.CoconeGlue
import Canon.Lemmas.InfinityCat.CatColimits.CoconeOfMap

/-!
# The cocone of a map out of the elements

A map out of the elements of a diagram of infinity-categories that inverts the transport edges
gives a cocone in `CatInfty`: its strict cocone glued to the constant diagram at the target.

## Main definitions and results

* `InfinityCat.mapCocone`: the cocone, as a map from a cylinder.
* `InfinityCat.ι₀_mapCocone`, `InfinityCat.ι₁_mapCocone`: its ends.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat

/-- The cylinder on a simplicial set, in two universes. -/
noncomputable def liftedTime (X : SSet.{w}) :
    SSet.uliftFunctor.{w + 1, w}.obj X ⊗ (Δ[1] : SSet.{w + 1}) ⟶
      SSet.uliftFunctor.{w + 1, w}.obj (X ⊗ Δ[1]) where
  app _ := ↾fun z => ⟨(z.1.down, stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.2))⟩
  naturality _ _ _ := rfl

/-- The constant diagram at `T` on a cylinder is based at `T`. -/
theorem isBasedAt_constTime (X : SSet.{w}) (T : CatObj.{w}) :
    StrictCocone.IsBasedAt
      (SSet.const (CoherentNerve.vertexOf (C := CatObj.{w}) T) :
        SSet.uliftFunctor.{w + 1, w}.obj (X ⊗ Δ[1]) ⟶ CatInfty.{w}) (snd X Δ[1]) T :=
  fun _ _ _ => rfl

/-- A point of a cylinder at time `i`. -/
theorem thr_timeConst {X : SSet.{w}} {d : SimplexCategoryᵒᵖ} (x : X.obj d) (i : Fin 2)
    (k : ULift.{w} (Fin (d.unop.len + 1))) :
    thr.{w, w} (snd X (Δ[1] : SSet.{w}))
      ((x, SSet.stdSimplex.const 1 i d) : (X ⊗ (Δ[1] : SSet.{w})).obj d) k = i :=
  rfl

variable {L : SSet.{w}} (q : SSet.uliftFunctor.{w + 1, w}.obj L ⟶ CatInfty.{w}) {T : CatObj.{w}}
  (g : catElements q ⟶ T.carrier) (hg : InvertsTransport q g)

/-- The cocone of a map out of the elements that inverts the transport edges. -/
noncomputable def mapCocone :
    SSet.uliftFunctor.{w + 1, w}.obj L ⊗ (Δ[1] : SSet.{w + 1}) ⟶ CatInfty.{w} :=
  liftedTime L ≫ ((coconeOfMap q g hg).comap (fst L Δ[1])).glue (isBasedAt_constTime L T)

/-- At time `0` the cocone is the diagram. -/
theorem ι₀_mapCocone : ι₀ ≫ mapCocone q g hg = q :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    StrictCocone.glue_app_of_zero ((coconeOfMap q g hg).comap (fst L Δ[1]))
      (isBasedAt_constTime L T) _ (thr_timeConst z.down 0)

/-- At time `1` the cocone is constant at the target. -/
theorem ι₁_mapCocone :
    ι₁ ≫ mapCocone q g hg = SSet.const (CoherentNerve.vertexOf (C := CatObj.{w}) T) :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    StrictCocone.glue_app_of_one ((coconeOfMap q g hg).comap (fst L Δ[1]))
      (isBasedAt_constTime L T) _ (thr_timeConst z.down 1)

end InfinityCat
