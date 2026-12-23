import Canon.Lemmas.InfinityCat.OperadicColimitUnique

/-!
# Operadic colimits in the underlying infinity-category

A cocone of objects over `⟨1⟩` is an operadic colimit diagram exactly when it is a colimit cocone
of the underlying infinity-category and stays one after tensoring with any object.

## Main results

* `InfinityCat.isOperadicColimit_comp_ι_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- **Operadic colimits in the underlying infinity-category.**  A cocone of objects over `⟨1⟩` is an
operadic colimit diagram exactly when it is a colimit cocone and stays one after tensoring with any
object. -/
theorem isOperadicColimit_comp_ι_iff {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
    {K : SSet.{u}} (c : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u}))
    (y : (underlying q : SSet.{u}) _⦋0⦌) :
    IsOperadicColimit (ι₀ ≫ c ≫ (underlying q).ι) (c ≫ (underlying q).ι) y ↔
      IsColimitCocone c y ∧
        ∀ (V : (underlying q : SSet.{u}) _⦋0⦌) (T : (underlying q : SSet.{u}) ⟶ underlying q),
          IsCompatibleWithColimitsOfShape.IsTensorFunctor q (NFin.rho 2) (NFin.fold 2) 1
            (fun _ => V) T → IsColimitCocone (c ≫ T) (T.app _ y) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have key := isOperadicColimit_prism_iff (σ := K ◁ stdSimplex.σ 0 ≫ c ≫ (underlying q).ι)
    (fun k => ?_) (whiskerLeft_δ_zero_σ_zero _) y
  · rwa [whiskerLeft_δ_one_σ_zero] at key
  refine (congrArg (IsCoCartesianEdge q) ?_).mpr (isCoCartesianEdge_σ
    (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1 ((ι₀ ≫ c ≫ (underlying q).ι).app _ k))
  have hk : lift (SSet.const k) (stdSimplex.δ 2) =
      lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ 2 :=
    ((lift_whiskerLeft _ _ _).trans (congrArg (lift _) (Category.id_comp _))).symm
  refine (congrArg SSet.yonedaEquiv (Eq.trans ?_ (SSet.const_comp k _))).trans
    (const_app_edge _ (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))))
  refine (congrArg (· ≫ _) hk).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (whiskerLeft_δ_two_σ_zero _)).trans ?_))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (lift_fst _ _))

end InfinityCat
