import Canon.InfinityCat.ModulePair
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ConstantDiagram
import Canon.Lemmas.InfinityCat.SectionPushforward

/-!
# Operadic colimits of coCartesian cocones

If all edges of a cocone of sifted shape in a symmetric monoidal infinity-category are
coCartesian, then the cocone is an operadic colimit diagram: the colimit is that of a constant
diagram.

## Main results

* `InfinityCat.isOperadicColimit_of_isSifted`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- A cocone of sifted shape with coCartesian edges is an operadic colimit diagram. -/
theorem isOperadicColimit_of_isSifted [IsSymmetricMonoidal q] {K : SSet.{u}}
    (hK : IsSifted K) (F : K ⊗ Δ[1] ⟶ C) {y : (underlying q : SSet.{u}) _⦋0⦌}
    (hy : ι₁ ≫ F = SSet.const y.1)
    (hF : ∀ k : K _⦋0⦌, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ F))) :
    IsOperadicColimit (ι₀ ≫ F) F y := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  refine ⟨rfl, K ◁ stdSimplex.σ 1 ≫ F, SSet.const y, ?_, fun k => ?_, ?_,
    FoundationalLemmas.isColimitCocone_const_of_isSifted hK y, fun V T _ => ?_⟩
  · exact whiskerLeft_δ_one_σ_one F
  · refine (congrArg (fun φ => IsCoCartesianEdge q (SSet.yonedaEquiv φ)) ?_).mpr (hF k)
    refine Eq.trans ?_ (congrArg (lift (SSet.const k) (𝟙 _) ≫ ·) (whiskerLeft_δ_two_σ_one F))
    exact (congrArg (· ≫ _) ((lift_whiskerLeft _ _ _).trans (congrArg (lift _)
      (Category.id_comp _)))).symm.trans (Category.assoc _ _ _)
  · refine (whiskerLeft_δ_zero_σ_one F).trans ((congrArg (fst _ _ ≫ ·) hy).trans ?_)
    exact (comp_const _ _).trans (SSet.const_comp y (underlying q).ι).symm
  · rw [SSet.const_comp]
    exact FoundationalLemmas.isColimitCocone_const_of_isSifted hK _

end InfinityCat
