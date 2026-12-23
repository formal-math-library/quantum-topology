/-
Coproducts read in the homotopy categories of families.
-/
import Canon.Lemmas.InfinityCat.CoproductCriterion
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.SatakeTheory.Unique.Cobar.HomotopyLimit

/-!
# Coproducts read in the homotopy categories of families

Edges with a common target are a coproduct as soon as the constant families of morphisms that they
give are coproducts in the homotopy category of families, for families over any simplicial set.

## Main result

* `InfinityCat.DiscreteDiagram.isColimitCocone_family_of_forall_bijective`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SatakeTheory
open SSet.Truncated.HomotopyCategory (mk homMk)

noncomputable section

namespace InfinityCat.DiscreteDiagram

variable {X : SSet.{u}} [Quasicategory X] {S : Type u} {a : S → X _⦋0⦌} {t : X _⦋0⦌}

/-- **Coproducts in the homotopy categories of all families are coproducts.** -/
theorem isColimitCocone_family_of_forall_bijective (i : ∀ s, Edge (a s) t)
    (hi : ∀ (K : SSet.{u}) (w : ((ihom K).obj X) _⦋0⦌), Function.Bijective
      fun (v : mk (V := (truncation 2).obj ((ihom K).obj X)) ((constFunctor K X).app _ t) ⟶ mk w)
        (s : S) => homMk ((i s).map (constFunctor K X)).toTruncated ≫ v) :
    IsColimitCocone (family fun s => (i s).edge) t := by
  refine isColimitCocone_family_of_exists i (fun Z c F hF₀ hF₁ => ?_) fun g hg => ?_
  · let γ (s : S) : Edge ((constFunctor Z X).app _ (a s)) (diagramVertex c) :=
      Edge.mk (SSet.yonedaEquiv (MonoidalClosed.curry (F s)))
        (by rw [δ_one_yonedaEquiv_curry, hF₀, constFunctor_app_eq_diagramVertex])
        (by rw [δ_zero_yonedaEquiv_curry, hF₁])
    obtain ⟨v, hv⟩ := (hi Z (diagramVertex c)).2 fun s => homMk (γ s).toTruncated
    obtain ⟨η, rfl⟩ := TwoCells.exists_homMk_eq v
    have hη : η.edge = SSet.yonedaEquiv (MonoidalClosed.curry
        (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm η.edge))) := by
      rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]
    choose σ h₂ h₀ h₁ using fun s =>
      (homMk_map_constFunctor_comp_iff (i s) η hη (γ s) rfl).1 (congrFun hv s)
    refine ⟨_, σ, diagramVertex_injective ?_, diagramVertex_injective ?_,
      fun s => ⟨h₂ s, h₀ s, h₁ s⟩⟩
    · rw [← δ_one_yonedaEquiv_curry, ← hη, η.src_eq]
      exact constFunctor_app_eq_diagramVertex t
    · rw [← δ_zero_yonedaEquiv_curry, ← hη, η.tgt_eq]
  · let F := constFunctor (Δ[0] : SSet.{u}) X
    let Φ := Truncated.mapHomotopyCategory ((truncation 2).map F)
    have h : homMk (g.map F).toTruncated = 𝟙 _ :=
      (hi Δ[0] (F.app _ t)).1 (funext fun s => (Φ.map_comp (homMk (i s).toTruncated) _).symm.trans
        ((congrArg Φ.map (hg s)).trans (Category.comp_id _).symm))
    have hF : F ≫ SSet.evalAt X (SSet.stdSimplex.obj₀Equiv.symm 0) = 𝟙 X := by
      rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_snd]
    have h' := (isInvertibleEdge_iff_edge _).1 (((isInvertibleEdge_iff_isIso_class (g.map F)).2
      (h ▸ inferInstance)).map (SSet.evalAt X (SSet.stdSimplex.obj₀Equiv.symm 0)))
    exact (congrArg (fun φ : X ⟶ X => X.IsInvertibleEdge (φ.app _ g.edge)) hF).mp h'

end InfinityCat.DiscreteDiagram
