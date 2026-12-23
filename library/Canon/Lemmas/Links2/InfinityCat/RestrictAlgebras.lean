import Canon.InfinityCat.OperadAlgebra
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Composites of algebras with maps of ∞-operads

## Main results

* `Published2.range_pre_le_operadAlgebras`: the composites of `O`-algebras with a map of ∞-operads
  from `O'` to `O` are `O'`-algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory InfinityCat

namespace Published2

variable {O O' P : SSet.{u}} {p : O ⟶ NFin.{u}} {p' : O' ⟶ NFin.{u}} {F : O' ⟶ O}

/-- The composites of `O`-algebras with a map `F` of ∞-operads from `O'` to `O` are
`O'`-algebras. -/
theorem range_pre_le_operadAlgebras (hF : IsOperadMap p' p F) (q : P ⟶ NFin.{u}) :
    Subcomplex.range ((operadAlgebras p q).ι ≫ (MonoidalClosed.pre F).app P) ≤ operadAlgebras p' q := by
  refine le_inf ?_ (range_le_fullSubcomplex _ fun x => ?_)
  · rintro Δ _ ⟨x, rfl⟩
    obtain ⟨s, hs⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 x.2.1
    refine (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨s, ?_⟩
    have h1 : homVertexEquiv O' NFin p' =
        ((MonoidalClosed.pre F).app NFin).app _ (homVertexEquiv O NFin p) :=
      congrArg (homVertexEquiv O' NFin) hF.1.symm
    rw [h1, ← NatTrans.naturality_apply, hs]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((MonoidalClosed.pre F).naturality q) Δ).symm x.1
  · obtain ⟨h1, h2⟩ := (vertex_mem_fullSubcomplex_iff _).1 x.2.2
    exact ⟨(Category.assoc F _ q).trans ((congrArg (F ≫ ·) h1).trans hF.1), fun e he => h2 _ (hF.2 e he)⟩

end Published2
