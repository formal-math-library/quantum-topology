import Canon.Lemmas.HigherCat.UnderlyingSegalObjects

/-!
# The 1-morphisms of the underlying n-fold Segal space

The underlying n-fold Segal space of an n-uple simplicial space `X` has the same chains of
1-morphisms of the first direction as `X`, up to chosen paths: the natural map to `X` has a section
at every level `(a, 0, …, 0)`, given by constant paths.

## Main results

* `HigherCat.exists_section_underlyingSegalCounit_cons`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The chains of 1-morphisms of the first direction are kept: the natural map from the underlying
n-fold Segal space of `X` to `X` has a section at every level `(a, 0, …, 0)`. -/
theorem exists_section_underlyingSegalCounit_cons :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} (n + 1)) (a : SimplexCategory),
      ∃ s : X.obj (op ((consFunctor n).obj (a, zeroIndex n))) ⟶
          ((underlyingSegal (n + 1)).obj X).obj (op ((consFunctor n).obj (a, zeroIndex n))),
        s ≫ ((underlyingSegalCounit (n + 1)).app X).app _ = 𝟙 _
  | 0, X, a => ⟨𝟙 _, Category.id_comp _⟩
  | n + 1, X, a => by
    let S := (splitFirst (n + 1)).obj X
    obtain ⟨s', hs'⟩ := exists_section_underlyingSegalCounit_zeroIndex (n + 1)
      (((restrictObjects (n + 1)).obj S).obj (op a))
    let f₀ : (S.obj (op a)).obj (op (zeroIndex (n + 1))) ⟶
        (vertexPower.obj (op a)).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) :=
      (((vertexMaps (n + 1)).app S).app (op a)).app (op (zeroIndex (n + 1)))
    let g₀ : (vertexPower.obj (op a)).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) ⟶
        (vertexPower.obj (op a)).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) :=
      (vertexPower.obj (op a)).map ((S.obj (op ⦋0⦌)).map (toZero (zeroIndex (n + 1))).op)
    have hg : g₀ = 𝟙 _ := by
      have h : toZero (zeroIndex (n + 1)) = 𝟙 _ := hom_zeroIndex_ext _ _
      show (vertexPower.obj (op a)).map ((S.obj (op ⦋0⦌)).map (toZero (zeroIndex (n + 1))).op) =
        𝟙 _
      rw [h, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    have w : 𝟙 _ ≫ f₀ = f₀ ≫ g₀ := by rw [hg, Category.id_comp, Category.comp_id]
    have hτ : X.map (relabelFirst (n + 1)
        ((consFunctor (n + 1)).obj (a, zeroIndex (n + 1)))).op = 𝟙 _ := by
      rw [← X.map_id]
      exact congrArg (fun f => X.map (Quiver.Hom.op f))
        (funext fun i => Fin.cases rfl (fun _ => rfl) i)
    refine ⟨hoPullback.lift w ≫ s', ?_⟩
    refine Eq.trans (b := (hoPullback.lift w ≫ s') ≫ ((((underlyingSegalCounit (n + 1)).app
        (((restrictObjects (n + 1)).obj S).obj (op a))).app (op (zeroIndex (n + 1))) ≫
          (hoPullback.fst f₀ g₀ ≫ 𝟙 _) ≫ 𝟙 _) ≫
        X.map (relabelFirst (n + 1) ((consFunctor (n + 1)).obj (a, zeroIndex (n + 1)))).op)) rfl ?_
    have key : ∀ {B C D : SSet.{u}} (ℓ : B ⟶ C) (σ : C ⟶ D) (ε : D ⟶ C)
        (π : C ⟶ B) (ρ : B ⟶ B), σ ≫ ε = 𝟙 C → ℓ ≫ π = 𝟙 B → ρ = 𝟙 B →
        (ℓ ≫ σ) ≫ ((ε ≫ (π ≫ 𝟙 B) ≫ 𝟙 B) ≫ ρ) = 𝟙 B := by
      intro B C D ℓ σ ε π ρ h₁ h₂ h₃
      simp only [Category.assoc, Category.comp_id, h₃]
      rw [reassoc_of% h₁, h₂]
    exact key _ _ _ _ _ hs' (hoPullback.lift_fst w) hτ

end HigherCat
