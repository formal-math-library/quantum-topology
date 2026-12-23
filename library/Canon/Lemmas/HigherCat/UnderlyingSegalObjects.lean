import Canon.HigherCat.HomSpace
import Canon.HigherCat.UnderlyingSegal

/-!
# The objects of the underlying n-fold Segal space

The underlying n-fold Segal space of an n-uple simplicial space `X` has the same objects as
`X`, up to chosen paths: the natural map to `X` has a section at the level `(0, …, 0)`, given by
constant paths, in any number of directions. In particular every object of `X` is the image of
an object of the underlying n-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- Every object is kept, in any number of directions: the natural map from the underlying
n-fold Segal space of `X` to `X` has a section at the level `(0, …, 0)`. -/
theorem exists_section_underlyingSegalCounit_zeroIndex :
    ∀ (n : ℕ) (X : NUpleSimplicialSpace.{u} n),
      ∃ s : X.obj (op (zeroIndex n)) ⟶ ((underlyingSegal n).obj X).obj (op (zeroIndex n)),
        s ≫ ((underlyingSegalCounit n).app X).app (op (zeroIndex n)) = 𝟙 _
  | 0, X => ⟨𝟙 _, Category.id_comp _⟩
  | 1, X => ⟨𝟙 _, Category.id_comp _⟩
  | n + 2, X => by
    obtain ⟨s', hs'⟩ := exists_section_underlyingSegalCounit_zeroIndex (n + 1)
      (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj (op ⦋0⦌))
    let S := (splitFirst (n + 1)).obj X
    let f₀ : (S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1))) ⟶
        (vertexPower.obj (op ⦋0⦌)).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) :=
      (((vertexMaps (n + 1)).app S).app (op ⦋0⦌)).app (op (zeroIndex (n + 1)))
    let g₀ : (vertexPower.obj (op ⦋0⦌)).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) ⟶
        (vertexPower.obj (op ⦋0⦌)).obj ((S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) :=
      (vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero (zeroIndex (n + 1))).op)
    have hg : g₀ = 𝟙 _ := by
      have h : toZero (zeroIndex (n + 1)) = 𝟙 _ := hom_zeroIndex_ext _ _
      show (vertexPower.obj (op ⦋0⦌)).map ((S.obj (op ⦋0⦌)).map (toZero (zeroIndex (n + 1))).op) =
        𝟙 _
      rw [h, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    have w : 𝟙 _ ≫ f₀ = f₀ ≫ g₀ := by rw [hg, Category.id_comp, Category.comp_id]
    have hτ : X.map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op ≫
        X.map (relabelFirst (n + 1) (zeroIndex (n + 2))).op = 𝟙 _ := by
      rw [← X.map_comp, ← op_comp, hom_zeroIndex_ext (relabelFirst (n + 1) (zeroIndex (n + 2)) ≫
        toZero _) (𝟙 _), op_id, X.map_id]
    refine ⟨X.map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op ≫
      hoPullback.lift w ≫ s', ?_⟩
    refine Eq.trans (b := (X.map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op ≫
      hoPullback.lift w ≫ s') ≫ ((((underlyingSegalCounit (n + 1)).app
        (((restrictObjects (n + 1)).obj S).obj (op ⦋0⦌))).app (op (zeroIndex (n + 1))) ≫
          (hoPullback.fst f₀ g₀ ≫ 𝟙 _) ≫ 𝟙 _) ≫
        X.map (relabelFirst (n + 1) (zeroIndex (n + 2))).op)) rfl ?_
    have key : ∀ {A B C D : SSet.{u}} (τ : A ⟶ B) (ℓ : B ⟶ C) (σ : C ⟶ D) (ε : D ⟶ C)
        (π : C ⟶ B) (ρ : B ⟶ A), σ ≫ ε = 𝟙 C → ℓ ≫ π = 𝟙 B → τ ≫ ρ = 𝟙 A →
        (τ ≫ ℓ ≫ σ) ≫ ((ε ≫ (π ≫ 𝟙 B) ≫ 𝟙 B) ≫ ρ) = 𝟙 A := by
      intro A B C D τ ℓ σ ε π ρ h₁ h₂ h₃
      simp only [Category.assoc, Category.comp_id]
      rw [reassoc_of% h₁, reassoc_of% h₂, h₃]
    exact key _ _ _ _ _ _ hs' (hoPullback.lift_fst w) hτ

/-- Every object of an n-uple simplicial space is the image of an object of its underlying
n-fold Segal space. -/
theorem objMap_underlyingSegalCounit_surjective (n : ℕ) (X : NUpleSimplicialSpace.{u} n) :
    Function.Surjective (objMap ((underlyingSegalCounit n).app X)) := by
  obtain ⟨s, hs⟩ := exists_section_underlyingSegalCounit_zeroIndex n X
  exact fun x => ⟨(ConcreteCategory.hom (s.app (op ⦋0⦌))) x,
    congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) x) hs⟩

end HigherCat
