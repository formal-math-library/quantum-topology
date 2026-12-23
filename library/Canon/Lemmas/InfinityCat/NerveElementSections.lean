import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Elements

/-!
# Sections of the nerve of a category of elements

A map of nerves into a category of elements over a diagram `D` gives an element over each value
of `D`, natural in the index.

## Main results

* `InfinityCat.exists_elements_of_nerveSection`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {C : Type (u + 1)} [Category.{u} C] {K : Type (u + 1)} [Category.{u} K] {F : C ⥤ Type u}
  (D : K ⥤ C) (s : nerve K ⟶ nerve F.Elements)

/-- **A section of a nerve of elements is a natural family of elements.** -/
theorem exists_elements_of_nerveSection
    (hs : s ≫ nerveMap (CategoryOfElements.π F) = nerveMap D) :
    ∃ x : ∀ i, F.obj (D.obj i), (∀ {i j : K} (f : i ⟶ j), F.map (D.map f) (x i) = x j) ∧
      ∀ i, s.app (op ⦋0⦌) (ComposableArrows.mk₀ i) =
        ComposableArrows.mk₀ (F.elementsMk (D.obj i) (x i)) := by
  let a : K → F.Elements := fun i => (s.app (op ⦋0⦌) (ComposableArrows.mk₀ i)).obj 0
  have ha : ∀ i, (a i).1 = D.obj i := fun i => by
    have h : ((nerveMap (CategoryOfElements.π F)).app (op ⦋0⦌)
        (s.app (op ⦋0⦌) (ComposableArrows.mk₀ i))) =
        (nerveMap D).app (op ⦋0⦌) (ComposableArrows.mk₀ i) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) (ComposableArrows.mk₀ i)
    exact congrArg (fun G : ComposableArrows C 0 => G.obj 0) h
  let x : ∀ i, F.obj (D.obj i) := fun i => F.map (eqToHom (ha i)) (a i).2
  have hx : ∀ i, a i = F.elementsMk (D.obj i) (x i) := fun i =>
    Functor.Elements.ext _ _ (ha i) rfl
  refine ⟨x, fun {i j} f => ?_, fun i => ComposableArrows.ext₀ (hx i)⟩
  let σ : ComposableArrows F.Elements 1 := s.app (op ⦋1⦌) (ComposableArrows.mk₁ f)
  have hσ : ∀ (l : Fin 2), σ.obj l = a ((ComposableArrows.mk₁ f).obj l) := fun l => by
    have h := NatTrans.naturality_apply s (SimplexCategory.const ⦋0⦌ ⦋1⦌ l).op
      (ComposableArrows.mk₁ f)
    refine Eq.trans ?_ (congrArg (fun G : ComposableArrows F.Elements 0 => G.obj 0)
      (h.symm.trans (congrArg (s.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl))))
    rfl
  let m : F.elementsMk (D.obj i) (x i) ⟶ F.elementsMk (D.obj j) (x j) :=
    eqToHom ((hσ 0).trans (hx i)).symm ≫ σ.map (homOfLE (Fin.zero_le 1)) ≫
      eqToHom ((hσ 1).trans (hx j))
  have hm : m.1 = D.map f := by
    have h := CategoryTheory.Functor.congr_hom (ConcreteCategory.congr_hom
      (NatTrans.congr_app hs (op ⦋1⦌)) (ComposableArrows.mk₁ f)) (homOfLE (Fin.zero_le (1 : Fin 2)))
    change (CategoryOfElements.π F).map m = _
    simp only [m, Functor.map_comp, eqToHom_map]
    refine (congrArg (fun q => _ ≫ q ≫ _) h).trans ?_
    have key : ∀ {a b a' b' a'' b'' : C} (q : a'' ⟶ b'') (e₁ : a = a') (e₂ : a' = a'')
        (e₃ : b'' = b') (e₄ : b' = b) (ea : a'' = a) (eb : b'' = b),
        eqToHom e₁ ≫ (eqToHom e₂ ≫ q ≫ eqToHom e₃) ≫ eqToHom e₄ =
          eqToHom ea.symm ≫ q ≫ eqToHom eb := by
      rintro _ _ _ _ _ _ q rfl rfl rfl rfl _ _
      simp
    exact (key (D.map f) _ _ _ _ rfl rfl).trans (by simp)
  exact hm ▸ m.2

end InfinityCat

end
