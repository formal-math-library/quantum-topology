/-
Adjunctions between 2-morphisms of the Morita 3-category of finitely cocomplete categories.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Bicategory
import Canon.Lemmas.CategoryTheory.Bicategory.Zigzag

/-!
# Adjunctions of bimodule functors

An adjunction in the bicategory of 1-morphisms of `Alg₁(Cat_k)` is an adjunction of the underlying
functors whose unit and counit are bimodule transformations.

* `HigherFusion.bimoduleFunctorAdjunction`: the adjunction of the underlying functors.
* `HigherFusion.BimodCatC.adjunctionMk`: the triangle identities at the objects are enough.
-/

open CategoryTheory TensorCat

universe w

namespace HigherFusion

variable {k : Type w} [Field k] {A B : TensorCatC k} {M N : BimodCatC k A B} {f : M ⟶ N} {g : N ⟶ M}

/-- An adjunction of bimodule functors is an adjunction of their functors. -/
def bimoduleFunctorAdjunction (a : Bicategory.Adjunction f g) : f.toFunctor ⊣ g.toFunctor :=
  Adjunction.mkOfUnitCounit
    { unit := a.unit.1
      counit := a.counit.1
      left_triangle := by
        ext x
        have h₀ := congrArg (fun t => t.1.app x) a.left_triangle
        simp [Bicategory.leftZigzag, bicategoricalComp] at h₀
        have h : f.toFunctor.map (a.unit.1.app x) ≫ 𝟙 _ ≫ a.counit.1.app (f.toFunctor.obj x) =
            𝟙 (f.toFunctor.obj x) ≫ 𝟙 (f.toFunctor.obj x) := h₀
        exact h.trans (Category.id_comp _)
      right_triangle := by
        ext x
        have h₀ := congrArg (fun t => t.1.app x) a.right_triangle
        simp [Bicategory.rightZigzag, bicategoricalComp] at h₀
        have h : a.unit.1.app (g.toFunctor.obj x) ≫ 𝟙 _ ≫ g.toFunctor.map (a.counit.1.app x) =
            𝟙 (g.toFunctor.obj x) ≫ 𝟙 (g.toFunctor.obj x) := h₀
        exact h.trans (Category.id_comp _) }

/-- Bimodule transformations are the unit and the counit of an adjunction when they satisfy the
triangle identities at the objects. -/
def BimodCatC.adjunctionMk (η : 𝟙 M ⟶ f ≫ g) (ε : g ≫ f ⟶ 𝟙 N)
    (h : ∀ x : M.carrier, f.toFunctor.map (η.1.app x) ≫ ε.1.app (f.toFunctor.obj x) = 𝟙 _)
    (h' : ∀ x : N.carrier, η.1.app (g.toFunctor.obj x) ≫ g.toFunctor.map (ε.1.app x) = 𝟙 _) :
    Bicategory.Adjunction f g where
  unit := η
  counit := ε
  left_triangle := by
    refine (Bicategory.leftZigzag_eq η ε).trans (BimoduleFunctor.hom_ext (NatTrans.ext (funext
      fun x => ?_)))
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((h x).trans (Category.id_comp _).symm)
  right_triangle := by
    refine (Bicategory.rightZigzag_eq η ε).trans (BimoduleFunctor.hom_ext (NatTrans.ext (funext
      fun x => ?_)))
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans ((h' x).trans (Category.id_comp _).symm)

end HigherFusion
