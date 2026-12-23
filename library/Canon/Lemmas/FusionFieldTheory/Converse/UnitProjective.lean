/-
A bimodule functor out of vector spaces with lifts against a second one takes the unit to a
projective object.
-/
import Canon.Lemmas.FusionFieldTheory.Labels.VectObjects
import Canon.Lemmas.TensorCat.DualNumberModules
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Projective values of bimodule functors out of vector spaces

Let `η` be a bimodule functor from `Vect` to `M`, `g` one back and `v₀` a transformation from the
identity to `η ≫ g`.  If every transformation into `η` through which `v₀` factors has a section,
as it does when `v₀` is the unit of an adjunction, then the value of `η` at the one-dimensional
space is projective: a morphism onto it comes from a transformation, and `v₀` factors through it
because `g` is right exact and the one-dimensional space is projective.

* `FusionFieldTheory.projective_unit_of_sections`: the statement.
-/

namespace FusionFieldTheory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open TensorCat.FinTensorCat (vect)
open scoped Bicategory

universe w

variable {k : Type w} [Field k]

/-- A bimodule functor out of `Vect` with sections against the factorisations of a transformation
`𝟙 ⟶ η ≫ g` takes the one-dimensional space to a projective object. -/
theorem projective_unit_of_sections {M : FinBimodCat k (vect k) (vect k)}
    (η : FinBimodCat.regular (vect k) ⟶ M) (g : M ⟶ FinBimodCat.regular (vect k))
    (v₀ : 𝟙 (FinBimodCat.regular (vect k)) ⟶ η ≫ g)
    (h : ∀ (q : FinBimodCat.regular (vect k) ⟶ M) (π : q ⟶ η) (v : 𝟙 _ ⟶ q ≫ g),
      v ≫ π ▷ g = v₀ → ∃ s : η ⟶ q, s ≫ π = 𝟙 η) :
    Projective (η.toFunctor.obj (𝟙_ (vect k).carrier)) := by
  obtain ⟨a, ha⟩ := M.isFiniteAbelian.abelian
  have := isEquivalence_evalUnit_vect M
  have := isEquivalence_evalUnit_vect (FinBimodCat.regular (vect k))
  have : PreservesFiniteColimits g.toFunctor := g.isRightExactLinear.2.2
  have hproj : Projective (𝟙_ (vect k).carrier) := projective_unit_fgModuleCat k
  have split : ∀ {x : M.carrier} (p : x ⟶ (evalUnit M).obj η), Epi p →
      ∃ s, s ≫ p = 𝟙 ((evalUnit M).obj η) := by
    intro x p hp
    let j := (evalUnit M).objObjPreimageIso x
    obtain ⟨π, hπ⟩ := (evalUnit M).map_surjective (j.hom ≫ p)
    have : Epi ((evalUnit M).map π) := hπ ▸ epi_comp _ _
    have hepi : Epi (g.toFunctor.map ((evalUnit M).map π)) := inferInstance
    obtain ⟨v, hv⟩ := (evalUnit (FinBimodCat.regular (vect k))).map_surjective
      (X := 𝟙 (FinBimodCat.regular (vect k))) (Y := (evalUnit M).objPreimage x ≫ g)
      (@Projective.factorThru _ _ (𝟙_ (vect k).carrier) _ _ hproj
        ((evalUnit (FinBimodCat.regular (vect k))).map v₀) _ hepi)
    obtain ⟨s, hs⟩ := h _ π v ((evalUnit (FinBimodCat.regular (vect k))).map_injective
      ((Functor.map_comp _ _ _).trans ((congrArg (· ≫ _) hv).trans
        (@Projective.factorThru_comp _ _ (𝟙_ (vect k).carrier) _ _ hproj _ _ hepi))))
    refine ⟨(evalUnit M).map s ≫ j.hom, ?_⟩
    rw [Category.assoc, ← hπ, ← Functor.map_comp, hs]
    exact (evalUnit M).map_id η
  refine ⟨fun {y z} f e _ => ?_⟩
  obtain ⟨s, hs⟩ := split (pullback.snd e f) (Abelian.epi_pullback_of_epi_f e f)
  refine ⟨s ≫ pullback.fst e f, (Category.assoc _ _ _).trans ?_⟩
  refine (congrArg (s ≫ ·) pullback.condition).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) hs).trans (Category.id_comp f))

end FusionFieldTheory
