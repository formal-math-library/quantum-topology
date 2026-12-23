import Canon.Lemmas.InfinityCat.NerveSlice
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Coproducts with a fixed object preserve connected colimits

The nerve of a functor `Γ` from a category to itself that sends an object `X`, naturally in
`X`, to a coproduct of a fixed object `W` and `X` preserves the colimits indexed by a connected
simplicial set.  The category is not asked to have any colimits.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

/-- The nerve of a functor `Γ` that is, naturally in `X`, a coproduct of a fixed object `W` and
`X` preserves colimits indexed by a connected simplicial set. -/
theorem preservesColimitsOfShape_nerveMap_of_isColimit_binaryCofan
    {D : Type (max u v)} [Category.{v} D] (K : SSet.{max u v}) [K.IsConnected] (Γ : D ⥤ D) {W : D}
    (i : (Functor.const D).obj W ⟶ Γ) (j : 𝟭 D ⟶ Γ)
    (h : ∀ X, Limits.IsColimit (Limits.BinaryCofan.mk (i.app X) (j.app X))) :
    PreservesColimitsOfShape K (nerveMap Γ) := by
  refine preservesColimitsOfShape_nerveMap_of_legs.{v, u} Γ fun p a α hα hu b β hβ ↦ ?_
  have hi : ∀ {X Y : D} (f : X ⟶ Y), i.app X ≫ Γ.map f = i.app Y := fun f ↦
    (i.naturality f).symm.trans (Category.id_comp _)
  have hj : ∀ {X Y : D} (f : X ⟶ Y), j.app X ≫ Γ.map f = f ≫ j.app Y := fun f ↦
    (j.naturality f).symm
  obtain ⟨f₁, hf₁, hf₁'⟩ := hu b (fun k ↦ j.app _ ≫ β k) fun ε ↦ by
    rw [← hβ ε, ← Category.assoc, ← hj, Category.assoc]
  let c : K _⦋0⦌ → (W ⟶ b) := fun k ↦ i.app _ ≫ β k
  have hc : ∀ ⦃k k' : K _⦋0⦌⦄ (_ : Edge k k'), c k = c k' := fun k k' ε ↦ by
    change i.app _ ≫ β k = i.app _ ≫ β k'
    rw [← hβ ε, ← Category.assoc, hi]
  have hc' : ∀ k k' : K _⦋0⦌, c k = c k' := fun k k' ↦
    congrArg (π₀.lift c hc) (Subsingleton.elim (π₀.mk k) (π₀.mk k'))
  obtain ⟨k₀⟩ : Nonempty (K _⦋0⦌) := inferInstanceAs K.Nonempty
  obtain ⟨f, hf, hf'⟩ : ∃ f : Γ.obj a ⟶ b, i.app a ≫ f = c k₀ ∧ j.app a ≫ f = f₁ :=
    let ⟨f, hf, hf'⟩ := Limits.BinaryCofan.IsColimit.desc' (h a) (c k₀) f₁
    ⟨f, hf, hf'⟩
  refine ⟨f, fun k ↦ ?_, fun g hg ↦ ?_⟩
  · refine Limits.BinaryCofan.IsColimit.hom_ext (h _) ?_ ?_
    · change i.app _ ≫ Γ.map (α k) ≫ f = i.app _ ≫ β k
      rw [← Category.assoc, hi]
      exact hf.trans (hc' k₀ k)
    · change j.app _ ≫ Γ.map (α k) ≫ f = j.app _ ≫ β k
      rw [← Category.assoc, hj, Category.assoc, ← hf₁ k]
      exact congrArg (α k ≫ ·) hf'
  · refine Limits.BinaryCofan.IsColimit.hom_ext (h a) ?_ ?_
    · refine Eq.trans ?_ hf.symm
      change i.app a ≫ g = i.app _ ≫ β k₀
      rw [← hg k₀, ← Category.assoc, hi]
    · refine (hf₁' (j.app a ≫ g) fun k ↦ ?_).trans hf'.symm
      rw [← hg k, ← Category.assoc, ← hj, Category.assoc]

end InfinityCat
