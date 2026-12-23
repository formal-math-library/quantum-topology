/-
Morphisms of topologically free modules as linear maps over formal power series.
-/
import Canon.Lemmas.Links2.Proofs.TopologicallyFree.InvariantAction
import Canon.Published2.DrinfeldCategory.Monoidal

/-!
# Morphisms of topologically free modules

A morphism of the proofs from `V[[ℏ]]` to `W[[ℏ]]` is a series of linear maps from `V` to `W`.  The
official morphisms are the linear maps over `k[[ℏ]]` that commute with the Lie algebra.  Every
series gives such a map, and every such map comes from one series.

## Main definition

* `Published2.Links.TopologicallyFree.moduleHomEquiv`: the morphisms of modules with free
  coefficients, with the same composition (`moduleHomEquiv_comp`).
-/

universe u

open CategoryTheory FormalHom

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Published2.Links.TopologicallyFree

open Canon.FiniteType

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  {X Y : TopologicallyFreeModule k g} [Module.Free k X.space] [Module.Free k Y.space]

/-- The linear map over `k[[ℏ]]` of an element of `g` is given by the series of its action. -/
theorem toEnd_eq (X : TopologicallyFreeLieModule k g) (x : g) :
    X.toEnd x = Series.ofHom (ofSeries (X.ρ x)) := by
  rw [← Series.endEquiv_apply, TopologicallyFreeLieModule.ρ_apply, RingEquiv.apply_symm_apply]

/-- An element of `g` acts on an official module by the series of the proofs. -/
theorem toEnd_toOfficial (x : g) : (toOfficial X).toEnd x = Series.ofHom (X.actionSeries x) :=
  (toEnd_eq _ x).trans (congrArg Series.ofHom (ofSeries_ρ x))

/-- A series of linear maps commutes with `g` exactly if the linear map over `k[[ℏ]]` does. -/
theorem ofHom_mem_moduleHom_iff (f : ℕ → X.space →ₗ[k] Y.space) :
    Series.ofHom f ∈ DrinfeldCategory.moduleHom (toOfficial X) (toOfficial Y) ↔
      ∀ x, LinearSeries.Intertwines (X.actionSeries x) (Y.actionSeries x) f := by
  refine forall_congr' fun x => ?_
  have h : Series.ofHom f ∘ₗ Series.ofHom (X.actionSeries x) =
      Series.ofHom (Y.actionSeries x) ∘ₗ Series.ofHom f ↔
        LinearSeries.Intertwines (X.actionSeries x) (Y.actionSeries x) f := by
    rw [← Series.ofHom_comp, ← Series.ofHom_comp, Series.ofHom_injective.eq_iff]
    exact Iff.rfl
  refine Iff.trans ?_ h
  exact iff_of_eq (congrArg₂ Eq (congrArg (Series.ofHom f ∘ₗ ·) (toEnd_toOfficial x))
    (congrArg (· ∘ₗ Series.ofHom f) (toEnd_toOfficial x)))

/-- **Morphisms agree**: the morphisms of the proofs between modules with free coefficients are the
official ones.  A series `∑ fₙ ℏⁿ` of linear maps is the linear map over `k[[ℏ]]` that sends `v` in
`V` to `∑ fₙ(v) ℏⁿ`. -/
def moduleHomEquiv : X.Hom Y ≃ DrinfeldCategory.moduleHom (toOfficial X) (toOfficial Y) :=
  Equiv.ofBijective (fun f => ⟨Series.ofHom f.series, (ofHom_mem_moduleHom_iff f.series).2 f.comm⟩)
    ⟨fun f f' h => TopologicallyFreeModule.Hom.ext
      (Series.ofHom_injective (congrArg Subtype.val h)), fun F => by
        obtain ⟨a, ha⟩ := Series.ofHom_surjective F.1
        exact ⟨⟨a, (ofHom_mem_moduleHom_iff a).1 (ha ▸ F.2)⟩, Subtype.ext ha⟩⟩

/-- The value of the linear map of a morphism at a series of vectors. -/
theorem coeff_moduleHomEquiv (f : X.Hom Y) (v : Series X.space) (n : ℕ) :
    ((moduleHomEquiv f).1 v).coeff n = ∑ p ∈ Finset.antidiagonal n, f.series p.1 (v.coeff p.2) :=
  rfl

/-- Composite morphisms are composite linear maps. -/
theorem moduleHomEquiv_comp {Z : TopologicallyFreeModule k g} [Module.Free k Z.space]
    (f : X ⟶ Y) (f' : Y ⟶ Z) :
    (moduleHomEquiv (f ≫ f')).1 = (moduleHomEquiv f').1 ∘ₗ (moduleHomEquiv f).1 :=
  Series.ofHom_comp f'.series f.series

end Published2.Links.TopologicallyFree
