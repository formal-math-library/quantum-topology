/-
The core of a complete n-uple Segal space is its underlying n-fold Segal space.
-/
import Canon.Lemmas.Links3.Proofs.HigherCategory.UnderlyingNFold
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Core

/-!
# The core of a complete n-uple Segal space

The proofs take, at every level of an `n`-uple Segal space `X`, the components that are degenerate
above every vanishing index.  When `X` is complete in every direction these components form the
underlying `n`-fold Segal space of `X`: the natural map to `X` of the official construction has its
values in them, and so gives a levelwise weak equivalence, which is natural in `X`.

## Main results

* `Published3.Links.UnderlyingCore.existsUnique_toCore`: the comparison with the core.
* `Published3.Links.UnderlyingCore.toCore_naturality`: it is natural.
* `Published3.Links.UnderlyingCore.existsUnique_toComponents`: the same for the components.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open Canon (IsInjectivelyFibrant)
open Canon.MultiSimplicialSpace (core coreι coreMap coreMap_ι coreClosedComponents)

namespace Published3.Links.UnderlyingCore

variable {n : ℕ} {X Y : Canon.MultiSimplicialSpace.{u} n}

/-- The inclusion of the core exhibits the underlying `n`-fold Segal space. -/
theorem isUnderlyingNFold_coreι (hC : ∀ i k, (X.direction i k).IsCompleteSegalSpace)
    (hX : IsInjectivelyFibrant X) : Canon.MultiSimplicialSpace.IsUnderlyingNFold (coreι X) where
  isNFold := (Canon.MultiSimplicialSpace.isCompleteNFoldSegalSpace_core hC hX).toIsNFoldSegalSpace
  fibrant_source := Canon.MultiSimplicialSpace.isInjectivelyFibrant_core hX
  fibrant_target := hX
  universal _ hW :=
    have := X.isIso_postcomp_coreι hW
    Canon.IsWeakEquivalence.of_isIso _

/-- **The core.** The natural map from the underlying `n`-fold Segal space of a complete `n`-uple
Segal space has its values in the core, and there it is a levelwise weak equivalence. -/
theorem existsUnique_toCore (hC : ∀ i k, (X.direction i k).IsCompleteSegalSpace)
    (hX : IsInjectivelyFibrant X) :
    ∃! φ : (underlyingSegal n).obj X ⟶ core X, φ ≫ coreι X = (underlyingSegalCounit n).app X ∧
      ∀ K, HigherCat.IsWeakEquivalence (φ.app K) := by
  have kX := hX.kanComplex_obj
  have hS : IsNUpleSegal X := fun i k => isSegalSpace_of_canon (hC i k).toIsSegalSpace
  have hF := isNFoldSegal_underlyingSegal n X kX hS
  have kF := kanComplex_underlyingSegal_obj n X kX
  have hU := isUnderlyingNFold_coreι hC hX
  obtain ⟨φ, hφ⟩ := X.exists_comp_coreι_of_nFold (canon_isNFoldSegalSpace hF kF)
    ((underlyingSegalCounit n).app X)
  refine ⟨φ, ⟨hφ, fun K => ?_⟩, fun ψ hψ => (cancel_mono (coreι X)).1 (hψ.1.trans hφ.symm)⟩
  have h₁ : HigherCat.IsWeakEquivalence (((underlyingSegal n).map φ).app K) := by
    refine HigherCat.IsWeakEquivalence.of_comp_right
      (UnderlyingFold.isWeakEquivalence_map_app hU hS K) ?_
    rw [← NatTrans.comp_app, ← Functor.map_comp, hφ]
    exact isWeakEquivalence_underlyingSegal_map_counit_app n X kX K
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (isWeakEquivalence_underlyingSegalCounit_app_app n _ kF hF.2 K) ?_
  have hn := congrArg (fun t => NatTrans.app t K) ((underlyingSegalCounit n).naturality φ)
  simp only [NatTrans.comp_app, Functor.id_map] at hn
  rw [← hn]
  exact h₁.comp (isWeakEquivalence_underlyingSegalCounit_app_app n _
    hU.fibrant_source.kanComplex_obj (isNFoldSegal_of_canon hU.isNFold).2 K)

/-- The comparison with the core is natural: the map of cores that a map of spaces induces is the
map of the underlying `n`-fold Segal spaces. -/
theorem toCore_naturality (f : X ⟶ Y) {φ : (underlyingSegal n).obj X ⟶ core X}
    {ψ : (underlyingSegal n).obj Y ⟶ core Y} (hφ : φ ≫ coreι X = (underlyingSegalCounit n).app X)
    (hψ : ψ ≫ coreι Y = (underlyingSegalCounit n).app Y) :
    (underlyingSegal n).map f ≫ ψ = φ ≫ coreMap f := by
  rw [← cancel_mono (coreι Y), Category.assoc, Category.assoc, hψ, coreMap_ι, ← Category.assoc, hφ]
  exact (underlyingSegalCounit n).naturality f

/-- **The components of the core.** The space that these components form is the underlying `n`-fold
Segal space, up to a levelwise weak equivalence over the given space. -/
theorem existsUnique_toComponents (hC : ∀ i k, (X.direction i k).IsCompleteSegalSpace)
    (hX : IsInjectivelyFibrant X) :
    ∃! φ : (underlyingSegal n).obj X ⟶ (coreClosedComponents X).space,
      φ ≫ (coreClosedComponents X).ι = (underlyingSegalCounit n).app X ∧
        ∀ K, HigherCat.IsWeakEquivalence (φ.app K) :=
  existsUnique_toCore hC hX

end Published3.Links.UnderlyingCore
