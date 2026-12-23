/-
Adjoint 2-morphisms of the Morita 3-category of finitely cocomplete categories induce adjoint ones.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgCatC.BimoduleAdjunction
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgCatC.Coherence
import Canon.Lemmas.TensorCat.FullyFaithfulBalanced.Adjunction
import Canon.Lemmas.TensorCat.FullyFaithfulBalanced.Induced
import Canon.Lemmas.TensorCat.InducedFunctorComp

/-!
# Adjoints of induced 2-morphisms

* `HigherFusion.BimodCatC.Composite.IsInduced.nonempty_adjunction`: composition along an object
  preserves adjunctions of 2-morphisms.
-/

open CategoryTheory TensorCat

universe w

namespace HigherFusion.BimodCatC.Composite

variable {k : Type w} [Field k] {A B C : TensorCatC k} {M M' : BimodCatC k A B}
  {N N' : BimodCatC k B C} {P P' : BimodCatC k A C} {c : Composite M N P} {c' : Composite M' N' P'}
  {F : M ⟶ M'} {F' : M' ⟶ M} {G : N ⟶ N'} {G' : N' ⟶ N} {H : P ⟶ P'} {H' : P' ⟶ P}

/-- **Composition along an object preserves adjunctions.** -/
theorem IsInduced.nonempty_adjunction (h : c.IsInduced c' F G H) (h' : c'.IsInduced c F' G' H')
    (aF : Bicategory.Adjunction F F') (aG : Bicategory.Adjunction G G') :
    Nonempty (Bicategory.Adjunction H H') := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  obtain ⟨η, hη⟩ := (isInducedFunctorIso_refl (A := C.carrier) (C := A.carrier)
    c.functor).exists_hom_of_universal (fun γ => P.leftAction_bilinear.1 γ)
      (fun a => P.rightAction_bilinear.1 a) (fun γ => P.leftAction_bilinear.1 γ)
      (fun a => P.rightAction_bilinear.1 a) c.isBimoduleBalanced (IsInducedFunctorIso.comp he he')
      aG.unit aF.unit
  obtain ⟨ε, hε⟩ := (IsInducedFunctorIso.comp he' he).exists_hom_of_universal
      (fun γ => P'.leftAction_bilinear.1 γ) (fun a => P'.rightAction_bilinear.1 a)
      (fun γ => P'.leftAction_bilinear.1 γ) (fun a => P'.rightAction_bilinear.1 a)
      c'.isBimoduleBalanced (isInducedFunctorIso_refl c'.functor) aG.counit aF.counit
  have t := BalancedFunctor.triangles (b := c.functor) (b' := c'.functor) H.isRightExactLinear
    H'.isRightExactLinear he.1 he'.1 (bimoduleFunctorAdjunction aG).left_triangle_components
    (bimoduleFunctorAdjunction aG).right_triangle_components
    (bimoduleFunctorAdjunction aF).left_triangle_components
    (bimoduleFunctorAdjunction aF).right_triangle_components (η := fun p => η.1.app p)
    (ε := fun p => ε.1.app p) (fun f => η.1.naturality f) (fun f => ε.1.naturality f)
    (fun n m => (Iso.eq_comp_inv (H'.toFunctor.mapIso (e n m) ≪≫ e' _ _)).1
      ((hη n m).trans (Category.id_comp _)))
    (fun n m => (hε n m).trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
      (Category.assoc _ _ _)))
  exact ⟨adjunctionMk η ε t.1 t.2⟩

end HigherFusion.BimodCatC.Composite
