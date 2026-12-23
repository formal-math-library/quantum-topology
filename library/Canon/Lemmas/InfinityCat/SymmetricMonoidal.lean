import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Lemmas on simplicial sets of symmetric monoidal functors

The simplicial set of symmetric monoidal functors into a symmetric monoidal infinity-category is
a quasicategory.  The identity of the nerve of pointed finite sets is a symmetric monoidal
infinity-category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S Y : SSet.{u}}

/-- A symmetric monoidal infinity-category is in particular an inner fibration. -/
instance innerFibration_of_isSymmetricMonoidal {C : SSet.{u}} (p : C ⟶ NFin.{u})
    [h : IsSymmetricMonoidal p] : InnerFibration p :=
  h.isCoCartesianFibration.1

/-- The simplicial set of symmetric monoidal functors into an inner fibration over the nerve
of pointed finite sets is a quasicategory. -/
instance quasicategory_funTensor {C D : SSet.{u}} (p : C ⟶ NFin.{u}) (q : D ⟶ NFin.{u})
    [InnerFibration q] : Quasicategory (FunTensor p q : SSet.{u}) :=
  quasicategory_inf_fullSubcomplex _ _

/-- The identity of `N(Fin_*)` is a symmetric monoidal infinity-category: every edge is
coCartesian, each fibre is a point, and so is each product of fibres. -/
instance isSymmetricMonoidal_id : IsSymmetricMonoidal (𝟙 NFin.{u}) where
  isCoCartesianFibration :=
    ⟨⟨fun _ _ _ _ => inferInstance⟩, fun _ f hf => ⟨f, hf, rfl, isCoCartesianEdge_id f⟩⟩
  segal n := by
    have hmem : ∀ k : ℕ, NFin.pt.{u} k ∈ (fibre (𝟙 NFin.{u}) (NFin.pt k)).obj (op ⦋0⦌) :=
      fun k => (vertex_mem_fibre_iff (𝟙 NFin.{u}) _ _).2 rfl
    refine ⟨fun _ => const ⟨NFin.pt 1, hmem 1⟩, fun i => ?_, ?_⟩
    · refine ⟨snd _ _ ≫ yonedaEquiv.symm (NFin.rho n i).edge,
        ⟨Category.comp_id _, fun k => isCoCartesianEdge_id _⟩, ?_, ?_⟩
      · rw [ι₀_snd_yonedaEquiv_symm, (NFin.rho n i).src_eq]
        exact (fibre_ι_comp (𝟙 NFin.{u}) (NFin.pt n)).symm.trans (Category.comp_id _)
      · rw [ι₁_snd_yonedaEquiv_symm, (NFin.rho n i).tgt_eq]
        exact (const_comp (⟨NFin.pt 1, hmem 1⟩ : (fibre (𝟙 NFin.{u}) (NFin.pt 1) : SSet.{u}) _⦋0⦌)
          (fibre (𝟙 NFin.{u}) (NFin.pt 1)).ι).symm
    · have : IsIso (Pi.lift fun _ : Fin n =>
          (const ⟨NFin.pt 1, hmem 1⟩ :
            (fibre (𝟙 NFin.{u}) (NFin.pt n) : SSet.{u}) ⟶ fibre (𝟙 NFin.{u}) (NFin.pt 1))) :=
        ⟨⟨const ⟨NFin.pt n, hmem n⟩, hom_ext_ofSimplex_vertex (NFin.pt n) _ _,
          Limits.Pi.hom_ext _ _ fun _ => hom_ext_ofSimplex_vertex (NFin.pt 1) _ _⟩⟩
      exact isEquivalence_of_isIso _

end InfinityCat
