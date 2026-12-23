import Canon.InfinityCat.GammaClassifyingDiagram
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.CoreHomotopy
import Canon.Lemmas.InfinityCat.CoreKanComplex
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.SectionConservative
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Properties of the classifying Segal space

The spaces of the classifying Segal space of a quasicategory are Kan complexes, an equivalence
of quasicategories gives a levelwise weak equivalence, and products are preserved.

## Main results

* `FurtherTheory.kanComplex_classifyingSegalSpace`
* `FurtherTheory.isWeakEquivalence_classifyingSegalSpace_map`
* `FurtherTheory.isIso_piComparison_classifyingSegalSpace`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Opposite Limits
open HigherCat InfinityCat
open SSet

namespace FurtherTheory

/-- The spaces of the classifying Segal space of a quasicategory are Kan complexes. -/
theorem kanComplex_classifyingSegalSpace (X : SSet.{u}) [Quasicategory X]
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) : KanComplex ((classifyingSegalSpace.obj X).obj K) :=
  kanComplex_core_of_innerHorns ((ihom (SSet.stdSimplex.obj (K.unop 0))).obj X)

/-- An equivalence of quasicategories gives a levelwise weak equivalence. -/
theorem isWeakEquivalence_classifyingSegalSpace_map {X Y : SSet.{u}} {φ : X ⟶ Y}
    (hφ : IsEquivalence φ) (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HigherCat.IsWeakEquivalence ((classifyingSegalSpace.map φ).app K) := by
  obtain ⟨ψ, H, H', h₀, h₁, h₀', h₁'⟩ :=
    (hφ.ihom_map (SSet.stdSimplex.obj (K.unop 0))).exists_homotopy_inverse_coreMap
  exact isWeakEquivalence_of_homotopyInverse _ ψ
    (HomotopyClass.mk_eq_of_homotopy
      { h := H, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }).symm
    (HomotopyClass.mk_eq_of_homotopy
      { h := H', h₀ := h₀', h₁ := h₁', rel := by ext _ ⟨⟨_, hx⟩, _⟩; simp at hx }).symm

/-- Products are preserved: the comparison at every level is an isomorphism. -/
theorem isIso_piComparison_classifyingSegalSpace {ι : Type} (X : ι → SSet.{u})
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    IsIso (Pi.lift fun i => (classifyingSegalSpace.map (Pi.π X i)).app K) := by
  let A : SSet.{u} := SSet.stdSimplex.obj (K.unop 0)
  let P : (ihom A).obj (∏ᶜ X) ≅ ∏ᶜ fun i => (ihom A).obj (X i) := PreservesProduct.iso (ihom A) X
  let ψ : (core ((ihom A).obj (∏ᶜ X)) : SSet.{u}) ⟶
      ∏ᶜ fun i => (core ((ihom A).obj (X i)) : SSet.{u}) :=
    Pi.lift fun i => coreMap ((ihom A).map (Pi.π X i))
  show IsIso ψ
  have hP : ∀ i, P.hom ≫ Pi.π (fun i => (ihom A).obj (X i)) i = (ihom A).map (Pi.π X i) :=
    fun i => piComparison_comp_π _ _ i
  have hψ : ψ ≫ Limits.Pi.map (fun i => (core ((ihom A).obj (X i))).ι) =
      (core ((ihom A).obj (∏ᶜ X))).ι ≫ P.hom := by
    refine Pi.hom_ext _ _ fun i => ?_
    rw [Category.assoc, Pi.map_π, Pi.lift_π_assoc, coreMap_ι, Category.assoc, hP]
  let j := Limits.Pi.map (fun i => (core ((ihom A).obj (X i))).ι) ≫ P.inv
  have hj : Subcomplex.range j ≤ core ((ihom A).obj (∏ᶜ X)) := by
    rintro Δ _ ⟨x, rfl⟩ e
    have hE : IsInvertibleEdge
        ((Edge.mk' (((ihom A).obj (∏ᶜ X)).map e.op (j.app Δ x))).map P.hom) := by
      refine isInvertibleEdge_pi _ fun i => ?_
      refine isInvertibleEdge_of_edge_eq ?_
        (((Pi.π (fun i => (core ((ihom A).obj (X i)) : SSet.{u})) i).app Δ x).2 e)
      have h : j ≫ P.hom ≫ Pi.π (fun i => (ihom A).obj (X i)) i =
          Pi.π (fun i => (core ((ihom A).obj (X i)) : SSet.{u})) i ≫
            (core ((ihom A).obj (X i))).ι := by
        simp only [j, Category.assoc, Iso.inv_hom_id_assoc, Pi.map_π]
      have h₁ := congrArg (fun y => ((ihom A).obj (X i)).map e.op y)
        (ConcreteCategory.congr_hom (NatTrans.congr_app h Δ) x)
      refine h₁.symm.trans ?_
      exact ((NatTrans.naturality_apply (Pi.π (fun i => (ihom A).obj (X i)) i) e.op _).symm.trans
        (congrArg ((Pi.π (fun i => (ihom A).obj (X i)) i).app _)
          (NatTrans.naturality_apply P.hom e.op _).symm))
    refine isInvertibleEdge_of_edge_eq ?_ (hE.map P.inv)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app P.hom_inv_id _) _
  refine ⟨Subcomplex.lift j hj, ?_, ?_⟩
  · rw [← cancel_mono (core ((ihom A).obj (∏ᶜ X))).ι, Category.assoc, Subcomplex.lift_ι,
      Category.id_comp]
    simp only [j]
    rw [reassoc_of% hψ, Iso.hom_inv_id, Category.comp_id]
  · have : Mono (Limits.Pi.map fun i => (core ((ihom A).obj (X i))).ι) := inferInstance
    rw [← cancel_mono (Limits.Pi.map fun i => (core ((ihom A).obj (X i))).ι), Category.assoc, hψ,
      Subcomplex.lift_ι_assoc, Category.id_comp]
    simp only [j, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end FurtherTheory
