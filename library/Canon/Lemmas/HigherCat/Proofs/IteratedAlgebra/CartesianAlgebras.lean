import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CartesianSections
import Canon.Lemmas.HigherCat.Proofs.IteratedAlgebra.CutCartesian
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Iterated algebras for the Cartesian product are monoid diagrams

Let `π : C.total ⟶ D` be a Cartesian structure on a symmetric monoidal infinity-category `C`.  The
maps from `N(Δⁿ)ᵒᵖ` to `C` over the cut functor that send inert edges to coCartesian ones are, by
their values under `π`, the monoid diagrams in `D`.

## Main results

* `InfinityCat.isMonoidDiagram_comp_of_algebra`: the values form a monoid diagram.
* `InfinityCat.exists_algebra_of_isMonoidDiagram`: every monoid diagram arises.
* `InfinityCat.areNaturallyEquivalentOver_of_comp_cartesian`: from one algebra up to equivalence.
-/

universe u

open CategoryTheory SSet Simplicial Limits

namespace InfinityCat

variable (C : SymmetricMonoidalInfinityCategory.{u}) {n : ℕ}

/-- A map to `C` over the cut functor that sends inert edges to coCartesian ones is a section of
the base change along the cut functor with the same property. -/
theorem exists_section_cut {A : NDelta.{u} n ⟶ C.total} (hA : A ≫ C.proj = NDelta.cut n)
    (hA' : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge C.proj (A.app _ e)) :
    ∃ B : NDelta.{u} n ⟶ pullback C.proj (NDelta.cut n), B ≫ pullback.fst _ _ = A ∧
      B ≫ pullback.snd _ _ = 𝟙 _ ∧ ∀ e, NDelta.IsInertEdge e →
        IsCoCartesianEdge (pullback.snd C.proj (NDelta.cut n)) (B.app _ e) := by
  let B : NDelta.{u} n ⟶ pullback C.proj (NDelta.cut n) :=
    pullback.lift A (𝟙 _) (hA.trans (Category.id_comp _).symm)
  have hB : B ≫ pullback.fst _ _ = A := pullback.lift_fst _ _ _
  refine ⟨B, hB, pullback.lift_snd _ _ _, fun e he => ?_⟩
  refine IsCoCartesianEdge.of_isPullback (IsPullback.of_hasPullback _ _) ?_
  have := hA' e he
  rwa [← hB] at this

variable {C} {D : SSet.{u}} [Quasicategory D] {π : C.total ⟶ D}
  (h : IsCartesianStructure (C.proj ≫ nfinIso.hom) π)

include h

omit [Quasicategory D] in
/-- The values of an algebra for a Cartesian structure form a monoid diagram. -/
theorem isMonoidDiagram_comp_of_algebra {A : NDelta.{u} n ⟶ C.total}
    (hA : A ≫ C.proj = NDelta.cut n)
    (hA' : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge C.proj (A.app _ e)) :
    IsMonoidDiagram (A ≫ π) := by
  obtain ⟨B, rfl, hB, hB'⟩ := exists_section_cut C hA hA'
  rw [Category.assoc]
  exact (isCartesianFamily_cut C h n).isMonoidDiagram_comp hB hB'

/-- Every monoid diagram is, up to equivalence, that of the values of an algebra. -/
theorem exists_algebra_of_isMonoidDiagram {M : NDelta.{u} n ⟶ D} (hM : IsMonoidDiagram M) :
    ∃ A : NDelta.{u} n ⟶ C.total, A ≫ C.proj = NDelta.cut n ∧
      (∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge C.proj (A.app _ e)) ∧
        AreNaturallyEquivalent (A ≫ π) M := by
  obtain ⟨B, hB, hB', hBM⟩ : ∃ B : NDelta.{u} n ⟶ pullback C.proj (NDelta.cut n),
      B ≫ pullback.snd _ _ = 𝟙 _ ∧ (∀ e, NDelta.IsInertEdge e →
        IsCoCartesianEdge (pullback.snd C.proj (NDelta.cut n)) (B.app _ e)) ∧
          AreNaturallyEquivalent (B ≫ pullback.fst _ _ ≫ π) M :=
    (isCartesianFamily_cut C h n).exists_section hM
  refine ⟨B ≫ pullback.fst _ _, ?_, fun e he => ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, reassoc_of% hB]
  · exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback C.isSymmetricMonoidal.1
      (IsPullback.of_hasPullback _ _) _).2 (hB' e he)
  · rwa [Category.assoc]

/-- Algebras with equivalent values are equivalent. -/
theorem areNaturallyEquivalentOver_of_comp_cartesian {A A' : NDelta.{u} n ⟶ C.total}
    (hA : A ≫ C.proj = NDelta.cut n)
    (hA' : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge C.proj (A.app _ e))
    (hB : A' ≫ C.proj = NDelta.cut n)
    (hB' : ∀ e, NDelta.IsInertEdge e → IsCoCartesianEdge C.proj (A'.app _ e))
    (hAB : AreNaturallyEquivalent (A ≫ π) (A' ≫ π)) : AreNaturallyEquivalentOver C.proj A A' := by
  obtain ⟨E, rfl, hE, hE'⟩ := exists_section_cut C hA hA'
  obtain ⟨F, rfl, hF, hF'⟩ := exists_section_cut C hB hB'
  have := C.isSymmetricMonoidal.1.1
  rw [Category.assoc, Category.assoc] at hAB
  exact ((isCartesianFamily_cut C h n).areNaturallyEquivalentOver hE hE' hF hF' hAB).comp_of_comm
    (pullback.fst _ _) (NDelta.cut n) pullback.condition

end InfinityCat
