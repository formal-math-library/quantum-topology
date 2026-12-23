import Canon.Lemmas.InfinityCat.Operators.TensorTriple

/-!
# Tensor triples with a given tensor product

Tensor triples of edges give isomorphisms of tensor products of colours with objects.  Every such
isomorphism comes from a tensor triple.

## Main results

* `InfinityCat.Operators.exists_isTensorTriple_of_iso`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- Every isomorphism of a tensor product of colours with an object is that of a tensor triple. -/
theorem exists_isTensorTriple_of_iso {a b w : (underlying C.proj : SSet.{u}) _⦋0⦌}
    (θ : colourAt C a ⊗ colourAt C b ≅ colourAt C w) :
    ∃ (x : C.total _⦋0⦌) (r₀ : Edge x a.1) (r₁ : Edge x b.1) (t : Edge x w.1)
      (H : Disjoint (selection (x := colourAt C a) (opClass C r₀))
        (selection (x := colourAt C b) (opClass C r₁))),
      C.IsTensorTriple r₀ r₁ t ∧
        IsUniversalArrow (homotopyIndex C.proj) (combine (isOperatorCategory_homotopyIndex C)
          (x := colourAt C a) (y := colourAt C b) (opClass C r₀) (opClass C r₁) H) ∧
        combine (isOperatorCategory_homotopyIndex C) (x := colourAt C a) (y := colourAt C b)
          (opClass C r₀) (opClass C r₁) H ≫ θ.hom.1 = opClass C t := by
  obtain ⟨x, w₀, r₀, r₁, t₀, h⟩ := exists_isTensorTriple a b
  obtain ⟨H, θ₀, hu, hθ₀⟩ := exists_iso_of_isTensorTriple h
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq (E := C.total) (opClass C t₀ ≫ (θ₀.inv ≫ θ.hom).1)
  have hc : combine (isOperatorCategory_homotopyIndex C) (x := colourAt C a) (y := colourAt C b)
      (opClass C r₀) (opClass C r₁) H ≫ θ.hom.1 = opClass C t := by
    refine Eq.trans ?_ ht.symm
    rw [← hθ₀]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (_ ≫ ·) (congrArg Subtype.val (θ₀.hom_inv_id_assoc θ.hom).symm)
  have l₀ : (homotopyIndex C.proj).IsHomLift (FinPtd.fold.{u} 2) (edgeClass C t₀) :=
    isHomLift_homMk (projNerve C) t₀ _ h.2.2.1
  have l : (homotopyIndex C.proj).IsHomLift (FinPtd.fold.{u} 2) (edgeClass C t) := by
    rw [show edgeClass C t = edgeClass C t₀ ≫ (θ₀.inv ≫ θ.hom).1 from ht]
    exact @IsHomLift.comp_lift_id_right _ _ _ _ (homotopyIndex C.proj) _ _ _ _ _ _ _ l₀ _
      (θ₀.inv ≫ θ.hom).2
  have hi : IsUniversalArrow (homotopyIndex C.proj) θ.hom.1 :=
    have : IsIso θ.hom.1 :=
      ⟨θ.inv.1, congrArg Subtype.val θ.hom_inv_id, congrArg Subtype.val θ.inv_hom_id⟩
    isUniversalArrow_of_isIso θ.hom.1
  refine ⟨x, r₀, r₁, t, H, ⟨h.1, h.2.1, app_edge_eq_of_isHomLift t _,
    isCoCartesianEdge_of_isUniversalArrow t ?_⟩, hu, hc⟩
  rw [show edgeClass C t = _ from hc.symm]
  exact hu.comp hi

end Operators

end InfinityCat
