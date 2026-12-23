import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual

/-!
# Tensor products are unique

Two tensor products of one family are isomorphic in the homotopy category: their tuples are
isomorphic by the universal property of tuples, and universal operations out of one tuple with one
selection have isomorphic targets.

## Main results

* `InfinityCat.Operators.nonempty_iso_of_isTensorOf`: uniqueness of the tensor product.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat InfinityCat.Operators

namespace InfinityCat.Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- Two tensor products of one family are isomorphic. -/
theorem nonempty_iso_of_isTensorOf {n : ℕ} {x : Fin n → C.total _⦋0⦌} {t t' : C.total _⦋0⦌}
    (h : IsTensorOf C.proj x t) (h' : IsTensorOf C.proj x t')
    (ht : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk t) = FinPtd.of 1)
    (ht' : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk t') = FinPtd.of 1) :
    Nonempty (colourMk t ht ≅ colourMk t' ht') := by
  obtain ⟨w, hw, e, he, hpe⟩ := h
  obtain ⟨w', hw', e', he', hpe'⟩ := h'
  choose p hp hpp using hw
  choose p' hp' hpp' using hw'
  let hP := isOperatorCategory_homotopyIndex C
  let P := homotopyIndex C.proj
  let c : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) w ⟶
      (colourMk t ht).1 := edgeClass C e
  let c' : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) w' ⟶
      (colourMk t' ht').1 := edgeClass C e'
  have hc := isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u} n) e he hpe
  have hc' := isStronglyCocartesian_edgeClass (C := C) (FinPtd.fold.{u} n) e' he' hpe'
  have hπ : IsOperatorTuple P fun i => edgeClass C (p i) := fun i =>
    isStronglyCocartesian_edgeClass (C := C) (FinPtd.rho.{u} n i) (p i) (hp i) (hpp i)
  have hπ' : IsOperatorTuple P fun i => edgeClass C (p' i) := fun i =>
    isStronglyCocartesian_edgeClass (C := C) (FinPtd.rho.{u} n i) (p' i) (hp' i) (hpp' i)
  have := hc.toIsHomLift
  have := hc'.toIsHomLift
  have hw := IsHomLift.domain_eq P (FinPtd.fold.{u} n) c
  have hw' := IsHomLift.domain_eq P (FinPtd.fold.{u} n) c'
  have lift : ∀ i, P.IsHomLift (eqToHom hw ≫ FinPtd.rho.{u} n i) (edgeClass C (p i)) := fun i =>
    have := (hπ i).toIsHomLift
    inferInstance
  have lift' : ∀ i, P.IsHomLift (eqToHom hw' ≫ FinPtd.rho.{u} n i) (edgeClass C (p' i)) :=
    fun i =>
      have := (hπ' i).toIsHomLift
      inferInstance
  obtain ⟨f, ⟨hf, hfπ⟩, -⟩ := hP.existsUnique_components _ hw' hπ' _ (eqToHom hw)
    (fun i => edgeClass C (p i)) lift
  obtain ⟨g, ⟨-, hgπ⟩, -⟩ := hP.existsUnique_components _ hw hπ _ (eqToHom hw')
    (fun i => edgeClass C (p' i)) lift'
  have : IsIso f := ⟨g, hπ.hom_ext hP hw fun i => by rw [Category.assoc, hgπ, hfπ, Category.id_comp],
    hπ'.hom_ext hP hw' fun i => by rw [Category.assoc, hfπ, hgπ, Category.id_comp]⟩
  refine ⟨descIso (f := c) (g := f ≫ c') (isUniversalArrow_of_isStronglyCocartesian hc)
    ((isUniversalArrow_of_isIso f).comp (isUniversalArrow_of_isStronglyCocartesian hc')) ?_⟩
  refine (selection_of_isHomLift c hc.toIsHomLift).trans (Eq.symm ?_)
  refine ((selection_comp (P := homotopyIndex C.proj) f c').trans (congrArg₂ (· ≫ ·)
    (IsHomLift.fac' (homotopyIndex C.proj) (eqToHom hw) f)
    (selection_of_isHomLift c' hc'.toIsHomLift))).trans ?_
  simp

end InfinityCat.Operators
