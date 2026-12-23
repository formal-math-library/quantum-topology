import Canon.Lemmas.InfinityCat.Operators.DualisableCompact

/-!
# The tensor product is symmetric up to natural equivalence

The symmetry of the pointwise symmetric monoidal structure on maps into the underlying
infinity-category exchanges the arguments of a tensor product, up to natural equivalence.  So
tensoring on the right with a dualisable object has a right adjoint, tensoring with a dual.

## Main results

* `InfinityCat.Operators.areNaturallyEquivalent_tensor_comm`: the symmetry.
* `InfinityCat.Operators.exists_rightAdjoint_tensorRight`: right adjoints of tensoring on the
  right.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K : SSet.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})}

/-- A tensor product of two maps is naturally equivalent to that of the exchanged maps. -/
theorem areNaturallyEquivalent_tensor_comm (hT : C.IsTensorProduct T)
    (p q : K ⟶ (underlying C.proj : SSet.{u})) :
    AreNaturallyEquivalent (lift p q ≫ T) (lift q p ≫ T) := by
  obtain ⟨i⟩ := nonempty_diagramColour_tensor_iso hT p q
  obtain ⟨j⟩ := nonempty_diagramColour_tensor_iso hT q p
  exact nonempty_diagramColour_iso_iff.1 ⟨i.symm ≪≫ β_ _ _ ≪≫ j⟩

/-- Tensoring on the right with a dualisable object is, up to natural equivalence, left adjoint
to tensoring with a dual, which is dualisable too. -/
theorem exists_rightAdjoint_tensorRight (hT : C.IsTensorProduct T)
    {x : (underlying C.proj : SSet.{u}) _⦋0⦌} (hx : IsDualisable C.proj x) :
    ∃ (F : C.underlyingQCat ⟶ C.underlyingQCat) (y : (underlying C.proj : SSet.{u}) _⦋0⦌),
      IsDualPair (homotopyIndex C.proj) (Truncated.HomotopyCategory.mk x.1)
        (Truncated.HomotopyCategory.mk y.1) ∧
      AreNaturallyEquivalent F.hom (lift (𝟙 _) (SSet.const x) ≫ T) ∧
      Nonempty (InfinityCat.Adjunction F
        (ObjectProperty.homMk (lift (SSet.const y) (𝟙 _) ≫ T))) := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨hp⟩ := nonempty_exactPairing_of_isDualPair (isOperatorCategory_homotopyIndex C)
    (objColour x) (objColour y) hy
  let _ : ExactPairing (objColour y) (objColour x) := BraidedCategory.exactPairing_swap _ _
  exact ⟨ObjectProperty.homMk (lift (SSet.const x) (𝟙 _) ≫ T), y, hy,
    areNaturallyEquivalent_tensor_comm hT _ _, exists_adjunction_of_exactPairing hT x y⟩

end Operators

end InfinityCat
