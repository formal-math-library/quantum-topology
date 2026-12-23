/-
The perturbations over the parts of a slice.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Functions

/-!
# Perturbations over the parts of a slice

A closed three-orbifold is a disjoint union of parts, and a perturbation does not mix them.  Then
its critical connections are the families of critical connections over the parts.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.areLocalParts_inclusion`: the components.
* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.areRestrictions`: the perturbations.
* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts.exists_restrict_eq`: **critical connections**
  may be given on the parts.
-/

namespace FurtherProofs.Orbifold.SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : SliceDatum J}

/-- The components are parts. -/
theorem areLocalParts_inclusion [J.Boundaryless] (hl : N.term.IsLocal) :
    AreLocalParts N.component (fun _ : Fin 1 => N) (fun _ => 0) N.inclusion where
  isClopenPart := N.isClopenPart_component
  bijective := by
    refine ⟨fun ⟨k, x, hx⟩ ⟨l, y, hy⟩ h => ?_, fun ⟨i, x⟩ => ?_⟩
    · obtain rfl : x = y := eq_of_heq (Sigma.mk.inj_iff.1 h).2
      obtain rfl : k = l := Eq.trans (Eq.symm hx) hy
      rfl
    · obtain ⟨k, y, rfl⟩ := N.exists_inclusion_eq x
      exact ⟨⟨k, y⟩, by rw [Subsingleton.elim i 0]⟩
  toFun_comp k _ hA := (N.isClopenPart_component k).restrictTerm_toFun hl hA

namespace AreLocalParts

variable {ι : Type*} {P : ι → SliceDatum J} {j : ∀ i, OpenPartialHomeomorph (P i).Slice N.Slice}
  (h : AreLocalParts P (fun _ : Fin 1 => N) (fun _ => 0) j)
include h

/-- The perturbations over the parts of a slice are restrictions. -/
theorem areRestrictions : SliceTerm.AreRestrictions (fun i => (P i).term) N.term j where
  areParts :=
    { isIdentification := fun i => (h.isClopenPart i).isIdentification.toIsIdentification
      source_eq := fun i => (h.isClopenPart i).source_eq
      existsUnique := fun y => by
        obtain ⟨⟨i, x⟩, hx⟩ := h.bijective.2 ⟨0, y⟩
        have hx : j i x = y := eq_of_heq (Sigma.mk.inj_iff.1 hx).2
        refine ⟨i, hx ▸ (j i).map_source ((h.isClopenPart i).mem_source x), fun k hk => ?_⟩
        have h1 : (⟨k, (j k).symm y⟩ : Σ i, (P i).Slice) = ⟨i, x⟩ :=
          h.bijective.1 (Sigma.ext rfl (heq_of_eq (((j k).right_inv hk).trans hx.symm)))
        exact congrArg Sigma.fst h1 }
  isIdentification i := (h.isClopenPart i).isIdentification
  toFun_comp i _ := h.toFun_comp i

/-- **Critical connections** over the parts are the restrictions of one over the slice. -/
theorem exists_restrict_eq [J.Boundaryless] (B : ∀ i, {B // (P i).term.IsCritical B}) :
    ∃ A : {A // N.term.IsCritical A}, ∀ i, h.restrict i A = B i := by
  obtain ⟨A, hA, h1⟩ := h.areRestrictions.exists_isCritical fun i => (B i).2
  exact ⟨⟨A, hA⟩, fun i => Subtype.ext (h1 i)⟩

end AreLocalParts

end FurtherProofs.Orbifold.SliceDatum
