import Canon.Lemmas.Jacobi.CodeDiagram.Class
import Canon.Lemmas.Jacobi.CodeDiagram.FourTerm

/-!
# The map from chord diagrams on several circles to Jacobi diagrams

The four-term relations hold among the classes of chord diagrams in the space of Jacobi diagrams
on `n` circles (`Jacobi.SupportSpace.fourTerm_le_ker_lift_chordClass`). Hence the classes define a
linear map `Jacobi.SupportSpace.ofChordSpace` from the space of chord diagrams on `n` circles
modulo the four-term relations to the space of Jacobi diagrams on `n` circles.
-/

noncomputable section

namespace Jacobi

open ChordDiagram

variable {n : ℕ}

namespace SupportSpace

variable (k : Type*) [CommRing k]

/-- The four-term relation among the classes of chord diagrams in the space of Jacobi diagrams on
`n` circles. -/
theorem chordClass_fourTerm (w : Fin n → List ℕ) (a b : ℕ) (c₁ c₂ : Fin n) (i₁ i₂ : ℕ)
    (h₁ : IsCode (insertAt w c₁ i₁ b)) (h₂ : IsCode (insertAfter w c₁ i₁ b))
    (h₃ : IsCode (insertAt w c₂ i₂ b)) (h₄ : IsCode (insertAfter w c₂ i₂ b))
    (ha₁ : (w c₁)[i₁]? = some a) (ha₂ : (w c₂)[i₂]? = some a) (hne : (c₁, i₁) ≠ (c₂, i₂)) :
    chordClass k (OnCircles.mk _ h₁) - chordClass k (OnCircles.mk _ h₂)
      + chordClass k (OnCircles.mk _ h₃) - chordClass k (OnCircles.mk _ h₄) = 0 := by
  rw [chordClass_mk, chordClass_mk, chordClass_mk, chordClass_mk,
    ← ofTangle_of_codeTangle k h₁, ← ofTangle_of_codeTangle k h₂, ← ofTangle_of_codeTangle k h₃,
    ← ofTangle_of_codeTangle k h₄, ← map_sub, ← map_add, ← map_sub]
  exact (congrArg _ (of_codeTangle_fourTerm k w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne)).trans
    (map_zero _)

/-- The four-term relations among chord diagrams on `n` circles hold among their classes in the
space of Jacobi diagrams on `n` circles. -/
theorem fourTerm_le_ker_lift_chordClass :
    fourTerm k n ≤ LinearMap.ker
      (Finsupp.lift (SupportSpace k fun _ : Fin n => true) k (OnCircles n) (chordClass k)) := by
  refine Submodule.span_le.mpr ?_
  rintro x ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  simp only [map_sub, map_add, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]
  exact chordClass_fourTerm k w a b c₁ c₂ i₁ i₂ h₁ h₂ h₃ h₄ ha₁ ha₂ hne

/-- The linear map from the space of chord diagrams on `n` circles, modulo the four-term
relations, to the space of Jacobi diagrams on `n` circles that sends the class of a chord
diagram to the class of the diagram without trivalent vertices with the same chords. -/
def ofChordSpace (n : ℕ) : ChordDiagram.Space k n →ₗ[k] SupportSpace k fun _ : Fin n => true :=
  (fourTerm k n).liftQ
    (Finsupp.lift (SupportSpace k fun _ : Fin n => true) k (OnCircles n) (chordClass k))
    (fourTerm_le_ker_lift_chordClass k)

/-- The class of a chord diagram goes to its class in the space of Jacobi diagrams. -/
theorem ofChordSpace_of (D : OnCircles n) :
    ofChordSpace k n (ChordDiagram.Space.of k D) = chordClass k D := by
  change Finsupp.lift (SupportSpace k fun _ : Fin n => true) k (OnCircles n) (chordClass k)
    (Finsupp.single D 1) = _
  simp only [Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul, one_smul]

end SupportSpace

end Jacobi

end
