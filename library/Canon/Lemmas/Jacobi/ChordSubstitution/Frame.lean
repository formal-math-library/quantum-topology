/-
Chordwise diagrams with renamed colours.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Chordwise
import Canon.Lemmas.Jacobi.ChordSubstitutionStrut
import Canon.Lemmas.Jacobi.GaussianParts.Recolour

/-!
# Chordwise diagrams with renamed colours

## Main statements

* `Jacobi.recolourHom_of_perm`: renaming the colours of the class of a diagram.
* `Jacobi.card_legs_of_isChordwiseFor`: a chordwise diagram has two legs for each colour.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

variable (k : Type*) [Field k] [CharZero k] {n : ℕ}

/-- The diagram with its colours renamed by `σ`. -/
def recolourDiagram (σ : Equiv.Perm (Colour n)) (D : TangleDiagram (Colour n)) :
    TangleDiagram (Colour n) where
  V := D.V
  L := D.L
  graph := D.graph
  legs y := D.legs (σ.symm y)
  legs_nodup y := D.legs_nodup _
  legs_disjoint y y' h := D.legs_disjoint _ _ fun e => h (σ.symm.injective e)
  legs_cover a := by
    obtain ⟨y, hy⟩ := D.legs_cover a
    exact ⟨σ y, by rwa [σ.symm_apply_apply]⟩
  linked_leg := D.linked_leg

variable {k}

omit [CharZero k] in
/-- Changing the colours along a permutation is reading the legs of each colour at its image. -/
theorem recolourHom_of_perm (σ : Equiv.Perm (Colour n)) (D : TangleDiagram (Colour n)) :
    GaussianParts.recolourHom (k := k) σ (of k (colourKinds n) D) =
      of k (colourKinds n) (recolourDiagram σ D) := by
  refine (GaussianParts.recolour_of (GaussianParts.colourKinds_eq n) σ D).trans ?_
  rw [GaussianParts.of_eq_openClass (recolourDiagram σ D)]
  refine congrArg (fun c => GaussianParts.openClass k c (D.graph.cls k)) (funext fun l => ?_)
  refine ((recolourDiagram σ D).site_eq_of_mem ?_).symm
  change l ∈ D.legs (σ.symm (σ (D.site l)))
  rw [σ.symm_apply_apply]
  exact D.mem_legs_site l

/-- A chordwise diagram has two legs for each colour. -/
theorem card_legs_of_isChordwiseFor {D : TangleDiagram (Colour n)}
    (hD : IsChordwiseFor (fun _ => 1) D) : Fintype.card D.L = 2 * n := by
  rw [← sum_numLegs_eq_card D]
  exact (Finset.sum_congr rfl fun y _ => hD.1 y).trans (by simp [mul_comm])

end Jacobi

end
