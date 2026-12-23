import Canon.Published2.JacobiDiagram.Resolution

/-!
# The resolution of a closed Jacobi diagram

The proofs resolve all the trivalent vertices of a closed Jacobi diagram by STU relations, one after
the other. The class of the chord diagrams found in this way is the official resolution of the
diagram.

## Main result

* `resolveChords_of`.
-/

open Jacobi

namespace Published3.Links.ChordClass

variable (k : Type*) [CommRing k]

/-- **The resolution.** The official resolution of the class of a closed diagram is the class of the
chord diagrams that the proofs find by resolving its trivalent vertices one after the other. -/
theorem resolveChords_of (D : TangleDiagram Unit) :
    Published2.JacobiDiagram.resolveChords k (TangleSpace.of k _ D) = D.chordClass k := by
  have hle : Submodule.span k (TangleSpace.relators k fun _ : Unit => SiteKind.circle) ≤
      LinearMap.ker (Finsupp.linearCombination k
        fun D : TangleDiagram Unit => TangleDiagram.chordClass k D) := by
    rw [Submodule.span_le]
    intro x hx
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hx with (((⟨D, E, h, rfl⟩ | ⟨D, v, i, j, hij, rfl⟩) | ⟨D, v, w, hD, hvw, rfl⟩) |
      ⟨D, s, l₁, l₂, p, q, hpq, -, hl, rfl⟩) | ⟨D, s, t, ℓ, hs, -, -, rfl⟩
    · simp [TangleDiagram.chordClass_iso h]
    · simp [TangleDiagram.chordClass_swapSlots D v hij]
    · simp [TangleDiagram.chordClass_ihx D hD hvw]
    · simp [TangleDiagram.chordClass_fuse D hpq hl]
    · exact absurd hs (by simp)
  let ρ : ClosedSpace k →ₗ[k] ChordDiagram.Space k 1 := Submodule.liftQ _ _ hle
  have h (E : TangleDiagram Unit) : ρ (TangleSpace.of k _ E) = E.chordClass k :=
    (Submodule.liftQ_apply _ _ _).trans
      ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _))
  have hρ : ρ ∘ₗ ofChordSpace k = LinearMap.id := ChordDiagram.Space.hom_ext fun E => by
    obtain ⟨w, hw, rfl⟩ := E.exists_mk
    rw [LinearMap.comp_apply, ofChordSpace_of_mk, h, TangleDiagram.chordClass_chordTangle,
      LinearMap.id_apply, ← ChordDiagram.Space.ofWords_of_isCode k hw]
    exact congrArg _ (funext fun c => congrArg w (Subsingleton.elim 0 c))
  obtain ⟨x, hx⟩ := (ofChordSpace_bijective k).2 (TangleSpace.of k _ D)
  rw [← h, ← hx]
  exact ((LinearEquiv.ofBijective (ofChordSpace k) (ofChordSpace_bijective k)).symm_apply_apply
    x).trans (LinearMap.congr_fun hρ x).symm

end Published3.Links.ChordClass
