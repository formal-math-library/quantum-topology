/-
Regular cylindrical structures that are standard far away in three-space.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.ClassSum

/-!
# Structures that are standard far away in three-space

The proofs about the Legendrian algebra of a conormal torus work with structures that agree with
the standard one where `‖q‖` is large.  These are among the regular structures of
`KnotContact.IsRegularStructure`, which also admit structures lifted from `T*S²`.
-/

namespace KnotContact

/-- The field is a cylindrical structure and is the standard one far away in `ℝ³`. -/
def IsAdmissible (J : Phase → Phase →L[ℝ] Phase) : Prop :=
  IsCylindrical J ∧ ∃ R : ℝ, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → ∀ v : Phase,
    J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

variable (K J) in
/-- The data are regular, and the structure is standard far away in `ℝ³`. -/
structure IsStandardRegular : Prop where
  /-- The chords are nondegenerate and every disc is regular. -/
  transverse : IsTransverse K J
  /-- The structure is cylindrical and standard far away. -/
  admissible : IsAdmissible J

/-- Structures that are standard far away in `ℝ³` are regular if their discs are. -/
theorem IsStandardRegular.isRegularStructure (h : IsStandardRegular K J) :
    IsRegularStructure K J where
  transverse := h.transverse
  cylindrical := h.admissible.1
  standard := .inl (h.admissible.2.imp fun _ hR x _ => hR x)

end KnotContact
