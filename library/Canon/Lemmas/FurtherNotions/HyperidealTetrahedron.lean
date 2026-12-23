/-
The numbers that give the dihedral angles of a truncated tetrahedron are positive.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.HyperbolicType

/-!
# Numbers with the dihedral angles of a truncated tetrahedron

The dihedral angles of a truncated tetrahedron are below `π`, so numbers `θᵢ` with the angles
`|2π(θᵢ - 1/2)|` lie between `0` and `1`.  An edge meets hyperbolic space when its number is not
`1/2`.

## Main results

* `FurtherNotions.HyperidealTetrahedron.mem_Ioo_of_hasDihedralAngles`
* `FurtherNotions.HyperidealTetrahedron.isHyperideal_iff`
-/

open Real UpperHalfSpace

namespace FurtherNotions.HyperidealTetrahedron

variable {θ : Fin 6 → ℝ} {T : TruncatedTetrahedron}

/-- If a truncated tetrahedron has the dihedral angles `|2π(θᵢ - 1/2)|`, all `θᵢ` lie strictly
between `0` and `1`. -/
theorem mem_Ioo_of_hasDihedralAngles
    (hT : T.HasDihedralAngles fun i => |2 * π * (θ i - 1 / 2)|) (i : Fin 6) :
    θ i ∈ Set.Ioo 0 1 := by
  have h := T.isHyperidealAngles_angles.abs_lt_pi i
  rw [show T.angles = _ from hT, abs_abs, abs_lt] at h
  constructor <;> nlinarith [pi_pos, h.1, h.2]

/-- All edges of a truncated tetrahedron with these dihedral angles meet hyperbolic space exactly
when no `θᵢ` is `1/2`. -/
theorem isHyperideal_iff (hT : T.HasDihedralAngles fun i => |2 * π * (θ i - 1 / 2)|) :
    T.IsHyperideal ↔ ∀ i, θ i ≠ 1 / 2 := by
  have h : ∀ p q : Fin 4, p ≠ q →
      ((T.edge p q).Nonempty ↔ θ (TruncatedTetrahedron.edgeIndex p q) ≠ 1 / 2) := fun p q hpq => by
    rw [T.edge_nonempty_iff hpq, show T.angles = _ from hT]
    simp [pi_ne_zero, sub_eq_zero]
  refine ⟨fun hI k => ?_, fun hk p q hpq => (h p q hpq).2 (hk _)⟩
  obtain ⟨p, q, hpq, rfl⟩ : ∃ p q : Fin 4, p ≠ q ∧ TruncatedTetrahedron.edgeIndex p q = k := by
    revert k
    decide
  exact (h p q hpq).1 (hI p q hpq)

end FurtherNotions.HyperidealTetrahedron
