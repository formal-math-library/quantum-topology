/-
The relations between the transports from the base point on the two sheets of a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.RingLens

/-!
# Transports on the sheets of a neck

For a flat connection on the product of a circle and a surface of genus two the transports from the
base point to the points of the two sheets and the holonomies of five loops satisfy relations.  Here
are these relations up to `ε`.

## Main definitions

* `FurtherProofs.PropertyP.baseTransport`: the transport from the base point.
* `FurtherProofs.PropertyP.IsNeckTransport`: the relations.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-- The transports `E`, `E'` from the base point on the two sheets, for a connection which is flat
up to `ε`, and its holonomies: `U`, `V` on the upper sheet, `A`, `J` on the lower one and `T` round
the circle. -/
structure IsNeckTransport (p : ℍ[ℝ]) (ε : ℝ) (E E' : ℝ × ℂ → ℍ[ℝ]) (U V A J T : ℍ[ℝ]) : Prop where
  norm_up {x : ℝ × ℂ} : x ∈ coreHorizontal ∪ coreVertical → ‖E x‖ = 1
  norm_low {x : ℝ × ℂ} : x ∈ coreHorizontal ∪ coreVertical → ‖E' x‖ = 1
  norm_U : ‖U‖ = 1
  norm_V : ‖V‖ = 1
  norm_A : ‖A‖ = 1
  norm_J : ‖J‖ = 1
  norm_T : ‖T‖ = 1
  up_one {x : ℝ × ℂ} : x ∈ coreHorizontal → ‖x‖ ≤ 2 → ‖E (x + (0, 1)) * U - E x‖ ≤ ε
  up_I {x : ℝ × ℂ} : x ∈ coreVertical → ‖x‖ ≤ 2 → ‖E (x + (0, Complex.I)) * V - E x‖ ≤ ε
  low_one {x : ℝ × ℂ} : x ∈ coreHorizontal → ‖x‖ ≤ 2 → ‖E' (x + (0, 1)) * A - E' x‖ ≤ ε
  low_I {x : ℝ × ℂ} : x ∈ coreVertical → ‖x‖ ≤ 2 →
    ‖E' (x + (0, Complex.I)) - p * E' x * J‖ ≤ ε
  ring {x : ℝ × ℂ} : x ∈ ringLens Complex.I ∪ ringLens 1 → |x.1| ≤ 1 → ‖E x - E' (ringMap x)‖ ≤ ε
  ring_left {x : ℝ × ℂ} : x ∈ ringLens (-1) → |x.1| ≤ 1 →
    ‖E (x + (0, 1)) * U - E' (ringMap x + (0, 1)) * A‖ ≤ ε
  ring_bottom {x : ℝ × ℂ} : x ∈ ringLens (-Complex.I) → |x.1| ≤ 1 →
    ‖p * (E (x + (0, Complex.I)) * V) * J - E' (ringMap x + (0, Complex.I))‖ ≤ ε
  U_V : ‖U * V - V * U‖ ≤ ε
  A_J : ‖A * J - J * A‖ ≤ ε
  T_U : ‖T * U - U * T‖ ≤ ε
  T_V : ‖T * V - V * T‖ ≤ ε
  T_A : ‖T * A - A * T‖ ≤ ε
  T_J : ‖T * J + J * T‖ ≤ ε
  J_J : ‖J * J + 1‖ ≤ ε

section Sheet

variable {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]} {W : Set (ℝ × ℂ)} {δ : ℝ} {q : ℍ[ℝ]} {τ x : ℝ × ℂ}

/-- The transport from the base point. -/
def baseTransport (α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]) (x : ℝ × ℂ) : ℍ[ℝ] :=
  segmentTransport α (0, ringPoint) x

theorem norm_ringPoint : ‖ringPoint‖ = 1 / 4 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq]
  norm_num [ringPoint, Complex.normSq_apply]

end Sheet

end FurtherProofs.PropertyP
