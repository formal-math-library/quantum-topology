/-
Duality of projections in terms of the rotation by half a turn.
-/
import Canon.Lemmas.SmallIndexSubfactors.Duality.Classes
import Canon.Published2.LambdaLattice.AreDualProjections

/-!
# Dual projections and the rotation

Two projections of a standard λ-lattice are dual when the rotation by half a turn carries the one to
a projection equivalent to the other.

## Main results

* `Published2.LambdaLattice.coe_reflection`: the reflection as a map of the union of the lattice.
* `Published2.LambdaLattice.areDualProjections_iff`: duality by the rotation.
-/

namespace Published2.LambdaLattice

open _root_.LambdaLattice SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  (hL : L.IsStandard) {k : ℕ}

/-- The reflection as a map of the union of the lattice. -/
theorem coe_reflection (x : L.alg 0 k) :
    ((reflection L hL k x).unop : 𝔄) = SmallIndexSubfactors.reflect L k x := by
  rw [SmallIndexSubfactors.reflect_apply, ← pow_mul, ← multiStepJonesProjection_zero_left]
  rfl

/-- The shift preserves and reflects equivalence. -/
private theorem projectionEquiv_iterate_shift_iff {i j m : ℕ} {p q : 𝔄} (hp : p ∈ L.alg i j)
    (hq : q ∈ L.alg i j) :
    ProjectionEquiv (L.alg (i + 2 * m) (j + 2 * m)) (L.shift^[m] p) (L.shift^[m] q) ↔
      ProjectionEquiv (L.alg i j) p q := by
  constructor
  · rintro ⟨v, hv, h1, h2⟩
    obtain ⟨w, hw, rfl⟩ := L.exists_iterate_shift_eq m hv
    rw [← iterate_shift_star, ← iterate_shift_mul] at h1 h2
    exact ⟨w, hw, L.iterate_shift_injective m h1, L.iterate_shift_injective m h2⟩
  · rintro ⟨w, hw, rfl, rfl⟩
    exact ⟨L.shift^[m] w, (L.iterate_shift_mem_iff m).2 hw, by
      rw [← iterate_shift_star, ← iterate_shift_mul], by
      rw [← iterate_shift_star, ← iterate_shift_mul]⟩

/-- Two projections are dual when the rotation by half a turn carries the first to one equivalent to
the second. -/
theorem areDualProjections_iff {p : L.alg 0 k} {q : L.alg (k % 2) (k % 2 + k)} :
    AreDualProjections L hL p q ↔ IsStarProjection (p : 𝔄) ∧
      ProjectionEquiv (L.alg (k % 2) (k % 2 + k)) (rotation L k p) q := by
  rw [AreDualProjections, coe_iterateTwoShift, coe_reflection, ← iterate_shift_rotation,
    ← projectionEquiv_iterate_shift_iff (m := k / 2) (rotation_mem k _) q.2,
    show k % 2 + 2 * (k / 2) = k by omega, show k % 2 + k + 2 * (k / 2) = 2 * k by omega]
  exact and_congr_left' ⟨fun h => ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩,
    fun h => ⟨Subtype.ext h.1, Subtype.ext h.2⟩⟩

end Published2.LambdaLattice
