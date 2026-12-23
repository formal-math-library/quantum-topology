/-
The constant Hamiltonian isotopy.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Tangent

/-!
# The constant Hamiltonian isotopy

## Main results

* `SeidelSmith.isHamiltonianFlow_id`: the constant family is a Hamiltonian isotopy.
-/

open EmbeddedKahler Set

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] {Y : Set E} {H : ℝ → E → ℝ}

/-- A path of functions that vanish outside a compact set has compact support in a closed subset. -/
theorem hasCompactlySupportedPath_of_isCompact (hY : IsClosed Y) {K : Set E} (hK : IsCompact K)
    (h0 : ∀ s, ∀ y ∉ K, H s y = 0) : HasCompactlySupportedPath Y H :=
  ⟨K ∩ Y, inter_subset_right, hK.inter_right hY, fun s _ _ hy hyK =>
    h0 s _ fun hy' => hyK ⟨hy', hy⟩⟩

/-- The constant family is a Hamiltonian isotopy. -/
theorem isHamiltonianFlow_id [InnerProductSpace ℂ E] (hY : IsSymplecticSubmanifold Y) :
    IsHamiltonianFlow Y (fun _ _ => 0) fun _ y => y :=
  ⟨⟨hY, contDiffOn_const, fun _ _ => rfl, fun _ _ => bijOn_id Y, fun y _ s _ =>
    ⟨0, zero_mem _, hasDerivWithinAt_const s _ y, fun w _ => by simp [symplecticForm]⟩⟩,
    ∅, empty_subset _, isCompact_empty, fun _ _ _ _ _ => rfl⟩

end SeidelSmith
