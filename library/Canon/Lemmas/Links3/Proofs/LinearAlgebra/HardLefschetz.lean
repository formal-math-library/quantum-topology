/-
Centred spaces and the hard Lefschetz property.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Lefschetz
import Canon.Published3.LinearAlgebra.HardLefschetz

/-!
# Centred spaces

A centred space is a bounded family of weights that span, with an operator that has the hard
Lefschetz property.

## Main result

* `Published3.Links.HardLefschetz.isCentred_iff`: the characterisation.
-/

open QuantumGroup.PositivityRoute

namespace Published3.Links.HardLefschetz

/-- The weights `G` are centred for the operator `c` if and only if `c` has the hard Lefschetz
property for them, they span, and only finitely many of negative degree are not zero. -/
theorem isCentred_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {c : Module.End ℝ V}
    {G : ℤ → Submodule ℝ V} : IsCentred c G ↔
      IsHardLefschetz G c ∧ ⨆ y, G y = ⊤ ∧ ∃ N : ℕ, ∀ k : ℕ, N < k → G (-k) = ⊥ := by
  refine ⟨fun h => ⟨⟨h.map_mem, fun i => ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, ?_⟩⟩,
    h.iSup_eq_top, h.bounded⟩, fun ⟨h, hG, hN⟩ => ⟨hG, h.mem, fun i x hx h0 => ?_, fun i y hy =>
      (h.bijOn i).surjOn hy, hN⟩⟩
  · have h2 := h.pow_mem hx i
    rwa [show -(i : ℤ) + 2 * i = i by ring] at h2
  · exact sub_eq_zero.1 (h.injective_pow i _ (sub_mem hx hy) (by rw [map_sub, hxy, sub_self]))
  · exact h.surjective_pow i
  · exact (h.bijOn i).injOn hx (zero_mem _) (h0.trans (map_zero _).symm)

end Published3.Links.HardLefschetz
