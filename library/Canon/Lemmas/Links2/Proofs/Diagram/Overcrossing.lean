import Canon.Bridge.Proofs.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Diagram
import Canon.Published2.Overcrossing

/-!
# Overcrossings of a component of a link

The proofs on surgery read the places where a component of a link of period one passes over another
branch as `Canon.Link.upperParams`. These are the overcrossings of the component in the official
sense, after the change of parameter from period one to period `2π`.
-/

open Set

namespace Published2.Links.Diagram

/-- **Overcrossings agree**, for all links in space and all their components: the parameters of
period one, multiplied by `2π`, are the overcrossings of the component of the link of period
`2π`. -/
theorem overcrossings_ofPeriodOne {n : ℕ} (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents)
    (i : Fin n) :
    Overcrossing.overcrossings (Knot.Link.ofPeriodOne M e) i =
      (2 * Real.pi * ·) '' M.upperParams (e i) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hv (p q : EuclideanSpace ℝ (Fin 3)) : _root_.Diagram.vertProj p = _root_.Diagram.vertProj q ↔
      (q 0, q 1) = (p 0, p 1) := by
    simp [_root_.Diagram.vertProj, eq_comm]
  ext s
  constructor
  · rintro ⟨hs, j, t, hp, hz⟩
    rw [hv] at hp
    have ht : M.curve (e j) (Int.fract ((2 * Real.pi)⁻¹ * t)) =
        M.curve (e j) ((2 * Real.pi)⁻¹ * t) := by
      rw [Int.fract, sub_eq_add_neg, ← Int.cast_neg, M.curve_add_int]
    refine ⟨(2 * Real.pi)⁻¹ * s, ⟨⟨mul_nonneg (inv_nonneg.2 hpi.le) hs.1, ?_⟩,
      (e j, Int.fract ((2 * Real.pi)⁻¹ * t)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_, ?_⟩,
      mul_inv_cancel_left₀ hpi.ne' s⟩
    · rw [inv_mul_lt_iff₀ hpi, mul_one]
      exact hs.2
    · simp only [Canon.Link.shadow, ht]
      exact hp
    · simp only [ht]
      exact hz
  · rintro ⟨t, ⟨ht, ⟨j, u⟩, -, hp, hz⟩, rfl⟩
    refine ⟨⟨mul_nonneg hpi.le ht.1, mul_lt_of_lt_one_right hpi ht.2⟩, e.symm j, 2 * Real.pi * u,
      (hv _ _).2 ?_, ?_⟩
    all_goals simp only [Knot.Link.ofPeriodOne_apply, inv_mul_cancel_left₀ hpi.ne',
      Equiv.apply_symm_apply]
    exacts [hp, hz]

end Published2.Links.Diagram
