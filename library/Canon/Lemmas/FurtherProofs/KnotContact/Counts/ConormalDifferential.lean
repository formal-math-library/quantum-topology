/-
Towards the differential of a conormal torus: chords between a knot and a point.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.TorusDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines

/-!
# The differential of a conormal torus
-/

open Set
open scoped RealInnerProductSpace Manifold ContDiff

noncomputable section

namespace KnotContact

variable {K : SpaceKnot}

/-- There are chords between the knot and the point. -/
theorem LinkChord.exists_not_isPure {p : Space} (hp : ∀ s, K 0 s ≠ p) :
    ∃ c : LinkChord K p, ¬ c.IsPure := by
  -- the nearest point of the knot
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).exists_isMinOn (f := fun q => ‖q - p‖ ^ 2) (range_nonempty _)
      (by fun_prop)
  have hd := (((K.contDiff 0).differentiable (by simp) s).hasDerivAt.sub_const p).norm_sq
  have h0 : ⟪K 0 s - p, deriv (K 0) s⟫ = 0 := by
    have h1 : IsLocalMin (fun t => ‖K 0 t - p‖ ^ 2) s :=
      Filter.Eventually.of_forall fun t => hs (mem_range_self t)
    simpa using h1.hasDerivAt_eq_zero hd
  have hr : 0 < ‖p - K 0 s‖ := norm_pos_iff.2 (sub_ne_zero.2 (hp s).symm)
  have hn : ‖‖p - K 0 s‖⁻¹ • (p - K 0 s)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
  have hf : (reebFlow ‖p - K 0 s‖ (K 0 s, ‖p - K 0 s‖⁻¹ • (p - K 0 s))).1 = p := by
    simp [reebFlow, smul_smul, hr.ne']
  refine ⟨⟨(K 0 s, _), _, hr, .inl ⟨s, rfl, hn, ?_⟩, .inr ⟨hf, hn⟩⟩, fun h => ?_⟩
  · rw [real_inner_smul_left, ← neg_sub, inner_neg_left, h0, neg_zero, mul_zero]
  · obtain ⟨t, ht, -⟩ := h.2
    exact hp t (ht.trans hf)

end KnotContact

end
