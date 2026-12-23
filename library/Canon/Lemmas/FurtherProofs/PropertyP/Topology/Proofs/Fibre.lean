/-
The fibre of a map to the circle that turns outside a side is connected.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Lines
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SmallerSide

/-!
# Connected fibres

Let a map `E` to the circle turn outside a side.  Its lines carry the points outside with `E = -1`
and the part of the edge where `Im E ≤ 0` onto the fibre of `E` over `1`.  So this fibre is
connected if these two sets together are.

## Main results

* `FurtherProofs.PropertyP.TurnsOutside.isConnected_fibre`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ} {E : N → ℂ} [IsManifold (𝓡 3) ∞ N]

/-- **The fibre is connected.**  Let the map `E` turn outside a side, and let the points outside
with `E = -1` be connected.  If every component of the part of the edge where `Im E ≤ 0` meets
`E = -1`, then the fibre of `E` over `1` is connected. -/
theorem TurnsOutside.isConnected_fibre [CompactSpace N] [T2Space N] (H : TurnsOutside h E)
    (hA : IsConnected {x | h x < 0 ∧ E x = -1})
    (hedge : ∀ x, h x = 0 → (E x).im ≤ 0 →
      (connectedComponentIn {y | h y = 0 ∧ (E y).im ≤ 0} x ∩ {y | E y = -1}).Nonempty) :
    IsConnected {x | E x = 1} := by
  have hhc := H.isCompactSide.contMDiff.continuous
  have hEc := H.contMDiff.continuous
  obtain ⟨V, d, hd, hV, hVr⟩ := H.exists_field
  obtain ⟨Θ, L, -⟩ := exists_hasLines hd H.isCompactSide.contMDiff H.contMDiff H.norm_eq_one
    (fun x hx => H.re_neg x hx.ge) hV (fun x => (hVr x).1) fun x => (hVr x).2
  -- the lines start at the level and at a part of the edge
  set B : Set N := {x | h x ≤ 0 ∧ E x = -1}
  set R : Set N := {x | h x = 0 ∧ (E x).im ≤ 0}
  have hBc : IsConnected B := hA.subset_closure (fun x hx => ⟨hx.1.le, hx.2⟩) fun x hx =>
    hx.1.lt_or_eq.elim (fun h1 => subset_closure ⟨h1, hx.2⟩) fun h1 => H.mem_closure_level h1 hx.2
  have hT : IsConnected (B ∪ R) := by
    obtain ⟨x₀, hx₀⟩ := hBc.nonempty
    refine ⟨⟨x₀, .inl hx₀⟩, isPreconnected_of_forall x₀ fun y hy => ?_⟩
    rcases hy with hy | hy
    · exact ⟨B, subset_union_left, hx₀, hy, hBc.isPreconnected⟩
    · obtain ⟨z, hz, hz1⟩ := hedge y hy.1 hy.2
      exact ⟨B ∪ connectedComponentIn R y,
        union_subset_union_right _ (connectedComponentIn_subset _ _), .inl hx₀,
        .inr (mem_connectedComponentIn hy), hBc.isPreconnected.union'
          ⟨z, ⟨(connectedComponentIn_subset _ _ hz).1.le, hz1⟩, hz⟩
          isPreconnected_connectedComponentIn⟩
  -- the angle at the start
  have hslit : ∀ x ∈ B ∪ R, -E x ∈ slitPlane := fun x hx => .inl (by
    rcases hx with hx | hx
    · simp [hx.2]
    · have := H.re_neg x hx.1.ge
      rw [neg_re]
      linarith)
  have hexp : ∀ x, E x = -exp (arg (-E x) * I) := fun x => by
    have h1 := norm_mul_exp_arg_mul_I (-E x)
    rw [norm_neg, H.norm_eq_one, ofReal_one, one_mul] at h1
    rw [h1, neg_neg]
  have harg : ∀ x ∈ B ∪ R, 0 ≤ arg (-E x) ∧ arg (-E x) < Real.pi := fun x hx => by
    refine ⟨arg_nonneg_iff.2 ?_, (arg_le_pi _).lt_of_ne (slitPlane_arg_ne_pi (hslit x hx))⟩
    rcases hx with hx | hx
    · simp [hx.2]
    · rw [neg_im]
      linarith [hx.2]
  -- the lines end at the fibre
  suffices hf : (fun x => Θ (Real.pi - arg (-E x)) x) '' (B ∪ R) = {x | E x = 1} from
    hf ▸ hT.image _ (L.continuous.comp_continuousOn ((continuousOn_const.sub fun x hx =>
      (ContinuousAt.comp (f := fun x => -E x) (continuousAt_arg (hslit x hx))
        hEc.neg.continuousAt).continuousWithinAt).prodMk continuousOn_id))
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := harg x hx
    refine (L.forward x (hx.elim (fun hx => hx.1) fun hx => hx.1.le) _ _ h1 (sub_pos.2 h2)
      (by linarith [Real.pi_pos]) (hexp x)).2.trans ?_
    rw [add_sub_cancel, exp_pi_mul_I, neg_neg]
  · have hy0 : h y < 0 := by
      by_contra! h1
      have := H.re_neg y h1
      rw [show E y = 1 from hy, one_re] at this
      linarith
    -- go down until the edge or the level is met
    obtain ⟨s, hs, hs0, hs1⟩ : ∃ s ∈ Icc 0 Real.pi, (∀ r ∈ Icc 0 s, h (Θ (-r) y) ≤ 0) ∧
        (s = Real.pi ∨ h (Θ (-s) y) = 0) := by
      have hc : Continuous fun r => h (Θ (-r) y) :=
        hhc.comp (L.continuous.comp (continuous_neg.prodMk continuous_const))
      by_cases hS : (Icc 0 Real.pi ∩ {r | 0 ≤ h (Θ (-r) y)}).Nonempty
      · obtain ⟨s, ⟨h1, h2⟩, h3⟩ :=
          (isCompact_Icc.inter_right (isClosed_le continuous_const hc)).exists_isLeast hS
        have h4 : ∀ r ∈ Ico 0 s, h (Θ (-r) y) ≤ 0 := fun r hr => by
          by_contra! h4
          exact hr.2.not_ge (h3 ⟨⟨hr.1, (hr.2.trans_le h1.2).le⟩, h4.le⟩)
        have h5 : 0 < s := h1.1.lt_of_ne fun h5 => by
          rw [mem_ofPred_eq, ← h5, neg_zero, L.zero] at h2
          exact hy0.not_ge h2
        have h6 : ∀ r ∈ Icc 0 s, h (Θ (-r) y) ≤ 0 := fun r hr =>
          closure_minimal h4 (isClosed_le hc continuous_const) (closure_Ico h5.ne ▸ hr)
        exact ⟨s, h1, h6, .inr ((h6 s ⟨h1.1, le_rfl⟩).antisymm h2)⟩
      · exact ⟨Real.pi, right_mem_Icc.2 Real.pi_pos.le, fun r hr => by
          by_contra! h1
          exact hS ⟨r, hr, h1.le⟩, .inl rfl⟩
    have h1 : E (Θ (-s) y) = -exp ((Real.pi - s : ℝ) * I) := by
      have h2 := L.turn (Θ (-s) y) s hs.1 fun r hr => by
        rw [← L.add, show r + -s = -(s - r) by ring]
        exact hs0 _ ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [← L.add, add_neg_cancel, L.zero, show E y = 1 from hy] at h2
      rw [ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, neg_div, neg_neg, one_div]
      exact eq_inv_of_mul_eq_one_right h2.symm
    refine ⟨Θ (-s) y, ?_, ?_⟩
    · rcases hs1 with h3 | h3
      · exact .inl ⟨hs0 s ⟨hs.1, le_rfl⟩, by rw [h1, h3]; simp⟩
      · refine .inr ⟨h3, ?_⟩
        rw [h1, neg_im, exp_ofReal_mul_I_im, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hs.2]) (by linarith [hs.1])
    · show Θ (Real.pi - arg (-E (Θ (-s) y))) (Θ (-s) y) = y
      rw [h1, neg_neg, arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith [hs.2, Real.pi_pos],
        by linarith [hs.1]⟩, ← L.add, show Real.pi - (Real.pi - s) + -s = 0 by ring, L.zero]

end FurtherProofs.PropertyP
