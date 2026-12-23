/-
The curves in the neck of a glued diagram and the jumps across them.
-/
import Canon.Lemmas.FloerTheory.BorderedPairing.GluedDomain

/-!
# Jumps in the neck

A connected piece of a lower circle that reaches both diagrams crosses the open neck on one of its
curves.  A function on the regions has one value near a point of the curve of the end `q` exactly
when the sectors on the two sides of `q` carry equal values.

## Main results

* `FloerTheory.BorderedPairing.exists_neckPoint_mem`: crossing the neck.
* `FloerTheory.BorderedPairing.eventually_neckPoint_iff`: the jump in the neck.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
  BoundaryCoordinates

noncomputable section

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- A point of the curve of an end in the neck is on the glued arc of its pair. -/
theorem neckPoint_mem_gluedArc (q : Fin (4 * k)) {r : ℝ} (hr : r ∈ Icc (1 / 8 : ℝ) (1 / 2)) :
    neckPoint H₁ H₂ q r ∈ gluedArc H₁ H₂ (W.reverse.matching q) :=
  Or.inr ⟨q, rfl, r, hr, rfl⟩

/-- It is on the lower circles. -/
theorem neckPoint_mem_lower (q : Fin (4 * k)) {r : ℝ} (hr : r ∈ Icc (1 / 8 : ℝ) (1 / 2)) :
    neckPoint H₁ H₂ q r ∈ circleSet (lowerCircle H₁ H₂) :=
  mem_iUnion.2 ⟨.inr (W.reverse.matching q),
    (range_gluedArcCircle H₁ H₂ _).symm ▸ neckPoint_mem_gluedArc H₁ H₂ q hr⟩

/-- **Crossing the neck**: a connected set in the lower circles that reaches both diagrams holds a
point of a curve in the open neck. -/
theorem exists_neckPoint_mem {T : Set (GluedSurface H₁ H₂)} (hT : IsPreconnected T)
    (hsub : T ⊆ circleSet (lowerCircle H₁ H₂)) {x : H₁.Surface}
    (hx : x ∉ H₁.endChart.symm '' ball 0 (1 / 2)) (hxT : left H₁ H₂ x ∈ T) {y : H₂.Surface}
    (hy : y ∉ H₂.endChart.symm '' ball 0 (1 / 2)) (hyT : right H₁ H₂ y ∈ T) :
    ∃ q, ∃ r ∈ Ioo (1 / 8 : ℝ) (1 / 2), neckPoint H₁ H₂ q r ∈ T := by
  by_contra hno
  have hopen : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z),
      IsClosed (H.endChart.symm '' ball (0 : ℂ) (1 / 2))ᶜ := fun H =>
    (H.endChart.symm.isOpen_image_of_subset_source isOpen_ball (by
      rw [H.endChart.symm_source, H.endChart_spec.2.2.1]
      exact ball_subset_ball (by norm_num))).isClosed_compl
  have h₁ : IsClosed (left H₁ H₂ '' (H₁.endChart.symm '' ball 0 (1 / 2))ᶜ) :=
    ((hopen H₁).isCompact.image_of_continuousOn
      ((left H₁ H₂).continuousOn.mono fun _ => mem_piece H₁ H₂)).isClosed
  have h₂ : IsClosed (right H₁ H₂ '' (H₂.endChart.symm '' ball 0 (1 / 2))ᶜ) :=
    ((hopen H₂).isCompact.image_of_continuousOn
      ((right H₁ H₂).continuousOn.mono fun _ => mem_piece' H₁ H₂)).isClosed
  have hcov : T ⊆ left H₁ H₂ '' (H₁.endChart.symm '' ball 0 (1 / 2))ᶜ ∪
      right H₁ H₂ '' (H₂.endChart.symm '' ball 0 (1 / 2))ᶜ := fun p hp => by
    rcases exists_outer_or_neck H₁ H₂ p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, hθ, rfl⟩
    · exact .inl ⟨x, hx, rfl⟩
    · exact .inr ⟨y, hy, rfl⟩
    · by_cases h : ∀ q, θ ≠ neckAngle H₁ H₂ q r
      · exact absurd (hsub hp) (neckAt_notMem_lower H₁ H₂ (Ioo_subset_Ioc_self hr) hθ h)
      · push Not at h
        obtain ⟨q, rfl⟩ := h
        exact absurd ⟨q, r, hr, hp⟩ hno
  obtain ⟨_, -, ⟨x', hx', rfl⟩, y', hy', he⟩ := isPreconnected_closed_iff.1 hT _ _ h₁ h₂ hcov
    ⟨_, hxT, x, hx, rfl⟩ ⟨_, hyT, y, hy, rfl⟩
  exact left_ne_right_of_notMem H₁ H₂ hx' hy' he.symm

variable {f : GluedSurface H₁ H₂ → ℤ}
  (hf : ∀ p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂),
    ∀ p' ∈ connectedComponentIn
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ p, f p' = f p)
include hf

/-- **The jump in the neck**: one value near a point of the curve of the end `q` means one value
in the sectors on its two sides. -/
theorem eventually_neckPoint_iff (q : Fin (4 * k)) {r : ℝ} (hr : r ∈ Ioo (1 / 8 : ℝ) (1 / 2)) :
    (∃ v, ∀ᶠ p in 𝓝 (neckPoint H₁ H₂ q r),
        p ∈ (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ → f p = v) ↔
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.castSucc) =
        pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.succ) := by
  have hr' : r ∈ Ioo (1 / 16 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  set a : Fin (4 * k) → ℝ → ℝ := neckAngle H₁ H₂
  have hanti := neckAngle_strictAnti H₁ H₂ r
  -- the sectors of the angles near that of `q`
  have hsec : ∀ᶠ w : ℝ × ℝ in 𝓝 (r, a q r), w.1 ∈ Ioo (1 / 8 : ℝ) (1 / 2) ∧
      (a q w.1 < w.2 → InSector (a · w.1) q.castSucc w.2) ∧
      (w.2 < a q w.1 → InSector (a · w.1) q.succ w.2) := by
    have hc : ∀ p, Continuous fun w : ℝ × ℝ => a p w.1 := fun p =>
      (contDiff_neckAngle H₁ H₂ p).continuous.comp continuous_fst
    have hord : ∀ᶠ w : ℝ × ℝ in 𝓝 (r, a q r), ∀ p : Fin (4 * k),
        (p < q → w.2 < a p w.1) ∧ (q < p → a p w.1 < w.2) := by
      refine eventually_all.2 fun p => ?_
      rcases lt_trichotomy p q with h | rfl | h
      · filter_upwards [continuous_snd.continuousAt.eventually_lt (hc p).continuousAt (hanti h)]
          with w hw
        exact ⟨fun _ => hw, fun h' => absurd h' h.asymm⟩
      · exact Eventually.of_forall fun w => ⟨fun h => absurd h (lt_irrefl _),
          fun h => absurd h (lt_irrefl _)⟩
      · filter_upwards [(hc p).continuousAt.eventually_lt continuous_snd.continuousAt (hanti h)]
          with w hw
        exact ⟨fun h' => absurd h' h.asymm, fun _ => hw⟩
    filter_upwards [hord, continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hr),
      continuous_snd.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (neckAngle_mem H₁ H₂ q r))] with w hw h1 h2
    refine ⟨h1, fun hlt => ⟨Ioo_subset_Icc_self h2, fun p => ⟨fun h => (hw p).1 h, fun h => ?_⟩⟩,
      fun hlt => ⟨Ioo_subset_Icc_self h2, fun p => ⟨fun h => ?_, fun h => (hw p).2 h⟩⟩⟩
    · rcases (show q ≤ p from h).eq_or_lt with rfl | h'
      exacts [hlt, (hw p).2 h']
    · rcases (show p ≤ q by rw [Fin.val_succ] at h; exact Nat.lt_succ_iff.1 h).eq_or_lt with
        rfl | h'
      exacts [hlt, (hw p).1 h']
  constructor
  · rintro ⟨v, hv⟩
    have htend : Tendsto (fun θ => neckAt H₁ H₂ r θ) (𝓝 (a q r))
        (𝓝 (neckPoint H₁ H₂ q r)) := by
      refine ((left H₁ H₂).continuousAt (neckAt_mem H₁ H₂ hr')).tendsto.comp ?_
      refine (H₁.endChart.continuousAt_symm (mem_endChart_target H₁ ?_)).tendsto.comp
        (Continuous.tendsto' (by fun_prop) _ _ rfl)
      rw [norm_neckAt (by linarith [hr.1])]
      exact hr'.2
    have hev := (htend.eventually hv).and
      ((Continuous.prodMk_right r).continuousAt.eventually hsec)
    obtain ⟨θ, ⟨h1, h2⟩, hθ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := a q r) (s := Ioi (a q r)))).exists
    obtain ⟨φ, ⟨h3, h4⟩, hφ⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := a q r) (s := Iio (a q r)))).exists
    rw [← apply_neck H₁ H₂ hf hr' (h2.2.1 hθ), ← apply_neck H₁ H₂ hf hr' (h4.2.2 hφ),
      h1 (neckAt_notMem H₁ H₂ hr' (h2.2.1 hθ)), h3 (neckAt_notMem H₁ H₂ hr' (h4.2.2 hφ))]
  · intro heq
    refine ⟨pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint q.succ),
      Filter.Eventually.filter_mono (nhds_neckAt_le H₁ H₂ hr') (eventually_map.2 ?_)⟩
    have hcont : Continuous fun w : ℂ => (Real.exp w.re, w.im) := by fun_prop
    have hto : Tendsto (fun w : ℂ => (Real.exp w.re, w.im)) (𝓝 ⟨Real.log r, a q r⟩)
        (𝓝 (r, a q r)) :=
      hcont.tendsto' _ _ (Prod.ext (Real.exp_log (by linarith [hr.1])) rfl)
    filter_upwards [hto.eventually hsec] with w hw
    intro hoff
    have hw' : Real.exp w.re ∈ Ioo (1 / 16 : ℝ) 1 :=
      ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    rcases lt_trichotomy w.im (a q (Real.exp w.re)) with h | h | h
    · rw [apply_neck H₁ H₂ hf hw' (hw.2.2 h)]
    · refine absurd (.inl ?_) hoff
      rw [h]
      exact neckPoint_mem_lower H₁ H₂ q (Ioo_subset_Icc_self hw.1)
    · rw [apply_neck H₁ H₂ hf hw' (hw.2.1 h), heq]

end FloerTheory.BorderedPairing
