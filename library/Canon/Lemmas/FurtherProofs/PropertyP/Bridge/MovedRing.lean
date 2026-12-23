/-
The holes in the ring are moved.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingLift
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.ZeroMotion

/-!
# Moving holes in the ring

The holes in the ring are the zeros of a function on the ball.  If the function is moved so that
zero remains a regular value and the zeros near the boundary do not move, then the covering stays
the same, and so it does if the function is multiplied by a square.

## Main results

* `FurtherProofs.PropertyP.exists_isBallIsotopy`: the isotopy which follows the zeros.
* `FurtherProofs.PropertyP.RingHole.exists_isRingIsomorphism_of_path`,
  `FurtherProofs.PropertyP.RingHole.exists_isRingIsomorphism_of_isSquareTimes`
-/

open scoped Manifold ContDiff
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

theorem continuous_ballHeight : Continuous ballHeight := by
  unfold ballHeight
  fun_prop

theorem isCompact_ballHeight_le (c : ℝ) : IsCompact {v | ballHeight v ≤ c} := by
  refine ((isCompact_closedBall (0 : ℝ) √c).prod
    (isCompact_closedBall (0 : ℂ) √c)).of_isClosed_subset (isClosed_le continuous_ballHeight
      continuous_const) fun v (hv : v.1 ^ 2 + ‖v.2‖ ^ 2 ≤ c) => ?_
  exact ⟨mem_closedBall_zero_iff.2 (Real.abs_le_sqrt (by nlinarith [sq_nonneg ‖v.2‖])),
    mem_closedBall_zero_iff.2 (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg v.1]))⟩

/-- **Moving zeros in the ball.** -/
theorem exists_isBallIsotopy {H : ℝ × (ℝ × ℂ) → ℂ} (hH : ContDiff ℝ ∞ H)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, H (t, v) = 0 →
      Function.Surjective (fderiv ℝ (fun v => H (t, v)) v))
    (hoff : ∀ v, 3 < ballHeight v → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      H (s, v) = 0 → H (t, v) = 0) :
    ∃ f g, IsBallIsotopy f g ∧
      ∀ t v, H (Real.smoothTransition (Real.smoothTransition t), f t v) = 0 ↔ H (0, v) = 0 := by
  let σ := Real.smoothTransition
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσ' : ∀ t, σ t ∈ Ioo (-1 : ℝ) 2 := fun t =>
    ⟨by linarith [(hσ t).1], by linarith [(hσ t).2]⟩
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσs : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℂ) => (σ q.1, q.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  let e : Fin (finrank ℝ (ℝ × ℂ)) → (v : ℝ × ℂ) → TangentSpace 𝓘(ℝ, ℝ × ℂ) v := fun i _ =>
    finBasis ℝ (ℝ × ℂ) i
  have he : IsLocalFrameOn 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) ∞ e univ :=
    ⟨fun _ => (finBasis ℝ (ℝ × ℂ)).linearIndependent, fun _ => (finBasis ℝ (ℝ × ℂ)).span_eq.ge,
      fun i => contMDiffOn_vectorSpace_iff_contDiffOn.2 contDiffOn_const⟩
  obtain ⟨φ, ψ, hφ, hψ, hφ0, hφL, hφψ⟩ := exists_zeroMotion (G := fun q => H (σ q.1, q.2))
    he isOpen_univ (contMDiffOn_time_prod_iff.2 (hH.comp hσs).contDiffOn) (fun t q hq h => by
        rw [mfderiv_eq_fderiv]
        exact hreg _ (hσ t) q h) (isClosed_le continuous_ballHeight continuous_const)
    (K := {v | ballHeight v ≤ 3}) (L := {v | ballHeight v ≤ 7 / 2})
    (fun v (hv : ballHeight v ≤ 3) => interior_maximal (s := {v | ballHeight v ≤ 7 / 2})
      (fun v (hv : ballHeight v < 7 / 2) => hv.le) (isOpen_lt continuous_ballHeight
        continuous_const) (hv.trans_lt (by norm_num)))
    (isCompact_ballHeight_le _) (subset_univ _)
    fun s t v _ hv h => hoff v (not_le.1 hv) _ (hσ s) _ (hσ t) h
  have h2 {φ : ℝ × (ℝ × ℂ) → ℝ × ℂ} (h : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, ℝ × ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞ φ) :
      ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => φ (σ p.1, p.2) :=
    (contDiffOn_univ.1 (contMDiffOn_time_prod_iff.1 (contMDiffOn_univ.2 h))).comp hσs
  refine ⟨fun t v => φ (σ t, v), fun t v => ψ (σ t, v), ⟨h2 hφ, h2 hψ, fun v => ?_, fun t v =>
    (hφψ _ (hσ' t) v).1, fun t v => (hφψ _ (hσ' t) v).2.1, fun t v hv => hφL v (.inl (not_le.2
      (hv.trans_lt' (by norm_num)))) _ (hσ' t)⟩, fun t v => ?_⟩
  · exact (congrArg (fun s => φ (s, v)) hσ0).trans (hφ0 v)
  · exact ((hφψ _ (hσ' t) v).2.2 trivial).2.trans (by simp only [hσ0])

namespace RingHole

/-- A function on the ball gives a function on the ring. -/
def ofBall (h : ℝ × ℂ → ℂ) (hh : ContDiff ℝ ∞ h) : RingHole where
  toFun q := h (ballPoint q)
  contDiffOn := hh.comp_contDiffOn (contDiffOn_ballPoint.mono fun _ hq => hq.1)

variable {F G : RingHole}

/-- **Moving holes in the ring.**  The first hole is moved to the last one in the inner part of the
ring so that zero remains a regular value. -/
theorem exists_isRingIsomorphism_of_path (m : ℕ) {H : ℝ × (ℝ × ℂ) → ℂ} (hH : ContDiff ℝ ∞ H)
    (h0 : ∀ q ∈ ring 3, H (0, ballPoint q) = F q) (h1 : ∀ q ∈ ring 3, H (1, ballPoint q) = G q)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, H (t, v) = 0 →
      Function.Surjective (fderiv ℝ (fun v => H (t, v)) v))
    (hoff : ∀ v, 3 < ballHeight v → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      H (s, v) = 0 → H (t, v) = 0) :
    ∃ α : F.piece m → G.piece m, IsRingIsomorphism (F.base m) (G.base m) α := by
  obtain ⟨f, g, hfg, hf⟩ := exists_isBallIsotopy hH hreg hoff
  have h2 {q : ℂ × ℂ} (hq : q ∈ ring 3) : G (ringLift (f 1) q) =
      H (Real.smoothTransition (Real.smoothTransition 1), f 1 (ballPoint q)) := by
    rw [← h1 _ (hfg.mem_ring 1 hq), ballPoint_ringLift _ hq.1, Real.smoothTransition.one,
      Real.smoothTransition.one]
  have h3 : ContinuousOn (fun p : ℝ × (ℂ × ℂ) =>
      H (Real.smoothTransition (Real.smoothTransition p.1), f p.1 (ballPoint p.2)))
        (Icc 0 1 ×ˢ F.part) :=
    hH.continuous.comp_continuousOn (ContinuousOn.prodMk
      ((Real.smoothTransition.continuous.comp Real.smoothTransition.continuous).comp_continuousOn
        continuousOn_fst) (hfg.contDiff.continuous.comp_continuousOn (continuousOn_fst.prodMk
          (contDiffOn_ballPoint.continuousOn.comp continuousOn_snd fun p hp => hp.2.1.1))))
  obtain ⟨r, hr, h4⟩ := IsSquareTimes.of_homotopy h3 fun t _ q hq h => hq.2 (by
    rw [← h0 q hq.1]
    exact (hf t _).1 h)
  refine (hfg.exists_isRingIsomorphism m (F := F) (G := G) ⟨r, hr, fun q hq => ⟨(h4 q hq).1,
    (h2 hq.1).trans ((h4 q hq).2.trans ?_)⟩⟩ fun q hq hF => by rw [h2 hq, hf, h0 q hq, hF]).imp
      fun _ h => h.1
  simp only [Real.smoothTransition.zero, hfg.apply_zero, h0 q hq.1]

/-- **Square factors** do not change the covering. -/
theorem exists_isRingIsomorphism_of_isSquareTimes (m : ℕ) (h : IsSquareTimes F.part F G)
    (h0 : ∀ q ∈ ring 3, F q = 0 → G q = 0) :
    ∃ α : F.piece m → G.piece m, IsRingIsomorphism (F.base m) (G.base m) α := by
  have h1 : IsBallIsotopy (fun _ v => v) fun _ v => v := ⟨contDiff_snd, contDiff_snd, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  have h2 (q : ℂ × ℂ) : ringLift (fun v => v) q = q := ringLift_of_eq rfl
  exact (h1.exists_isRingIsomorphism m (F := F) (G := G) (by simpa only [h2]) (by
    simpa only [h2])).imp fun _ h => h.1

end RingHole

end FurtherProofs.PropertyP
