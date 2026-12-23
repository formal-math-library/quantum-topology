/-
The first vector of a framing is turned out of a handlebody.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.DirectionLift
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TurnPath

/-!
# Framings whose first vector points outwards

Where the first vector of a framing is normal to a Heegaard surface and points into one of the
handlebodies is prescribed: at the base points of the circles and in the ball in which the fan
starts. Off a neighbourhood of these points it can be turned to the normal which points outwards, on
the shortest way, by a homotopy of framings of the same form.

## Main results

* `FurtherProofs.KuperbergFramed.exists_outward`: the framing with this first vector.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT
open scoped Manifold ContDiff Topology Quaternion

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {h : M → ℝ} {σ δ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ : VecThree → M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {O K : Set M}

/-- **The first vector of a framing is turned out of the handlebody** along the surface, away from
the zeros which belong to this handlebody. Nothing changes on a closed set where it points outwards
already. -/
theorem exists_outward (hσ : σ = 1 ∨ σ = -1) (hF : IsFraming o F) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ F) (hγ : ∀ j, Continuous (γ j))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : Continuous χ) (hO : IsOpen O) (hZO : sideZeros γ χ σ ⊆ O) (hK : IsClosed K)
    (hKout : ∀ p ∈ K, h p = 0 → σ * frameGradient F h p 0 < 0) :
    ∃ F₁, IsSideHomotopic o h σ γ χ F F₁ ∧ (∀ p ∈ K, F₁ p = F p) ∧
      (∀ᶠ p in 𝓝ˢ (sideZeros γ χ σ), F₁ p = F p) ∧
      ∀ p ∉ O, h p = 0 → σ * frameGradient F₁ h p 0 < 0 := by
  have hσ1 : ‖σ‖ = 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  let e : VecThree := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hgc : Continuous fun p => gradVec F h p := continuous_gradVec hF hh
  have hg0 : ∀ p, h p = 0 → gradVec F h p ≠ 0 := fun p h0 h1 => hreg p h0 <|
    ContinuousLinearMap.ext fun v => (mfderiv_eq_sum_frameGradient F h p v).trans <|
      Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right ((F p).symm v i) (congrArg (· i) h1)
  have hZ : IsClosed (sideZeros γ χ σ) :=
    ((finite_range _).isCompact.union ((isCompact_closedBall _ _).image hχ)).isClosed
  -- where the first vector is neither normal to the surface on the given side nor to be kept
  let V : Set M := {p | ‖gradVec F h p‖ • e ≠ σ • gradVec F h p} ∩ (sideZeros γ χ σ ∪ K)ᶜ
  have hV : IsOpen V := (isOpen_ne_fun (hgc.norm.smul continuous_const) (hgc.const_smul σ)).inter
    (hZ.union hK).isOpen_compl
  have hVne : ∀ p ∈ V, ∀ c d : ℝ, 0 ≤ c → 0 ≤ d → c • e = d • σ • gradVec F h p → d = 0 :=
    fun p hpV c d hc hd h1 => by
      by_contra hd0
      have h2 := congrArg norm h1
      rw [norm_smul, norm_smul, norm_smul, hσ1, he, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd,
        one_mul, mul_one] at h2
      rw [h2, mul_smul] at h1
      exact hpV.1 (smul_right_injective _ hd0 h1)
  -- where it is to be turned
  let A : Set M := {p | h p = 0} ∩ (Oᶜ ∩ {p | 0 ≤ σ * gradVec F h p 0})
  have hA : IsClosed A := (isClosed_eq hh.continuous continuous_const).inter
    (hO.isClosed_compl.inter (isClosed_le continuous_const
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp hgc))))
  have hAV : A ⊆ V := by
    rintro p ⟨h0, hpO, hp0⟩
    refine ⟨fun h1 => ?_, ?_⟩
    · have h2 : ∀ i, ‖gradVec F h p‖ * e i = σ * gradVec F h p i := fun i => congrArg (· i) h1
      have h3 : ∀ i ≠ 0, frameGradient F h p i = 0 := fun i hi => by
        have h4 := h2 i
        rw [show e i = 0 by simp [e, hi], mul_zero] at h4
        exact (mul_eq_zero.1 h4.symm).resolve_left fun h5 => by simp [h5] at hσ2
      refine hpO (hZO (hp.mem p h0 ⟨h3 1 (by decide), h3 2 (by decide)⟩ ?_))
      have h4 := h2 0
      rw [show e 0 = 1 by simp [e], mul_one] at h4
      exact (norm_pos_iff.2 (hg0 p h0)).trans_eq h4
    · rintro (h1 | h1)
      exacts [hpO (hZO h1), (hKout p h1 h0).not_ge hp0]
  obtain ⟨a, haV, ha1, ha⟩ := exists_tsupport_one_of_isOpen_isClosed hV
    isClosed_closure.isCompact hA hAV
  let u : unitInterval × M → VecThree := fun z =>
    (1 - z.1 * a z.2) • e - (z.1 * a z.2) • σ • gradVec F h z.2
  have hu : Continuous u := by
    have h1 : Continuous fun z : unitInterval × M => (z.1 : ℝ) * a z.2 :=
      (continuous_subtype_val.comp continuous_fst).mul (a.continuous.comp continuous_snd)
    exact ((continuous_const.sub h1).smul continuous_const).sub
      (h1.smul ((hgc.comp continuous_snd).const_smul σ))
  have hs : ∀ (t : unitInterval) p, (t : ℝ) * a p ∈ Icc (0 : ℝ) 1 := fun t p =>
    ⟨mul_nonneg t.2.1 (ha p).1, mul_le_one₀ t.2.2 (ha p).1 (ha p).2⟩
  have hu0 : ∀ z, u z ≠ 0 := fun ⟨t, p⟩ h1 => by
    have h2 : t * a p = 0 := by
      by_cases hpa : a p = 0
      · rw [hpa, mul_zero]
      · exact hVne p (haV (subset_tsupport _ hpa)) _ _ (sub_nonneg.2 (hs t p).2) (hs t p).1
          (sub_eq_zero.1 h1)
    simp [u, h2, e] at h1
  obtain ⟨Q, hQ, hQ1, hQ0, hQu, hQe⟩ := exists_quaternion_path hu hu0
  have hu1 : ∀ p, u (0, p) = e := fun p => by simp [u]
  simp only [hu1] at hQu
  have hout : ∀ p ∉ tsupport a, ∀ t, Q (t, p) = 1 := fun p hp => hQe p fun t => by
    simp [u, image_eq_zero_of_notMem_tsupport hp]
  have hpath := isSideHomotopic_rotor hF hδ hp hσ hγ hQ hQ1 (isClosed_tsupport a)
    (fun t p hp => hout p hp t) (fun p hp hpa => (haV hpa).2 (.inl hp)) fun t p hpa h0 h1 => ?_
  · have hF0 : frameMul F (fun p => rotor (Q (0, p))) = F := funext fun p =>
      frameMul_eq_self (by rw [hQ0, rotor_one])
    have hF1 : ∀ p ∉ tsupport a, frameMul F (fun p => rotor (Q (1, p))) p = F p := fun p hp =>
      frameMul_eq_self (by rw [hout p hp, rotor_one])
    rw [hF0] at hpath
    refine ⟨_, hpath, fun p hp => hF1 p fun hpa => (haV hpa).2 (.inr hp),
      eventually_nhdsSet_iff_exists.2 ⟨_, (isClosed_tsupport a).isOpen_compl, fun p hp hpa =>
        (haV hpa).2 (.inl hp), hF1⟩, fun p hpO h0 => ?_⟩
    obtain ⟨c, hc, hcu⟩ := hQu 1 p
    have h2 := congrArg (inner ℝ e) (gradVec_of_rotor (h := h) (F := F) (hQ1 (1, p))
      (frameMul_apply F (fun p => rotor (Q (1, p))) (bijective_of_det_pos (by
        rw [det_rotor, hQ1, one_pow]
        exact one_pos))))
    rw [← inner_rotor_left (hQ1 _), hcu] at h2
    simp only [u, e, inner_smul_left, inner_sub_left, EuclideanSpace.inner_single_left, map_one,
      one_mul, Icc.coe_one, real_inner_self_eq_norm_sq, conj_trivial] at h2
    have h3 : 0 < ‖gradVec F h p‖ ^ 2 := pow_pos (norm_pos_iff.2 (hg0 p h0)) 2
    rw [← gradVec_apply, h2, show ∀ x y : ℝ, σ * (c * ((1 - a p) * x - a p * (σ * y))) =
      c * ((1 - a p) * (σ * x) - a p * y) from fun x y => by linear_combination -c * a p * y * hσ2]
    refine mul_neg_of_pos_of_neg hc (sub_neg.2 ?_)
    rcases (ha p).2.eq_or_lt with h4 | h4
    · simpa [h4] using h3
    · have h5 : σ * gradVec F h p 0 < 0 := not_le.1 fun h5 => h4.ne (ha1 ⟨h0, hpO, h5⟩)
      exact (mul_neg_of_pos_of_neg (sub_pos.2 h4) h5).trans_le (mul_nonneg (ha p).1 h3.le)
  · obtain ⟨c, hc, hcu⟩ := hQu t p
    have h2 := (haV hpa).1
    have h3 : 0 < ‖gradVec F h p‖ := norm_pos_iff.2 fun h3 => h2 (by simp [h3])
    have h4 : 0 < c * (t * a p) + ‖gradVec F h p‖⁻¹ :=
      add_pos_of_nonneg_of_pos (mul_nonneg hc.le (hs t p).1) (inv_pos.2 h3)
    refine h4.ne' (hVne p (haV hpa) (c * (1 - t * a p)) _
      (mul_nonneg hc.le (sub_nonneg.2 (hs t p).2)) h4.le ?_)
    rw [hcu, unitNormal, smul_comm, smul_sub, sub_eq_iff_eq_add] at h1
    rw [mul_smul, h1, ← mul_smul c, ← add_smul, add_comm]

end FurtherProofs.KuperbergFramed
