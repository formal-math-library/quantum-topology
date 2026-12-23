/-
Paths of framings which are turned by quaternions, on one side of a Heegaard surface.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.LooseFanSide
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedZeros

/-!
# Framings turned along a path of quaternions

A framing with a fan up to homotopy on one side of a Heegaard surface is turned by quaternions which
depend on the point and on a parameter. The turned framings keep their form at the zeros of the
combing, if nothing is turned near these zeros and the turned first vector is nowhere else normal to
the surface. And a framing which is turned about its first vector on this side has the same fan.

## Main results

* `FurtherProofs.KuperbergFramed.isSideHomotopic_rotor`: the path of framings.
* `FurtherProofs.KuperbergFramed.HasLooseFan.of_axis`: turns about the first vector.
-/

open Set Filter Module Kuperberg Manifold Manifold3.KKT
open IsPresentedFraming (IsFan)
open scoped Manifold ContDiff Topology Quaternion Real

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {σ δ : ℝ} {g : ℕ} {p : M}
  {γ : Fin g → Circle → M} {χ : VecThree → M}

/-- After a turn the first vector of the frame is normal to the surface and points to the side `σ`
only if it is turned to the normal of this side. -/
theorem rotor_eq_smul_unitNormal {q : ℍ[ℝ]} (hσ : σ = 1 ∨ σ = -1) (hq : Quaternion.normSq q = 1)
    (hG : ∀ v, G p v = F p (rotor q v)) (hz : IsCombingZero G h p)
    (hpos : 0 < σ * frameGradient G h p 0) :
    rotor q (EuclideanSpace.single 0 1) = σ • unitNormal F h p := by
  have h1 : gradVec G h p = frameGradient G h p 0 • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i
    · simp [gradVec_apply]
    · simp [gradVec_apply, hz.1]
    · simp [gradVec_apply, hz.2]
  have h2 := congrArg (rotor q) (gradVec_of_rotor hq hG (h := h))
  rw [← rotor_mul_apply, Quaternion.self_mul_star, hq, Quaternion.coe_one, rotor_one, h1,
    map_smul] at h2
  have h3 : gradVec F h p = frameGradient G h p 0 • rotor q (EuclideanSpace.single 0 1) := h2.symm
  have h4 : ‖rotor q (EuclideanSpace.single 0 1)‖ = 1 := by
    rw [norm_rotor hq]
    simp
  have h5 : |frameGradient G h p 0| = σ * frameGradient G h p 0 := by
    rw [← abs_of_pos hpos, abs_mul]
    rcases hσ with rfl | rfl <;> simp
  have h6 : σ * ((σ * frameGradient G h p 0)⁻¹ * frameGradient G h p 0) = 1 := by
    rw [mul_left_comm, inv_mul_cancel₀ hpos.ne']
  rw [unitNormal, h3, norm_smul, h4, mul_one, Real.norm_eq_abs, h5, smul_smul, smul_smul,
    mul_assoc, h6, one_smul]

/-- A turn with a phase does not take the first coordinate vector to the opposite direction. -/
theorem rotor_ne_of_phase_ne_zero {q : ℍ[ℝ]} {m : VecThree} (hq : Quaternion.normSq q = 1)
    (hm : ‖m‖ = 1) (h : phase q (-m) ≠ 0) : rotor q (EuclideanSpace.single 0 1) ≠ m := fun h1 => by
  have h2 := TranslationFilling.norm_sq_three m
  have h3 := normSq_phase (m := -m) (by simpa [hm] using h2.symm) q
  rw [h1, hq, inner_neg_left, real_inner_self_eq_norm_sq, hm] at h3
  exact h (Complex.normSq_eq_zero.1 (by rw [h3]; ring))

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **A path of turned framings** keeps its form at the zeros of the combing on one side, if nothing
is turned near these zeros and the turned first vector is nowhere else normal to the surface. -/
theorem isSideHomotopic_rotor {Q : unitInterval × M → ℍ[ℝ]} {K : Set M} (hF : IsFraming o F)
    (hδ : 0 < δ) (hp : IsSidePinned h σ γ χ δ F) (hσ : σ = 1 ∨ σ = -1) (hγ : ∀ j, Continuous (γ j))
    (hQ : Continuous Q) (hQ1 : ∀ z, Quaternion.normSq (Q z) = 1) (hK : IsClosed K)
    (hQK : ∀ t, ∀ p ∉ K, Q (t, p) = 1) (hz : ∀ p ∈ sideZeros γ χ σ, p ∉ K)
    (hne : ∀ t, ∀ p ∈ K, h p = 0 →
      rotor (Q (t, p)) (EuclideanSpace.single 0 1) ≠ σ • unitNormal F h p) :
    IsSideHomotopic o h σ γ χ (frameMul F fun p => rotor (Q (0, p)))
      (frameMul F fun p => rotor (Q (1, p))) := by
  have hk : Continuous fun q : unitInterval × M => rotor (Q (q.1, q.2)) := continuous_rotor.comp hQ
  have hdet : ∀ (t : unitInterval) p, 0 < (rotor (Q (t, p))).det := fun t p => by
    rw [det_rotor, hQ1, one_pow]
    exact one_pos
  let L : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    frameMul F fun p => rotor (Q (t, p))
  have hLf : ∀ t, IsFraming o (L t) := fun t => by
    have h1 := hk.comp (Continuous.prodMk_right t)
    exact isFraming_frameMul hF h1 (hdet t)
  have hout : ∀ p ∉ K, ∀ t, L t p = F p := fun p hp t =>
    frameMul_eq_self (by rw [hQK t p hp, rotor_one])
  have hmem : ∀ t p, h p = 0 → IsCombingZero (L t) h p → 0 < σ * frameGradient (L t) h p 0 →
      p ∈ sideZeros γ χ σ := fun t p hp0 hpz hpos => by
    by_cases hps : p ∈ K
    · exact absurd (rotor_eq_smul_unitNormal hσ (hQ1 _) (frameMul_apply F _
        (bijective_of_det_pos (hdet t _))) hpz hpos) (hne t p hps hp0)
    · have h2 := hout p hps t
      simp only [IsCombingZero, frameGradient, h2] at hpz hpos
      exact hp.mem p hp0 hpz hpos
  obtain ⟨δ', hδ', hnear⟩ := exists_pos_forall_mem_of_sideZeros hK.isOpen_compl hz hγ
  exact ⟨min δ δ', lt_min hδ hδ', L, continuous_frameMul_family (T := unitInterval)
    (k := fun t p => rotor (Q (t, p))) hF hk hdet, rfl, rfl, fun t => ⟨hLf t,
      hp.congr hδ' (fun j τ hτ => ⟨rfl, hout _ (hnear j τ hτ) t⟩) (fun v hv => hout _ (hz _ (.inr
        (mem_image_of_mem _ hv))) t) (hmem t)⟩⟩

/-- **A framing turned about its first vector** on one side has a fan up to homotopy on this side,
if nothing is turned near the points where the fan starts and at the base points. -/
theorem HasLooseFan.of_axis {q : M → ℍ[ℝ]} (hF : HasLooseFan o h σ γ χ F) (hσ : σ = 1 ∨ σ = -1)
    (hγ : ∀ j, Continuous (γ j)) (hq : Continuous q) (hq1 : ∀ p, Quaternion.normSq (q p) = 1)
    (haxis : ∀ p, 0 ≤ σ * h p →
      rotor (q p) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1)
    {K : Set M} (hK : IsClosed K) (hqK : ∀ p ∉ K, q p = 1) (hz : ∀ p ∈ sideZeros γ χ σ, p ∉ K) :
    HasLooseFan o h σ γ χ (frameMul F fun p => rotor (q p)) := by
  obtain ⟨G, Θ, ⟨δ, hδ, L, hL, rfl, rfl, hp⟩, hΘ⟩ := hF
  have hrot : Continuous fun p => rotor (q p) := continuous_rotor.comp hq
  have hdet : ∀ p, 0 < (rotor (q p)).det := fun p => by
    rw [det_rotor, hq1, one_pow]
    exact one_pos
  have happ : ∀ t p v, frameMul (L t) (fun p => rotor (q p)) p v = L t p (rotor (q p) v) :=
    fun t p => frameMul_apply _ _ (bijective_of_det_pos (hdet p))
  have hout : ∀ p ∉ K, ∀ t, frameMul (L t) (fun p => rotor (q p)) p = L t p := fun p hp t =>
    frameMul_eq_self (by rw [hqK p hp, rotor_one])
  obtain ⟨δ', hδ', hnear⟩ := exists_pos_forall_mem_of_sideZeros hK.isOpen_compl hz hγ
  refine ⟨frameMul (L 1) fun p => rotor (q p), Θ, ⟨min δ δ', lt_min hδ hδ', fun t =>
    frameMul (L t) fun p => rotor (q p), ?_, rfl, rfl, fun t => ⟨isFraming_frameMul (hp t).1 hrot
      hdet, (hp t).2.congr hδ' (fun j τ hτ => ⟨rfl, hout _ (hnear j τ hτ) t⟩) (fun v hv =>
        hout _ (hz _ (.inr (mem_image_of_mem _ hv))) t) fun p hp0 hpz hpos => ?_⟩⟩, ?_⟩
  · simp only [happ]
    exact hL.comp (f := fun z : (unitInterval × M) × VecThree => (z.1, rotor (q z.1.2) z.2))
      (continuous_fst.prodMk ((hrot.comp (continuous_snd.comp continuous_fst)).clm_apply
        continuous_snd))
  · have h1 := rotor_eq_smul_unitNormal hσ (hq1 p) (happ t p) hpz hpos
    rw [haxis p (by rw [hp0, mul_zero])] at h1
    have h2 : unitNormal (L t) h p 0 = σ := by
      have h3 := congrArg (σ * · 0) h1
      rcases hσ with rfl | rfl
      · simpa using h3.symm
      · simpa using h3.symm
    exact (hp t).2.mem p hp0 ((unitNormal_eq_iff hσ).1 h2).1 ((unitNormal_eq_iff hσ).1 h2).2
  · refine isFan_of_rotor hΘ (by rcases hσ with rfl | rfl <;> norm_num) hq hq1 (happ 1)
      fun p hpH => ?_
    by_cases h1 : p ∈ K
    · exact .inr ⟨fun j hj => hz p (.inl ⟨j, hj.symm⟩) h1, .inl (haxis p hpH)⟩
    · exact .inl ((hK.isOpen_compl.eventually_mem h1).mono hqK)

end FurtherProofs.KuperbergFramed

end
