/-
A chord crosses the middle of its twist box.
-/
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Box
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.State

/-!
# The middle of a twist box

A chord that runs along the real axis of a twist box from one point of the binding to the other one
passes through the middle of the box with non-zero speed.

## Main results

* `ContactClass.HalfTwist.IsTwistBox.neg`: a twist box turned by a half turn.
* `ContactClass.IsChord.exists_crossing`: the passage through the middle.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {B : Set M} {π : M → ℂ} {φ : M → ℝ}
  {Γ : Set M} {c : ℝ → M} {τ : ℝ} {s : M → ℂ} {Φ : ℝ × ℂ → M} {ε : ℝ}

/-- A twist box turned by a half turn is a twist box. -/
theorem HalfTwist.IsTwistBox.neg (h : IsTwistBox o s Φ ε) :
    IsTwistBox o s (fun p => Φ (p.1, -p.2)) ε := by
  let N : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  have hN : ∀ p ∈ box ε, N p ∈ box ε := fun p hp => ⟨hp.1, by simpa [N] using hp.2⟩
  have hdet : ∀ p, 0 < (fderiv ℝ N p).det := fun p => by
    rw [N.fderiv]
    show 0 < LinearMap.det ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (-LinearMap.id : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, ← neg_one_smul ℝ, LinearMap.det_smul,
      LinearMap.det_id, Complex.finrank_real_complex]
    norm_num
  refine ⟨h.pos, fun p hp => ?_, fun p hp q hq hpq => N.injective (h.injOn (hN p hp) (hN q hq) hpq),
    fun p hp => ?_, fun p hp => ?_⟩
  · exact (N.toDiffeomorph.isLocalDiffeomorph p).comp (𝓡 3) M (h.isLocalDiffeomorphAt _ (hN p hp))
  · exact (h.preservesAt _ (hN p hp)).comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
      (hdet p)) ((h.isLocalDiffeomorphAt _ (hN p hp)).mdifferentiableAt (by simp))
      N.differentiableAt.mdifferentiableAt
  · exact (h.apply_eq _ (hN p hp)).trans (by simp [N])

/-- **A chord crosses the middle of its twist box.** -/
theorem IsChord.exists_crossing (h : IsChord B π φ Γ c τ) (hΦ : IsTwistBox o s Φ ε)
    (hs : ∀ x ∈ B, s x = 0)
    (hcΦ : c '' Icc 0 1 ⊆ (fun x : ℝ => Φ (0, (x : ℂ))) '' Icc (-1) 1) :
    ∃ (X : ℝ → ℝ) (u₀ : ℝ), u₀ ∈ Ioo (0 : ℝ) 1 ∧ (∀ᶠ u in 𝓝 u₀, ContDiffAt ℝ ∞ X u) ∧ X u₀ = 0 ∧
      deriv X u₀ ≠ 0 ∧ ∀ᶠ u in 𝓝 u₀, c u = Φ (0, (X u : ℂ)) := by
  obtain ⟨η, hη, hc, -, -⟩ := h.exists_nhds
  have hbox : ∀ x ∈ Icc (-1 : ℝ) 1, ((0 : ℝ), (x : ℂ)) ∈ box ε := fun x hx =>
    ⟨⟨by linarith [hΦ.pos], hΦ.pos⟩, mem_ball_zero_iff.2 (by
      rw [Complex.norm_real]
      exact (abs_le.2 hx).trans_lt (by norm_num))⟩
  let X : ℝ → ℝ := fun u => (invFunOn Φ (box ε) (c u)).2.re
  have hX : ∀ u ∈ Icc (0 : ℝ) 1, c u = Φ (0, (X u : ℂ)) ∧ X u ∈ Icc (-1 : ℝ) 1 := fun u hu => by
    obtain ⟨x, hx, hxu⟩ := hcΦ ⟨u, hu, rfl⟩
    have h1 : invFunOn Φ (box ε) (c u) = (0, (x : ℂ)) := by
      rw [← hxu]
      exact hΦ.injOn.leftInvOn_invFunOn (hbox x hx)
    have h2 : X u = x := by simp [X, h1]
    exact ⟨by rw [h2]; exact hxu.symm, h2 ▸ hx⟩
  have hXs : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ X u := fun u hu => by
    obtain ⟨h1, h2⟩ := hX u hu
    have hd := hΦ.isLocalDiffeomorphAt _ (hbox _ h2)
    have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (invFunOn Φ (box ε)) (Φ (0, (X u : ℂ))) :=
      Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) hd.contMDiffAt
        (hd.mfderivToContinuousLinearEquiv (by simp)).bijective contMDiffAt_id
        (eventually_of_mem ((isOpen_box ε).mem_nhds (hbox _ h2)) fun p hp =>
          hΦ.injOn.leftInvOn_invFunOn hp)
    rw [← h1] at h3
    have h4 := h3.comp u (hc.contMDiffAt (isOpen_Ioo.mem_nhds
      ⟨by linarith [hu.1], by linarith [hu.2]⟩))
    exact Complex.reCLM.contDiff.contDiffAt.comp u (contDiffAt_snd.comp u h4.contDiffAt)
  have hend : ∀ u : ℝ, u = 0 ∨ u = 1 → X u = 1 ∨ X u = -1 := fun u hu => by
    obtain ⟨h1, h2⟩ := hX u (by rcases hu with rfl | rfl <;> norm_num)
    have h3 : c u ∈ B := by
      rcases hu with rfl | rfl
      exacts [h.apply_zero_mem, h.apply_one_mem]
    have h4 := hs _ h3
    rw [h1, hΦ.apply_eq _ (hbox _ h2), mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)] at h4
    have h5 : ((X u : ℂ)) ^ 2 = 1 := sub_eq_zero.1 h4
    exact sq_eq_one_iff.1 (by exact_mod_cast h5)
  have hne : X 0 ≠ X 1 := fun h0 => zero_ne_one (h.injOn ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ (by
      rw [(hX 0 ⟨le_rfl, zero_le_one⟩).1, (hX 1 ⟨zero_le_one, le_rfl⟩).1, h0]))
  obtain ⟨u₀, hu₀, hX0⟩ : (0 : ℝ) ∈ X '' uIcc 0 1 := intermediate_value_uIcc
    (fun u hu => (hXs u (by
      rwa [uIcc_of_le zero_le_one] at hu)).continuousAt.continuousWithinAt) (by
      rcases hend 0 (Or.inl rfl) with h0 | h0 <;> rcases hend 1 (Or.inr rfl) with h1 | h1
      · exact absurd (h0.trans h1.symm) hne
      · rw [h0, h1]
        simp
      · rw [h0, h1]
        simp
      · exact absurd (h0.trans h1.symm) hne)
  rw [uIcc_of_le zero_le_one] at hu₀
  have hu₁ : u₀ ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hu₀.1 ?_, lt_of_le_of_ne hu₀.2 ?_⟩
    · rintro rfl
      rcases hend 0 (Or.inl rfl) with h0 | h0 <;> rw [hX0] at h0 <;> norm_num at h0
    · rintro rfl
      rcases hend 1 (Or.inr rfl) with h0 | h0 <;> rw [hX0] at h0 <;> norm_num at h0
  have hnear : ∀ᶠ u in 𝓝 u₀, u ∈ Icc (0 : ℝ) 1 := Icc_mem_nhds hu₁.1 hu₁.2
  refine ⟨X, u₀, hu₁, hnear.mono hXs, hX0, fun hd => h.mfderiv_ne_zero u₀ hu₀ ?_,
    hnear.mono fun u hu => (hX u hu).1⟩
  have h1 : c =ᶠ[𝓝 u₀] Φ ∘ fun u => ((0 : ℝ), (X u : ℂ)) := hnear.mono fun u hu => (hX u hu).1
  have h2 : HasDerivAt X 0 u₀ := hd ▸ ((hXs u₀ hu₀).differentiableAt (by simp)).hasDerivAt
  have h3 : HasDerivAt (fun u => ((0 : ℝ), (X u : ℂ))) 0 u₀ := by
    exact ((hasDerivAt_const u₀ (0 : ℝ)).prodMk h2.ofReal_comp).congr_deriv (by simp)
  have h4 := ((hΦ.isLocalDiffeomorphAt _ (hbox _ (hX u₀ hu₀).2)).contMDiffAt.mdifferentiableAt
    (by simp)).hasMFDerivAt.comp u₀ h3.hasFDerivAt.hasMFDerivAt
  rw [h1.mfderiv_eq, h4.mfderiv]
  ext1
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ _) (smul_zero (1 : ℝ))).trans (map_zero _)

end FurtherProofs.ContactClass
