/-
Turns of functions without zeros along the edges and the middle of a band.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.BandTwist
import Canon.Lemmas.Topology.CircleDegree

/-!
# Turns along a band

A function without zeros below the level turns zero times along an edge of a band, as the edge
bounds a cap below.  On the band it turns alike along an edge and along the middle, where the
turns are the degree on the circle times that of the change of angle.  A compact set meeting the
circle in an open set has, in a low band, only points over that open set.

## Main results

* `FarFloer.Cosmetic.winds_edge_eq_zero`: the turns along an edge of a function from below.
* `FarFloer.Cosmetic.winds_edge_of_core`: the edge and the middle.
* `FarFloer.Cosmetic.winds_of_degree`: the middle and the circle.
* `FarFloer.Cosmetic.eventually_core_mem`: points over an open set of the circle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.SpinClass
  FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow
  FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

/-- A function whose direction factors through a change of angle of degree `ρ` turns `ρ` times
the degree of that direction. -/
theorem winds_of_degree {u : C(Circle, Circle)} {f : ℝ → ℂ} {Φ : ℝ → ℝ} {ρ : ℤ}
    (hΦ : Continuous Φ) (hper : ∀ θ, Φ (θ + 2 * π) = Φ θ + ρ * (2 * π)) (hf : Continuous f)
    (hf0 : ∀ θ, f θ ≠ 0) (hp : Periodic f (2 * π)) (hu : ∀ θ, f θ = ‖f θ‖ * u (Circle.exp (Φ θ))) :
    Winds f (ρ * Circle.degree u) := by
  obtain ⟨F, hF⟩ := Circle.exists_lift u
  have hn : ∀ θ, (0 : ℝ) < ‖f θ‖ := fun θ => norm_pos_iff.2 (hf0 θ)
  refine ⟨fun θ => (Real.log ‖f θ‖ : ℂ) + F (Φ θ) * Complex.I,
    (Complex.continuous_ofReal.comp (hf.norm.log fun θ => (hn θ).ne')).add
      ((Complex.continuous_ofReal.comp (F.continuous.comp hΦ)).mul continuous_const),
    fun θ => ?_, ?_⟩
  · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hn θ), ← Circle.coe_exp, hF]
    exact (hu θ).symm
  · have h1 := hper 0
    rw [zero_add] at h1
    simp only
    rw [show f (2 * π) = f 0 by rw [← hp 0, zero_add], h1, Circle.lift_add_int_mul F.continuous hF]
    push_cast
    ring

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}
  (B : LowerFlow.Bands F L) (i : Fin g)

omit [CompactSpace M] in
/-- **No turns along an edge from below.** -/
theorem winds_edge_eq_zero (hC : IsCompact (F.circle i)) (hne : (F.circle i).Nonempty)
    {A : M → ℂ} (hA : ContinuousOn A F.below) (hA0 : ∀ q ∈ F.below, A q ≠ 0) {δ : ℝ}
    (hδ : |δ| = B.ε i) : Winds (fun θ => A (B.param i (δ, θ))) 0 := by
  have hR := B.isRadius i
  have hsub : F.capSet i (B.R i) (sideLoop (B.R i) δ) ⊆ F.below := fun q hq => by
    refine ((B.caps_spec i hC hne).2 q ?_).1
    rcases abs_choice δ with e | e <;> rw [hδ] at e
    · exact Or.inl (e ▸ hq)
    · exact Or.inr (by rwa [show -B.ε i = δ by linarith])
  set P : ℝ → M := fun θ => F.point i (sideLoop (B.R i) δ θ) with hP
  have hd : |δ| ≤ B.R i / 2 := hδ.le.trans (B.ε_le i)
  set sq : ℝ × ℝ → ℝ × ℂ := fun p => (δ, ((p.1 * B.R i : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I))
  have hsq : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ‖(sq p).2‖ ≤ B.R i := fun p hp => by
    simp only [sq, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [Real.norm_of_nonneg hp.1.1, Real.norm_of_nonneg hR.1.le]
    exact mul_le_of_le_one_left hR.1.le hp.1.2
  have hpt : ContinuousOn (fun p => F.point i (sq p)) (Icc (0 : ℝ) 1 ×ˢ univ) := fun p hp =>
    (ContinuousAt.comp (g := (F.e i).symm) (f := fun p => axes (sq p))
      ((F.e i).continuousAt_symm (mem_target_of_small hR (Y := sq p) hd (hsq p hp)).2.1)
      (axes.continuous.comp (by fun_prop : Continuous sq)).continuousAt).continuousWithinAt
  have hdisc : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), F.point i (sq p) ∈ F.below := fun p hp =>
    hsub (Or.inl ⟨sq p, ⟨⟨0, rfl⟩, mem_closedBall_zero_iff.2 (hsq p hp)⟩, rfl⟩)
  have h1 := winds_of_homotopy (G := fun τ θ => A (F.point i (sq (τ, θ))))
    (hA.comp hpt hdisc) (fun τ hτ θ => hA0 _ (hdisc (τ, θ) ⟨hτ, mem_univ _⟩))
    (fun τ _ θ => by
      have e := periodic_sideLoop (τ * B.R i) δ θ
      exact congrArg (fun Y => A (F.point i Y.1)) e)
    (n := 0) ⟨fun _ => Complex.log (A (F.point i (sq (0, 0)))), continuous_const, fun θ => by
      rw [Complex.exp_log (hA0 _ (hdisc _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩))]
      simp [sq], by simp⟩
  have hPsq : ∀ θ, F.point i (sq (1, θ)) = P θ := fun θ => by simp [sq, hP, sideLoop]
  have hcyl : ∀ θ, P θ = F.cyl i (B.R i) (δ, θ) := fun θ => by
    simp [hP, LowerFlow.point, LowerFlow.cyl, cylPoint_eq, sideLoop]
  have hcr : ∀ θ, P θ ∈ F.crossing := fun θ => hcyl θ ▸ B.crossing i δ θ hδ.le
  have hPc : Continuous P := by
    rw [show P = fun θ => F.point i (sq (1, θ)) from funext fun θ => (hPsq θ).symm]
    exact hpt.comp_continuous (f := fun θ : ℝ => ((1 : ℝ), θ)) (by fun_prop)
      fun θ => ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
  have ht : Continuous fun θ => F.time (P θ) := F.continuousOn_time.comp_continuous hPc hcr
  have hflow : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, F.Θ (τ * F.time (P θ)) (P θ) ∈ F.below := fun τ hτ θ =>
    hsub (Or.inr ⟨(τ, θ), ⟨hτ, mem_univ _⟩, rfl⟩)
  have h2 := winds_of_homotopy (G := fun τ θ => A (F.Θ (τ * F.time (P θ)) (P θ)))
    (hA.comp (F.continuous_flow.comp ((continuous_fst.mul (ht.comp continuous_snd)).prodMk
      (hPc.comp continuous_snd))).continuousOn fun p hp => hflow p.1 hp.1 p.2)
    (fun τ hτ θ => hA0 _ (hflow τ hτ θ))
    (fun τ _ θ => by
      have e : P (θ + 2 * π) = P θ :=
        congrArg (fun Y => F.point i Y.1) (periodic_sideLoop (B.R i) δ θ)
      simp only [e])
    (n := 0) (by simpa only [zero_mul, F.flow_zero, hPsq] using h1)
  simpa only [one_mul, hcyl, LowerFlow.Bands.param, LowerFlow.annulus, LowerFlow.exit] using h2

omit [CompactSpace M] in
/-- **The edge and the middle.**  A function without zeros on the band turns along an edge as
along the middle. -/
theorem winds_edge_of_core {f : M → ℂ} (hf : ContinuousOn f (B.band i))
    (hf0 : ∀ q ∈ B.band i, f q ≠ 0) {δ : ℝ} (hδ : |δ| ≤ B.ε i) {n : ℤ}
    (h : Winds (fun θ => f (B.param i (0, θ))) n) : Winds (fun θ => f (B.param i (δ, θ))) n := by
  have hs : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, ((τ * δ, θ) : ℝ × ℝ) ∈ B.strip i := fun τ hτ θ =>
    ⟨abs_le.1 (by
      rw [abs_mul, abs_of_nonneg hτ.1]
      exact (mul_le_of_le_one_left (abs_nonneg δ) hτ.2).trans hδ), mem_univ _⟩
  have := winds_of_homotopy (G := fun τ θ => f (B.param i (τ * δ, θ)))
    (hf.comp ((B.continuousOn_param i).comp (f := fun p : ℝ × ℝ => (p.1 * δ, p.2))
      (by fun_prop) fun p hp => hs p.1 hp.1 p.2) fun p hp => mem_image_of_mem _ (hs p.1 hp.1 p.2))
    (fun τ hτ θ => hf0 _ (mem_image_of_mem _ (hs τ hτ θ)))
    (fun τ _ θ => by simpa using congrArg f (B.param_add_int i (τ * δ) θ 1))
    (n := n) (by simpa only [zero_mul] using h)
  simpa only [one_mul] using this

omit [CompactSpace M] in
/-- **Tubes.**  Low parameters over a compact set of angles stay in an open set about its
middle. -/
theorem eventually_image_subset {C : Set ℝ} (hC : IsCompact C) {U : Set M} (hU : IsOpen U)
    (h : ∀ θ ∈ C, B.param i (0, θ) ∈ U) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ δ, |δ| ≤ e → ∀ θ ∈ C, B.param i (δ, θ) ∈ U := by
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ θ ∈ C, B.param i (δ, θ) ∈ U :=
    hC.eventually_forall_of_forall_eventually fun θ hθ =>
      ((B.continuousOn_param i).continuousAt (prod_mem_nhds
        (Icc_mem_nhds (by linarith [B.ε_pos i]) (B.ε_pos i)) univ_mem)).eventually_mem
        (hU.mem_nhds (h θ hθ))
  obtain ⟨r, hr, hrU⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Ioo_mem_nhdsGT hr] with e he δ hδ
  exact hrU (by rw [dist_zero_right, Real.norm_eq_abs]; exact hδ.trans_lt he.2)

omit [CompactSpace M] in
/-- **Points over an open set of the circle.**  Let a compact set meet the circle in an open set
only.  Its points in a low band lie over that open set. -/
theorem eventually_core_mem {P U : Set M} (hP : IsClosed P) (hU : IsOpen U)
    (h : ∀ θ, B.param i (0, θ) ∈ P → B.param i (0, θ) ∈ U) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ δ θ, |δ| ≤ e → B.param i (δ, θ) ∈ P → B.param i (0, θ) ∈ U := by
  set C : Set ℝ := Icc 0 (2 * π) ∩ (fun θ => B.param i (0, θ)) ⁻¹' Uᶜ
  have hC : IsCompact C := isCompact_Icc.inter_right (hU.isClosed_compl.preimage
    ((B.continuousOn_param i).comp_continuous (by fun_prop)
      fun θ => ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩))
  filter_upwards [eventually_image_subset B i hC hP.isOpen_compl
    fun θ hθ hp => hθ.2 (h θ hp)] with e he δ θ hδ hp
  by_contra hU'
  obtain ⟨n, hn⟩ : ∃ n : ℤ, θ + n * (2 * π) ∈ Icc 0 (2 * π) := by
    refine ⟨-toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
    have := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 θ
    rw [zsmul_eq_mul, zero_add] at this
    push_cast
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  refine he δ hδ _ ⟨hn, ?_⟩ (by rwa [B.param_add_int])
  simpa only [mem_preimage, mem_compl_iff, B.param_add_int] using hU'

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
