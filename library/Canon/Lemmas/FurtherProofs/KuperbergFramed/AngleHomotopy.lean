/-
Paths of framings along which an angle returns are straightened.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.QuaternionPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceCompression

/-!
# Straightening a path of framings that rests on the circles

On one side of a Heegaard surface two framings have the form of a presented framing, and they are
joined by framings that have the same zeros of the combing on this side and rest on its circles. On
the way the framings may lose their form near the zero in the chart. The path is replaced by one
along which they keep it: the phases of the turns have angles, and these return to their start near
this zero if the first vector is never radial there.

## Main results

* `FurtherProofs.KuperbergFramed.exists_phase_rest`: a family of quaternions is made constant
  where the angle of the phase returns.
* `FurtherProofs.KuperbergFramed.isSideHomotopic_of_angle`: the same for a framing turned by
  quaternions.
* `FurtherProofs.KuperbergFramed.isSideHomotopic_of_rests`: the path of framings.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion ComplexConjugate Real

namespace FurtherProofs.KuperbergFramed

/-- The phase of the identity is not negative. -/
theorem phase_one_eq_norm {m : VecThree} (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1) :
    phase 1 m = ‖phase 1 m‖ := by
  rw [phase_one, Complex.norm_real, Real.norm_of_nonneg]
  nlinarith [sq_nonneg (m 1), sq_nonneg (m 2)]

/-- If the angle returns to its start along one loop of a family of loops of nonzero complex
numbers, it does so along the others. -/
theorem angle_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsPreconnected U) {f : unitInterval × X → ℂ} (hf : ContinuousOn f (univ ×ˢ U))
    (hne : ∀ t, ∀ x ∈ U, f (t, x) ≠ 0) (h0 : ∀ x ∈ U, f (0, x) = ‖f (0, x)‖)
    (h1 : ∀ x ∈ U, f (1, x) = f (0, x)) {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    (hret : ∀ θ : unitInterval → ℝ, Continuous θ →
      (∀ t, f (t, x) = ‖f (t, x)‖ * Complex.exp (θ t * Complex.I)) → θ 1 = θ 0)
    {θ : unitInterval → ℝ} (hθ : Continuous θ)
    (e : ∀ t, f (t, y) = ‖f (t, y)‖ * Complex.exp (θ t * Complex.I)) : θ 1 = θ 0 := by
  obtain ⟨α, hα, hα0, hαe⟩ := exists_angle_path hf hne h0
  have hαc (x) (hx : x ∈ U) : Continuous fun t => α (t, x) :=
    hα.comp_continuous (by fun_prop) fun t => ⟨mem_univ _, hx⟩
  have h2 : ∀ x ∈ U, Circle.exp (α (1, x)) = 1 := fun x hx => by
    have h3 := hαe 1 x hx
    rw [h1 x hx] at h3
    refine Circle.ext ?_
    rw [Circle.coe_exp, Circle.coe_one]
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne 0 x hx))) ?_
    rw [← h3, mul_one]
    exact h0 x hx
  have h3 : α (1, y) = α (1, x) := Circle.isCoveringMap_exp.constOn_of_comp hU
    (g := fun x => α (1, x)) (hα.comp (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩)
    (fun x hx y hy => (h2 x hx).trans (h2 y hy).symm) hy hx
  have h4 : α (1, x) = 0 := by
    rw [hret _ (hαc x hx) fun t => hαe t x hx, hα0]
  have h5 : θ 1 - α (1, y) = θ 0 - α (0, y) := Circle.isCoveringMap_exp.const_of_comp
    (hθ.sub (hαc y hy)) (fun t t' => ?_) 1 0
  · rw [h3, h4, hα0] at h5
    linarith
  · have h6 (t) : Circle.exp (θ t - α (t, y)) = 1 := by
      rw [Circle.exp_sub, div_eq_one]
      refine Circle.ext ?_
      rw [Circle.coe_exp, Circle.coe_exp]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne t y hy)))
        ((e t).symm.trans (hαe t y hy))
    exact (h6 t).trans (h6 t').symm

/-- **A family of quaternions with one phase** is joined, with fixed ends, to one that rests at the
points where nothing is turned at the end and the angle of the phase returns to its start. -/
theorem exists_phase_rest {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {S : Set M} (hS : IsClosed S) {m : M → VecThree} (hm : ContinuousOn m S)
    (hm1 : ∀ p ∈ S, m p 0 ^ 2 + m p 1 ^ 2 + m p 2 ^ 2 = 1) {q : unitInterval × M → ℍ[ℝ]}
    (hq : Continuous q) (hq1 : ∀ z, Quaternion.normSq (q z) = 1) (hq0 : ∀ p, q (0, p) = 1)
    (hz : ∀ t, ∀ p ∈ S, m p 0 = -1 → q (t, p) = 1)
    (hne : ∀ t, ∀ p ∈ S, m p 0 ≠ -1 → phase (q (t, p)) (m p) ≠ 0) :
    ∃ Q : unitInterval × M → ℍ[ℝ], Continuous Q ∧ (∀ z, Quaternion.normSq (Q z) = 1) ∧
      (∀ p, Q (0, p) = 1) ∧ (∀ p, Q (1, p) = q (1, p)) ∧
      (∀ t, ∀ p ∈ S, m p 0 ≠ -1 → phase (Q (t, p)) (m p) ≠ 0) ∧
      ∀ t, ∀ p ∈ S, q (1, p) = 1 → (m p 0 ≠ -1 → ∀ θ : unitInterval → ℝ, Continuous θ →
        (∀ t, phase (q (t, p)) (m p) = ‖phase (q (t, p)) (m p)‖ * Complex.exp (θ t * Complex.I)) →
          θ 1 = θ 0) → Q (t, p) = 1 := by
  have h1 : ContinuousOn (fun z : unitInterval × M => (q z, m z.2))
      (univ ×ˢ {p ∈ S | m p 0 ≠ -1}) :=
    hq.continuousOn.prodMk (hm.comp continuousOn_snd fun z hz => hz.2.1)
  obtain ⟨θ, hθ, hθ0, hθe⟩ := exists_angle_path (continuous_phase.comp_continuousOn h1)
    (fun t p hp => hne t p hp.1 hp.2) fun p hp => by
      show phase (q (0, p)) (m p) = ‖phase (q (0, p)) (m p)‖
      rw [hq0]
      exact phase_one_eq_norm (hm1 p hp.1)
  obtain ⟨Q, hQ, hQ1, hQ0, hQend, hQne, hQone⟩ := exists_phase_family hS hm hm1 hq hq1 hq0 hz hne
    hθ hθ0 fun t p hp h => hθe t p ⟨hp, h⟩
  refine ⟨Q, hQ, hQ1, hQ0, hQend, hQne, fun t p hp h1 h => hQone t p hp h1 fun h2 => ?_⟩
  rw [← hθ0 p]
  exact h h2 (fun t => θ (t, p)) (hθ.comp_continuous (by fun_prop) fun t => ⟨mem_univ _, hp, h2⟩)
    fun t => hθe t p ⟨hp, h2⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {h : M → ℝ} {σ δ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ : VecThree → M}

/-- A framing keeps its form on one side of the surface while it is turned if it rests on the
circles and in the ball in which the fan starts, and if the phases do not vanish. -/
theorem isSideHomotopic_of_phase (hσ : σ = 1 ∨ σ = -1) (hF : IsFraming o F) (hδ : 0 < δ)
    (hp : IsSidePinned h σ γ χ δ F) (hreg : ∀ p, h p = 0 → gradVec F h p ≠ 0)
    {f : unitInterval × M → ℍ[ℝ]} (hf : Continuous f) (hf1 : ∀ z, Quaternion.normSq (f z) = 1)
    (hfγ : ∀ t j z, f (t, γ j z) = 1) (hfχ : ∀ t, ∀ v ∈ startBall σ, f (t, χ v) = 1)
    (hfh : ∀ t p, h p = 0 → unitNormal F h p 0 ≠ σ →
      phase (f (t, p)) (-σ • unitNormal F h p) ≠ 0) :
    IsSideHomotopic o h σ γ χ (frameMul F fun p => rotor (f (0, p)))
      (frameMul F fun p => rotor (f (1, p))) := by
  have hdet (z) : 0 < (rotor (f z)).det := by
    rw [det_rotor, hf1]
    norm_num
  have hself (t p) (h : f (t, p) = 1) : frameMul F (fun p => rotor (f (t, p))) p = F p :=
    frameMul_eq_self (by rw [h, rotor_one])
  refine ⟨min δ 1, lt_min hδ one_pos, fun t => frameMul F fun p => rotor (f (t, p)),
    continuous_frameMul_family (k := fun t p => rotor (f (t, p))) hF (continuous_rotor.comp hf)
      fun t p => hdet _, rfl, rfl, fun t => ⟨isFraming_frameMul hF
        (continuous_rotor.comp (by fun_prop)) fun p => hdet _, hp.congr one_pos
          (fun j τ _ => ⟨rfl, hself t _ (hfγ t j _)⟩) (fun v hv => hself t _ (hfχ t v hv))
          fun p hp0 hz hpos => ?_⟩⟩
  by_cases h1 : unitNormal F h p 0 = σ
  · obtain ⟨h2, h3⟩ := (unitNormal_eq_iff hσ).1 h1
    exact hp.mem p hp0 h2 h3
  · exact absurd ((phase_eq_zero_iff hσ (hf1 (t, p)) (frameMul_apply F (fun p => rotor (f (t, p)))
      (bijective_of_det_pos (hdet _))) (hreg p hp0)).2 (.inr ((unitNormal_eq_iff hσ).2 ⟨hz, hpos⟩)))
      (hfh t p hp0 h1)

/-- In a chart which straightens the surface the directions of the plane are tangent to it. -/
theorem mfderiv_mfderiv_eq_zero (F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hχ : IsSurfaceChart o h χ) {v w : VecThree} (hv : v 2 = 0)
    (hw : w 2 = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (χ v) (mfderiv (𝓡 3) (𝓡 3) χ v w) = 0 := by
  refine (mfderiv_eq_sum_frameGradient F h (χ v) _).trans (?_ : _ = (0 : ℝ))
  have h0 := sum_frameColumn_mul_frameGradient (F := F) hh hχ hv (k := 0) (by decide)
  have h1 := sum_frameColumn_mul_frameGradient (F := F) hh hχ hv (k := 1) (by decide)
  rw [symm_mfderiv_eq_sum]
  simp only [Fin.sum_univ_three, hw, zero_smul, add_zero, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul] at h0 h1 ⊢
  linear_combination w 0 * h0 + w 1 * h1

omit [IsManifold (𝓡 3) ∞ M] in
/-- The opposite of the unit normal has length one. -/
theorem sum_sq_smul_unitNormal (hσ : σ = 1 ∨ σ = -1) {p : M} (hN : gradVec F h p ≠ 0) :
    (-σ • unitNormal F h p) 0 ^ 2 + (-σ • unitNormal F h p) 1 ^ 2 +
      (-σ • unitNormal F h p) 2 ^ 2 = 1 := by
  rw [← norm_sq_three, norm_smul, norm_unitNormal hN]
  rcases hσ with rfl | rfl <;> simp

/-- **A framing is turned by quaternions** that rest at the zeros of the combing on one side. It is
joined to the turned one by framings which keep the form on this side, if the angle of the phase
returns to its start in the disc in which the fan starts. -/
theorem isSideHomotopic_of_angle [T2Space M] [CompactSpace M] (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hF : IsFraming o F) (hN : ∀ p, h p = 0 → gradVec F h p ≠ 0)
    (hδ : 0 < δ) (hp : IsSidePinned h σ γ χ δ F) (hγ0 : ∀ j z, h (γ j z) = 0)
    (hχ : IsSurfaceChart o h χ) {q : unitInterval × M → ℍ[ℝ]} (hq : Continuous q)
    (hq1 : ∀ z, Quaternion.normSq (q z) = 1) (hq0 : ∀ p, q (0, p) = 1)
    (hqγ : ∀ t j z, q (t, γ j z) = 1) (hqχ : ∀ v ∈ startBall σ, q (1, χ v) = 1)
    (hz : ∀ t p, h p = 0 → unitNormal F h p 0 = σ → q (t, p) = 1)
    (hne : ∀ t p, h p = 0 → unitNormal F h p 0 ≠ σ →
      phase (q (t, p)) (-σ • unitNormal F h p) ≠ 0)
    (hangle : ∀ v ∈ startBall σ, v 2 = 0 → unitNormal F h (χ v) 0 ≠ σ →
      ∀ θ : unitInterval → ℝ, Continuous θ → (∀ t, phase (q (t, χ v)) (-σ • unitNormal F h (χ v)) =
        ‖phase (q (t, χ v)) (-σ • unitNormal F h (χ v))‖ * Complex.exp (θ t * Complex.I)) →
          θ 1 = θ 0) :
    IsSideHomotopic o h σ γ χ F (frameMul F fun p => rotor (q (1, p))) := by
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hm0 (p) : (-σ • unitNormal F h p) 0 = -1 ↔ unitNormal F h p 0 = σ := by
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact ⟨fun h => by linear_combination -σ * h - unitNormal F _ p 0 * hσ2,
      fun h => by rw [h]; linear_combination -hσ2⟩
  have hm1 (p) (hp : h p = 0) := sum_sq_smul_unitNormal hσ (hN p hp)
  obtain ⟨Q, hQ, hQ1, hQ0, hQend, hQne, hQone⟩ := exists_phase_rest (S := {p | h p = 0})
    (m := fun p => -σ • unitNormal F h p) (isClosed_eq hh.continuous continuous_const)
    ((continuousOn_unitNormal hF hh hN).const_smul (-σ)) hm1 hq hq1 hq0
    (fun t p hp h => hz t p hp ((hm0 p).1 h))
    fun t p hp h => hne t p hp fun h' => h ((hm0 p).2 h')
  have hQγ (t j z) : Q (t, γ j z) = 1 := by
    refine hQone t _ (hγ0 j z) (hqγ 1 j z) fun h1 θ hθ hθe => angle_eq_of_slitPlane hθ
      (a := fun _ => 1) (b := fun _ => 1) (z := 1) continuous_const continuous_const
      (fun _ => Complex.one_mem_slitPlane) (fun _ => Complex.one_mem_slitPlane) (fun s => ?_) rfl
      rfl
    have h2 := hθe s
    have h3 := hne s _ (hγ0 j z) fun h' => h1 ((hm0 _).2 h')
    refine ⟨1, one_pos, ?_⟩
    simp only [hqγ] at h2 h3
    have h4 := phase_one_eq_norm (hm1 _ (hγ0 j z))
    rw [Complex.ofReal_one, one_mul, one_mul, one_mul]
    exact (mul_right_eq_self₀.1 (h2.symm.trans h4)).resolve_right (by simpa using h3) |>.symm
  have hQχ (t v) (hv : v ∈ startBall σ) (hv2 : v 2 = 0) : Q (t, χ v) = 1 := by
    have hS : h (χ v) = 0 := by simpa [hv2] using hχ.2.2.2 v
    exact hQone t _ hS (hqχ v hv) fun h => hangle v hv hv2 fun h' => h ((hm0 _).2 h')
  obtain ⟨c, hc, hc0, hch, hcχ⟩ := exists_compression hχ
  have hcb {v : VecThree} (hv : v ∈ startBall σ) (s : unitInterval) :
      v - ((s : ℝ) * v 2) • EuclideanSpace.single 2 1 ∈ startBall σ := by
    refine mem_closedBall_iff_norm.2 (le_trans ?_ (mem_closedBall_iff_norm.1 hv))
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, norm_sq_three,
      norm_sq_three]
    have h1 : ((1 - s : ℝ) * v 2) ^ 2 ≤ v 2 ^ 2 := by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (by linarith [s.2.2])
        (by linarith [s.2.1]))
    simp
    linarith
  have hcv {v : VecThree} (hv : v ∈ startBall σ) (s : ℝ) :
      c (s, χ v) = χ (v - (s * v 2) • EuclideanSpace.single 2 1) :=
    hcχ s v (norm_le_one_of_mem_startBall hσ hv)
  have h1 := isSideHomotopic_of_phase hσ hF hδ hp hN (f := fun z => Q (z.1, c (1, z.2)))
    (by fun_prop) (fun z => hQ1 _) (fun t j z => by rw [hch _ _ (hγ0 j z), hQγ])
    (fun t v hv => by
      rw [hcv hv]
      exact hQχ t _ (hcb hv 1) (by simp)) fun t p hp0 h => by
        rw [hch _ _ hp0]
        exact hQne t p hp0 fun h' => h ((hm0 p).1 h')
  have h2 := isSideHomotopic_of_phase hσ hF hδ hp hN
    (f := fun z => q (1, c (1 - (z.1 : ℝ), z.2))) (by fun_prop) (fun z => hq1 _)
    (fun t j z => by rw [hch _ _ (hγ0 j z), hqγ])
    (fun t v hv => by
      rw [hcv hv]
      exact hqχ _ (hcb hv (unitInterval.symm t))) fun t p hp0 h => by
        rw [hch _ _ hp0]
        exact hne 1 p hp0 h
  simp only [hQ0, hQend, Icc.coe_zero, Icc.coe_one, sub_zero, sub_self, hc0,
    rotor_one] at h1 h2
  have h3 : (frameMul F fun _ => 1) = F := funext fun p => frameMul_eq_self rfl
  exact (h3 ▸ h1).trans h2

/-- **A path of framings which rests on the circles** of one side, and ends in the ball in which the
fan starts as it begins, is straightened if the zeros of the combing on this side rest and the first
vector is never radial near the zero in the chart. -/
theorem isSideHomotopic_of_rests [T2Space M] [CompactSpace M] (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hγ : ∀ j, Continuous (γ j)) (hγ0 : ∀ j z, h (γ j z) = 0) (hχ : IsSurfaceChart o h χ)
    (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z) (hδ : 0 < δ)
    {K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hK : Continuous fun q : (unitInterval × M) × VecThree =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hKf : ∀ t, IsFraming o (K t)) (h0 : IsSidePinned h σ γ χ δ (K 0))
    (h1 : IsSidePinned h σ γ χ δ (K 1)) (hball : ∀ v ∈ startBall σ, K 1 (χ v) = K 0 (χ v))
    (hrest : ∀ t j z, K t (γ j z) = K 0 (γ j z))
    (hmem : ∀ t p, h p = 0 → unitNormal (K t) h p 0 = σ → p = χ !₂[0, σ / 2, 0] ∨ ∃ j, p = γ j 1)
    (hp₀ : ∀ t, unitNormal (K t) h (χ !₂[0, σ / 2, 0]) 0 = σ)
    (hrad : ∀ᶠ v in 𝓝 (!₂[0, σ / 2, 0] : VecThree), v 2 = 0 → v ≠ !₂[0, σ / 2, 0] → ∀ t (a b : ℝ),
      a • gradVec (K t) h (χ v) + b • (K t (χ v)).symm
        (mfderiv (𝓡 3) (𝓡 3) χ v (v - !₂[0, σ / 2, 0] : VecThree)) ≠ EuclideanSpace.single 0 1) :
    IsSideHomotopic o h σ γ χ (K 0) (K 1) := by
  obtain ⟨q, T, hq, hq1, hq0, hqγ, hqp, hqχ, hqK, hTdet, hTc, hlast⟩ :=
    exists_quaternion_of_path hσ hγ hχ.1.continuous hoff hδ hK hKf h1 hball hrest hp₀
  have hN (p) (hp : h p = 0) : gradVec (K 0) h p ≠ 0 := gradVec_ne_zero_iff.2 (hreg p hp)
  let G : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    frameMul (K 0) fun p => rotor (q (t, p))
  have hG (t p w) : G t p w = K 0 p (rotor (q (t, p)) w) :=
    frameMul_apply (K 0) (fun p => rotor (q (t, p))) (bijective_of_det_pos (by
      rw [det_rotor, hq1]
      norm_num)) w
  have hne (t p) (hp : h p = 0) (hp' : unitNormal (K 0) h p 0 ≠ σ) :
      phase (q (t, p)) (-σ • unitNormal (K 0) h p) ≠ 0 := fun h2 => by
    have h3 := (unitNormal_eq_iff_of_plane hσ (hTc (t, p)) fun w => (hG t p w).trans
      (hqK t p w)).1 (((phase_eq_zero_iff hσ (hq1 _) (hG t p) (hN p hp)).1 h2).resolve_left hp')
    obtain rfl | ⟨j, rfl⟩ := hmem t p hp h3
    · exact hp' (hp₀ 0)
    · exact hp' ((unitNormal_eq_iff_of_plane (T := 1) hσ ⟨1, one_pos, fun w => (one_mul _).symm⟩
        fun w => by rw [hrest]; rfl).1 h3)
  refine (isSideHomotopic_of_angle hσ hh (hKf 0) hN hδ h0 hγ0 hχ hq hq1 hq0 hqγ hqχ
    (fun t p hp h2 => ?_) hne fun v hv hv2 hv' => ?_).trans hlast.symm
  · obtain rfl | ⟨j, rfl⟩ := hmem 0 p hp h2
    · exact hqp t
    · exact hqγ t j 1
  -- the angle along the ray to the zero in the chart
  set c : VecThree := !₂[0, σ / 2, 0] with hc
  have hvc : v - c ≠ 0 := fun h2 => hv' (by rw [sub_eq_zero.1 h2, hp₀])
  let x : ℝ → VecThree := fun r => c + r • (v - c)
  have hx : Continuous x := by fun_prop
  have hxc (r) : x r - c = r • (v - c) := add_sub_cancel_left _ _
  have hx2 (r) : x r 2 = 0 := by simp [x, c, hv2]
  have hxS (r) : h (χ (x r)) = 0 := by simpa [hx2] using hχ.2.2.2 (x r)
  have hx1 : x 1 = v := by simp [x]
  have hxb (r) (hr : r ∈ Ioc (0 : ℝ) 1) : x r ∈ startBall σ := by
    refine mem_closedBall_iff_norm.2 (le_trans ?_ (mem_closedBall_iff_norm.1 hv))
    rw [hxc, norm_smul, Real.norm_of_nonneg hr.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2
  have hNx : Continuous fun r => unitNormal (K 0) h (χ (x r)) :=
    (continuousOn_unitNormal (hKf 0) hh hN).comp_continuous (hχ.1.continuous.comp hx) hxS
  have hmx (r) (hr : r ∈ Ioc (0 : ℝ) 1) : unitNormal (K 0) h (χ (x r)) 0 ≠ σ := fun h' => by
    obtain h2 | ⟨j, h2⟩ := hmem 0 _ (hxS r) h'
    · exact smul_ne_zero hr.1.ne' hvc (by rw [← hxc, hχ.2.1 h2, sub_self])
    · exact hoff _ (norm_le_one_of_mem_startBall hσ (hxb r hr)) j 1 h2
  have hqx : Continuous fun z : unitInterval × ℝ => q (z.1, χ (x z.2)) :=
    hq.comp (continuous_fst.prodMk (hχ.1.continuous.comp (hx.comp continuous_snd)))
  have hpos : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ t,
      0 < (phase (q (t, χ (x r))) (σ • unitNormal (K 0) h (χ (x r)))).re := by
    have h2 : Continuous fun z : ℝ × unitInterval =>
        (q (z.2, χ (x z.1)), σ • unitNormal (K 0) h (χ (x z.1))) :=
      (hqx.comp continuous_swap).prodMk ((hNx.comp continuous_fst).const_smul σ)
    refine (isCompact_univ.eventually_forall_of_forall_eventually fun t _ =>
      ((Complex.continuous_re.comp (continuous_phase.comp h2)).tendsto (0, t)).eventually_const_lt
        ?_).mono fun r h t => h t (mem_univ t)
    have h3 : x 0 = c := by simp [x]
    show 0 < (phase (q (t, χ (x 0))) (σ • unitNormal (K 0) h (χ (x 0)))).re
    rw [h3, hqp, phase_one, Complex.ofReal_re, PiLp.smul_apply, hp₀, smul_eq_mul]
    rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨r, ⟨hr1, hr2⟩, hr⟩ := ((hpos.and ((hx.tendsto' 0 c (by simp [x])).eventually
    hrad)).filter_mono nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT one_pos)).exists
  have hm : Continuous fun z : unitInterval × ℝ =>
      (q (z.1, χ (x z.2)), -σ • unitNormal (K 0) h (χ (x z.2))) :=
    hqx.prodMk ((hNx.comp continuous_snd).const_smul (-σ))
  intro θ hθ e
  refine angle_eq_of_isPreconnected isPreconnected_Ioc (continuous_phase.comp hm).continuousOn
    (fun t r hr => hne t _ (hxS r) (hmx r hr)) (fun r hr => ?_) (fun r hr => ?_) hr
    ⟨one_pos, le_rfl⟩ (fun θ hθ e => ?_) hθ ?_
  · show phase (q (0, χ (x r))) _ = ‖phase (q (0, χ (x r))) _‖
    rw [hq0]
    exact phase_one_eq_norm (sum_sq_smul_unitNormal hσ (hN _ (hxS r)))
  · show phase (q (1, χ (x r))) _ = phase (q (0, χ (x r))) _
    rw [hq0, hqχ _ (hxb r hr)]
  · have hk : Continuous fun t => frameRatio (K 0) (K t) (χ (x r)) :=
      (continuous_frameRatio hK (hKf 0)).comp (Continuous.prodMk_left (χ (x r)))
    obtain ⟨A, hA, -⟩ := hχ.2.2.1 (x r)
    refine angle_eq_of_path hσ (q := fun t => q (t, χ (x r))) (by fun_prop) (fun t => hq1 _) (hq0 _)
      (hqχ _ (hxb r hr)) (K := K) (G := G) (fun t w => hG t _ w) hk
      (fun t => det_frameRatio_pos ((hKf 0).2 _) ((hKf _).2 _)) (fun t w => ?_) (fun t => hTdet _)
      (fun t => hTc _) (fun t w => (hG t _ w).trans (hqK t _ w))
      (v := mfderiv (𝓡 3) (𝓡 3) χ (x r) (x r - c)) (fun h2 => ?_)
      (mfderiv_mfderiv_eq_zero (K 0) hh hχ (hx2 r) (by simp [hxc, c, hv2])) (hN _ (hxS r))
      (hr2 (hx2 r) fun h2 => ?_) hr1 (fun t => hne t _ (hxS r) (hmx r hr)) hθ e
    · rw [frameRatio_apply]
      exact ((K 0 (χ (x r))).apply_symm_apply _).symm
    · have h3 := A.map_eq_zero_iff.1 ((hA _).trans h2)
      exact smul_ne_zero hr.1.ne' hvc ((hxc r).symm.trans h3)
    · exact smul_ne_zero hr.1.ne' hvc (by rw [← hxc, h2, sub_self])
  · simpa only [Function.comp_def, hx1] using e

end FurtherProofs.KuperbergFramed
