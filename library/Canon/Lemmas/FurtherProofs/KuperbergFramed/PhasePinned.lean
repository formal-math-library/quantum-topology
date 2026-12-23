/-
Paths of framings in the form of a diagram, from phases whose angles have no jumps.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PhaseQuotient
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PlaneAngle
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TurnPhase

/-!
# Phases without jumps

Two framings which are loosely presented by one Heegaard diagram differ by a map to the unit
quaternions. If the two phases of this map have continuous angles, which are close to each other
near the base points of the circles, then the angles can shrink to zero. So the framings are joined,
along the Heegaard surface, by a path of framings which keep their form at the zeros of the combing.

## Main results

* `IsSidePinned.of_phases`: the form of the framings on the way.
* `HasJumps.exists_isPinnedHomotopic`: the path.
-/

open Set Filter Kuperberg Manifold Manifold3.KKT TranslationFilling
open scoped Manifold ContDiff Topology Quaternion Real ComplexConjugate

namespace FurtherProofs.KuperbergFramed

/-- A vector turned by less than a half turn stays in the right half plane on the way if its end is
there. -/
theorem re_exp_mul_pos {z : ℂ} {x t : ℝ} (hz : 0 < z.re) (hx : |x| < π)
    (h1 : 0 < (Complex.exp ((x : ℝ) * Complex.I) * z).re) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (Complex.exp ((t * x : ℝ) * Complex.I) * z).re := by
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => by simp [h] at hz
  have key : ∀ y : ℝ, (Complex.exp ((y : ℝ) * Complex.I) * z).re = ‖z‖ * Real.cos (y + z.arg) := by
    intro y
    have h2 : Complex.exp ((y : ℝ) * Complex.I) * z =
        (‖z‖ : ℂ) * Complex.exp ((y + z.arg : ℝ) * Complex.I) := by
      nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I z]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [h2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have ha : |z.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hz)
  rw [key] at h1 ⊢
  have h2 : 0 < Real.cos (x + z.arg) := pos_of_mul_pos_right h1 hz0.le
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
  have h3 : x + z.arg < π / 2 := not_le.1 fun h =>
    h2.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith))
  have h4 : -(π / 2) < x + z.arg := not_le.1 fun h => by
    rw [← Real.cos_neg] at h2
    exact h2.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
  have h5 := convex_Ioo (-(π / 2)) (π / 2) ⟨ha1, ha2⟩ ⟨h4, h3⟩ (sub_nonneg.2 ht.2) ht.1 (by ring)
  refine mul_pos hz0 (Real.cos_pos_of_mem_Ioo ?_)
  convert h5 using 1
  simp only [smul_eq_mul]
  ring

/-- Turns about the first axis keep the vectors of this axis. -/
theorem rotor_star_eq_self {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) (h2 : q.imJ = 0)
    (h3 : q.imK = 0) {n : VecThree} (hn : n 1 = 0 ∧ n 2 = 0) : rotor (star q) n = n := by
  rw [Quaternion.normSq_def', h2, h3] at hq
  ext i
  fin_cases i
  · simp [rotor_apply, h2, h3]
    linear_combination n 0 * hq
  · simp [rotor_apply, h2, h3, hn]
  · simp [rotor_apply, h2, h3, hn]

/-- A turn that keeps a vector of the first axis is a turn about this axis. -/
theorem imJ_imK_of_rotor_star {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) {n : VecThree}
    (hn : n 1 = 0 ∧ n 2 = 0) (h0 : n 0 ≠ 0) (h : rotor (star q) n 0 = n 0) :
    q.imJ = 0 ∧ q.imK = 0 := by
  rw [Quaternion.normSq_def'] at hq
  simp [rotor_apply, hn] at h
  have h1 : n 0 * (2 * (q.imJ ^ 2 + q.imK ^ 2)) = 0 := by linear_combination n 0 * hq - h
  have h2 : q.imJ ^ 2 + q.imK ^ 2 = 0 := by
    have := (mul_eq_zero.1 h1).resolve_left h0
    linarith
  constructor <;> nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {g : ℕ} {σ δ : ℝ}
  {α β γ : Fin g → Circle → M} {χ : VecThree → M}
  {F G : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {a b : Fin g → M → ℝ} {f : M → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A tangent vector of the surface, seen from the combings of a framing and of the turned framing,
when the two phases have given angles. -/
theorem exists_turnVector_eq {p : M} {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1)
    (hG : ∀ v, G p v = F p (rotor q v)) (hN : gradVec F h p ≠ 0) {v : TangentSpace (𝓡 3) p}
    (hv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p v = 0) (h1 : unitNormal F h p 0 ^ 2 < 1) {x₁ x₂ : ℝ}
    (e₁ : ∃ c : ℝ, 0 < c ∧ phase q (unitNormal F h p) = c * Complex.exp (x₁ * Complex.I))
    (e₂ : ∃ c : ℝ, 0 < c ∧ phase q (-unitNormal F h p) = c * Complex.exp (x₂ * Complex.I)) :
    ∃ c : ℝ, 0 < c ∧ turnVector G h p v =
      c * (Complex.exp ((x₂ - x₁ : ℝ) * Complex.I) * turnVector F h p v) := by
  obtain ⟨c₁, hc₁, e₁⟩ := e₁
  obtain ⟨c₂, hc₂, e₂⟩ := e₂
  have key := turnVector_of_rotor hq hG hN hv
  have h2 : 0 < 1 - unitNormal F h p 0 ^ 2 := sub_pos.2 h1
  refine ⟨c₁ * c₂ / (1 - unitNormal F h p 0 ^ 2), by positivity, ?_⟩
  have h3 : conj (phase q (unitNormal F h p)) * phase q (-unitNormal F h p) =
      (c₁ * c₂ : ℝ) * Complex.exp ((x₂ - x₁ : ℝ) * Complex.I) := by
    rw [e₁, e₂, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_mul_mul_comm, ← Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [h3] at key
  have h4 : ((1 - unitNormal F h p 0 ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
  rw [Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff h4, mul_comm (turnVector G h p v), ← key,
    mul_assoc]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The path of a framing which is turned by quaternions keeps its form on one side of the surface,
if the angles of the phases grow from zero and its end has this form. -/
theorem IsSidePinned.of_phases (hσ : σ = 1 ∨ σ = -1) (hF : IsSidePinned h σ γ χ δ F)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hN : ∀ p, h p = 0 → gradVec F h p ≠ 0)
    (hγ : ∀ j z, h (γ j z) = 0) {H : unitInterval × M → ℍ[ℝ]}
    (hH : ∀ z, Quaternion.normSq (H z) = 1) (hHχ : ∀ t, ∀ p ∈ startSet χ, H (t, p) = 1)
    (hH0 : ∀ t p, h p = 0 → unitNormal F h p 0 = 1 ∨ unitNormal F h p 0 = -1 →
      (H (t, p)).imJ = 0 ∧ (H (t, p)).imK = 0) {θ₁ θ₂ : M → ℝ}
    (hθ : ∀ t p, h p = 0 →
      (unitNormal F h p 0 ≠ -1 → ∃ c : ℝ, 0 < c ∧
        phase (H (t, p)) (unitNormal F h p) = c * Complex.exp (t * θ₁ p * Complex.I)) ∧
      (unitNormal F h p 0 ≠ 1 → ∃ c : ℝ, 0 < c ∧
        phase (H (t, p)) (-unitNormal F h p) = c * Complex.exp (t * θ₂ p * Complex.I)))
    (hG : IsSidePinned h σ γ χ δ (frameMul F fun p => rotor (H (1, p))))
    (hδ : ∀ j τ, τ ≠ 0 → |τ| < δ → |θ₂ (γ j (Circle.exp τ)) - θ₁ (γ j (Circle.exp τ))| < π)
    (t : unitInterval) : IsSidePinned h σ γ χ δ (frameMul F fun p => rotor (H (t, p))) := by
  have hL : ∀ t p v, frameMul F (fun p => rotor (H (t, p))) p v = F p (rotor (H (t, p)) v) :=
    fun t p v => frameMul_apply F _ (bijective_of_det_pos (by
      rw [det_rotor, hH]
      norm_num)) v
  have hstart : ∀ v ∈ startBall σ, frameMul F (fun p => rotor (H (t, p))) (χ v) = F (χ v) :=
    fun v hv => frameMul_eq_self (by
      rw [hHχ t _ (mem_image_of_mem χ (by
        rcases hσ with rfl | rfl
        exacts [.inl hv, .inr hv])), rotor_one])
  have hgrad : ∀ p, h p = 0 → unitNormal F h p 0 = σ →
      gradVec (frameMul F fun p => rotor (H (t, p))) h p = gradVec F h p := fun p hp h1 => by
    obtain ⟨h2, h3⟩ := hH0 t p hp (by rcases hσ with rfl | rfl <;> simp [h1])
    rw [gradVec_of_rotor (hH _) (hL t p)]
    exact rotor_star_eq_self (hH _) h2 h3 ((unitNormal_eq_iff hσ).1 h1).1
  have hvel : ∀ j τ s, τ ≠ 0 → |τ| < δ → 0 < s * frameVelocity F (γ j) τ 0 →
      0 < s * frameVelocity (frameMul F fun p => rotor (H (1, p))) (γ j) τ 0 →
      0 < s * frameVelocity (frameMul F fun p => rotor (H (t, p))) (γ j) τ 0 := by
    intro j τ s hτ hτδ h1 h2
    set p := γ j (Circle.exp τ) with hp
    have hp0 : h p = 0 := hγ j _
    set v : TangentSpace (𝓡 3) p :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => γ j (Circle.exp s)) τ (1 : ℝ) with hv
    have hre : ∀ K : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p,
        (turnVector K h p v).re = frameVelocity K (γ j) τ 0 * ‖gradVec K h p‖ := fun K => by
      rw [norm_gradVec]
      rfl
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => γ j (Circle.exp s)) τ := by
      by_contra hd
      have hv0 : v = 0 := by
        rw [hv, mfderiv_zero_of_not_mdifferentiableAt hd]
        rfl
      have h3 : frameVelocity F (γ j) τ = 0 := by
        show (F p).symm v = 0
        rw [hv0, map_zero]
      simp [h3] at h1
    have hsum := sum_frameVelocity_mul_frameGradient_of_mdifferentiableAt F
      (hh.mdifferentiableAt (by simp)) hd (hγ j)
    have hv0 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p v = 0 := (mfderiv_eq_sum_frameGradient F h p v).trans hsum
    have hne : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → unitNormal F h p 0 ≠ ε := fun ε hε h3 => by
      obtain ⟨⟨h4, h5⟩, h6⟩ := (unitNormal_eq_iff hε).1 h3
      rw [Fin.sum_univ_three, h4, h5, mul_zero, mul_zero, add_zero, add_zero] at hsum
      rcases mul_eq_zero.1 hsum with h7 | h7
      · simp [h7] at h1
      · rw [show frameGradient F h p 0 = 0 from h7, mul_zero] at h6
        exact h6.false
    have hlt : unitNormal F h p 0 ^ 2 < 1 := by
      have h3 := norm_sq_three (unitNormal F h p)
      rw [norm_unitNormal (hN p hp0)] at h3
      refine lt_of_le_of_ne (by nlinarith) fun h4 => ?_
      rcases sq_eq_one_iff.1 h4 with h5 | h5
      exacts [hne _ (.inl rfl) h5, hne _ (.inr rfl) h5]
    have key (t : unitInterval) : ∃ c : ℝ, 0 < c ∧
        turnVector (frameMul F fun p => rotor (H (t, p))) h p v =
          c * (Complex.exp ((t * (θ₂ p - θ₁ p) : ℝ) * Complex.I) * turnVector F h p v) := by
      have h3 := exists_turnVector_eq (hH (t, p)) (hL t p) (hN p hp0) hv0 hlt
        (x₁ := t * θ₁ p) (x₂ := t * θ₂ p) (by simpa using (hθ t p hp0).1 (hne _ (.inr rfl)))
        (by simpa using (hθ t p hp0).2 (hne _ (.inl rfl)))
      rwa [← mul_sub] at h3
    have hpos : ∀ t : unitInterval, 0 < ‖gradVec (frameMul F fun p => rotor (H (t, p))) h p‖ :=
      fun t => by
        rw [gradVec_of_rotor (hH _) (hL t p), norm_rotor (by rw [Quaternion.normSq_star, hH])]
        exact norm_pos_iff.2 (hN p hp0)
    obtain ⟨c₁, hc₁, e₁⟩ := key 1
    obtain ⟨c, hc, e⟩ := key t
    have hz : 0 < ((s : ℂ) * turnVector F h p v).re := by
      rw [Complex.re_ofReal_mul, hre, ← mul_assoc]
      exact mul_pos h1 (norm_pos_iff.2 (hN p hp0))
    have h3 : ∀ (t : unitInterval) (c : ℝ),
        turnVector (frameMul F fun p => rotor (H (t, p))) h p v =
          c * (Complex.exp ((t * (θ₂ p - θ₁ p) : ℝ) * Complex.I) * turnVector F h p v) →
        s * frameVelocity (frameMul F fun p => rotor (H (t, p))) (γ j) τ 0 *
          ‖gradVec (frameMul F fun p => rotor (H (t, p))) h p‖ =
        c * (Complex.exp ((t * (θ₂ p - θ₁ p) : ℝ) * Complex.I) *
          ((s : ℂ) * turnVector F h p v)).re := fun t c e => by
      rw [mul_assoc, ← hre, e, ← Complex.re_ofReal_mul, ← Complex.re_ofReal_mul]
      congr 1
      ring
    have h4 := mul_pos h2 (hpos 1)
    rw [h3 1 c₁ e₁] at h4
    have h5 := re_exp_mul_pos hz (hδ j τ hτ hτδ) (by simpa using pos_of_mul_pos_right h4 hc₁.le) t.2
    have h6 := mul_pos hc h5
    rw [← h3 t c e] at h6
    exact pos_of_mul_pos_left h6 (hpos t).le
  refine ⟨fun j => ?_, fun j τ hτ => ?_, fun v hv => hstart v hv ▸ hF.model v hv,
    fun v hv => hstart v hv ▸ hF.vertical v hv, fun p hp hz hpos => ?_⟩
  · have h1 := hgrad _ (hγ j 1) ((unitNormal_eq_iff hσ).2 (hF.zero j))
    have h2 : ∀ i, frameGradient (frameMul F fun p => rotor (H (t, p))) h (γ j 1) i =
        frameGradient F h (γ j 1) i := fun i => congrArg (· i) h1
    rw [IsCombingZero, h2, h2, h2]
    exact hF.zero j
  · have h1 := hF.leaves j τ hτ
    have h2 := hG.leaves j τ hτ
    have hτ' : |τ| < δ := by rw [abs_of_pos hτ.1]; exact hτ.2
    constructor
    · simpa using hvel j τ 1 hτ.1.ne' hτ' (by simpa using h1.1) (by simpa using h2.1)
    · simpa using hvel j (-τ) (-1) (by simpa using hτ.1.ne') (by simpa using hτ')
        (by simpa using h1.2) (by simpa using h2.2)
  · have hNL : gradVec (frameMul F fun p => rotor (H (t, p))) h p ≠ 0 := fun h0 => by
      rw [← gradVec_apply, h0] at hpos
      simp at hpos
    have h1 := (unitNormal_eq_iff hσ).2 ⟨hz, hpos⟩
    have h2 : unitNormal F h p 0 = σ := by
      by_contra hne
      have h3 : phase (H (t, p)) (-σ • unitNormal F h p) ≠ 0 := by
        rcases hσ with rfl | rfl
        · obtain ⟨c, hc, h4⟩ := (hθ t p hp).2 hne
          rw [neg_smul, one_smul, h4]
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Complex.exp_ne_zero _)
        · obtain ⟨c, hc, h4⟩ := (hθ t p hp).1 hne
          rw [neg_neg, one_smul, h4]
          exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Complex.exp_ne_zero _)
      have h4 := unitNormal_of_rotor (h := h) (hH _) (hL t p)
      have h5 : inner ℝ (unitNormal F h p) (rotor (H (t, p)) (EuclideanSpace.single 0 1)) = σ := by
        rw [real_inner_comm, inner_rotor_left (hH _), ← h4, EuclideanSpace.inner_single_left, h1]
        simp
      have h6 := norm_sq_three (unitNormal F h p)
      rw [norm_unitNormal (hN p hp)] at h6
      have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
      refine h3 (Complex.normSq_eq_zero.1 ?_)
      rw [normSq_phase, hH, inner_smul_left, h5]
      · simp [hσ2]
      · simp only [PiLp.smul_apply, smul_eq_mul]
        linear_combination hσ2 - σ * σ * h6
    obtain ⟨h3, h4⟩ := (unitNormal_eq_iff hσ).1 h2
    exact hF.mem p hp h3 h4

/-- A loosely presented framing has its form at the zeros of the combing on both sides. -/
theorem IsLooselyPresented.exists_isSidePinned (hF : IsLooselyPresented o F h α β χ) :
    IsFraming o F ∧ (∀ i z, h (α i z) = 0) ∧ (∀ j z, h (β j z) = 0) ∧
      ∃ δ > 0, IsSidePinned h (-1) α χ δ F ∧ IsSidePinned h 1 β χ δ F := by
  obtain ⟨_, _, ⟨δ₁, hδ₁, K₁, -, h₁, -, hK₁⟩, hα⟩ := hF.lower
  obtain ⟨_, _, ⟨δ₂, hδ₂, K₂, -, h₂, -, hK₂⟩, hβ⟩ := hF.upper
  exact ⟨h₁ ▸ (hK₁ 0).1, eq_zero_of_isFan (by norm_num) hα, eq_zero_of_isFan one_ne_zero hβ,
    min δ₁ δ₂, lt_min hδ₁ hδ₂, (h₁ ▸ (hK₁ 0).2).anti (min_le_left _ _),
    (h₂ ▸ (hK₂ 0).2).anti (min_le_right _ _)⟩

/-- **If the angles of the phases have no jumps**, the framing is joined to the turned one by a path
of framings in the form of the diagram, up to what happens off the surface. -/
theorem HasJumps.exists_isPinnedHomotopic [T2Space M] [CompactSpace M]
    (hf : HasJumps F h α β χ a b f 0 0 0 0 (Ioo (-1 / 2) (1 / 2)))
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hF : IsLooselyPresented o F h α β χ) (hG : IsLooselyPresented o G h α β χ)
    (hfc : Continuous f) (hf1 : ∀ p, Quaternion.normSq (f p) = 1) (hfχ : ∀ p ∈ startSet χ, f p = 1)
    (hFG : ∀ p v, G p v = F p (rotor (f p) v)) :
    ∃ G', IsPinnedHomotopic o h α β χ F G' ∧ ∀ p, h p = 0 ∨ p ∈ startSet χ → G' p = G p := by
  obtain ⟨θ₁, θ₂, hθ, hθχ, hθα, hθβ⟩ := hf
  obtain ⟨hFf, hα, hβ, δ₁, hδ₁, hFl, hFu⟩ := hF.exists_isSidePinned
  obtain ⟨-, -, -, δ₂, hδ₂, hGl, hGu⟩ := hG.exists_isSidePinned
  have hnear : ∀ γ : Fin g → Circle → M, (∀ i, ∀ᶠ τ in 𝓝[≠] (0 : ℝ), θ₁ (γ i (Circle.exp τ)) -
      θ₂ (γ i (Circle.exp τ)) - ((0 : Fin g → ℤ) i : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) →
      ∃ δ > 0, ∀ j τ, τ ≠ 0 → |τ| < δ → |2 * π * θ₂ (γ j (Circle.exp τ)) -
        2 * π * θ₁ (γ j (Circle.exp τ))| < π := fun γ hγ => by
    obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 (eventually_all.2 hγ))
    refine ⟨δ, hδ, fun j τ hτ hτδ => ?_⟩
    have h2 := h1 (by simpa using hτδ) hτ j
    simp only [Pi.zero_apply, Int.cast_zero, sub_zero, mem_Ioo] at h2
    have hπ := Real.pi_pos
    rw [abs_lt]
    constructor <;> nlinarith
  obtain ⟨δ₃, hδ₃, hθα⟩ := hnear α hθα
  obtain ⟨δ₄, hδ₄, hθβ⟩ := hnear β hθβ
  obtain ⟨δ, hδ, h1, h2, h3, h4⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ ∧ δ ≤ δ₄ :=
    ⟨min (min δ₁ δ₂) (min δ₃ δ₄), by positivity, by simp, by simp, by simp, by simp⟩
  replace hFl := hFl.anti h1
  replace hFu := hFu.anti h1
  replace hGl := hGl.anti h2
  replace hGu := hGu.anti h2
  have hN : ∀ p, h p = 0 → gradVec F h p ≠ 0 := fun p hp h0 => hreg p hp (by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [mfderiv_eq_sum_frameGradient F h p v]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← gradVec_apply, h0]
    exact mul_zero ((F p).symm v i))
  have hgc : Continuous fun p => gradVec F h p := continuous_gradVec hFf hh
  have hNc : ContinuousOn (unitNormal F h) {p | h p = 0} :=
    (hgc.norm.continuousOn.inv₀ fun p hp => norm_ne_zero_iff.2 (hN p hp)).smul hgc.continuousOn
  have hχc : IsCompact (startSet χ) :=
    ((isCompact_closedBall _ _).union (isCompact_closedBall _ _)).image hF.chart.1.continuous
  have hz : ∀ p ∈ {p | h p = 0}, unitNormal F h p 0 = 1 ∨ unitNormal F h p 0 = -1 →
      (f p).imJ = 0 ∧ (f p).imK = 0 := fun p hp h1 => by
    have h2 := (hF.unitNormal_eq_iff hG h1 hh hp).1 rfl
    rw [unitNormal_of_rotor (hf1 p) (hFG p)] at h2
    have h3 := ((unitNormal_eq_iff h1).1 rfl).1
    refine imJ_imK_of_rotor_star (hf1 p) ⟨?_, ?_⟩ ?_ h2
    · simp [unitNormal, gradVec_apply, h3.1]
    · simp [unitNormal, gradVec_apply, h3.2]
    · rcases h1 with h1 | h1 <;> simp [h1]
  have hA : ∀ p, h p = 0 → unitNormal F h p 0 ≠ -1 →
      IsAngle (phase (f p) (unitNormal F h p)).re (phase (f p) (unitNormal F h p)).im (θ₁ p) :=
    fun p hp h1 => by simpa using hθ.isAngle_left p hp h1
  have hB : ∀ p, h p = 0 → unitNormal F h p 0 ≠ 1 →
      IsAngle (phase (f p) (-unitNormal F h p)).re (phase (f p) (-unitNormal F h p)).im (θ₂ p) :=
    fun p hp h1 => by simpa using hθ.isAngle_right p hp h1
  have hexp : ∀ {w : ℂ} {a : ℝ}, IsAngle w.re w.im a →
      w = ‖w‖ * Complex.exp ((2 * π * a : ℝ) * Complex.I) := fun {w a} hw => by
    obtain ⟨r, hr, rfl⟩ := isAngle_iff.1 hw
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  have hN1 : ∀ p ∈ {p | h p = 0}, unitNormal F h p 0 ^ 2 + unitNormal F h p 1 ^ 2 +
      unitNormal F h p 2 ^ 2 = 1 := fun p hp => by
    rw [← norm_sq_three, norm_unitNormal (hN p hp), one_pow]
  obtain ⟨H, hHc, hH1, hH0, hHf, hHχ, hHz, hHθ⟩ := exists_phase_path
    (isClosed_eq hh.continuous continuous_const) hχc.isClosed hNc hN1
    hfc.continuousOn (fun p _ => hf1 p) hz (fun p hp h1 => ne_zero_of_isAngle (hA p hp h1))
    (fun p hp h1 => ne_zero_of_isAngle (hB p hp h1))
    (θ₁ := fun p => 2 * π * θ₁ p) (θ₂ := fun p => 2 * π * θ₂ p)
    (hθ.continuousOn_left.const_mul _) (hθ.continuousOn_right.const_mul _)
    (fun p hp h1 => hexp (hA p hp h1)) (fun p hp h1 => hexp (hB p hp h1)) fun p hp => by
      obtain ⟨h1, h2⟩ := hθχ p hp.2 hp.1
      exact ⟨hfχ p hp.2, fun _ => by simp [h1], fun _ => by simp [h2]⟩
  have hdet : ∀ (t : unitInterval) p, 0 < (rotor (H (t, p))).det := fun t p => by
    rw [det_rotor, hH1]
    norm_num
  let K : unitInterval → (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t =>
    frameMul F fun p => rotor (H (t, p))
  have hK1 : ∀ p, h p = 0 ∨ p ∈ startSet χ → K 1 p = G p := fun p hp => LinearEquiv.ext fun v => by
    rw [hFG]
    refine (frameMul_apply F _ (bijective_of_det_pos (hdet 1 p)) v).trans ?_
    rcases hp with hp | hp
    · rw [hHf p hp]
    · rw [hHχ 1 p hp, hfχ p hp]
  have hrc : Continuous fun q : unitInterval × M => rotor (H q) := continuous_rotor.comp hHc
  refine ⟨K 1, ⟨δ, hδ, K, continuous_frameMul_family (T := unitInterval)
    (k := fun t p => rotor (H (t, p))) hFf hrc hdet, ?_, rfl, fun t => ⟨isFraming_frameMul hFf
      (hrc.comp (Continuous.prodMk_right t)) (hdet t), ?_, ?_⟩⟩, hK1⟩
  · exact funext fun p => frameMul_eq_self (by rw [hH0, rotor_one])
  · exact hFl.of_phases (.inr rfl) hh hN hα hH1 hHχ hHz hHθ (hGl.congr_surface hα (.inr rfl) hK1)
      (fun j τ hτ hτδ => hθα j τ hτ (hτδ.trans_le h3)) t
  · exact hFu.of_phases (.inl rfl) hh hN hβ hH1 hHχ hHz hHθ (hGu.congr_surface hβ (.inl rfl) hK1)
      (fun j τ hτ hτδ => hθβ j τ hτ (hτδ.trans_le h4)) t

end FurtherProofs.KuperbergFramed
