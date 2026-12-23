/-
Linear equations that are attached a little farther out to an end of a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.AttachedTerms
import Canon.Lemmas.FloerApplications.Taubes.Systems.FrameSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.GluedSystems

/-!
# Equations that are attached a little farther out

A linear equation on the cylinder is attached to an end of a punctured surface.  If the distance
changes a little, then so does the new equation, and its sign stays the same.

## Main result

* `FarFloer.Taubes.SurfaceEnds.AreSigns.eventually_attach_eq`: **the sign does not change.**
-/

universe u

open Complex EmbeddedContact Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

/-- Functions on the cylinder that are constant far out change little if the time changes little. -/
private theorem eventually_norm_sub_le {V : Type*} [NormedAddCommGroup V] {f : ℝ × ℝ → V}
    (hf : Continuous f) (hp : ∀ s t, f (s, t + 1) = f (s, t)) {R : ℝ}
    (h : ∀ (σ : ℤˣ) (s s' t : ℝ), R ≤ σ * s → R ≤ σ * s' → f (s, t) = f (s', t)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ x : ℝ in 𝓝 0, ∀ s t, ‖f (s + x, t) - f (s, t)‖ ≤ ε := by
  have h1 : ∀ᶠ x : ℝ in 𝓝 0, ∀ p ∈ Icc (-(R + 1)) (R + 1) ×ˢ Icc (0 : ℝ) 1,
      ‖f (p.1 + x, p.2) - f p‖ ≤ ε :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun p _ => by
      have h1 : Continuous fun x : ℝ × ℝ × ℝ => ‖f (x.2.1 + x.1, x.2.2) - f x.2‖ := by fun_prop
      exact h1.continuousAt.eventually_le_const (by simpa)
  filter_upwards [h1, Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with x h1 h2 s t
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at h2
  have h3 (τ : ℤˣ) (hs : R + 1 ≤ τ * s) : ‖f (s + x, t) - f (s, t)‖ ≤ ε := by
    rw [h τ (s + x) s t ?_ (by linarith), sub_self, norm_zero]
    · exact hε.le
    · obtain rfl | rfl := Int.units_eq_one_or τ <;> simp at hs ⊢ <;> linarith
  rcases le_or_gt (R + 1) s with h4 | h4
  · exact h3 1 (by simpa)
  rcases le_or_gt s (-(R + 1)) with h5 | h5
  · exact h3 (-1) (by simp; linarith)
  · have h6 : Periodic (fun t => f (s + x, t) - f (s, t)) 1 := fun t => by simp only [hp]
    obtain ⟨t', ht', e⟩ := h6.exists_mem_Ico₀ one_pos t
    exact (congrArg (‖·‖) e).trans_le (h1 (s, t') ⟨⟨h5.le, h4.le⟩, Ico_subset_Icc_self ht'⟩)

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ}

variable (σ) in
/-- A function on the cylinder, read on the end at `p`. -/
private def onEnd (p : v.Domain) (x : ℝ) (f : ℝ × ℝ → ℂ) : v.Domain → ℂ :=
  indicator (chartAt ℂ p).source fun z =>
    f ((endCoordinate v p (σ p) z).re - (σ p : ℤ) * x, (endCoordinate v p (σ p) z).im)

variable [CompactSpace v.Domain] [T2Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {l : v.Domain → ℤ}
  {Y : v.Domain → ℂ} {hY : IsSurfaceField v σ l Y} {R₀ : ℝ}

namespace SurfaceEnds

section Functions

variable (W : SurfaceEnds hY R₀) {k : v.punctures} {f : ℝ × ℝ → ℂ} (hf : Continuous f)
  (hp : ∀ s t, f (s, t + 1) = f (s, t)) {b x : ℝ} (hb : 0 < b) (h0 : ∀ s t, b ≤ |s| → f (s, t) = 0)

include W hf hp hb h0

private theorem memLp_onEnd (hx : R₀ + 3 + 4 * b ≤ x) :
    MemLp (fun z : surface v => onEnd σ k x f z) 2 (surfaceMetric hY).volume := by
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, R₀ + 2 * r + 3 = x := ⟨(x - (R₀ + 3)) / 2, by ring⟩
  have hr : b ≤ r / 2 := by linarith
  have h1 := W.coeFn_glueF_inr (k := k) (r := ⟨r, (by linarith : 0 < r)⟩)
    (memLp_onCylinder_of_continuous hf h0) hp fun s t h => h0 s t (hr.trans h)
  rw [← W.volume_eq]
  exact (Lp.memLp _).ae_eq h1

/-- The functions on an end change little if they are moved by little. -/
private theorem eventually_norm_squareVector_sub_le (hx : R₀ + 12 + 4 * b ≤ x) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ y in 𝓝 x,
      ‖squareVector hY (onEnd σ k y f) - squareVector hY (onEnd σ k x f)‖ ≤ ε := by
  let ψ (p : ℝ × ℝ) : ℂ := (max 0 (b + 2 - |p.1|) : ℝ)
  have hψ0 (s t : ℝ) (h : b + 2 ≤ |s|) : ψ (s, t) = 0 := by
    simp [ψ, max_eq_left (sub_nonpos.2 h)]
  have h1 := W.memLp_onEnd (k := k) (f := ψ) (by fun_prop) (fun _ _ => rfl) (by linarith) hψ0
    (x := x) (by linarith)
  obtain ⟨C, hC⟩ : ∃ C, C = ‖squareVector hY (onEnd σ k x ψ)‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := hC ▸ norm_nonneg _
  have h0' (τ : ℤˣ) (s t : ℝ) (h : b ≤ τ * s) : f (s, t) = 0 := h0 s t (by
    obtain rfl | rfl := Int.units_eq_one_or τ
    · exact (h.trans_eq (by simp)).trans (le_abs_self s)
    · exact (h.trans_eq (by simp)).trans (neg_le_abs s))
  have hε' : 0 < ε / (C + 1) := by positivity
  have h2 := eventually_norm_sub_le hf hp (fun τ s s' t h h' => (h0' τ s t h).trans
    (h0' τ s' t h').symm) hε'
  have h3 : Tendsto (fun y => ((σ k.1 : ℤ) : ℝ) * (x - y)) (𝓝 x) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h3.eventually h2, Metric.ball_mem_nhds x one_pos] with y h2 hy
  rw [Metric.mem_ball, dist_comm, Real.dist_eq] at hy
  have h4 := W.memLp_onEnd (k := k) hf hp hb h0 (x := x) (by linarith)
  have h5 := W.memLp_onEnd (k := k) hf hp hb h0 (x := y) (by linarith [(abs_lt.1 hy).2])
  have h6 : ‖squareVector hY (onEnd σ k y f) - squareVector hY (onEnd σ k x f)‖ ≤
      ε / (C + 1) * ‖squareVector hY (onEnd σ k x ψ)‖ := by
    rw [squareVector, squareVector, squareVector, dif_pos h4, dif_pos h5, dif_pos h1]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [h4.coeFn_toLp, h5.coeFn_toLp, h1.coeFn_toLp, Lp.coeFn_sub (h5.toLp _)
      (h4.toLp _)] with z h4 h5 h1 h6
    rw [h6, Pi.sub_apply, h4, h5, h1]
    by_cases hz : (z : v.Domain) ∈ (chartAt ℂ k.1).source
    · simp only [onEnd, indicator_of_mem hz]
      set s := (endCoordinate v k.1 (σ k.1) z).re - ((σ k.1 : ℤ) : ℝ) * x
      have h7 : (endCoordinate v k.1 (σ k.1) z).re - ((σ k.1 : ℤ) : ℝ) * y =
          s + σ k.1 * (x - y) := by ring
      rw [h7]
      rcases le_or_gt (b + 1) |s| with h8 | h8
      · have h9 : |((σ k.1 : ℤ) : ℝ) * (x - y)| < 1 := by rwa [abs_sign_mul]
        have h10 := abs_sub_abs_le_abs_sub s (-(((σ k.1 : ℤ) : ℝ) * (x - y)))
        rw [abs_neg, sub_neg_eq_add] at h10
        rw [h0 _ _ (by linarith), h0 _ _ (by linarith), sub_self, norm_zero]
        positivity
      · refine (h2 _ _).trans (le_mul_of_one_le_right hε'.le ?_)
        have h9 : 1 ≤ max 0 (b + 2 - |s|) := le_max_of_le_right (by linarith)
        exact (h9.trans (Real.le_norm_self _)).trans_eq (norm_real _).symm
    · simp [onEnd, hz]
  refine h6.trans ?_
  rw [← hC, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end Functions

variable {W : SurfaceEnds hY R₀}
  {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) → BorderFunction CylinderSobolev CylinderSquare}
  {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2} {R : Type*} [LinearOrder R] {r : v.Domain → R}
  {τ : (v.punctures → Loop) → principalOperators hY →
    BorderFunction (MetricBundle.trivial W.metric ℂ).jets (Lp ℂ 2 W.metric.volume)} {c : ℤ}

/-- **The sign does not change** if a system is attached a little farther out. -/
theorem AreSigns.eventually_attach_eq (hτ : W.AreSigns σ₀ d r τ) {ℓ : CylinderSystem}
    (hℓ : ℓ.IsRegular) {S : SurfaceSystem v} {κ b x₀ x : ℝ} (hκ : 0 < κ) {p : v.Domain}
    (hp : p ∈ v.punctures) (h : ∀ y ≥ x₀, (S.attach σ l p y ℓ).IsRegular hY κ) (hb : 0 < b)
    (hℓb : ∀ f ∈ range ℓ.border.unknown ∪ range ℓ.border.equation, Continuous f ∧
      (∀ s t, f (s, t + 1) = f (s, t)) ∧ ∀ s t, b ≤ |s| → f (s, t) = 0)
    (hb' : R₀ + 12 + 4 * b ≤ x₀) (hx : x₀ ≤ x) : ∀ᶠ y in 𝓝 x, x₀ ≤ y →
      W.signBy τ c (S.attach σ l p y ℓ) = W.signBy τ c (S.attach σ l p x ℓ) := by
  obtain ⟨ε, hε, e⟩ := hτ.exists_of_norm_sub_le (S.border.m + ℓ.border.m)
    (S.border.n + ℓ.border.n) hκ
  obtain ⟨R₁, hR₁⟩ := hℓ.exists_eq
  have h1 := eventually_norm_sub_le hℓ.continuous hℓ.periodic (fun τ s s' t h h' =>
    (hR₁ τ s t h).trans (hR₁ τ s' t h').symm) hε
  have h2 : Tendsto (fun y => ((σ p : ℤ) : ℝ) * (x - y)) (𝓝 x) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h3 (i : Fin ℓ.border.m) := W.eventually_norm_squareVector_sub_le (k := ⟨p, hp⟩)
    (f := fun q => conj (exp (2 * Real.pi * l p * q.2 * I)) * ℓ.border.unknown i q) (x := x)
    ((continuous_conj.comp (by fun_prop)).mul (hℓb _ (.inl ⟨i, rfl⟩)).1) (fun s t => by
      have h3 : 2 * Real.pi * l p * (t + 1 : ℝ) * I = 2 * Real.pi * l p * t * I +
          l p * (2 * Real.pi * I) := by
        push_cast
        ring
      rw [(hℓb _ (.inl ⟨i, rfl⟩)).2.1, h3, exp_add, exp_int_mul_two_pi_mul_I, mul_one]) hb
    (fun s t h => by rw [(hℓb _ (.inl ⟨i, rfl⟩)).2.2 s t h, mul_zero]) (by linarith) hε
  have h4 (i : Fin ℓ.border.n) := W.eventually_norm_squareVector_sub_le (k := ⟨p, hp⟩)
    (f := ℓ.border.equation i) (x := x) (hℓb _ (.inr ⟨i, rfl⟩)).1 (hℓb _ (.inr ⟨i, rfl⟩)).2.1 hb
      (hℓb _ (.inr ⟨i, rfl⟩)).2.2 (by linarith) hε
  filter_upwards [h2.eventually h1, eventually_all.2 h3, eventually_all.2 h4] with y h1 h3 h4 hy
  refine (e (S.attach σ l p x ℓ).limit (S.attach σ l p x ℓ).term (S.attach σ l p y ℓ).term
    (S.attach σ l p x ℓ).border.unknown (S.attach σ l p y ℓ).border.unknown
    (S.attach σ l p x ℓ).border.equation (S.attach σ l p y ℓ).border.equation (h x hx)
    (h y hy).isBoundedTerm (fun z hz P => (h y hy).norm_le z P hz) (h y hy).hasEndLoops
    (fun z hz => ContinuousLinearMap.opNorm_le_bound _ hε.le fun q => ?_)
    (fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i)
    fun i => Fin.addCases (fun i => ?_) (fun i => ?_) i).2
  · by_cases hz : z ∈ (chartAt ℂ p).source
    · set ζ := endCoordinate v p (σ p) z with hζ
      have h5 : ζ.re - ((σ p : ℤ) : ℝ) * x + (σ p : ℤ) * (x - y) = ζ.re - (σ p : ℤ) * y := by ring
      have h6 : endTurn v p (σ p) (l p) z * ((S.attach σ l p y ℓ).term z -
          (S.attach σ l p x ℓ).term z) q = -(ℓ.term (ζ.re - (σ p : ℤ) * x + (σ p : ℤ) * (x - y),
            ζ.im) - ℓ.term (ζ.re - (σ p : ℤ) * x, ζ.im)) q.1 := by
        rw [h5, sub_apply, sub_apply]
        linear_combination S.endTurn_mul_term_attach (ℓ := ℓ) y hz q -
          S.endTurn_mul_term_attach (ℓ := ℓ) x hz q
      have h7 := congrArg norm h6
      rw [norm_mul, norm_endTurn, one_mul, norm_neg] at h7
      rw [h7]
      exact (ContinuousLinearMap.le_of_opNorm_le _ (h1 _ _) _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le q) hε.le)
    · rw [S.term_attach_eq fun h => absurd h hz, S.term_attach_eq fun h => absurd h hz, sub_self,
        zero_apply, norm_zero]
      positivity
  · have h5 (y : ℝ) : (S.attach σ l p y ℓ).border.unknown (Fin.castAdd _ i) = S.border.unknown i :=
      Fin.append_left _ _ i
    rw [h5, h5, sub_self, norm_zero]
    exact hε.le
  · have h5 (y : ℝ) : (S.attach σ l p y ℓ).border.unknown (Fin.natAdd _ i) = onEnd σ p y fun q =>
        conj (exp (2 * Real.pi * l p * q.2 * I)) * ℓ.border.unknown i q := Fin.append_right _ _ i
    rw [h5, h5]
    exact h3 i
  · have h5 (y : ℝ) : (S.attach σ l p y ℓ).border.equation (Fin.castAdd _ i) =
        S.border.equation i := Fin.append_left _ _ i
    rw [h5, h5, sub_self, norm_zero]
    exact hε.le
  · have h5 (y : ℝ) : (S.attach σ l p y ℓ).border.equation (Fin.natAdd _ i) = onEnd σ p y
        (ℓ.border.equation i) := Fin.append_right _ _ i
    rw [h5, h5]
    exact h4 i

end SurfaceEnds

end FarFloer.Taubes
