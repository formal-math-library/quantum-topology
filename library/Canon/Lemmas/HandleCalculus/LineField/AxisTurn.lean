/-
The turnings about the two sides of a triple line under a change of charts along it.
-/
import Canon.Lemmas.HandleCalculus.LineField.AxisStereo
import Canon.Lemmas.HandleCalculus.LineField.TwoPointTurn
import Canon.Lemmas.HandleCalculus.LineField.TriangleWinding
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Convex.Topology

/-!
# Turnings at a triple line in two charts

Let an injective map of a ball, homogeneous and commuting with translations along the line, carry
the graphs of sign `σ` at a triple line to those of sign `η σ`.  Read in the plane it is an
injection that permutes the two sides.  So there is an integer `m`, by which it multiplies the
turning of a small loop, such that from one side to a point near the first sheet the turning about
the other side exceeds `m` times itself by as much on either side.

## Main results

* `HandleCalculus.LineField.exists_axis_turn`: the two curves and the loop.
-/

noncomputable section

open Set Metric Filter Topology
open scoped Real

namespace HandleCalculus.LineField

/-- The turning of the side coordinate of sign `σ` along a curve. -/
def axisSideTurn (σ : ℝ) (γ : unitInterval → Fin 4 → ℝ) : ℝ :=
  (Complex.logChange fun t => axisSideCoord σ (γ t)).im

/-- A turning is the change of the principal argument up to full turns. -/
theorem exists_turn_eq {γ : unitInterval → ℂ} (hγ : Continuous γ) (h0 : ∀ t, γ t ≠ 0) :
    ∃ n : ℤ, (Complex.logChange γ).im =
      Complex.arg (γ 1) - Complex.arg (γ 0) + n * (2 * π) := by
  obtain ⟨l, hl, hle⟩ := Complex.exists_continuous_log_of_ne_zero hγ h0
  have key : ∀ t, ∃ n : ℤ, (l t).im = Complex.arg (γ t) + n * (2 * π) := fun t => by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      ((hle t).trans (Complex.exp_log (h0 t)).symm)
    exact ⟨n, by rw [hn]; simp [Complex.log_im]⟩
  obtain ⟨n, hn⟩ := key 1
  obtain ⟨n', hn'⟩ := key 0
  refine ⟨n - n', ?_⟩
  rw [Complex.logChange_eq hl hle, Complex.sub_im, hn, hn']
  push_cast
  ring

/-- A positive factor does not change a turning. -/
theorem turn_pos_mul {γ : unitInterval → ℂ} {r : unitInterval → ℝ} (hγ : Continuous γ)
    (h0 : ∀ t, γ t ≠ 0) (hr : Continuous r) (hr0 : ∀ t, 0 < r t) :
    (Complex.logChange fun t => r t • γ t).im = (Complex.logChange γ).im := by
  have hrc : Continuous fun t => (r t : ℂ) := Complex.continuous_ofReal.comp hr
  have hne : ∀ t, (r t : ℂ) ≠ 0 := fun t => Complex.ofReal_ne_zero.2 (hr0 t).ne'
  simp only [Complex.real_smul]
  rw [Complex.logChange_mul hrc hne hγ h0,
    Complex.logChange_of_mem_slitPlane hrc fun t => Complex.ofReal_mem_slitPlane.2 (hr0 t)]
  simp [Complex.log_im, Complex.arg_ofReal_of_nonneg (hr0 1).le,
    Complex.arg_ofReal_of_nonneg (hr0 0).le]

/-- The turning over a curve of the plane, by the point it turns about. -/
theorem turn_axisStereoInv {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {u : unitInterval → ℂ}
    (hu : Continuous u) (hne : ∀ t, u t ≠ (-σ * wingRoot : ℝ)) :
    (Complex.logChange fun t => axisSideCoord σ (axisStereoInv (u t))).im =
      (Complex.logChange fun t => u t - (-σ * wingRoot : ℝ)).im +
        (Complex.arg (axisSideCoord σ (axisStereoInv (u 1)) / (u 1 + σ * wingRoot)) -
          Complex.arg (axisSideCoord σ (axisStereoInv (u 0)) / (u 0 + σ * wingRoot))) := by
  set ρ := fun t => axisSideCoord σ (axisStereoInv (u t)) / (u t + σ * wingRoot)
  have hs : ∀ t, ρ t ∈ Complex.slitPlane := fun t =>
    (axisSideCoord_div_mem_slitPlane hσ).2 (hne t)
  have he : ∀ t, u t - (-σ * wingRoot : ℝ) = u t + σ * wingRoot := fun t => by
    push_cast; ring
  have hd : ∀ t, u t + σ * wingRoot ≠ 0 := fun t => by
    rw [← he]; exact sub_ne_zero.2 (hne t)
  have hρ : Continuous ρ :=
    ((continuous_axisSideCoord σ).comp (continuous_axisStereoInv.comp hu)).div
      (hu.add continuous_const) hd
  rw [show (fun t => axisSideCoord σ (axisStereoInv (u t))) =
      fun t => (u t + σ * wingRoot) * ρ t from funext fun t => (mul_div_cancel₀ _ (hd t)).symm,
    show (fun t => u t - (-σ * wingRoot : ℝ)) = fun t => u t + σ * wingRoot from funext he,
    Complex.logChange_mul (γ := fun t => u t + σ * wingRoot) (hu.add continuous_const) hd hρ
      fun t => Complex.slitPlane_ne_zero (hs t),
    Complex.logChange_of_mem_slitPlane hρ hs]
  simp [Complex.log_im, ρ]

/-- At real points other than its zero the factor is positive. -/
theorem arg_axisSideCoord_div_ofReal {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ}
    (hx : x ≠ -σ * wingRoot) :
    Complex.arg (axisSideCoord σ (axisStereoInv x) / ((x : ℂ) + σ * wingRoot)) = 0 := by
  have hs := (axisSideCoord_div_mem_slitPlane hσ (w := (x : ℂ))).2
    (fun e => hx (Complex.ofReal_injective e))
  have him : (axisSideCoord σ (axisStereoInv x) / ((x : ℂ) + σ * wingRoot)).im = 0 := by
    simp [axisSideCoord_axisStereoInv, Complex.div_im, -Complex.real_smul, Complex.smul_im]
  refine Complex.arg_eq_zero_iff.2 ⟨?_, him⟩
  rcases Complex.mem_slitPlane_iff.1 hs with h | h
  · exact h.le
  · exact absurd him h

/-- Beyond the unit circle the two side coordinates agree. -/
theorem axisSideCoord_axisStereoInv_far {w : ℂ} (hw : 1 ≤ ‖w‖) (σ σ' : ℝ) :
    axisSideCoord σ (axisStereoInv w) = axisSideCoord σ' (axisStereoInv w) := by
  have : 1 ≤ Complex.normSq w := by rw [Complex.normSq_eq_norm_sq]; nlinarith
  simp [axisSideCoord_axisStereoInv, max_eq_left (show 1 - Complex.normSq w ≤ 0 by linarith)]

/-- The argument of the side coordinate over the other side's point. -/
theorem arg_axisSideCoord_wing {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Complex.arg (axisSideCoord σ (axisStereoInv (σ * wingRoot : ℝ))) =
      if σ = 1 then 0 else π := by
  obtain ⟨ha0, ha1, -⟩ := wingRoot_spec
  set q := axisSideCoord σ (axisStereoInv (σ * wingRoot : ℝ))
  have hi : 0 < (Complex.normSq (σ * wingRoot : ℝ) + 1)⁻¹ :=
    inv_pos.2 (by linarith [Complex.normSq_nonneg ((σ * wingRoot : ℝ) : ℂ)])
  have hM : 0 ≤ max 0 (1 - Complex.normSq (σ * wingRoot : ℝ)) := le_max_left _ _
  have him : q.im = 0 := by
    simp [q, axisSideCoord_axisStereoInv, -Complex.real_smul, Complex.smul_im]
  rcases hσ with rfl | rfl
  · rw [if_pos rfl, Complex.arg_eq_zero_iff]
    refine ⟨?_, him⟩
    simp only [q, axisSideCoord_axisStereoInv, Complex.smul_re, smul_eq_mul, one_mul,
      Complex.ofReal_re] at hi hM ⊢
    exact mul_nonneg hi.le (by linarith)
  · rw [if_neg (by norm_num), Complex.arg_eq_pi_iff]
    refine ⟨?_, him⟩
    simp only [q, axisSideCoord_axisStereoInv, Complex.smul_re, smul_eq_mul, neg_one_mul,
      Complex.ofReal_re] at hi hM ⊢
    exact mul_neg_of_pos_of_neg hi (by linarith)

variable {ρ c η : ℝ} {Y : (Fin 4 → ℝ) → Fin 4 → ℝ}

/-- **Turnings at a triple line in two charts.**  The map multiplies the turning of a loop by `m`,
and the excesses of the curves from the two sides to one point far out agree. -/
theorem exists_axis_turn (hc : c ≠ 0) (hρ : 0 < ρ) (hη : η = 1 ∨ η = -1)
    (hYc : ContinuousOn Y (closedBall 0 ρ)) (hYi : InjOn Y (closedBall 0 ρ))
    (hYh : ∀ y ∈ closedBall (0 : Fin 4 → ℝ) ρ, ∀ k ∈ Icc (0 : ℝ) 1, Y (k • y) = k • Y y)
    (hYe : ∀ y k, y ∈ closedBall (0 : Fin 4 → ℝ) ρ →
      y + k • ![0, 1, 0, 0] ∈ closedBall (0 : Fin 4 → ℝ) ρ →
        Y (y + k • ![0, 1, 0, 0]) = Y y + (c * k) • ![0, 1, 0, 0])
    (hzero : ∀ p ∈ closedBall (0 : Fin 4 → ℝ) ρ, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (axisSideCoord σ p = 0 ↔ axisSideCoord (η * σ) (Y p) = 0)) :
    ∃ m : ℤ,
      (∃ θ : unitInterval → Fin 4 → ℝ, Continuous θ ∧ θ 0 = θ 1 ∧
        (∀ t, θ t ∈ closedBall 0 ρ ∧ axisSideCoord 1 (θ t) ≠ 0) ∧
        axisSideTurn 1 θ = 2 * π ∧ axisSideTurn η (fun t => Y (θ t)) = m * (2 * π)) ∧
      ∀ᶠ R : ℝ in atTop, ∃ α β : unitInterval → Fin 4 → ℝ,
        Continuous α ∧ Continuous β ∧
        (∀ t, α t ∈ closedBall 0 ρ ∧ axisSideCoord 1 (α t) ≠ 0) ∧
        (∀ t, β t ∈ closedBall 0 ρ ∧ axisSideCoord (-1) (β t) ≠ 0) ∧
        axisSideCoord (-1) (α 0) = 0 ∧ axisSideCoord 1 (β 0) = 0 ∧
        α 1 = ρ • axisStereoInv R ∧ β 1 = ρ • axisStereoInv R ∧
        axisSideTurn η (fun t => Y (α t)) - m * axisSideTurn 1 α =
          axisSideTurn (η * -1) (fun t => Y (β t)) - m * axisSideTurn (-1) β := by
  obtain ⟨ha0, ha1, -⟩ := wingRoot_spec
  set a := wingRoot
  have hmem : ∀ w, ρ • axisStereoInv w ∈ closedBall (0 : Fin 4 → ℝ) ρ := fun w => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (norm_axisStereoInv_le w)
  have hcr : ∀ (r : ℝ) p, crossPart (r • p) = r • crossPart p := fun r p => by
    ext i; fin_cases i <;> simp [crossPart]
  have hsmul : ∀ σ w, axisSideCoord σ (ρ • axisStereoInv w) =
      ρ • axisSideCoord σ (axisStereoInv w) :=
    fun σ w => axisSideCoord_of_crossPart hρ.le (hcr ρ _) σ
  have hne : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ {w : ℂ}, w ≠ (-σ * a : ℝ) →
      axisSideCoord σ (axisStereoInv w) ≠ 0 := fun {σ} hσ {w} hw e => by
    have := Complex.slitPlane_ne_zero ((axisSideCoord_div_mem_slitPlane hσ).2 hw)
    simp [e] at this
  have hη1 : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → (η * σ = 1 ∨ η * σ = -1) := fun hσ => by
    rcases hη with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
  -- the map in the plane
  let p : ℂ → Fin 4 → ℝ := fun w => Y (ρ • axisStereoInv w)
  let φ : ℂ → ℂ := fun w => axisStereo (p w)
  have hpc : Continuous p :=
    hYc.comp_continuous (continuous_axisStereoInv.const_smul ρ) hmem
  have hden : ∀ w, 0 < axisDen (p w) := fun w => by
    rw [axisDen_pos_iff]
    rintro ⟨e1, e2⟩
    have h1 : w = (-1 * a : ℝ) := by
      by_contra hw
      refine hne (.inl rfl) hw ?_
      have := (hzero _ (hmem w) 1 (.inl rfl)).2
        (by rcases hη with rfl | rfl <;> simpa [p] using by assumption)
      rw [hsmul] at this
      exact (smul_eq_zero.1 this).resolve_left hρ.ne'
    refine hne (σ := -1) (.inr rfl) (w := w) (fun e => ?_) ?_
    · rw [h1] at e
      have := Complex.ofReal_injective e
      linarith
    · have := (hzero _ (hmem w) (-1) (.inr rfl)).2
        (by rcases hη with rfl | rfl <;> simpa [p] using by assumption)
      rw [hsmul] at this
      exact (smul_eq_zero.1 this).resolve_left hρ.ne'
  choose t ht hcross using fun w => exists_crossPart_eq (hden w)
  have hS : ∀ τ w, axisSideCoord τ (p w) = t w • axisSideCoord τ (axisStereoInv (φ w)) :=
    fun τ w => axisSideCoord_of_crossPart (ht w).le (hcross w) τ
  have hφc : Continuous φ := continuousOn_axisStereo.comp_continuous hpc hden
  have hφi : Function.Injective φ := fun w w' e => by
    have h1 : crossPart (p w) = (t w / t w') • crossPart (p w') := by
      rw [hcross w, hcross w', smul_smul, div_mul_cancel₀ _ (ht w').ne', show axisStereo (p w) =
        axisStereo (p w') from e]
    have h2 := crossPart_eq_of_map hc hρ hYi hYh hYe (hmem w) (hmem w')
      (div_pos (ht w) (ht w')).le h1
    rw [hcr, hcr, smul_comm] at h2
    have h3 := smul_right_injective _ hρ.ne' h2
    have h4 : crossPart (axisStereoInv w) = (1 : ℝ) • crossPart (axisStereoInv w) := by
      rw [one_smul]
    rw [← axisStereo_of_crossPart one_pos h4, axisStereo_of_crossPart (div_pos (ht w) (ht w')) h3]
  have hφz : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → φ (-σ * a : ℝ) = (-(η * σ) * a : ℝ) := fun {σ} hσ => by
    by_contra hw
    have h0 := (hzero _ (hmem (-σ * a : ℝ)) σ hσ).1
      (by rw [hsmul, (axisSideCoord_div_mem_slitPlane (w := 0) hσ).1, smul_zero])
    rw [show Y _ = p _ from rfl, hS] at h0
    exact hne (hη1 hσ) hw ((smul_eq_zero.1 h0).resolve_left (ht _).ne')
  have hφne : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ {w : ℂ}, w ≠ (-σ * a : ℝ) →
      φ w ≠ (-(η * σ) * a : ℝ) := fun {σ} hσ {w} hw e => hw (hφi (e.trans (hφz hσ).symm))
  -- the turnings along a curve of the plane
  have hsrc : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ {u : unitInterval → ℂ}, Continuous u →
      (∀ s, u s ≠ (-σ * a : ℝ)) →
      axisSideTurn σ (fun s => ρ • axisStereoInv (u s)) =
        (Complex.logChange fun s => u s - (-σ * a : ℝ)).im +
          (Complex.arg (axisSideCoord σ (axisStereoInv (u 1)) / (u 1 + σ * a)) -
            Complex.arg (axisSideCoord σ (axisStereoInv (u 0)) / (u 0 + σ * a))) := by
    intro σ hσ u hu hu0
    rw [axisSideTurn, show (fun s => axisSideCoord σ (ρ • axisStereoInv (u s))) =
        fun s => ρ • axisSideCoord σ (axisStereoInv (u s)) from funext fun s => hsmul σ _,
      turn_pos_mul (γ := fun s => axisSideCoord σ (axisStereoInv (u s))) (r := fun _ => ρ)
        ((continuous_axisSideCoord σ).comp (continuous_axisStereoInv.comp hu))
        (fun s => hne hσ (hu0 s)) continuous_const (fun _ => hρ), turn_axisStereoInv hσ hu hu0]
  have htgt : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ {u : unitInterval → ℂ}, Continuous u →
      (∀ s, u s ≠ (-σ * a : ℝ)) →
      axisSideTurn (η * σ) (fun s => p (u s)) =
        (Complex.logChange fun s => φ (u s) - φ (-σ * a : ℝ)).im +
          (Complex.arg (axisSideCoord (η * σ) (axisStereoInv (φ (u 1))) /
              (φ (u 1) + (η * σ : ℝ) * a)) -
            Complex.arg (axisSideCoord (η * σ) (axisStereoInv (φ (u 0))) /
              (φ (u 0) + (η * σ : ℝ) * a))) := by
    intro σ hσ u hu hu0
    have hS' : ∀ s, axisSideCoord (η * σ) (axisStereoInv (φ (u s))) =
        (t (u s))⁻¹ • axisSideCoord (η * σ) (p (u s)) := fun s => by
      rw [hS, inv_smul_smul₀ (ht _).ne']
    have hS0 : ∀ s, axisSideCoord (η * σ) (axisStereoInv (φ (u s))) ≠ 0 := fun s =>
      hne (hη1 hσ) (hφne hσ (hu0 s))
    have htc : Continuous fun s => t (u s) := by
      have h1 : Continuous fun s => ‖axisSideCoord (η * σ) (p (u s))‖ /
          ‖axisSideCoord (η * σ) (axisStereoInv (φ (u s)))‖ :=
        (((continuous_axisSideCoord _).comp (hpc.comp hu)).norm).div
          (((continuous_axisSideCoord _).comp
            (continuous_axisStereoInv.comp (hφc.comp hu))).norm) fun s => norm_ne_zero_iff.2 (hS0 s)
      refine h1.congr fun s => ?_
      rw [hS, norm_smul, Real.norm_of_nonneg (ht _).le,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (hS0 s))]
    rw [axisSideTurn, show (fun s => axisSideCoord (η * σ) (p (u s))) =
        fun s => t (u s) • axisSideCoord (η * σ) (axisStereoInv (φ (u s))) from
        funext fun s => hS _ _,
      turn_pos_mul (γ := fun s => axisSideCoord (η * σ) (axisStereoInv (φ (u s))))
        ((continuous_axisSideCoord _).comp
        (continuous_axisStereoInv.comp (hφc.comp hu))) hS0 htc (fun s => ht _),
      turn_axisStereoInv (u := fun s => φ (u s)) (hη1 hσ) (hφc.comp hu) (fun s => hφne hσ (hu0 s)),
      hφz hσ]
  -- the loop
  let u₀ : unitInterval → ℂ := fun s =>
    ((-a : ℝ) : ℂ) + a * Complex.exp (2 * π * Complex.I * s)
  have hu₀ : Continuous u₀ := by fun_prop
  have hu₀n : ∀ s, ‖u₀ s - (-(1 : ℝ) * a : ℝ)‖ = a := fun s => by
    simp [u₀, Complex.norm_exp, abs_of_pos ha0]
  have hu₀ne : ∀ s, u₀ s ≠ (-(1 : ℝ) * a : ℝ) := fun s e => by
    have := hu₀n s
    rw [e, sub_self, norm_zero] at this
    exact ha0.ne this
  have hu₀1 : u₀ 1 = u₀ 0 := by simp [u₀, Complex.exp_two_pi_mul_I]
  have hu₀t : (Complex.logChange fun s => u₀ s - (-(1 : ℝ) * a : ℝ)).im = 2 * π := by
    rw [show (fun s => u₀ s - (-(1 : ℝ) * a : ℝ)) =
        fun s : unitInterval => (a : ℂ) * Complex.exp (2 * π * Complex.I * s) from
        funext fun s => by simp [u₀],
      Complex.logChange_const_mul (γ := fun s : unitInterval => Complex.exp (2 * π * Complex.I * s))
        (Complex.ofReal_ne_zero.2 ha0.ne') (by fun_prop)
        fun s => Complex.exp_ne_zero _, Complex.logChange_exp_two_pi]
    simp
  have hdeg : ∀ {r : ℝ} {m : ℤ}, a < r → (∀ (z : ℂ) (γ : unitInterval → ℂ), Continuous γ →
      γ 0 = γ 1 → (∀ t, γ t - z ∈ ball (0 : ℂ) r \ {0}) →
        (Complex.logChange fun t => φ (γ t) - φ z).im =
          m * (Complex.logChange fun t => γ t - z).im) →
      axisSideTurn η (fun s => p (u₀ s)) = m * (2 * π) := fun {r m} hr hm => by
    have h := htgt (σ := 1) (.inl rfl) hu₀ hu₀ne
    rw [mul_one] at h
    rw [h, hu₀1, sub_self, add_zero, hm _ u₀ hu₀ hu₀1.symm (fun s => ⟨mem_ball_zero_iff.2
      ((hu₀n s).trans_lt hr), sub_ne_zero.2 (hu₀ne s)⟩), hu₀t]
  obtain ⟨m, -, hm, -⟩ := Complex.exists_two_point_turn hφc hφi (R := 2) ha0 (by linarith)
  refine ⟨m, ⟨fun s => ρ • axisStereoInv (u₀ s), (continuous_axisStereoInv.comp hu₀).const_smul ρ,
    by simp only [hu₀1], fun s => ⟨hmem _, ?_⟩, ?_, hdeg (by linarith) hm⟩, ?_⟩
  · rw [hsmul]
    exact smul_ne_zero hρ.ne' (hne (.inl rfl) (hu₀ne s))
  · rw [hsrc (.inl rfl) hu₀ hu₀ne, hu₀1, sub_self, add_zero, hu₀t]
  -- far out
  obtain ⟨M, hM⟩ := (show IsCompact (segment ℝ (-(a : ℂ)) a) by
    rw [← convexHull_pair]
    exact ((finite_singleton _).insert _).isCompact_convexHull (𝕜 := ℝ)).exists_bound_of_continuousOn
    hφc.continuousOn
  have hbig : ∀ᶠ R : ℝ in atTop, max M 1 < ‖φ (R : ℂ)‖ := by
    have hlim : Tendsto (fun R : ℝ => p (R : ℂ)) atTop (𝓝 (Y (ρ • ![1, 0, 0, 0]))) := by
      refine (hYc _ (by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
        refine mul_le_of_le_one_right hρ.le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
        fin_cases i <;> simp)).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨tendsto_axisStereoInv_atTop.const_smul ρ, Eventually.of_forall fun R => hmem _⟩)
    set d := ρ • (![1, 0, 0, 0] : Fin 4 → ℝ)
    have hd : d ∈ closedBall (0 : Fin 4 → ℝ) ρ := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hρ.le]
      refine mul_le_of_le_one_right hρ.le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_)
      fin_cases i <;> simp
    set q := Y d
    have hq : ∀ τ : ℝ, τ = 1 ∨ τ = -1 → axisSideCoord (η * τ) q = 0 := fun τ hτ =>
      (hzero d hd τ hτ).1 (by simp [d, axisSideCoord, hρ.le, Complex.ext_iff])
    obtain ⟨hq2, hq3, hq0⟩ : q 2 = 0 ∧ q 3 = 0 ∧ 0 < q 0 := by
      have e1 := hq 1 (.inl rfl)
      have e2 := hq (-1) (.inr rfl)
      have hne0 : crossPart q ≠ (0 : ℝ) • crossPart q := fun e => by
        have := congrFun (crossPart_eq_of_map hc hρ hYi hYh hYe hd hd le_rfl e) 0
        simp [d, crossPart, hρ.ne'] at this
      have hb : axisSideCoord 1 q = 0 ∧ axisSideCoord (-1) q = 0 := by
        rcases hη with rfl | rfl <;> simp only [neg_mul_neg, one_mul, mul_one] at e1 e2 <;>
          first | exact ⟨e1, e2⟩ | exact ⟨e2, e1⟩
      simp [axisSideCoord, Complex.ext_iff] at hb
      have h2 : q 2 = 0 := by linarith [hb.1.1, hb.2.1]
      have h0 : 0 ≤ q 0 := by
        by_contra hlt
        have := hb.1.1
        rw [min_eq_right (not_le.1 hlt).le] at this
        linarith
      refine ⟨h2, hb.1.2, h0.lt_of_ne fun e => hne0 ?_⟩
      ext i; fin_cases i <;> simp [crossPart, h2, hb.1.2, ← e]
    set B := max M 1
    have hF : Continuous fun x : Fin 4 → ℝ =>
        Real.sqrt (x 0 ^ 2 + x 2 ^ 2 + x 3 ^ 2) + x 0 - B ^ 2 * axisDen x := by
      unfold axisDen; fun_prop
    have hFq : 0 < Real.sqrt (q 0 ^ 2 + q 2 ^ 2 + q 3 ^ 2) + q 0 - B ^ 2 * axisDen q := by
      simp [axisDen, hq2, hq3, Real.sqrt_sq hq0.le]
      linarith
    filter_upwards [((hF.tendsto q).comp hlim).eventually (lt_mem_nhds hFq)] with R hR
    have hn : ‖φ (R : ℂ)‖ ^ 2 = (Real.sqrt (p R 0 ^ 2 + p R 2 ^ 2 + p R 3 ^ 2) + p R 0) /
        axisDen (p R) := by
      rw [← Complex.normSq_eq_norm_sq]
      have hD := hden (R : ℂ)
      have hsq := Real.mul_self_sqrt
        (show 0 ≤ p R 0 ^ 2 + p R 2 ^ 2 + p R 3 ^ 2 by positivity)
      show Complex.normSq (axisStereo (p R)) = _
      rw [axisStereo, Complex.normSq_apply]
      simp
      field_simp
      rw [axisDen]
      nlinarith [hsq]
    have hB0 : (0 : ℝ) ≤ B := zero_le_one.trans (le_max_right M 1)
    refine (pow_lt_pow_iff_left₀ hB0 (norm_nonneg _) two_ne_zero).1 ?_
    rw [hn, lt_div_iff₀ (hden _)]
    simp only [Function.comp_apply] at hR
    linarith
  filter_upwards [hbig, eventually_gt_atTop (1 : ℝ)] with R hR hR1
  have hR' : 1 < ‖φ (R : ℂ)‖ := (le_max_right M 1).trans_lt hR
  obtain ⟨m', hodd, hm', hdiff⟩ :=
    Complex.exists_two_point_turn hφc hφi (R := R + 2) ha0 (by linarith)
  have hmm : m' = m := by
    have := (hdeg (by linarith) hm').symm.trans (hdeg (by linarith) hm)
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' this
  subst hmm
  let u : unitInterval → ℂ := fun s => ((a + (R - a) * s : ℝ) : ℂ)
  let v : unitInterval → ℂ := fun s => (((R - a) / 2 : ℝ) : ℂ) +
    ((R + a) / 2 : ℝ) * Complex.exp ((π * (1 - s) : ℝ) * Complex.I)
  have huc : Continuous u := by fun_prop
  have hvc : Continuous v := by fun_prop
  have hub : ∀ s : unitInterval, a ≤ a + (R - a) * s ∧ a + (R - a) * s ≤ R := fun s =>
    ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩
  have hun : ∀ s, u s - -(a : ℂ) ∈ ball (0 : ℂ) (R + 2) \ {0} := fun s => by
    obtain ⟨h1, h2⟩ := hub s
    simp only [u, sub_neg_eq_add, ← Complex.ofReal_add, Set.mem_sdiff, mem_ball_zero_iff,
      Complex.norm_real, Real.norm_eq_abs, mem_singleton_iff, Complex.ofReal_eq_zero]
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have hvn : ∀ s, v s - a ∈ ball (0 : ℂ) (R + 2) \ {0} := fun s => by
    set e := ((R + a) / 2 : ℝ) * Complex.exp ((π * (1 - s) : ℝ) * Complex.I)
    set x : ℂ := ((((R - a) / 2 - a) : ℝ) : ℂ)
    have he : ‖e‖ = (R + a) / 2 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
    have hve : v s - a = x + e := by simp only [v, x, e]; push_cast; ring
    have hx : ‖x‖ < (R + a) / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith, by linarith⟩
    refine ⟨mem_ball_zero_iff.2 ?_, fun h0 => ?_⟩
    · rw [hve]; linarith [norm_add_le x e]
    · rw [mem_singleton_iff, hve, add_eq_zero_iff_eq_neg] at h0
      rw [h0, norm_neg, he] at hx
      exact hx.false
  have hu1 : ∀ s, u s ≠ (-(1 : ℝ) * a : ℝ) := fun s e => (hun s).2 (by
    rw [mem_singleton_iff, e]; simp)
  have hv1 : ∀ s, v s ≠ (-(-1 : ℝ) * a : ℝ) := fun s e => (hvn s).2 (by
    rw [mem_singleton_iff, e]; simp)
  have e0 : u 0 = a ∧ u 1 = R ∧ v 0 = -(a : ℂ) ∧ v 1 = R := by
    refine ⟨by simp [u], by simp [u], ?_, ?_⟩ <;> simp [v, Complex.exp_pi_mul_I] <;> ring
  obtain ⟨eu0, eu1, ev0, ev1⟩ := e0
  refine ⟨fun s => ρ • axisStereoInv (u s), fun s => ρ • axisStereoInv (v s),
    (continuous_axisStereoInv.comp huc).const_smul ρ,
    (continuous_axisStereoInv.comp hvc).const_smul ρ,
    fun s => ⟨hmem _, by rw [hsmul]; exact smul_ne_zero hρ.ne' (hne (.inl rfl) (hu1 s))⟩,
    fun s => ⟨hmem _, by rw [hsmul]; exact smul_ne_zero hρ.ne' (hne (.inr rfl) (hv1 s))⟩,
    by simpa [eu0, hsmul, hρ.ne', a] using (axisSideCoord_div_mem_slitPlane (w := 0) (σ := -1) (.inr rfl)).1,
    by simpa [ev0, hsmul, hρ.ne', a] using (axisSideCoord_div_mem_slitPlane (w := 0) (σ := 1) (.inl rfl)).1,
    by simp only [eu1], by simp only [ev1], ?_⟩
  have hφa : φ a = (η * a : ℝ) ∧ φ (-(a : ℂ)) = (-η * a : ℝ) := by
    constructor
    · have := hφz (σ := -1) (.inr rfl); simpa using this
    · have := hφz (σ := 1) (.inl rfl); simpa using this
  have hne2 : η * a ≠ -η * a := fun e => by rcases hη with rfl | rfl <;> linarith
  have hsmallA : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 →
      |Complex.arg (axisSideCoord σ (axisStereoInv (φ R)) / (φ R + σ * a))| < π / 2 := fun hσ =>
    Complex.abs_arg_lt_pi_div_two_iff.2 (.inl (axisSideCoord_div_re_pos hσ hR'))
  have hD := hdiff R u v (by linarith) (by linarith)
    (fun x hx => (hM x hx).trans_lt ((le_max_left M 1).trans_lt hR)) huc eu0 eu1 hun hvc ev0 ev1 hvn
  set T := axisSideTurn η (fun s => p (u s)) - m' * axisSideTurn 1 (fun s => ρ • axisStereoInv (u s)) -
    (axisSideTurn (η * -1) (fun s => p (v s)) -
      m' * axisSideTurn (-1) (fun s => ρ • axisStereoInv (v s))) with hT
  suffices T = 0 by linarith [this]
  have hsmall : |T| < 2 * π := by
    have k1 := htgt (σ := 1) (.inl rfl) huc hu1
    have k2 := htgt (σ := -1) (.inr rfl) hvc hv1
    have k3 := hsrc (σ := 1) (.inl rfl) huc hu1
    have k4 := hsrc (σ := -1) (.inr rfl) hvc hv1
    rw [mul_one] at k1
    have z1 : Complex.arg (axisSideCoord η (axisStereoInv (η * a : ℝ)) /
        ((η * a : ℝ) + η * a)) = 0 :=
      arg_axisSideCoord_div_ofReal hη (by rwa [neg_mul] at hne2 ⊢)
    have z2 : Complex.arg (axisSideCoord (η * -1) (axisStereoInv (-η * a : ℝ)) /
        ((-η * a : ℝ) + (η * -1 : ℝ) * a)) = 0 :=
      arg_axisSideCoord_div_ofReal (hη1 (.inr rfl)) (by
        rw [show -(η * -1) * a = η * a by ring]; exact hne2.symm)
    have z3 : ∀ x : ℝ, -a < x → Complex.arg
        (axisSideCoord 1 (axisStereoInv x) / ((x : ℂ) + (1 : ℝ) * a)) = 0 := fun x hx =>
      arg_axisSideCoord_div_ofReal (.inl rfl) (by linarith)
    have z4 : ∀ x : ℝ, x ≠ a → Complex.arg
        (axisSideCoord (-1) (axisStereoInv x) / ((x : ℂ) + (-1 : ℝ) * a)) = 0 := fun x hx =>
      arg_axisSideCoord_div_ofReal (.inr rfl) (by simpa using hx)
    rw [eu0, eu1, hφa.1, z1] at k1
    rw [ev0, ev1, hφa.2, z2] at k2
    rw [eu0, eu1, z3 a (by linarith), z3 R (by linarith)] at k3
    rw [ev0, ev1, show -(a : ℂ) = ((-a : ℝ) : ℂ) by simp, z4 (-a) (by linarith),
      z4 R (by linarith)] at k4
    rw [hT, k1, k2, k3, k4]
    simp only [neg_mul, one_mul, neg_neg, Complex.ofReal_neg] at hD ⊢
    have := hsmallA hη
    have := hsmallA (hη1 (σ := -1) (.inr rfl))
    rw [abs_lt] at *
    constructor <;> linarith
  have harg : ∀ τ w, Complex.arg (axisSideCoord τ (p w)) =
      Complex.arg (axisSideCoord τ (axisStereoInv (φ w))) := fun τ w => by
    rw [hS, Complex.real_smul, Complex.arg_real_mul _ (ht w)]
  have hargρ : ∀ τ w, Complex.arg (axisSideCoord τ (ρ • axisStereoInv w)) =
      Complex.arg (axisSideCoord τ (axisStereoInv w)) := fun τ w => by
    rw [hsmul, Complex.real_smul, Complex.arg_real_mul _ hρ]
  have hc1 : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∀ {w : unitInterval → ℂ}, Continuous w →
      (∀ s, w s ≠ (-σ * a : ℝ)) →
      (∃ n : ℤ, axisSideTurn σ (fun s => ρ • axisStereoInv (w s)) =
        Complex.arg (axisSideCoord σ (axisStereoInv (w 1))) -
          Complex.arg (axisSideCoord σ (axisStereoInv (w 0))) + n * (2 * π)) ∧
      ∃ n : ℤ, axisSideTurn (η * σ) (fun s => p (w s)) =
        Complex.arg (axisSideCoord (η * σ) (axisStereoInv (φ (w 1)))) -
          Complex.arg (axisSideCoord (η * σ) (axisStereoInv (φ (w 0)))) + n * (2 * π) := by
    intro σ hσ w hw hw0
    constructor
    · obtain ⟨n, hn⟩ := exists_turn_eq (γ := fun s => axisSideCoord σ (ρ • axisStereoInv (w s)))
        ((continuous_axisSideCoord σ).comp ((continuous_axisStereoInv.comp hw).const_smul ρ))
        fun s => by rw [hsmul]; exact smul_ne_zero hρ.ne' (hne hσ (hw0 s))
      exact ⟨n, by rw [axisSideTurn, hn, hargρ, hargρ]⟩
    · obtain ⟨n, hn⟩ := exists_turn_eq (γ := fun s => axisSideCoord (η * σ) (p (w s)))
        ((continuous_axisSideCoord _).comp (hpc.comp hw))
        fun s => by rw [hS]; exact smul_ne_zero (ht _).ne' (hne (hη1 hσ) (hφne hσ (hw0 s)))
      exact ⟨n, by rw [axisSideTurn, hn, harg, harg]⟩
  obtain ⟨⟨n3, k3⟩, n1, k1⟩ := hc1 (σ := 1) (.inl rfl) huc hu1
  obtain ⟨⟨n4, k4⟩, n2, k2⟩ := hc1 (σ := -1) (.inr rfl) hvc hv1
  rw [mul_one] at k1
  have w1 : Complex.arg (axisSideCoord η (axisStereoInv (η * a : ℝ))) -
      Complex.arg (axisSideCoord (η * -1) (axisStereoInv (-η * a : ℝ))) = -η * π := by
    rw [arg_axisSideCoord_wing hη, show (-η * a : ℝ) = η * -1 * a by ring,
      arg_axisSideCoord_wing (hη1 (.inr rfl))]
    rcases hη with rfl | rfl <;> norm_num
  have w2 : Complex.arg (axisSideCoord 1 (axisStereoInv (a : ℂ))) = 0 := by
    simpa using arg_axisSideCoord_wing (σ := 1) (.inl rfl)
  have w3 : Complex.arg (axisSideCoord (-1) (axisStereoInv (-(a : ℂ)))) = π := by
    have h := arg_axisSideCoord_wing (σ := -1) (.inr rfl)
    rw [if_neg (by norm_num)] at h
    simpa using h
  have w4 := congrArg Complex.arg
    (axisSideCoord_axisStereoInv_far hR'.le η (η * -1))
  have w5 := congrArg Complex.arg (axisSideCoord_axisStereoInv_far (w := (R : ℂ))
    (by simp [abs_of_pos (show (0 : ℝ) < R by linarith), hR1.le]) 1 (-1))
  rw [eu0, eu1, hφa.1] at k1
  rw [ev0, ev1, hφa.2] at k2
  rw [eu0, eu1] at k3
  rw [ev0, ev1] at k4
  obtain ⟨j, hj⟩ := hodd
  obtain ⟨n, hn⟩ : ∃ n : ℤ, T = n * (2 * π) := by
    rcases hη with e | e
    · refine ⟨n1 - n2 - m' * (n3 - n4) - j, ?_⟩
      rw [hT, k1, k2, k3, k4, w2, w3, w4, w5]
      rw [e] at w1 ⊢
      subst hj
      push_cast at w1 ⊢
      linarith
    · refine ⟨n1 - n2 - m' * (n3 - n4) - j - 1, ?_⟩
      rw [hT, k1, k2, k3, k4, w2, w3, w4, w5]
      rw [e] at w1 ⊢
      subst hj
      push_cast at w1 ⊢
      linarith
  rw [hn] at hsmall ⊢
  have : n = 0 := by
    by_contra h0
    have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hsmall
    nlinarith [Real.two_pi_pos]
  simp [this]

end HandleCalculus.LineField

end
