/-
Solutions over half annuli about the points of the edges, in the coordinates of the neck.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CarriedBounds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckDistance
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckFamily
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckSolution

/-!
# Solutions in the coordinates of a neck

Over a half annulus about a point of the edges of the bigon the fibres are pushed by a flow, for a
time that grows with the angle about this point.  A solution of Floer's equation with the term of
this push becomes a solution on a long strip, the neck.  From some time on the push depends on the
angle only, and then the flow carries the solution back to a strip for a path of structures.

## Main definitions

* `SymplecticKhovanov.pushPart`, `SymplecticKhovanov.pushTime`, `SymplecticKhovanov.pushAngle`: the
  push and the structures over the half disc.

## Main result

* `SymplecticKhovanov.exists_isNeckSolution`: **solutions in the coordinates of the neck**.
-/

open Set EmbeddedKahler FloerAnalysis HeegaardFloer SeidelSmith
open scoped ContDiff Manifold

noncomputable section

namespace SeidelSmith

/-- The function that gives the term matters on the domain only. -/
theorem IsTermSolution.congr_term {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] {T₀ T₁ : Set X}
    {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    {Y : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} {κ κ' : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X}
    (h : IsTermSolution T₀ T₁ J Y κ D v) (hκ : EqOn κ' κ D) : IsTermSolution T₀ T₁ J Y κ' D v where
  isOpen := h.isOpen
  contMDiffOn := h.contMDiffOn
  contDiffOn_term := h.contDiffOn_term.congr fun _ hz => hκ hz.1
  equation z hz := by
    rw [(hκ.eventuallyEq_of_mem (h.isOpen.mem_nhds hz.1)).fderiv_eq]
    exact h.equation z hz
  edge_zero := h.edge_zero
  edge_one := h.edge_one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E} {F : ℝ → M → M}
  {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {s t : ℝ}

/-- The flow intertwines the structures with those that it carries along. -/
theorem IsSymplecticFlow.carriedFamily_apply (hF : IsSymplecticFlow (d := d) ι F) (x : M)
    (u : Fin d → ℂ) :
    (carriedFamily F (fun _ => t) (fun _ => K) 0 s (F t x) (flowDeriv F t x u) : Fin d → ℂ) =
      flowDeriv F t x (K s x u) := by
  have h1 : F (-t) (F t x) = x := by rw [← hF.add, neg_add_cancel, hF.zero]
  have h2 : flowDeriv F (-t) (F t x) (flowDeriv F t x u) = u := by
    have h := congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L u) (hF.flowDeriv_mul (-t) x)
    rwa [neg_neg] at h
  have h3 {x' : M} (h : F (-t) (F t x) = x') : flowDeriv F t (F (-t) (F t x))
      ((K s (F (-t) (F t x)) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
        (flowDeriv F (-t) (F t x) (flowDeriv F t x u))) =
      flowDeriv F t x' ((K s x' : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) u) := by
    subst h
    rw [h2]
  exact h3 h1

/-- Carried structures are almost complex. -/
theorem IsSymplecticFlow.carriedFamily_carriedFamily
    (hF : IsSymplecticFlow (d := d) ι F)
    (hK : ∀ (x : M) (u : Fin d → ℂ), (K s x (K s x u) : Fin d → ℂ) = -u) (x : M) (u : Fin d → ℂ) :
    (carriedFamily F (fun _ => t) (fun _ => K) 0 s x
      (carriedFamily F (fun _ => t) (fun _ => K) 0 s x u) : Fin d → ℂ) = -u := by
  have h1 (x : M) (v : Fin d → ℂ) : flowDeriv (d := d) F t (F (-t) x) (flowDeriv F (-t) x v) = v :=
    ContinuousLinearMap.ext_iff.1 (hF.flowDeriv_mul t x) v
  have h2 (x : M) (v : Fin d → ℂ) :
      flowDeriv (d := d) F (-t) x (flowDeriv F t (F (-t) x) v) = v := by
    have h := ContinuousLinearMap.ext_iff.1 (hF.flowDeriv_mul (-t) (F (-t) x)) v
    rw [neg_neg, hF.apply_neg] at h
    exact h
  let A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := flowDeriv F t (F (-t) x)
  let J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := K s (F (-t) x)
  exact (congrArg (fun w => A (J w)) (h2 x (J (flowDeriv F (-t) x u)))).trans
    ((congrArg A (hK _ _)).trans ((map_neg A _).trans (congrArg Neg.neg (h1 x u))))

end SeidelSmith

namespace SymplecticKhovanov

/-- The part of the push that has been made at the angle `t`. -/
def pushPart (t : ℝ) : ℝ := Real.smoothTransition (-(4 * Real.cos (Real.pi * t)) - 2) ^ 2

/-- The time of the push over the half disc. -/
def pushTime (σ a r : ℝ) (z : ℝ × ℝ) : ℝ := σ * neckPush a r (z.1 + z.2 * Complex.I) ^ 2

/-- The structures over the half disc are those at these angles. -/
def pushAngle (a r : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (neckCutoff a r ‖(z.1 + z.2 * Complex.I : ℂ)‖) *
    (1 / 2 + neckAngle a r (z.1 + z.2 * Complex.I))

/-! ### The push in the coordinates of the neck -/

theorem contDiff_pushPart : ContDiff ℝ ∞ pushPart :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).pow 2

theorem pushPart_mem (t : ℝ) : pushPart t ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

/-- Nothing is pushed up to the angle `2 / 3`. -/
theorem pushPart_eq_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (2 / 3)) : pushPart t = 0 := by
  have h1 : -(1 / 2) ≤ Real.cos (Real.pi * t) := by
    have h2 : Real.cos (Real.pi * (2 / 3)) = -(1 / 2) := by
      rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_three]
    rw [← h2]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by have := ht.1; positivity)
      (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, ht.2])
  rw [pushPart, Real.smoothTransition.zero_of_nonpos (by linarith), zero_pow two_ne_zero]

theorem pushPart_one : pushPart 1 = 1 := by
  rw [pushPart, mul_one, Real.cos_pi, Real.smoothTransition.one_of_one_le (by norm_num), one_pow]

/-- The growth of the push along a neck. -/
def neckStart (t : ℝ) : ℝ := Real.smoothTransition (2 - 2 * Real.exp (-(Real.pi * t))) ^ 2

theorem contDiff_neckStart : ContDiff ℝ ∞ neckStart :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).pow 2

theorem neckStart_mem (t : ℝ) : neckStart t ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, pow_le_one₀ (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

theorem neckStart_eq_one {t : ℝ} (ht : Real.exp (-(Real.pi * t)) ≤ 1 / 2) : neckStart t = 1 := by
  rw [neckStart, Real.smoothTransition.one_of_one_le (by linarith), one_pow]

/-- The derivatives of the time of the push along a neck. -/
theorem exists_abs_fderiv_neckStart_le : ∃ C > 0, ∀ σ t₀ : ℝ, 0 ≤ σ → ∀ z : ℝ × ℝ,
    z.1 ∈ Icc (0 : ℝ) 1 →
    |fderiv ℝ (fun z : ℝ × ℝ => σ * (neckStart (z.2 - t₀) * pushPart z.1)) z (1, 0)| ≤ C * σ ∧
    |fderiv ℝ (fun z : ℝ × ℝ => σ * (neckStart (z.2 - t₀) * pushPart z.1)) z (0, 1)| ≤ C * σ := by
  obtain ⟨C₁, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_pushPart.continuous_deriv (by simp)).continuousOn
  obtain ⟨C₂, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (contDiff_neckStart.continuous_deriv (by simp)).continuousOn
  have h3 (t : ℝ) : ‖deriv neckStart t‖ ≤ max 0 C₂ := by
    rcases lt_or_ge t 0 with ht | ht
    · have h4 : neckStart =ᶠ[nhds t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds ht] with s hs
        rw [neckStart, Real.smoothTransition.zero_of_nonpos, zero_pow two_ne_zero]
        have : 1 ≤ Real.exp (-(Real.pi * s)) :=
          Real.one_le_exp (by nlinarith [Real.pi_pos, mem_Iio.1 hs])
        linarith
      rw [h4.deriv_eq, deriv_const, norm_zero]
      exact le_max_left _ _
    rcases le_or_gt t 1 with ht' | ht'
    · exact (h2 t ⟨ht, ht'⟩).trans (le_max_right _ _)
    · have h4 : neckStart =ᶠ[nhds t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds ht'] with s hs
        refine neckStart_eq_one ?_
        have h5 : 2 ≤ Real.exp (Real.pi * s) := by
          have := Real.add_one_le_exp (Real.pi * s)
          nlinarith [Real.pi_gt_three, mem_Ioi.1 hs]
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos h5
      rw [h4.deriv_eq, deriv_const, norm_zero]
      exact le_max_left _ _
  refine ⟨max 1 (max C₁ C₂), by positivity, fun σ t₀ hσ z hz => ?_⟩
  have h4 : HasFDerivAt (fun z : ℝ × ℝ => neckStart (z.2 - t₀))
      (deriv neckStart (z.2 - t₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    ((contDiff_neckStart.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt z
      (hasFDerivAt_snd.sub_const t₀)
  have h5 : HasFDerivAt (fun z : ℝ × ℝ => pushPart z.1)
      (deriv pushPart z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    ((contDiff_pushPart.differentiable (by simp) _).hasDerivAt).comp_hasFDerivAt z hasFDerivAt_fst
  rw [((h4.fun_mul h5).const_mul σ).fderiv]
  have h6 (u v : ℝ) (hu : |u| ≤ max 1 (max C₁ C₂)) (hv : v ∈ Icc (0 : ℝ) 1) :
      |σ * (v * u)| ≤ max 1 (max C₁ C₂) * σ := by
    rw [abs_mul, abs_of_nonneg hσ, mul_comm, abs_mul, abs_of_nonneg hv.1]
    gcongr
    exact (mul_le_of_le_one_left (abs_nonneg u) hv.2).trans hu
  constructor
  · simpa using h6 (deriv pushPart z.1) _ ((h1 _ hz).trans ((le_max_left _ _).trans
      (le_max_right _ _))) (neckStart_mem (z.2 - t₀))
  · simpa using h6 (deriv neckStart (z.2 - t₀)) _ ((h3 _).trans (max_le (by positivity)
      ((le_max_right _ _).trans (le_max_right _ _)))) (pushPart_mem z.1)

variable {a r ρ : ℝ} {z : ℝ × ℝ}

theorem norm_neckMap_eq (hρ : 0 < ρ) (z : ℝ × ℝ) :
    ‖((ρ • neckMap z).1 + (ρ • neckMap z).2 * Complex.I : ℂ)‖ =
      ρ * Real.exp (-(Real.pi * z.2)) :=
  norm_eq_of_neckMap hρ.le (Prod.ext (by simp) (by simp))

/-- The quotient of the radii as a time of the neck. -/
theorem exp_sub_log (hr : 0 < r) (hρ : 0 < ρ) (t : ℝ) :
    Real.exp (-(Real.pi * (t - Real.log (ρ / r) / Real.pi))) =
      ρ * Real.exp (-(Real.pi * t)) / r := by
  rw [show -(Real.pi * (t - Real.log (ρ / r) / Real.pi)) = Real.log (ρ / r) + -(Real.pi * t) by
    field_simp
    ring, Real.exp_add, Real.exp_log (by positivity)]
  ring

/-- **The time of the push** in the coordinates of the neck. -/
theorem pushTime_neckMap (σ : ℝ) (ha : 0 < a) (hr : 0 < r) (hρ : 0 < ρ)
    (hz : a ≤ ρ * Real.exp (-(Real.pi * z.2))) : pushTime σ a r (ρ • neckMap z) =
      σ * (neckStart (z.2 - Real.log (ρ / r) / Real.pi) * pushPart z.1) := by
  have h1 : ((ρ • neckMap z).1 + (ρ • neckMap z).2 * Complex.I : ℂ).im =
      ρ * Real.exp (-(Real.pi * z.2)) * -Real.cos (Real.pi * z.1) := by
    have h (u v : ℝ) : (u + v * Complex.I : ℂ).im = v := by simp
    rw [h]
    simp [neckMap, mul_assoc]
  have h2 : 0 < ρ * Real.exp (-(Real.pi * z.2)) := by positivity
  rw [pushTime, neckPush, h1, norm_neckMap_eq hρ, mul_div_cancel_left₀ _ h2.ne', neckCutoff,
    Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ ha]
      linarith), one_mul, mul_pow, neckStart, exp_sub_log hr hρ, pushPart]
  ring_nf

/-- The angle of a point of the half disc is in the unit interval. -/
theorem pushAngle_mem (hz : 0 ≤ z.1) : pushAngle a r z ∈ Icc (0 : ℝ) 1 := by
  have h1 := abs_le.1 (abs_neckAngle_le (a := a) (r := r)
    (β := (z.1 + z.2 * Complex.I : ℂ)) (by simpa using hz))
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (by linarith),
    mul_le_one₀ (Real.smoothTransition.le_one _) (by linarith) (by linarith)⟩

/-- **The angle** in the coordinates of the neck. -/
theorem pushAngle_neckMap (ha : 0 < a) (hr : 0 < r) (hρ : 0 < ρ) (hz : z.1 ∈ Icc (0 : ℝ) 1)
    (hza : a ≤ ρ * Real.exp (-(Real.pi * z.2))) (hzr : ρ * Real.exp (-(Real.pi * z.2)) ≤ r / 2) :
    pushAngle a r (ρ • neckMap z) = z.1 := by
  have h1 : ((ρ • neckMap z).1 + (ρ • neckMap z).2 * Complex.I : ℂ).arg =
      Real.pi * z.1 - Real.pi / 2 := by
    have h2 : ((ρ • neckMap z).1 + (ρ • neckMap z).2 * Complex.I : ℂ) =
        (ρ * Real.exp (-(Real.pi * z.2)) : ℝ) * (Complex.cos (Real.pi * z.1 - Real.pi / 2 : ℝ) +
          Complex.sin (Real.pi * z.1 - Real.pi / 2 : ℝ) * Complex.I) := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_sub_pi_div_two,
        Real.sin_sub_pi_div_two]
      simp [neckMap]
      ring
    rw [h2]
    exact Complex.arg_mul_cos_add_sin_mul_I (by positivity)
      ⟨by nlinarith [Real.pi_pos, hz.1], by nlinarith [Real.pi_pos, hz.2]⟩
  rw [pushAngle, neckAngle, h1, norm_neckMap_eq hρ, neckCutoff_eq_one ha hr hza hzr,
    neckCutoff_eq_one (half_pos ha) (by linarith) (by linarith) (by linarith),
    Real.smoothTransition.one]
  field_simp
  ring

/-! ### Solutions in the coordinates of the neck -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A larger constant of a tamed structure. -/
theorem norm_sq_le_mul_symplecticForm {u w : E} {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c')
    (h : ‖u‖ ^ 2 ≤ c * symplecticForm u w) : ‖u‖ ^ 2 ≤ c' * symplecticForm u w := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain rfl : u = 0 := by simpa using h
    simp [symplecticForm]
  · exact h.trans (mul_le_mul_of_nonneg_right hcc
      (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) hc))

variable [FiniteDimensional ℂ E] {d : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {F : ℝ → M → M}
  {Y : M → Fin d → ℂ}

/-- **Solutions over a half annulus** about a point of the edges, in the coordinates of the neck.
The constant depends on the flow and the bounds only. -/
theorem exists_isNeckSolution (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (hF : IsSymplecticFlow (d := d) ι F) {Φ : ℝ × E → E} (hΦ : ContDiff ℝ ∞ Φ)
    (hFΦ : ∀ t x, ι (F t x) = Φ (t, ι x))
    (hY : ∀ t x, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) (fun t => F t x) t (1 : ℝ) = Y (F t x))
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (R : ℝ) : ∃ c > 0, c₀ ≤ c ∧
      ∀ {σ : ℝ} {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}, σ ∈ Icc (0 : ℝ) 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ (x : M) (u : Fin d → ℂ), (K t x (K t x u) : Fin d → ℂ) = -u ∧
        ‖derivAt ι x (K t x u)‖ ≤ c₀ * ‖derivAt ι x u‖ ∧
        ‖derivAt ι x u‖ ^ 2 ≤ c₀ * symplecticForm (derivAt ι x u) (derivAt ι x (K t x u))) →
      ∀ {a r ρ T : ℝ}, 0 < a → 0 < r → r ≤ ρ → ρ < 1 → a < ρ * Real.exp (-(Real.pi * T)) →
      ∀ {V V' : Set M} {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → M},
        IsTermSolution V V' (fun z => carriedFamily F (fun _ => pushTime σ a r z) (fun _ => K) 0
          (pushAngle a r z)) Y (pushTime σ a r) D v →
      ∀ {q : ℝ × ℝ}, q.1 ≤ 3 / 5 → (∀ z ∈ timeRect 0 T, z ≠ q → ρ • neckMap z ∈ D) →
        (∀ z ∈ timeRect 0 T, min 1 (dist z q) * ‖ι (v (ρ • neckMap z))‖ ≤ R) →
        IsNeckSolution V K ι Y F pushPart c σ R (Real.log (2 * ρ / r) / Real.pi) T q
          fun z => v (ρ • neckMap z) := by
  obtain ⟨C, hC, hCκ⟩ := exists_abs_fderiv_neckStart_le
  obtain ⟨A, hA, hAK⟩ := hF.exists_norm_carriedFamily_le hι hΦ hFΦ (15 * R)
  refine ⟨max C (A * c₀), lt_max_of_lt_left hC, (le_mul_of_one_le_left hc₀ hA).trans
    (le_max_right _ _), fun {σ K} hσ hK {a r ρ T} ha hr hrρ hρ1 haT {V V' D v} h {q} hq hD hR => ?_⟩
  have hρ : 0 < ρ := hr.trans_le hrρ
  set t₀ := Real.log (ρ / r) / Real.pi with ht₀
  set S := Real.log (2 * ρ / r) / Real.pi with hS
  have hS0 : 0 ≤ S := div_nonneg (Real.log_nonneg ((one_le_div hr).2 (by linarith))) Real.pi_pos.le
  have hSr {t : ℝ} (ht : S ≤ t) : ρ * Real.exp (-(Real.pi * t)) ≤ r / 2 := by
    have h1 : Real.exp (-(Real.pi * t)) ≤ (2 * ρ / r)⁻¹ := by
      rw [← Real.exp_log (by positivity : 0 < (2 * ρ / r)⁻¹), Real.log_inv]
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rwa [hS, div_le_iff₀' Real.pi_pos] at ht
    calc _ ≤ ρ * (2 * ρ / r)⁻¹ := by gcongr
      _ = r / 2 := by field_simp
  let κ : ℝ × ℝ → ℝ := fun z => σ * (neckStart (z.2 - t₀) * pushPart z.1)
  have hκ (z : ℝ × ℝ) (hz : a < ρ * Real.exp (-(Real.pi * z.2))) :
      pushTime σ a r (ρ • neckMap z) = κ z := pushTime_neckMap σ ha hr hρ hz.le
  have hκS {z : ℝ × ℝ} (hz : S ≤ z.2) : κ z = σ * pushPart z.1 := by
    have h1 : Real.exp (-(Real.pi * (z.2 - t₀))) ≤ 1 / 2 := by
      rw [exp_sub_log hr hρ, div_le_iff₀ hr]
      linarith [hSr hz]
    simp only [κ, neckStart_eq_one h1, one_mul]
  have hκI (z : ℝ × ℝ) : κ z ∈ Icc (0 : ℝ) 1 :=
    have h1 := neckStart_mem (z.2 - t₀)
    have h2 := pushPart_mem z.1
    ⟨mul_nonneg hσ.1 (mul_nonneg h1.1 h2.1), mul_le_one₀ hσ.2 (mul_nonneg h1.1 h2.1)
      (mul_le_one₀ h1.2 h2.1 h2.2)⟩
  set U : Set (ℝ × ℝ) := {z | ρ • neckMap z ∈ D ∧ ρ * Real.exp (-(Real.pi * z.2)) < 1} ∩
    {z | a < ρ * Real.exp (-(Real.pi * z.2))} with hU
  have h1 := h.neck_left (fun z hz u => hF.carriedFamily_carriedFamily
    (fun x u => (hK _ (pushAngle_mem hz.2.1.1.le) x u).1) _ u) hρ
  have h2 := (h1.mono (h1.isOpen.inter (isOpen_lt continuous_const (by fun_prop)) : IsOpen U)
    fun z hz => hz.1.1).congr_term (κ' := κ) fun z hz => (hκ z hz.2).symm
  have hUT : timeRect 0 T \ {q} ⊆ U := fun z hz => by
    have h3 : Real.exp (-(Real.pi * T)) ≤ Real.exp (-(Real.pi * z.2)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hz.1.2.2 Real.pi_pos.le))
    have h4 : Real.exp (-(Real.pi * z.2)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg Real.pi_pos.le hz.1.2.1))
    exact ⟨⟨hD z hz.1 hz.2, (mul_le_of_le_one_right hρ.le h4).trans_lt hρ1⟩,
      haT.trans_le (by gcongr)⟩
  refine ⟨⟨_, κ, U, h2, hUT, fun z hz => hκS hz.2, fun z hz hzq => ?_⟩, ?_, hR⟩
  · have hzT : z ∈ timeRect 0 T := ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
    have h3 := hCκ σ t₀ hσ.1 z hzT.1
    have h4 : C * σ ≤ max C (A * c₀) * σ := mul_le_mul_of_nonneg_right (le_max_left _ _) hσ.1
    refine ⟨h3.1.trans h4, h3.2.trans h4, fun u => ?_⟩
    have hs : pushAngle a r (ρ • neckMap z) ∈ Icc (0 : ℝ) 1 := pushAngle_mem (mul_nonneg hρ.le
      (mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le hzT.1.1) (mul_le_of_le_one_right Real.pi_pos.le hzT.1.2))))
    have ht : pushTime σ a r (ρ • neckMap z) = κ z := hκ z (hUT ⟨hzT, hzq⟩).2
    let x := v (ρ • neckMap z)
    let J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := carriedFamily F
      (fun _ => pushTime σ a r (ρ • neckMap z)) (fun _ => K) 0 (pushAngle a r (ρ • neckMap z)) x
    have h5 : ‖derivAt ι x (J u)‖ ≤ A * c₀ * ‖derivAt ι x u‖ ∧ ‖derivAt ι x u‖ ^ 2 ≤
        A * c₀ * symplecticForm (derivAt ι x u) (derivAt ι x (J u)) := by
      rcases le_or_gt z.1 (2 / 3) with hz1 | hz1
      · have h6 : pushTime σ a r (ρ • neckMap z) = 0 := by
          rw [ht]
          simp only [κ, pushPart_eq_zero ⟨hzT.1.1, hz1⟩, mul_zero]
        obtain ⟨-, h7, h8⟩ := hK _ hs x u
        rw [show J = K (pushAngle a r (ρ • neckMap z)) x from hF.carriedFamily_of_eq_zero h6]
        exact ⟨h7.trans (by gcongr; exact le_mul_of_one_le_left hc₀ hA),
          norm_sq_le_mul_symplecticForm hc₀ (le_mul_of_one_le_left hc₀ hA) h8⟩
      · refine hAK _ (ht ▸ hκI z) hc₀ (fun x u => (hK _ hs x u).2) _ ?_ u
        have h6 : 1 / 15 ≤ min 1 (dist z q) := le_min (by norm_num) (by
          have h7 : dist z.1 q.1 ≤ dist z q := le_max_left _ _
          rw [Real.dist_eq] at h7
          linarith [le_abs_self (z.1 - q.1)])
        nlinarith [hR z hzT, norm_nonneg (ι x)]
    exact ⟨h5.1.trans (by gcongr; exact le_max_right _ _),
      norm_sq_le_mul_symplecticForm (by positivity) (le_max_right _ _) h5.2⟩
  · have h3 : univ ×ˢ Ioo S T \ {q} ∩ Icc (0 : ℝ) 1 ×ˢ univ ⊆ U := fun z hz =>
      hUT ⟨⟨hz.2.1, hS0.trans hz.1.1.2.1.le, hz.1.1.2.2.le⟩, hz.1.2⟩
    have h4 := (h2.mono ((isOpen_univ.prod isOpen_Ioo).sdiff isClosed_singleton) h3).congr_term
      (κ' := fun z => σ * pushPart z.1) fun z hz => (hκS hz.1.2.1.le).symm
    refine h4.isStripSolution_flow hF.contMDiff hF.apply_neg hY (fun z hz x u => ?_)
      (fun t ht => ?_) fun t ht => ?_
    · have hzU := h3 ⟨hz.1, Ioo_subset_Icc_self hz.2.1, mem_univ _⟩
      have h5 : pushTime σ a r (ρ • neckMap z) = σ * pushPart z.1 :=
        (hκ z hzU.2).trans (hκS hz.1.1.2.1.le)
      change carriedFamily F (fun _ => pushTime σ a r (ρ • neckMap z)) (fun _ => K) 0
        (pushAngle a r (ρ • neckMap z)) _ _ = _
      rw [h5, pushAngle_neckMap ha hr hρ (Ioo_subset_Icc_self hz.2.1) hzU.2.le (hSr hz.1.1.2.1.le)]
      exact hF.carriedFamily_apply x u
    · rw [pushPart_eq_zero ⟨le_rfl, by norm_num⟩, mul_zero, neg_zero, hF.zero]
      exact h4.edge_zero t ht
    · rw [pushPart_one, mul_one]
      exact mem_image_of_mem _ (h4.edge_one t ht)

end SymplecticKhovanov
