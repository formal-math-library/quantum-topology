/-
A complex function on a contact manifold whose argument is a supporting open book.
-/
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.Integral.InteriorStokes
import Canon.Lemmas.Manifold.Integral.Positive
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ReebField

/-!
# An open book from a section

Let `α` be a positive contact form on a closed three-manifold and `s` a complex function such that
`ds` is positive on the planes of `α` where `s` is small and the Reeb field of `α` turns the
argument of `s` forward where `s` is not small.  The Reeb field may cross the zeros, so the argument
need not grow along it nearby.

The Reeb field `X` of `α / H` satisfies `ds (X) = H ds (R) + dH (Y) + i dH (Z)`, where `R` is the
Reeb field of `α` and `Y`, `Z` are the fields in the planes dual to the parts of `s`.  Let
`dα (Y, Z) = σ` and `ds (R) = a + i b`.  The logarithm of `H` is the sum of `(a Im s - b Re s) / σ`,
cut off away from the zeros, which makes `X` tangent to them, and of a large multiple of an
increasing function of `‖s‖ ^ 2` that is constant where `s` is not small.  Then `X` turns the
argument of `s` everywhere at a rate bounded below, so the argument is the projection of an open
book, unless `s` has no zero.  This is impossible: the differential of the argument times `α / H`
would have a positive exterior derivative.

* `FurtherProofs.ContactClass.exists_turning_multiple`: the function `H`.
* `FurtherProofs.ContactClass.exists_zero_of_turning`: a zero exists.
* `FurtherProofs.ContactClass.exists_isAdapted_of_section`: the open book, to which a multiple of
  the form is adapted.
* `FurtherProofs.ContactClass.exists_isSupportingOpenBook_of_section`: it supports the form.
-/

open Set Module GaugeAnalysis.ContactExistence ContactOpenBook ContactClass
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- The derivative of the function `exp (-1 / y)`. -/
theorem hasDerivAt_expNegInvGlue (y : ℝ) :
    HasDerivAt expNegInvGlue (y⁻¹ ^ 2 * expNegInvGlue y) y := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y

/-- A quadratic form in two variables is bounded below by its coefficients. -/
theorem neg_le_quadratic {k₁ k₂ k₃ C₁ C₂ C₃ : ℝ} (h₁ : |k₁| ≤ C₁) (h₂ : |k₂| ≤ C₂) (h₃ : |k₃| ≤ C₃)
    (p q : ℝ) :
    -((C₁ + C₂ + C₃) * (p ^ 2 + q ^ 2)) ≤ k₁ * p ^ 2 + k₂ * (p * q) + k₃ * q ^ 2 := by
  rw [abs_le] at h₁ h₂ h₃
  nlinarith [mul_nonneg (neg_le_iff_add_nonneg.1 h₁.1) (sq_nonneg p),
    mul_nonneg (neg_le_iff_add_nonneg.1 h₃.1) (sq_nonneg q),
    mul_nonneg (neg_le_iff_add_nonneg.1 h₂.1) (sq_nonneg (p + q)),
    mul_nonneg (sub_nonneg.2 h₂.2) (sq_nonneg (p - q)), sq_nonneg p, sq_nonneg q]

/-- The product of a covector `T` and a two-form annihilated by `X` is the value of `T` on `X` times
the volume. -/
theorem wedge_eq_apply_mul_volume {V : Type*} [AddCommGroup V] [Module ℝ V] {A T : V →ₗ[ℝ] ℝ}
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ u v, B v u = -B u v) {X : V} (hX : A X = 1)
    (hXB : ∀ v, B X v = 0) {b : Fin 3 → V} {y : Fin 3 → ℝ}
    (hy : y 0 • b 0 + y 1 • b 1 + y 2 • b 2 = X) :
    T (b 0) * B (b 1) (b 2) - T (b 1) * B (b 0) (b 2) + T (b 2) * B (b 0) (b 1) =
      T X * (A (b 0) * B (b 1) (b 2) - A (b 1) * B (b 0) (b 2) + A (b 2) * B (b 0) (b 1)) := by
  have h : ∀ v, B v v = 0 := fun v => self_eq_neg.1 (hB v v)
  have h0 := hXB (b 0)
  have h1 := hXB (b 1)
  have h2 := hXB (b 2)
  rw [← hy] at hX h0 h1 h2 ⊢
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h,
    hB (b 0) (b 1), hB (b 0) (b 2), hB (b 1) (b 2)] at hX h0 h1 h2 ⊢
  linear_combination T (b 0) * (-B (b 1) (b 2) * hX + A (b 1) * h2 - A (b 2) * h1) +
    T (b 1) * (B (b 0) (b 2) * hX - A (b 0) * h2 + A (b 2) * h0) +
    T (b 2) * (-B (b 0) (b 1) * hX + A (b 0) * h1 - A (b 1) * h0)

/-- On a vector space, the exterior derivative of the product `η` of a one-form `a` with a closed
one-form `b`. -/
private theorem extDerivWithin_mul_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → E [⋀^Fin 1]→L[ℝ] ℝ} {η : E → E [⋀^Fin 2]→L[ℝ] ℝ} {s : Set E} {z : E}
    (hs : UniqueDiffWithinAt ℝ s z) (ha : DifferentiableWithinAt ℝ a s z)
    (hb : DifferentiableWithinAt ℝ b s z) (hη : DifferentiableWithinAt ℝ η s z)
    (h : ∀ y p q, η y ![p, q] = a y ![p] * b y ![q] - a y ![q] * b y ![p])
    (hd : ∀ p q, extDerivWithin b s z ![p, q] = 0) (u v w : E) :
    extDerivWithin η s z ![u, v, w] = extDerivWithin a s z ![u, v] * b z ![w] -
      extDerivWithin a s z ![u, w] * b z ![v] + extDerivWithin a s z ![v, w] * b z ![u] := by
  have hv : ∀ {c : E → E [⋀^Fin 1]→L[ℝ] ℝ}, DifferentiableWithinAt ℝ c s z → ∀ p,
      DifferentiableWithinAt ℝ (fun y => c y ![p]) s z := fun hc p =>
    (ContinuousAlternatingMap.apply ℝ E ℝ ![p]).differentiableAt.comp_differentiableWithinAt z hc
  have h1 : ∀ {c : E → E [⋀^Fin 1]→L[ℝ] ℝ}, DifferentiableWithinAt ℝ c s z → ∀ p q,
      extDerivWithin c s z ![p, q] =
        fderivWithin ℝ (fun y => c y ![q]) s z p - fderivWithin ℝ (fun y => c y ![p]) s z q :=
    fun hc p q => by
      have r0 : Fin.removeNth (0 : Fin 2) ![p, q] = ![q] := by
        funext j
        fin_cases j
        rfl
      have r1 : Fin.removeNth (1 : Fin 2) ![p, q] = ![p] := by
        funext j
        fin_cases j
        rfl
      rw [extDerivWithin_apply hc hs, Fin.sum_univ_two, r0, r1]
      simp [sub_eq_add_neg]
  have h2 : ∀ p q r, fderivWithin ℝ (fun y => η y ![p, q]) s z r =
      a z ![p] * fderivWithin ℝ (fun y => b y ![q]) s z r +
        fderivWithin ℝ (fun y => a y ![p]) s z r * b z ![q] -
      (a z ![q] * fderivWithin ℝ (fun y => b y ![p]) s z r +
        fderivWithin ℝ (fun y => a y ![q]) s z r * b z ![p]) := fun p q r => by
    have h3 := (((hv ha p).hasFDerivWithinAt.mul (hv hb q).hasFDerivWithinAt).sub
      ((hv ha q).hasFDerivWithinAt.mul (hv hb p).hasFDerivWithinAt)).fderivWithin hs
    rw [funext fun y => h y p q]
    refine (congrArg (fun L : E →L[ℝ] ℝ => L r) h3).trans ?_
    simp [mul_comm]
  have r0 : Fin.removeNth (0 : Fin 3) ![u, v, w] = ![v, w] := by
    funext j
    fin_cases j <;> rfl
  have r1 : Fin.removeNth (1 : Fin 3) ![u, v, w] = ![u, w] := by
    funext j
    fin_cases j <;> rfl
  have r2 : Fin.removeNth (2 : Fin 3) ![u, v, w] = ![u, v] := by
    funext j
    fin_cases j <;> rfl
  rw [extDerivWithin_apply hη hs, Fin.sum_univ_three, r0, r1, r2, h1 ha, h1 ha, h1 ha]
  simp only [h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.val_zero,
    Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul, even_two, Even.neg_pow,
    one_pow]
  linear_combination -a z ![w] * (h1 hb u v).symm.trans (hd u v) +
    a z ![v] * (h1 hb u w).symm.trans (hd u w) - a z ![u] * (h1 hb v w).symm.trans (hd v w)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

omit [T2Space M] [CompactSpace M] in
/-- The exterior derivative of the product of a one-form with a closed one-form. -/
private theorem extDeriv_wedgeOne_closed {θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) (hθ : Manifold.IsSmoothForm (𝓡 3) θ) {x : M}
    (hd : ∀ u v, Manifold.extDeriv (𝓡 3) θ x ![u, v] = 0) (u v w : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) β θ) x
        ![u, v, w] =
      Manifold.extDeriv (𝓡 3) β x ![u, v] * θ x ![w] -
        Manifold.extDeriv (𝓡 3) β x ![u, w] * θ x ![v] +
          Manifold.extDeriv (𝓡 3) β x ![v, w] * θ x ![u] := by
  have h := extDerivWithin_mul_closed (z := extChartAt (𝓡 3) x x)
    ((𝓡 3).uniqueDiffOn _ (mem_range_self _)) (hβ.differentiableWithinAt x)
    (hθ.differentiableWithinAt x)
    ((Manifold.IsSmoothForm.wedgeOne (ContinuousLinearMap.mul ℝ ℝ) hβ hθ).differentiableWithinAt x)
    (fun y p q => by
      rw [Manifold.formInChart_wedgeOne]
      exact ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_one _ _ _ _ _) hd u v w
  rwa [Manifold.formInChart_extChartAt_self θ x] at h

/-- **The Reeb field of a suitable multiple of the form turns the argument forward everywhere**, at
a rate bounded below. -/
theorem exists_turning_multiple (hα : Manifold3.IsContactForm o α) {s : M → ℂ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s) {η : ℝ} (hη : 0 < η)
    (hplane : ∀ x, ‖s x‖ < η → ∀ u v, α x ![u] = 0 → α x ![v] = 0 →
      0 < Manifold.extDeriv (𝓡 3) α x ![u, v] → 0 < (conj (dC s x u) * dC s x v).im)
    (hreeb : ∀ x, η / 2 ≤ ‖s x‖ → ∀ v, 0 < α x ![v] →
      (∀ u, Manifold.extDeriv (𝓡 3) α x ![v, u] = 0) → 0 < (conj (s x) * dC s x v).im) :
    ∃ (H : M → ℝ) (X : (x : M) → TangentSpace (𝓡 3) x) (c : ℝ),
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧ (∀ x, 0 < H x) ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, α x ![X x] = H x) ∧
      (∀ x v, Manifold.extDeriv (𝓡 3) (fun y => (H y)⁻¹ • α y) x ![X x, v] = 0) ∧
      0 < c ∧ ∀ x, c * ‖s x‖ ^ 2 ≤ (conj (s x) * dC s x (X x)).im := by
  set p : M → ℝ := fun x => (s x).re with hp'
  set q : M → ℝ := fun x => (s x).im with hq'
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p := contMDiff_re hs
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := contMDiff_im hs
  by_contra hgoal
  obtain ⟨R, hR, hR1, hRd⟩ := exists_reebField hα
  obtain ⟨Y, hY, hY0, hYd⟩ := exists_planeField hα hp
  obtain ⟨Z, hZ, hZ0, hZd⟩ := exists_planeField hα hq
  -- the derivatives of smooth functions along the fields are smooth
  have hder : ∀ {u : M → ℝ} {V : (x : M) → TangentSpace (𝓡 3) x}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M)) →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => Manifold.differential (𝓡 3) u x ![V x] := fun hu hV =>
    (Manifold.isSmoothForm_differential hu).contMDiff_apply_vectorField hV
  set a : M → ℝ := fun x => Manifold.differential (𝓡 3) p x ![R x]
  set b : M → ℝ := fun x => Manifold.differential (𝓡 3) q x ![R x]
  set σ : M → ℝ := fun x => Manifold.extDeriv (𝓡 3) α x ![Y x, Z x]
  have ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a := hder hp hR
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b := hder hq hR
  have hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ σ := hα.1.extDeriv.contMDiff_apply_vectorFields hY hZ
  have hYZ : ∀ x, Manifold.differential (𝓡 3) p x ![Y x] = 0 ∧
      Manifold.differential (𝓡 3) q x ![Y x] = -σ x ∧
      Manifold.differential (𝓡 3) p x ![Z x] = σ x ∧
      Manifold.differential (𝓡 3) q x ![Z x] = 0 := fun x => by
    obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (α x) (Manifold.extDeriv (𝓡 3) α x)
    have h1 := hYd x _ (hY0 x)
    have h2 := hYd x _ (hZ0 x)
    have h3 := hZd x _ (hY0 x)
    have h4 := hZd x _ (hZ0 x)
    rw [hB] at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [hBs (Y x) (Y x)]
    · rw [← h3, hBs, ← hB]
    · rw [← h2, ← hB]
    · linarith [hBs (Z x) (Z x)]
  -- the square of the norm
  set P : M → ℝ := fun x => p x ^ 2 + q x ^ 2
  have hP : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ P := (hp.pow 2).add (hq.pow 2)
  have hsP : ∀ x, ‖s x‖ ^ 2 = P x := fun x => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [P, p, q]
    ring
  have hP0 : ∀ x, 0 ≤ P x := fun x => by positivity
  set δ := η ^ 2 / 4 with hδ'
  have hδ : 0 < δ := by positivity
  have hσ0 : ∀ x, P x < 4 * δ → 0 < σ x := fun x hx =>
    pos_of_plane hα hs (hR1 x) (hYd x) (hZd x) (hplane x (lt_of_pow_lt_pow_left₀ 2 hη.le (by
      rw [hsP]; linarith)))
  -- the coefficient of the correction
  set g : M → ℝ := fun x => expNegInvGlue (δ - P x)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g :=
    expNegInvGlue.contDiff.contMDiff.comp (contMDiff_const.sub hP)
  have hg0 : ∀ x, 0 ≤ g x := fun x => expNegInvGlue.nonneg _
  set N : M → ℝ := fun x => σ x ^ 2 * g x + P x
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ N := ((hσ.pow 2).mul hg).add hP
  have hN0 : ∀ x, 0 < N x := fun x => by
    rcases (hP0 x).eq_or_lt with h | h
    · have h1 := hσ0 x (by rw [← h]; positivity)
      have h2 : 0 < g x := expNegInvGlue.pos_of_pos (by rw [← h, sub_zero]; exact hδ)
      exact add_pos_of_pos_of_nonneg (by positivity) (hP0 x)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (hg0 x)) h
  set f : M → ℝ := fun x => σ x * (N x)⁻¹
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f := hσ.mul (hN.inv₀ fun x => (hN0 x).ne')
  set ρ : M → ℝ := fun x => g x * f x
  have hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ := hg.mul hf
  have hρσ : ∀ x, 1 - ρ x * σ x = P x * (N x)⁻¹ := fun x => by
    have := (hN0 x).ne'
    simp only [ρ, f]
    field_simp
    simp only [N]
    ring
  -- the factors
  set G : ℝ → M → ℝ := fun m x =>
    Real.exp (ρ x * (a x * q x - b x * p x) - m * expNegInvGlue (2 * δ - P x))
  have hG : ∀ m, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (G m) := fun m => Real.contDiff_exp.contMDiff.comp
    ((hρ.mul ((ha.mul hq).sub (hb.mul hp))).sub (contMDiff_const.mul
      (expNegInvGlue.contDiff.contMDiff.comp (contMDiff_const.sub hP))))
  set κ : M → ℝ := fun x => (2 * δ - P x)⁻¹ ^ 2 * expNegInvGlue (2 * δ - P x)
  have hGd : ∀ m x (v : TangentSpace (𝓡 3) x), Manifold.differential (𝓡 3) (G m) x ![v] =
      G m x * (Manifold.differential (𝓡 3) ρ x ![v] * (a x * q x - b x * p x) +
        ρ x * (Manifold.differential (𝓡 3) a x ![v] * q x +
          a x * Manifold.differential (𝓡 3) q x ![v] -
          (Manifold.differential (𝓡 3) b x ![v] * p x +
            b x * Manifold.differential (𝓡 3) p x ![v])) +
        2 * m * κ x * (p x * Manifold.differential (𝓡 3) p x ![v] +
          q x * Manifold.differential (𝓡 3) q x ![v])) := fun m x v => by
    obtain ⟨γ, h0, hγ⟩ := exists_curve x v
    have h1 := (((hγ _ hρ).mul (((hγ _ ha).mul (hγ _ hq)).sub ((hγ _ hb).mul (hγ _ hp)))).sub
      (((hasDerivAt_expNegInvGlue _).comp 0 ((((hγ _ hp).pow 2).add
        ((hγ _ hq).pow 2)).const_sub (2 * δ))).const_mul m)).exp
    refine ((hγ _ (hG m)).unique h1).trans ?_
    simp only [h0, Function.comp_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      Nat.cast_ofNat, G, κ, P]
    ring
  -- the rate of turning, but for the factor `G m x`
  set E : M → ℝ := fun x => p x * b x - q x * a x - ρ x * σ x * (p x * b x - q x * a x) +
    (a x * q x - b x * p x) * (p x * Manifold.differential (𝓡 3) ρ x ![Z x] -
      q x * Manifold.differential (𝓡 3) ρ x ![Y x]) +
    ρ x * (p x * q x * (Manifold.differential (𝓡 3) a x ![Z x] +
      Manifold.differential (𝓡 3) b x ![Y x]) - p x ^ 2 * Manifold.differential (𝓡 3) b x ![Z x] -
        q x ^ 2 * Manifold.differential (𝓡 3) a x ![Y x])
  have hrate : ∀ m x (v : TangentSpace (𝓡 3) x), α x ![v] = G m x →
      (∀ w, α x ![w] = 0 → Manifold.extDeriv (𝓡 3) α x ![v, w] =
        -Manifold.differential (𝓡 3) (G m) x ![w]) →
      (conj (s x) * dC s x v).im = G m x * (E x + 2 * m * κ x * σ x * P x) := fun m x v hv hvd => by
    obtain ⟨h1, h2, h3, h4⟩ := hYZ x
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, ← differential_re_apply hs,
      ← differential_im_apply hs,
      differential_scaledReeb (hR1 x) (hRd x) hv hvd (hY0 x) (hYd x),
      differential_scaledReeb (hR1 x) (hRd x) hv hvd (hZ0 x) (hZd x), hGd, hGd, h1, h2, h3, h4]
    simp only [E, P, p, q, a, b]
    ring
  -- the correction makes the rate quadratic near the zeros
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ x, -(C * P x) ≤ E x := by
    have hbd : ∀ {u : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → ∃ C, ∀ x, |u x| ≤ C := fun hu => by
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuous.continuousOn
      exact ⟨C, fun x => hC x (mem_univ x)⟩
    have h0 := ((hp.mul hb).sub (hq.mul ha)).mul (hN.inv₀ fun x => (hN0 x).ne')
    obtain ⟨C₁, h1⟩ := hbd ((h0.sub (hb.mul (hder hρ hZ))).sub (hρ.mul (hder hb hZ)))
    obtain ⟨C₂, h2⟩ := hbd (((ha.mul (hder hρ hZ)).add (hb.mul (hder hρ hY))).add
      (hρ.mul ((hder ha hZ).add (hder hb hY))))
    obtain ⟨C₃, h3⟩ := hbd ((h0.sub (ha.mul (hder hρ hY))).sub (hρ.mul (hder ha hY)))
    refine ⟨|C₁| + |C₂| + |C₃|, by positivity, fun x => ?_⟩
    refine (neg_le_quadratic ((h1 x).trans (le_abs_self C₁)) ((h2 x).trans (le_abs_self C₂))
      ((h3 x).trans (le_abs_self C₃)) (p x) (q x)).trans_eq ?_
    simp only [Pi.mul_apply, Pi.add_apply, E]
    linear_combination -(p x * b x - q x * a x) * hρσ x
  have hκ0 : ∀ x, 0 ≤ κ x := fun x => mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _)
  have hκσ : ∀ x, 0 ≤ κ x * σ x := fun x => by
    rcases lt_or_ge (P x) (2 * δ) with h | h
    · exact mul_nonneg (hκ0 x) (hσ0 x
        (h.trans_le (mul_le_mul_of_nonneg_right (by norm_num) hδ.le))).le
    · simp only [κ]
      rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h), mul_zero, zero_mul]
  -- near the zeros a large multiple of the cut-off outweighs the rest
  obtain ⟨m, hm⟩ : ∃ m, 0 ≤ m ∧ ∀ x, P x ≤ δ → P x ≤ E x + 2 * m * κ x * σ x * P x := by
    obtain ⟨σ₀, hσ₀, h1⟩ := (isClosed_le hP.continuous continuous_const).isCompact.exists_forall_le'
      (s := {x | P x ≤ δ}) hσ.continuous.continuousOn (a := 0) fun x hx => hσ0 x (by
        have : P x ≤ δ := hx
        exact this.trans_lt (lt_mul_of_one_lt_left hδ (by norm_num)))
    set κ₀ := (2 * δ)⁻¹ ^ 2 * expNegInvGlue δ
    have hκ₀ : 0 < κ₀ := mul_pos (by positivity) (expNegInvGlue.pos_of_pos hδ)
    refine ⟨(C + 1) / (2 * κ₀ * σ₀), by positivity, fun x hx => ?_⟩
    have h2 : κ₀ ≤ κ x := by
      have hy : δ ≤ 2 * δ - P x := le_sub_iff_add_le.2
          ((add_le_add le_rfl hx).trans_eq (two_mul _).symm)
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) (inv_anti₀
          (sub_pos.2 ((lt_add_of_le_of_pos hx hδ).trans_eq (two_mul _).symm)) ?_) 2)
        (expNegInvGlue.monotone hy) (expNegInvGlue.nonneg _) (sq_nonneg _)
      exact sub_le_self _ (hP0 x)
    have h3 : κ₀ * σ₀ ≤ κ x * σ x := mul_le_mul h2 (h1 x hx) hσ₀.le (hκ0 x)
    have h4 : C + 1 ≤ 2 * ((C + 1) / (2 * κ₀ * σ₀)) * (κ x * σ x) := by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
      field_simp
    have h5 := mul_le_mul_of_nonneg_right h4 (hP0 x)
    linarith [hC x]
  -- away from the zeros the Reeb field of `α` turns the argument
  have hfar : ∀ x, δ ≤ P x → 0 < p x * b x - q x * a x ∧
      E x = p x * b x - q x * a x := fun x hx => by
    have hgx : expNegInvGlue (δ - P x) = 0 := expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hx)
    have hρx : ρ x = 0 := by simp only [ρ, g, hgx, zero_mul]
    have hρd : ∀ v : TangentSpace (𝓡 3) x, Manifold.differential (𝓡 3) ρ x ![v] = 0 := fun v => by
      obtain ⟨γ, h0, hγ⟩ := exists_curve x v
      have h1 := (hγ _ hg).unique ((hasDerivAt_expNegInvGlue _).comp 0 ((hγ _ hP).const_sub δ))
      rw [h0, hgx, mul_zero, zero_mul] at h1
      have h2 := (hγ _ hρ).unique ((hγ _ hg).mul (hγ _ hf))
      rw [h0, h1, zero_mul, zero_add, show g x = 0 from hgx, zero_mul] at h2
      exact h2
    have h := hreeb x (le_of_sq_le_sq (by rw [hsP]; linarith) (norm_nonneg _)) (R x)
      (by rw [hR1]; exact one_pos) (hRd x)
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, ← differential_re_apply hs,
      ← differential_im_apply hs] at h
    refine ⟨h.trans_eq ?_, ?_⟩
    · simp only [p, q, a, b]
      ring
    · simp only [E, hρx, hρd]
      ring
  obtain ⟨t, ht, h1⟩ := (isClosed_le continuous_const hP.continuous).isCompact.exists_forall_le'
    (s := {x | δ ≤ P x}) ((hp.mul hb).sub (hq.mul ha)).continuous.continuousOn (a := 0)
    fun x hx => (hfar x hx).1
  obtain ⟨h, hh, h2⟩ := isCompact_univ.exists_forall_le' (hG m).continuous.continuousOn (a := 0)
    fun x _ => Real.exp_pos _
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hP.continuous.continuousOn
  obtain ⟨X, hX, hX1, hX2, hXd⟩ := exists_scaledReebField hα (hG m) fun x => Real.exp_pos _
  refine hgoal ⟨G m, X, h * min 1 (t / (|B| + 1)), hG m, fun x => Real.exp_pos _, hX, hX1, hX2,
    by positivity, fun x => ?_⟩
  rw [hsP, hrate m x (X x) (hX1 x) (hXd x), mul_assoc]
  have h3 : min 1 (t / (|B| + 1)) * P x ≤ E x + 2 * m * κ x * σ x * P x := by
    rcases le_total (P x) δ with hx | hx
    · exact (mul_le_of_le_one_left (hP0 x) (min_le_left _ _)).trans (hm.2 x hx)
    · have h4 : P x ≤ |B| + 1 := by
        linarith [le_abs_self (P x), hB x (mem_univ x), le_abs_self B, Real.norm_eq_abs (P x)]
      have h5 : t / (|B| + 1) * P x ≤ t := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h4 ht.le
      have h6 := mul_nonneg (mul_nonneg hm.1 (hκσ x)) (hP0 x)
      have h7 := h1 x hx
      have h8 := mul_le_mul_of_nonneg_right (min_le_right 1 (t / (|B| + 1))) (hP0 x)
      simp only [Pi.mul_apply] at h7
      rw [(hfar x hx).2]
      linarith
  exact mul_le_mul (h2 x (mem_univ x)) h3 (by positivity) (Real.exp_pos _).le

/-- A function whose argument a Reeb field turns forward has a zero. -/
theorem exists_zero_of_turning [Nonempty M] (hβ : Manifold3.IsContactForm o β)
    {X : (x : M) → TangentSpace (𝓡 3) x} (hX : ∀ x, β x ![X x] = 1)
    (hXd : ∀ x v, Manifold.extDeriv (𝓡 3) β x ![X x, v] = 0) {s : M → ℂ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s)
    (hturn : ∀ x, s x ≠ 0 → 0 < (conj (s x) * dC s x (X x)).im) : ∃ x, s x = 0 := by
  by_contra! hne
  set p : M → ℝ := fun x => (s x).re
  set q : M → ℝ := fun x => (s x).im
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ p := contMDiff_re hs
  have hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q := contMDiff_im hs
  have hP : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => p x ^ 2 + q x ^ 2 := (hp.pow 2).add (hq.pow 2)
  have hP0 : ∀ x, 0 < p x ^ 2 + q x ^ 2 := fun x => by
    have h := Complex.normSq_pos.2 (hne x)
    rw [Complex.normSq_apply] at h
    simpa only [p, q, sq] using h
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (p x ^ 2 + q x ^ 2)⁻¹ :=
    hP.inv₀ fun x => (hP0 x).ne'
  -- the differential of the argument
  set θ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
    fun x => (p x ^ 2 + q x ^ 2)⁻¹ • turningForm s x
  have hτ := isSmoothForm_turningForm hs
  have hθ : Manifold.IsSmoothForm (𝓡 3) θ := hτ.fun_smul hf
  have hθd : ∀ x u v, Manifold.extDeriv (𝓡 3) θ x ![u, v] = 0 := fun x u v => by
    have hd : ∀ w : TangentSpace (𝓡 3) x, Manifold.differential (𝓡 3)
        (fun x => (p x ^ 2 + q x ^ 2)⁻¹) x ![w] = -(2 * (p x * (dC s x w).re +
          q x * (dC s x w).im)) / (p x ^ 2 + q x ^ 2) ^ 2 := fun w => by
      obtain ⟨γ, h0, hγ⟩ := exists_curve x w
      have h1 := (hγ _ hf).unique ((((hγ _ hp).pow 2).add ((hγ _ hq).pow 2)).inv
        (by simpa [h0] using (hP0 x).ne'))
      rw [h1]
      simp only [h0, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, p, q, differential_re_apply hs,
        differential_im_apply hs]
      ring
    rw [Manifold.extDeriv_fun_smul hf hτ]
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, Manifold.wedgeOne_apply_one,
      ContinuousLinearMap.mul_apply', hd, turningForm_apply hs, extDeriv_turningForm_apply hs,
      smul_eq_mul, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    have := (hP0 x).ne'
    field_simp
    simp only [p, q]
    ring
  -- its product with the form has a positive exterior derivative
  have hω := Manifold.IsSmoothForm.wedgeOne (ContinuousLinearMap.mul ℝ ℝ) hβ.1 hθ
  have hpos : ∀ x, IsPositiveAt o (Manifold.extDeriv (𝓡 3)
      (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) β θ)) x := fun x b hb => by
    obtain ⟨A, B, hA, hB, hBs⟩ := exists_linear_bilinear (β x) (Manifold.extDeriv (𝓡 3) β x)
    obtain ⟨T, -, hT, -⟩ := exists_linear_bilinear (θ x) (Manifold.extDeriv (𝓡 3) β x)
    let y : Fin 3 → ℝ := fun k => b.repr (X x) (finCongr finrank_euclideanSpace_fin.symm k)
    have hy : y 0 • frame b 0 + y 1 • frame b 1 + y 2 • frame b 2 = X x := by
      rw [← Fin.sum_univ_three fun k => y k • frame b k]
      refine Eq.trans ?_ (b.sum_repr (X x))
      rw [← Equiv.sum_comp (finCongr finrank_euclideanSpace_fin.symm)]
      rfl
    have h := wedge_eq_apply_mul_volume (T := T) hBs (by rw [← hA, hX]) (fun v => by rw [← hB, hXd])
      hy
    rw [show frame b = ![frame b 0, frame b 1, frame b 2] by funext i; fin_cases i <;> rfl,
      extDeriv_wedgeOne_closed hβ.1 hθ (hθd x)]
    simp only [hT, hB]
    have h1 : 0 < T (X x) := by
      rw [← hT]
      simp only [θ, ContinuousAlternatingMap.smul_apply, turningForm_apply hs, smul_eq_mul]
      exact mul_pos (inv_pos.2 (hP0 x)) (hturn x (hne x))
    exact lt_of_lt_of_eq (mul_pos h1 (volume_pos_of_isContactForm hβ hb (e := frame b)
      (fun _ => rfl) hA hB)) (h.symm.trans (by ring))
  have h0 := Manifold.eq_zero_of_integral_eq_zero o (by simp) finrank_euclideanSpace_fin.symm
    (fun x b hb => (hpos x b hb).le) hω.extDeriv.continuousInCharts
    (Manifold.integral_extDeriv_eq_zero o (by simp) hω)
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨b, hb⟩ := exists_positive_basis o x
  have h := hpos x b hb
  rw [h0] at h
  exact lt_irrefl _ h

/-- **An open book from a section.**  If `ds` is positive on the planes of `α` where `s` is small
and the Reeb direction turns the argument of `s` forward where `s` is not small, the argument of
`s` is the projection of an open book to which a multiple of `α` is adapted, and its binding is the
zero set. -/
theorem exists_isAdapted_of_section [Nonempty M] (hα : Manifold3.IsContactForm o α)
    {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s) {η : ℝ} (hη : 0 < η)
    (hplane : ∀ x, ‖s x‖ < η → ∀ u v, α x ![u] = 0 → α x ![v] = 0 →
      0 < Manifold.extDeriv (𝓡 3) α x ![u, v] →
      0 < (conj (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x u) *
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im)
    (hreeb : ∀ x, η / 2 ≤ ‖s x‖ → ∀ v, 0 < α x ![v] →
      (∀ u, Manifold.extDeriv (𝓡 3) α x ![v, u] = 0) →
      0 < (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im) :
    ∃ (B : Manifold3.OpenBook o) (H : M → ℝ), B.binding.carrier = {x | s x = 0} ∧
      B.proj = (fun x => s x / (‖s x‖ : ℂ)) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧ (∀ x, 0 < H x) ∧
      Manifold3.IsSupportingOpenBook.IsAdapted o B.binding B.proj fun y => (H y)⁻¹ • α y := by
  obtain ⟨H, X, c, hH, hpos, hX, hXα, hXd, hc, hturn⟩ :=
    exists_turning_multiple hα hs hη hplane hreeb
  have hβ : Manifold3.IsContactForm o fun y => (H y)⁻¹ • α y := by
    obtain ⟨-, -, A, -, hA, -, h1⟩ := isContactIsotopic_smul hα
      (hH.inv₀ fun x => (hpos x).ne') fun x => inv_pos.2 (hpos x)
    exact h1 ▸ hA 1
  have hzero := exists_zero_of_turning hβ (X := X) (fun x => by
    rw [ContinuousAlternatingMap.smul_apply, hXα, smul_eq_mul, inv_mul_cancel₀ (hpos x).ne'])
    hXd hs fun x hx => lt_of_lt_of_le (by positivity) (hturn x)
  obtain ⟨B, hL, hπ, hB⟩ := exists_isAdapted_of_turning hα hs hH hpos hX hXα hXd hc hturn
    (fun x hx => hplane x (by rwa [hx, norm_zero])) hzero
  exact ⟨B, H, hL, hπ, hH, hpos, hB⟩

/-- The open book of a section supports the contact form. -/
theorem exists_isSupportingOpenBook_of_section [Nonempty M] (hα : Manifold3.IsContactForm o α)
    {s : M → ℂ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ s) {η : ℝ} (hη : 0 < η)
    (hplane : ∀ x, ‖s x‖ < η → ∀ u v, α x ![u] = 0 → α x ![v] = 0 →
      0 < Manifold.extDeriv (𝓡 3) α x ![u, v] →
      0 < (conj (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x u) *
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im)
    (hreeb : ∀ x, η / 2 ≤ ‖s x‖ → ∀ v, 0 < α x ![v] →
      (∀ u, Manifold.extDeriv (𝓡 3) α x ![v, u] = 0) →
      0 < (conj (s x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) s x v)).im) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) M n), L.carrier = {x | s x = 0} ∧
      Manifold3.IsSupportingOpenBook o α L fun x => s x / (‖s x‖ : ℂ) := by
  obtain ⟨B, H, hL, hπ, hH, hpos, hB⟩ := exists_isAdapted_of_section hα hs hη hplane hreeb
  exact ⟨_, B.binding, hL, hπ ▸ ⟨B.numBinding_pos, B.isOpenBook, _, isContactIsotopic_smul hα
    (hH.inv₀ fun x => (hpos x).ne') fun x => inv_pos.2 (hpos x), hB⟩⟩

end FurtherProofs.ContactClass
