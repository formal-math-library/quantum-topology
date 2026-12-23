import Canon.Lemmas.FurtherTheory.Faithful.Operator.Algebra
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Germ
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Hermitian
import Canon.Lemmas.Disproofs.HitchinConnection.CriticalPoint

/-!
# Complex frames on germs

On the germs of functions of two variables, the second one in a complex space `V`, a vector `v` of
`V` gives the derivations `(∂ᵥ - √-1 ∂_{√-1 v}) / 2` and `(∂ᵥ + √-1 ∂_{√-1 v}) / 2`, and a
connection form the covariant derivatives over them.

## Main results

* `FurtherTheory.Faithful.smoothGerm.wcov_wcov`: the commutators of the covariant derivatives, for a
  curvature of type `(1, 1)`.
-/

open Filter Disproofs
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

namespace smoothGerm

section Form

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {y : V} {ϑ : V → V →L[ℝ] ℝ}
  (hϑ : ContDiffAt ℝ ∞ ϑ y)

/-- The germ of the value of a real one-form on a vector. -/
def form (v : V) : smoothGerm y :=
  mk (fun z => (ϑ z v : ℂ))
    (Complex.ofRealCLM.contDiff.contDiffAt.comp y (hϑ.clm_apply contDiffAt_const))

end Form

variable {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℂ V] {y : W × V} {ϑ : W × V → W × V →L[ℝ] ℝ} (hϑ : ContDiffAt ℝ ∞ ϑ y) (k : ℕ)

/-- The derivation `(∂ᵥ + c ∂_{√-1 v}) / 2` along a vector `v` of the second factor. -/
def wderiv (c : ℂ) (v : V) : Derivation ℂ (smoothGerm y) (smoothGerm y) :=
  (2⁻¹ : ℂ) • (deriv (0, v) + c • deriv (0, Complex.I • v))

/-- The value of the connection form on `(v + c √-1 v) / 2`. -/
def wform (c : ℂ) (v : V) : smoothGerm y :=
  (2⁻¹ : ℂ) • (form hϑ (0, v) + c • form hϑ (0, Complex.I • v))

/-- The covariant derivative along `(v + c √-1 v) / 2`, on the `k`-th power of the line bundle. -/
def wcov (c : ℂ) (v : V) : smoothGerm y →+ smoothGerm y :=
  (wderiv c v).toLinearMap.toAddMonoidHom +
    AddMonoidHom.mulLeft ((k * Complex.I : ℂ) • wform hϑ c v)

/-- The value of the derivation. -/
theorem wderiv_apply (c : ℂ) (v : V) (γ : smoothGerm y) :
    wderiv c v γ = (2⁻¹ : ℂ) • (deriv (0, v) γ + c • deriv (0, Complex.I • v) γ) := rfl

/-- The value of the covariant derivative. -/
theorem wcov_apply (c : ℂ) (v : V) (γ : smoothGerm y) :
    wcov hϑ k c v γ = wderiv c v γ + (k * Complex.I : ℂ) • wform hϑ c v * γ := rfl

/-- The derivative of the germ of a function. -/
theorem IsGermOf.wderiv {γ : smoothGerm y} {f : W × V → ℂ} (h : IsGermOf γ f) (c : ℂ) (v : V) :
    IsGermOf (wderiv c v γ) fun z => typePart c (fun u => fderiv ℝ f z (0, u)) v :=
  (((h.deriv _).add ((h.deriv _).smul c)).smul _)

/-- The covariant derivative of the germ of a function. -/
theorem IsGermOf.wcov {γ : smoothGerm y} {f : W × V → ℂ} (h : IsGermOf γ f) (c : ℂ) (v : V) :
    IsGermOf (wcov hϑ k c v γ) fun z => typePart c (fun u => frameCov ϑ k f z (0, u)) v := by
  refine ((h.wderiv c v).add (((((isGermOf_mk _).add ((isGermOf_mk _).smul c)).smul _).smul _).mul
    h)).congr (.of_forall fun z => ?_)
  have h1 : ∀ u, frameCov ϑ k f z u =
    fderiv ℝ f z u + f z * (k * Complex.I) * (ϑ z u : ℂ) := fun _ => rfl
  simp only [typePart, h1]
  ring

/-- The germ of a function of the second variable. -/
def ofSnd (f : V → ℂ) (hf : ContDiffAt ℝ ∞ f y.2) : smoothGerm y :=
  mk (fun z => f z.2) (hf.comp y contDiffAt_snd)

/-- The germ of a function of the second variable is its germ. -/
theorem isGermOf_ofSnd {f : V → ℂ} (hf : ContDiffAt ℝ ∞ f y.2) :
    IsGermOf (ofSnd f hf) fun z => f z.2 := rfl

/-- A function of the second variable is smooth when it has a germ. -/
theorem IsGermOf.contDiffAt_snd {γ : smoothGerm y} {f : V → ℂ} (h : IsGermOf γ fun z => f z.2) :
    ContDiffAt ℝ ∞ f y.2 :=
  ContDiffAt.comp (g := fun z : W × V => f z.2) y.2 (show ContDiffAt ℝ ∞ _ (y.1, y.2) from
    h.contDiffAt) (contDiffAt_const.prodMk contDiffAt_id)

/-- The derivative of the germ of a function of the second variable. -/
theorem IsGermOf.wderiv_snd {γ : smoothGerm y} {f : V → ℂ} (h : IsGermOf γ fun z => f z.2)
    (c : ℂ) (v : V) :
    IsGermOf (smoothGerm.wderiv c v γ) fun z => typePart c (fderiv ℝ f z.2) v := by
  refine (h.wderiv c v).congr ?_
  filter_upwards [continuousAt_snd.eventually (eventually_differentiableAt h.contDiffAt_snd)]
    with z hz
  have h1 : ∀ u : V, fderiv ℝ (fun z : W × V => f z.2) z (0, u) = fderiv ℝ f z.2 u := fun u => by
    have h2 := hz.hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
    exact congrArg (fun L : W × V →L[ℝ] ℂ => L (0, u)) h2.fderiv
  simp only [h1]

/-- The derivative of the coefficients of the connection form. -/
theorem IsGermOf.deriv_form (v w : W × V) :
    IsGermOf (smoothGerm.deriv v (form hϑ w)) fun z => (fderiv ℝ ϑ z v w : ℂ) := by
  refine ((isGermOf_mk _).deriv v).congr ?_
  have h : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ ϑ z :=
    ((hϑ.of_le (m := 1) (by simp)).eventually (by simp)).mono fun _ h =>
      h.differentiableAt (by simp)
  filter_upwards [h] with z hz
  have h2 := Complex.ofRealCLM.hasFDerivAt.comp z (hz.hasFDerivAt.clm_apply (hasFDerivAt_const w z))
  refine (congrArg (fun L : W × V →L[ℝ] ℂ => L v) h2.fderiv).trans ?_
  simp

/-- The derivations commute. -/
theorem wderiv_comm (c c' : ℂ) (v v' : V) (γ : smoothGerm y) :
    wderiv c v (wderiv c' v' γ) = wderiv c' v' (wderiv c v γ) := by
  simp only [wderiv_apply, Derivation.map_smul, Derivation.map_add, deriv_comm (0, v) _ γ,
    deriv_comm (0, Complex.I • v) _ γ]
  module

/-- The rule of Leibniz. -/
theorem isCovariant_wcov (c : ℂ) (v : V) : IsCovariant (wderiv c v) (wcov hϑ k c v) := by
  intro f s
  simp only [wcov_apply, Derivation.leibniz, smul_eq_mul]
  ring

section Curvature

variable {b : V → V → smoothGerm y}
  (hb : ∀ v w, deriv (0, v) (form hϑ (0, w)) - deriv (0, w) (form hϑ (0, v)) = -b v w)
  (hJ : ∀ v w, b (Complex.I • v) (Complex.I • w) = b v w)
  (hJ' : ∀ v w, b (Complex.I • v) w = -b v (Complex.I • w))
include hb hJ hJ'

/-- The parts of type `(2, 0)` and `(1, 1)` of the derivative of the connection form. -/
theorem wderiv_wform (v w : V) :
    wderiv (-Complex.I) w (wform hϑ (-Complex.I) v) =
      wderiv (-Complex.I) v (wform hϑ (-Complex.I) w) ∧
    wderiv Complex.I w (wform hϑ (-Complex.I) v) - wderiv (-Complex.I) v (wform hϑ Complex.I w) =
      (2⁻¹ : ℂ) • (b v w + Complex.I • b v (Complex.I • w)) := by
  have h0 : ∀ v w, b v w = -b w v := fun v w => by
    rw [eq_neg_iff_add_eq_zero, ← neg_eq_zero, neg_add, ← hb, ← hb]
    abel
  have h1 := hb w v
  have h2 := hb w (Complex.I • v)
  have h3 := hb (Complex.I • w) v
  have h4 := hb (Complex.I • w) (Complex.I • v)
  rw [h0 w v] at h1
  rw [h0 w _, hJ'] at h2
  rw [hJ', h0 w, hJ'] at h3
  rw [hJ, h0 w v] at h4
  simp only [wderiv_apply, wform, Derivation.map_smul, Derivation.map_add]
  simp only [Algebra.smul_def, map_neg]
  obtain ⟨i, hi⟩ : ∃ i, algebraMap ℂ (smoothGerm y) Complex.I = i := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, algebraMap ℂ (smoothGerm y) 2⁻¹ = t := ⟨_, rfl⟩
  have hi2 : i * i = -1 := by rw [← hi, ← map_mul, Complex.I_mul_I, map_neg, map_one]
  have ht2 : 2 * t = 1 := by
    rw [← ht, ← map_ofNat (algebraMap ℂ (smoothGerm y)) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero,
      map_one]
  rw [hi, ht]
  constructor
  · linear_combination t * t * (h1 - i * h2 - i * h3 - h4) + t * t * hi2 *
      (deriv (0, Complex.I • w) (form hϑ (0, Complex.I • v)) -
        deriv (0, Complex.I • v) (form hϑ (0, Complex.I • w)))
  · linear_combination t * t * (h1 - i * h2 + i * h3 + h4) +
      t * (b v w + i * b v (Complex.I • w)) * ht2 - t * t * hi2 *
      (deriv (0, Complex.I • w) (form hϑ (0, Complex.I • v)) -
        deriv (0, Complex.I • v) (form hϑ (0, Complex.I • w)))

/-- The part of type `(1, 1)` of the curvature is closed. -/
theorem wderiv_curvature (u v w : V) :
    wderiv (-Complex.I) u ((2⁻¹ : ℂ) • (b v w + Complex.I • b v (Complex.I • w))) =
      wderiv (-Complex.I) v ((2⁻¹ : ℂ) • (b u w + Complex.I • b u (Complex.I • w))) := by
  rw [← (wderiv_wform hϑ hb hJ hJ' v w).2, ← (wderiv_wform hϑ hb hJ hJ' u w).2, Derivation.map_sub,
    Derivation.map_sub, wderiv_comm _ _ u v, wderiv_comm _ _ u w, wderiv_comm _ _ v w,
    (wderiv_wform hϑ hb hJ hJ' v u).1]

/-- The commutator of the covariant derivatives of the types `(0, 1)` and `(1, 0)`. -/
theorem wcov_wcov (v w : V) (γ : smoothGerm y) :
    wcov hϑ k Complex.I w (wcov hϑ k (-Complex.I) v γ) =
      wcov hϑ k (-Complex.I) v (wcov hϑ k Complex.I w γ) +
        (k * Complex.I : ℂ) • ((2⁻¹ : ℂ) • (b v w + Complex.I • b v (Complex.I • w))) * γ := by
  rw [← (wderiv_wform hϑ hb hJ hJ' v w).2]
  simp only [wcov_apply, Derivation.map_add, Derivation.leibniz, Derivation.map_smul, smul_eq_mul,
    wderiv_comm _ _ v w]
  simp only [Algebra.smul_def]
  ring

end Curvature

end smoothGerm

end FurtherTheory.Faithful
