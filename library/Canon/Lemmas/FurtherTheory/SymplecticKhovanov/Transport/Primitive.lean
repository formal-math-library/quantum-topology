/-
The Liouville form along the transport in a tame family.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Evolution

/-!
# Primitives of the transport

The transport from the time `r` to the time `s` with the rescaling `σ` pulls the form
`Im ⟪y, ·⟫ / 2` of the fibres back to `exp (-σ (s - r))` times itself, up to the differential of a
function, which is smooth in all variables.

## Main result

* `SeidelSmith.Transport.IsEvolution.exists_primitive`.
-/

open Function Set Filter Topology MeasureTheory
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith.Transport

variable {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {G : B × E → W} {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {b : Q × ℝ → B} {σ : Q → ℝ}
  {S : Set Q} {J : Set ℝ} {φ : Q → ℝ → ℝ → E → E}

/-- The integral over an interval with variable ends of a function that is smooth in all variables
is smooth. -/
theorem contDiff_integral_ends {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r s : P → ℝ} (hr : ContDiff ℝ ∞ r)
    (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ fun p => ∫ t in r p..s p, f (p, t) := by
  have h1 : (fun p => ∫ t in r p..s p, f (p, t)) =
      fun p => (s p - r p) • ∫ x in (0 : ℝ)..1, f (p, r p + (s p - r p) * x) := funext fun p => by
    rw [intervalIntegral.smul_integral_comp_add_mul (fun t => f (p, t))]
    simp
  rw [h1]
  exact (hs.sub hr).smul (contDiff_intervalIntegral_of_contDiff
    (ψ := fun p x => f (p, r p + (s p - r p) * x)) (hf.comp (contDiff_fst.prodMk
      ((hr.comp contDiff_fst).add (((hs.comp contDiff_fst).sub (hr.comp contDiff_fst)).mul
        contDiff_snd)))))

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
/-- The transport preserves, up to a factor, the Liouville form of the fibres modulo the
differential of an integral of that form along the lines. -/
theorem IsEvolution.exists_primitive_integral (h : IsEvolution G b σ S J φ) (hσ : ContDiff ℝ ∞ σ)
    (hJ : J.OrdConnected) :
    ∃ κ : Q → ℝ → ℝ → E → ℝ, ContDiff ℝ ∞ (fun p : Q × ℝ × ℝ × E => κ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      (∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)), ∀ v, slope G (b (q, r), y) v = 0 →
        Real.exp (σ q * (s - r)) * ((⟪φ q r s y, fderiv ℝ (φ q r s) y v⟫_ℂ).im / 2) -
          (⟪y, v⟫_ℂ).im / 2 = fderiv ℝ (κ q r s) y v) ∧
      ∀ q r s y, κ q r s y = ∫ t in r..s, Real.exp (σ q * (t - r)) *
        ((⟪φ q r t y, deriv (fun t => φ q r t y) t⟫_ℂ).im / 2) := by
  let Φ : Q × ℝ × ℝ × E → E := fun p => φ p.1 p.2.1 p.2.2.1 p.2.2.2
  have hΦ : ContDiff ℝ ∞ Φ := h.contDiff
  let Φ' : Q × ℝ × ℝ × E → E := fun p => fderiv ℝ Φ p (0, 0, 1, 0)
  have hΦ' : ContDiff ℝ ∞ Φ' := (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd : ∀ q r t y, HasDerivAt (fun t => φ q r t y) (Φ' (q, r, t, y)) t := fun q r t y =>
    HasFDerivAt.comp_hasDerivAt_of_eq t (hΦ.differentiable (by simp) (q, r, t, y)).hasFDerivAt
      ((hasDerivAt_const t q).prodMk ((hasDerivAt_const t r).prodMk
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t y)))) rfl
  let g : Q × ℝ × ℝ × E → ℝ := fun p =>
    Real.exp (σ p.1 * (p.2.2.1 - p.2.1)) * ((⟪Φ p, Φ' p⟫_ℂ).im / 2)
  have hg : ContDiff ℝ ∞ g :=
    (((hσ.comp contDiff_fst).mul (by fun_prop)).exp).mul
      ((Complex.imCLM.contDiff.comp (hΦ.inner ℂ hΦ')).div_const 2)
  let κ : Q → ℝ → ℝ → E → ℝ := fun q r s y => ∫ t in r..s, g (q, r, t, y)
  have hκ : ContDiff ℝ ∞ fun p : Q × ℝ × ℝ × E => κ p.1 p.2.1 p.2.2.1 p.2.2.2 :=
    contDiff_integral_ends (f := fun p : (Q × ℝ × ℝ × E) × ℝ => g (p.1.1, p.1.2.1, p.2, p.1.2.2.2))
      (r := fun p => p.2.1) (s := fun p => p.2.2.1) (hg.comp (by fun_prop)) (by fun_prop)
      (by fun_prop)
  refine ⟨κ, hκ, fun q hq r hr s hs y hy v hv => ?_, fun q r s y => by
    simp only [(hd q r _ y).deriv]
    rfl⟩
  let e : ℝ → ℝ := fun t => Real.exp (σ q * (t - r))
  have he : ∀ t, HasDerivAt e (e t * σ q) t := fun t => by
    simpa using (((hasDerivAt_id t).sub_const r).const_mul (σ q)).exp
  have hφs : ∀ t, HasFDerivAt (φ q r t) (fderiv ℝ (φ q r t) y) y := fun t =>
    ((hΦ.comp (f := fun y : E => (q, r, t, y)) (by fun_prop)).differentiable (by simp)
      y).hasFDerivAt
  have hφs' : ∀ t, HasFDerivAt (fun y => Φ' (q, r, t, y))
      (fderiv ℝ (fun y => Φ' (q, r, t, y)) y) y := fun t =>
    ((hΦ'.comp (f := fun y : E => (q, r, t, y)) (by fun_prop)).differentiable (by simp)
      y).hasFDerivAt
  -- the derivatives of the three terms
  have hD : ∀ t, HasDerivAt (fun t => fderiv ℝ (φ q r t) y v)
      (fderiv ℝ (fun y => Φ' (q, r, t, y)) y v) t := fun t =>
    hasDerivAt_fderiv_apply (f := fun p : ℝ × E => φ q r p.1 p.2)
      (hΦ.comp (f := fun p : ℝ × E => (q, r, p.1, p.2)) (by fun_prop)) (hd q r t) y v
  have hK : ∀ t, HasDerivAt (fun t => fderiv ℝ (κ q r t) y v)
      (fderiv ℝ (fun y => g (q, r, t, y)) y v) t := fun t => by
    refine hasDerivAt_fderiv_apply (f := fun p : ℝ × E => κ q r p.1 p.2)
      (hκ.comp (f := fun p : ℝ × E => (q, r, p.1, p.2)) (by fun_prop)) (fun y => ?_) y v
    exact ((hg.continuous.comp (f := fun t : ℝ => (q, r, t, y))
      (by fun_prop)).integral_hasStrictDerivAt r t).hasDerivAt
  have hgv : ∀ t, fderiv ℝ (fun y => g (q, r, t, y)) y v = e t *
      (((⟪φ q r t y, fderiv ℝ (fun y => Φ' (q, r, t, y)) y v⟫_ℂ).im +
        (⟪fderiv ℝ (φ q r t) y v, Φ' (q, r, t, y)⟫_ℂ).im) / 2) := fun t => by
    have h1 := fderiv_inner_apply ℂ (hφs t).differentiableAt (hφs' t).differentiableAt v
    have h2 : HasFDerivAt (fun y => ⟪φ q r t y, Φ' (q, r, t, y)⟫_ℂ) _ y :=
      ((hφs t).differentiableAt.inner ℂ (hφs' t).differentiableAt).hasFDerivAt
    have h3 : HasFDerivAt (fun y => g (q, r, t, y)) _ y :=
      (((Complex.imCLM.hasFDerivAt.comp y h2).mul_const
        (1 / 2)).const_mul (e t)).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp [g, e, Φ, div_eq_mul_inv])
    rw [h3.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, h1, smul_eq_mul,
      Complex.imCLM_apply, Complex.add_im]
    ring
  let F : ℝ → ℝ := fun t => e t * ((⟪φ q r t y, fderiv ℝ (φ q r t) y v⟫_ℂ).im / 2) -
    fderiv ℝ (κ q r t) y v
  have hF : ∀ t ∈ uIcc r s, HasDerivWithinAt F 0 (uIcc r s) t := fun t ht => by
    have htJ := hJ.uIcc_subset hr hs ht
    have h1 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.inner ℂ (hd q r t y) (hD t))).div_const 2
    refine ((((he t).mul h1).sub (hK t)).congr_deriv ?_).hasDerivWithinAt
    obtain ⟨V, hV, ho⟩ := h.velocity q hq r hr t htJ y hy
    have h2 := congrArg Complex.im (ho _ ((h.slope_fderiv q hq r hr t htJ y hy v).trans hv))
    rw [hV.unique (hd q r t y), inner_add_left, inner_smul_left, Complex.conj_ofReal,
      Complex.add_im, Complex.im_ofReal_mul, Complex.zero_im] at h2
    have h3 : (⟪fderiv ℝ (φ q r t) y v, Φ' (q, r, t, y)⟫_ℂ).im =
        -(⟪Φ' (q, r, t, y), fderiv ℝ (φ q r t) y v⟫_ℂ).im := by
      rw [← inner_conj_symm, Complex.conj_im]
    rw [hgv, h3]
    simp only [Function.comp_apply, Complex.imCLM_apply, Complex.add_im]
    linear_combination e t * h2
  have h1 := (convex_uIcc r s).norm_image_sub_le_of_norm_hasDerivWithin_le hF
    (C := 0) (fun _ _ => norm_zero.le) left_mem_uIcc right_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h1
  have h2 : φ q r r = id := funext fun y => h.self q r y
  have h3 : κ q r r = fun _ => 0 := funext fun y => by simp [κ]
  have h4 : F r = (⟪y, v⟫_ℂ).im / 2 := by simp [F, e, h2, h3]
  rw [h4] at h1
  exact (sub_eq_iff_eq_add.1 h1).symm ▸ by ring

omit [NormedAddCommGroup B] [NormedSpace ℝ B] in
/-- **The transport is exact.**  Up to a factor it preserves the Liouville form of the fibres modulo
differentials of functions that are smooth in all variables. -/
theorem IsEvolution.exists_primitive (h : IsEvolution G b σ S J φ) (hσ : ContDiff ℝ ∞ σ)
    (hJ : J.OrdConnected) :
    ∃ κ : Q → ℝ → ℝ → E → ℝ, ContDiff ℝ ∞ (fun p : Q × ℝ × ℝ × E => κ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
      ∀ q ∈ S, ∀ r ∈ J, ∀ s ∈ J, ∀ y ∈ level G (b (q, r)), ∀ v, slope G (b (q, r), y) v = 0 →
        Real.exp (σ q * (s - r)) * ((⟪φ q r s y, fderiv ℝ (φ q r s) y v⟫_ℂ).im / 2) -
          (⟪y, v⟫_ℂ).im / 2 = fderiv ℝ (κ q r s) y v := by
  obtain ⟨κ, hκ, hκφ, -⟩ := h.exists_primitive_integral hσ hJ
  exact ⟨κ, hκ, hκφ⟩

end SeidelSmith.Transport
