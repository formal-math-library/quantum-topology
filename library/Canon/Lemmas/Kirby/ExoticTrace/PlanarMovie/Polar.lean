/-
Polar coordinates of the plane about a point of the unit disc, adapted to the unit circle.
-/
import Canon.Lemmas.Analysis.SecondDerivative
import Canon.Lemmas.Knot.Concordance.Height
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Polar coordinates about a point of the unit disc

For a point `p₀` of the open unit disc the map
`(t, u) ↦ p₀ + exp (A + B u) (exp (t i) - p₀)`, `0 < B`, is a covering of the plane without `p₀`
by the plane, with the deck translations of the periodic strip: the lines `u = const` go to the
images of the unit circle under the homotheties about `p₀`.  It reverses the orientation.

## Main results

* `Kirby.ExoticTrace.exists_discPolar_eq`, `Kirby.ExoticTrace.exists_eq_add_deck_of_discPolar_eq`:
  it is onto the plane without `p₀` and injective up to deck translations.
* `Kirby.ExoticTrace.norm_discPolar_lt_one_iff`: the unit disc in these coordinates.
* `Kirby.ExoticTrace.fderiv_comp_discPolar_snd`: the `u`-derivative of a composed function is its
  radial derivative.
* `Kirby.ExoticTrace.apply_I_fderiv_discPolar_hamiltonian`: the Hamiltonian field of a composed
  height goes to a vector field running with larger values on its right.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace Kirby.ExoticTrace

/-- Polar coordinates about `p₀`: the circle of the parameter `u` is the unit circle moved by
the homothety about `p₀` of factor `exp (A + B u)`. -/
def discPolar (p₀ : ℂ) (A B : ℝ) (p : ℝ × ℝ) : ℂ :=
  p₀ + Real.exp (A + B * p.2) • (Complex.exp (p.1 * Complex.I) - p₀)

variable {p₀ : ℂ} {A B : ℝ}

theorem contDiff_discPolar : ContDiff ℝ ∞ (discPolar p₀ A B) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Complex.exp (p.1 * Complex.I) :=
    ((Complex.contDiff_exp (𝕜 := ℂ) (n := ∞)).restrict_scalars ℝ).comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  exact contDiff_const.add ((Real.contDiff_exp.comp
    (contDiff_const.add (contDiff_const.mul contDiff_snd))).smul (h1.sub contDiff_const))

theorem discPolar_add_deck (p : ℝ × ℝ) (k : ℤ) :
    discPolar p₀ A B (p + Knot.deck k) = discPolar p₀ A B p := by
  have h : Complex.exp (((p.1 + k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (p.1 * Complex.I) := by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩
  simp only [discPolar, Prod.fst_add, Prod.snd_add, Knot.deck_fst, Knot.deck_snd, add_zero, h]

/-- On a ray from a point of the open unit disc there is at most one point of the unit circle. -/
theorem eq_one_of_norm_add_smul_eq {v : ℂ} {k : ℝ} (hp₀ : ‖p₀‖ < 1) (hk : 0 < k)
    (h1 : ‖p₀ + v‖ = 1) (hk1 : ‖p₀ + k • v‖ = 1) : k = 1 := by
  have hp : p₀.re * p₀.re + p₀.im * p₀.im < 1 := by
    have := Complex.sq_norm p₀
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg p₀]
  have e1 := Complex.sq_norm (p₀ + v)
  have e2 := Complex.sq_norm (p₀ + k • v)
  rw [Complex.normSq_apply, h1] at e1
  rw [Complex.normSq_apply, hk1] at e2
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    one_pow] at e1 e2
  by_contra hne
  have h3 : (k - 1) * (k * (v.re * v.re + v.im * v.im) + (1 - (p₀.re * p₀.re + p₀.im * p₀.im)))
      = 0 := by linear_combination k * e1 - e2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact hne (by linarith)
  · nlinarith [mul_nonneg hk.le (add_nonneg (mul_self_nonneg v.re) (mul_self_nonneg v.im))]

theorem exp_sub_ne_zero (hp₀ : ‖p₀‖ < 1) (t : ℝ) : Complex.exp (t * Complex.I) - p₀ ≠ 0 := by
  intro h
  rw [← sub_eq_zero.1 h, Complex.norm_exp_ofReal_mul_I] at hp₀
  exact lt_irrefl _ hp₀

/-- The polar coordinates are injective up to deck translations. -/
theorem exists_eq_add_deck_of_discPolar_eq (hp₀ : ‖p₀‖ < 1) (hB : 0 < B) {p q : ℝ × ℝ}
    (h : discPolar p₀ A B p = discPolar p₀ A B q) : ∃ k : ℤ, p = q + Knot.deck k := by
  set s := Real.exp (A + B * p.2) with hs
  set s' := Real.exp (A + B * q.2) with hs'
  have hs0 : 0 < s := Real.exp_pos _
  have hs'0 : 0 < s' := Real.exp_pos _
  have h' : Complex.exp (q.1 * Complex.I) - p₀ =
      (s / s') • (Complex.exp (p.1 * Complex.I) - p₀) := by
    have h2 : s • (Complex.exp (p.1 * Complex.I) - p₀) =
        s' • (Complex.exp (q.1 * Complex.I) - p₀) := add_left_cancel h
    rw [div_eq_inv_mul, ← smul_smul, h2, smul_smul, inv_mul_cancel₀ hs'0.ne', one_smul]
  have hk : s / s' = 1 := by
    refine eq_one_of_norm_add_smul_eq (v := Complex.exp (p.1 * Complex.I) - p₀) hp₀
      (div_pos hs0 hs'0) ?_ ?_
    · rw [add_sub_cancel, Complex.norm_exp_ofReal_mul_I]
    · rw [← h', add_sub_cancel, Complex.norm_exp_ofReal_mul_I]
  have h2 : p.2 = q.2 := by
    have := Real.exp_injective ((div_eq_one_iff_eq hs'0.ne').1 hk)
    nlinarith
  have h3 : Complex.exp (p.1 * Complex.I) = Complex.exp (q.1 * Complex.I) := by
    rw [hk, one_smul] at h'
    exact (sub_left_inj.1 h').symm
  obtain ⟨k, hk'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
  refine ⟨k, Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add, Knot.deck_fst]
    have := congrArg Complex.im hk'
    simpa using this
  · simp only [Prod.snd_add, Knot.deck_snd, add_zero, h2]

/-- The polar coordinates reach every point but `p₀`. -/
theorem exists_discPolar_eq (hp₀ : ‖p₀‖ < 1) (hB : 0 < B) {z : ℂ} (hz : z ≠ p₀) :
    ∃ p, discPolar p₀ A B p = z := by
  set v := z - p₀ with hv
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hc : Continuous fun l : ℝ => ‖p₀ + l • v‖ := by fun_prop
  obtain ⟨l, hl, hl1⟩ : ∃ l ∈ Icc (0 : ℝ) (2 / ‖v‖), ‖p₀ + l • v‖ = 1 := by
    refine intermediate_value_Icc (by positivity) hc.continuousOn ⟨?_, ?_⟩
    · simpa using hp₀.le
    · have h1 : ‖(2 / ‖v‖) • v‖ = 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hv0.ne']
      have h2 := norm_sub_norm_le ((2 / ‖v‖) • v) (-p₀)
      rw [sub_neg_eq_add, norm_neg, add_comm, h1] at h2
      rw [add_comm p₀] at h2 ⊢
      linarith
  have hl0 : 0 < l := by
    refine lt_of_le_of_ne hl.1 fun h => ?_
    rw [← h, zero_smul, add_zero] at hl1
    exact absurd hl1 hp₀.ne
  refine ⟨(Complex.arg (p₀ + l • v), (Real.log l⁻¹ - A) / B), ?_⟩
  have hx : Complex.exp ((Complex.arg (p₀ + l • v) : ℂ) * Complex.I) = p₀ + l • v := by
    have := Complex.norm_mul_exp_arg_mul_I (p₀ + l • v)
    rwa [hl1, Complex.ofReal_one, one_mul] at this
  simp only [discPolar, hx, mul_div_cancel₀ _ hB.ne', add_sub_cancel, add_sub_cancel_left]
  rw [Real.exp_log (inv_pos.2 hl0), smul_smul, inv_mul_cancel₀ hl0.ne', one_smul]
  simp [hv]

theorem discPolar_ne (hp₀ : ‖p₀‖ < 1) (p : ℝ × ℝ) : discPolar p₀ A B p ≠ p₀ := by
  intro h
  rw [discPolar, add_eq_left, smul_eq_zero] at h
  exact h.elim (Real.exp_pos _).ne' (exp_sub_ne_zero hp₀ _)

/-- The image of the unit disc: the parameters with factor less than one. -/
theorem norm_discPolar_lt_one_iff (hp₀ : ‖p₀‖ < 1) (p : ℝ × ℝ) :
    ‖discPolar p₀ A B p‖ < 1 ↔ A + B * p.2 < 0 := by
  set s := Real.exp (A + B * p.2) with hs
  set x := Complex.exp (p.1 * Complex.I) with hx
  have hx1 : ‖x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hs0 : 0 < s := Real.exp_pos _
  have key : ∀ (l : ℝ) (w : ℂ), 0 ≤ l → l ≤ 1 → ‖p₀ + l • w‖ ≤ (1 - l) * ‖p₀‖ + l * ‖p₀ + w‖ :=
    fun l w h0 h1 => by
      have e : p₀ + l • w = (1 - l) • p₀ + l • (p₀ + w) := by
        rw [sub_smul, one_smul, smul_add]; abel
      rw [e]
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1), Real.norm_of_nonneg h0]
  rw [← Real.exp_lt_one_iff, ← hs]
  show ‖p₀ + s • (x - p₀)‖ < 1 ↔ s < 1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hle
    have h1 := key s⁻¹ (s • (x - p₀)) (inv_nonneg.2 hs0.le) (inv_le_one_of_one_le₀ (not_lt.1 hle))
    rw [smul_smul, inv_mul_cancel₀ hs0.ne', one_smul, add_sub_cancel, hx1] at h1
    have h2 : s⁻¹ * ‖p₀ + s • (x - p₀)‖ < s⁻¹ * 1 := mul_lt_mul_of_pos_left h (inv_pos.2 hs0)
    have h3 : (1 - s⁻¹) * ‖p₀‖ ≤ (1 - s⁻¹) * 1 := mul_le_mul_of_nonneg_left hp₀.le
      (sub_nonneg.2 (inv_le_one_of_one_le₀ (not_lt.1 hle)))
    linarith
  · have h1 := key s (x - p₀) hs0.le h.le
    rw [add_sub_cancel, hx1] at h1
    have h3 : (1 - s) * ‖p₀‖ < (1 - s) * 1 := mul_lt_mul_of_pos_left hp₀ (sub_pos.2 h)
    linarith

/-- The derivative of the polar coordinates. -/
theorem fderiv_discPolar_apply (p v : ℝ × ℝ) :
    fderiv ℝ (discPolar p₀ A B) p v =
      v.1 • (Real.exp (A + B * p.2) • (Complex.I * Complex.exp (p.1 * Complex.I))) +
        v.2 • (B • (discPolar p₀ A B p - p₀)) := by
  have hd : HasFDerivAt (discPolar p₀ A B) (fderiv ℝ (discPolar p₀ A B) p) (p.1, p.2) :=
    (contDiff_discPolar.differentiable (by simp) p).hasFDerivAt
  have g1 : HasDerivAt (fun t : ℝ => discPolar p₀ A B (t, p.2))
      (fderiv ℝ (discPolar p₀ A B) p (1, 0)) p.1 :=
    hd.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1
      ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2))
  have g2 : HasDerivAt (fun u : ℝ => discPolar p₀ A B (p.1, u))
      (fderiv ℝ (discPolar p₀ A B) p (0, 1)) p.2 :=
    hd.comp_hasDerivAt (f := fun u : ℝ => (p.1, u)) p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))
  have h1 : HasDerivAt (fun t : ℝ => discPolar p₀ A B (t, p.2))
      (Real.exp (A + B * p.2) • (Complex.I * Complex.exp (p.1 * Complex.I))) p.1 := by
    have := (((hasDerivAt_id' p.1).ofReal_comp.mul_const Complex.I).cexp.sub_const p₀).const_smul
      (Real.exp (A + B * p.2))
    exact (this.const_add p₀).congr_deriv (by simp [mul_comm])
  have h2 : HasDerivAt (fun u : ℝ => discPolar p₀ A B (p.1, u))
      (B • (discPolar p₀ A B p - p₀)) p.2 := by
    have := ((((hasDerivAt_id' p.2).const_mul B).const_add A).exp.smul_const
      (Complex.exp (p.1 * Complex.I) - p₀))
    refine (this.const_add p₀).congr_deriv ?_
    simp only [discPolar, add_sub_cancel_left, smul_smul]
    ring_nf
  have e1 := h1.unique g1
  have e2 := h2.unique g2
  rw [e1, e2, ← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- The derivatives in the two coordinates are positively based in the opposite orientation. -/
theorem discPolar_area_pos (hp₀ : ‖p₀‖ < 1) (hB : 0 < B) (p : ℝ × ℝ) :
    0 < (conj (fderiv ℝ (discPolar p₀ A B) p (0, 1)) *
      fderiv ℝ (discPolar p₀ A B) p (1, 0)).im := by
  simp only [fderiv_discPolar_apply, zero_smul, one_smul, zero_add, add_zero, discPolar,
    add_sub_cancel_left]
  set s := Real.exp (A + B * p.2) with hs
  set x := Complex.exp (p.1 * Complex.I) with hx
  have hs0 : 0 < s := Real.exp_pos _
  have hx1 : x.re * x.re + x.im * x.im = 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm, hx, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hp : p₀.re * p₀.re + p₀.im * p₀.im < 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg p₀]
  simp only [Complex.real_smul, map_mul, map_sub, Complex.conj_ofReal, Complex.mul_im,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring_nf
  nlinarith [mul_pos (mul_pos hB hs0) hs0, sq_nonneg (x.re - p₀.re), sq_nonneg (x.im - p₀.im)]

/-- The derivative of the polar coordinates is injective. -/
theorem injective_fderiv_discPolar (hp₀ : ‖p₀‖ < 1) (hB : 0 < B) (p : ℝ × ℝ) :
    Function.Injective (fderiv ℝ (discPolar p₀ A B) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h := discPolar_area_pos (A := A) hp₀ hB p
  have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [e, map_add, map_smul, map_smul] at hv
  revert h hv
  generalize fderiv ℝ (discPolar p₀ A B) p (1, 0) = a
  generalize fderiv ℝ (discPolar p₀ A B) p (0, 1) = b
  intro hv h
  have hre := congrArg Complex.re hv
  have him := congrArg Complex.im hv
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.zero_re, Complex.zero_im, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hre him h
  have hκ : b.re * a.im - b.im * a.re ≠ 0 := by intro h0; linarith
  have h1 : v.1 * (b.re * a.im - b.im * a.re) = 0 := by linear_combination b.re * him - b.im * hre
  have h2 : v.2 * (b.re * a.im - b.im * a.re) = 0 := by linear_combination a.im * hre - a.re * him
  exact Prod.ext ((mul_eq_zero.1 h1).resolve_right hκ) ((mul_eq_zero.1 h2).resolve_right hκ)

variable {h : ℂ → ℝ} {p : ℝ × ℝ}

theorem fderiv_comp_discPolar (hh : DifferentiableAt ℝ h (discPolar p₀ A B p)) :
    fderiv ℝ (fun q => h (discPolar p₀ A B q)) p =
      (fderiv ℝ h (discPolar p₀ A B p)).comp (fderiv ℝ (discPolar p₀ A B) p) :=
  fderiv_comp p hh (contDiff_discPolar.differentiable (by simp) p)

/-- The `u`-derivative of a composed function is `B` times its derivative away from `p₀`. -/
theorem fderiv_comp_discPolar_snd (hh : DifferentiableAt ℝ h (discPolar p₀ A B p)) :
    fderiv ℝ (fun q => h (discPolar p₀ A B q)) p (0, 1) =
      B * fderiv ℝ h (discPolar p₀ A B p) (discPolar p₀ A B p - p₀) := by
  rw [fderiv_comp_discPolar hh, ContinuousLinearMap.comp_apply, fderiv_discPolar_apply]
  simp only [zero_smul, one_smul, zero_add, map_smul, smul_eq_mul]

/-- The critical points of a composed function are those over the critical points. -/
theorem fderiv_comp_discPolar_eq_zero_iff (hp₀ : ‖p₀‖ < 1) (hB : 0 < B)
    (hh : DifferentiableAt ℝ h (discPolar p₀ A B p)) :
    fderiv ℝ (fun q => h (discPolar p₀ A B q)) p = 0 ↔
      fderiv ℝ h (discPolar p₀ A B p) = 0 := by
  rw [fderiv_comp_discPolar hh]
  refine ⟨fun h0 => ?_, fun h0 => by rw [h0, ContinuousLinearMap.zero_comp]⟩
  have hinj : Function.Injective (fderiv ℝ (discPolar p₀ A B) p).toLinearMap :=
    injective_fderiv_discPolar hp₀ hB p
  have hsurj : Function.Surjective (fderiv ℝ (discPolar p₀ A B) p).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).1 hinj
  ext1 w
  obtain ⟨v, rfl⟩ := hsurj w
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h0

/-- A non-degenerate critical point stays one in polar coordinates. -/
theorem injective_fderiv_fderiv_comp_discPolar (hp₀ : ‖p₀‖ < 1) (hB : 0 < B)
    (hh : ContDiff ℝ ∞ h) (h0 : fderiv ℝ h (discPolar p₀ A B p) = 0)
    (hnd : Function.Injective (fderiv ℝ (fderiv ℝ h) (discPolar p₀ A B p))) :
    Function.Injective (fderiv ℝ (fderiv ℝ fun q => h (discPolar p₀ A B q)) p) := by
  have hinj : Function.Injective (fderiv ℝ (discPolar p₀ A B) p).toLinearMap :=
    injective_fderiv_discPolar hp₀ hB p
  have hsurj : Function.Surjective (fderiv ℝ (discPolar p₀ A B) p).toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).1 hinj
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have key : ∀ w, fderiv ℝ (fderiv ℝ h) (discPolar p₀ A B p)
      (fderiv ℝ (discPolar p₀ A B) p v) (fderiv ℝ (discPolar p₀ A B) p w) = 0 := fun w => by
    rw [← SecondDerivative.fderiv_fderiv_comp (contDiff_discPolar.of_le (by
      exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt
      (hh.of_le (by exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt h0]
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) hv
  have hz : fderiv ℝ (fderiv ℝ h) (discPolar p₀ A B p)
      (fderiv ℝ (discPolar p₀ A B) p v) = 0 := by
    ext1 w
    obtain ⟨u, rfl⟩ := hsurj w
    exact key u
  exact hinj ((hnd (hz.trans (map_zero _).symm)).trans (map_zero _).symm)

/-- The Hamiltonian field of a composed height runs, in the plane, with larger heights on its
right. -/
theorem apply_I_fderiv_discPolar_hamiltonian (hp₀ : ‖p₀‖ < 1) (hB : 0 < B)
    (hh : DifferentiableAt ℝ h (discPolar p₀ A B p))
    (h0 : fderiv ℝ h (discPolar p₀ A B p) ≠ 0) :
    fderiv ℝ h (discPolar p₀ A B p) (Complex.I * fderiv ℝ (discPolar p₀ A B) p
      (Knot.hamiltonian (fun q => h (discPolar p₀ A B q)) p)) < 0 := by
  set G := fderiv ℝ h (discPolar p₀ A B p) with hG
  have hκ := discPolar_area_pos (A := A) hp₀ hB p
  have hham : Knot.hamiltonian (fun q => h (discPolar p₀ A B q)) p =
      (G (fderiv ℝ (discPolar p₀ A B) p (0, 1))) • ((1 : ℝ), (0 : ℝ)) +
        (-G (fderiv ℝ (discPolar p₀ A B) p (1, 0))) • ((0 : ℝ), (1 : ℝ)) := by
    simp only [Knot.hamiltonian, fderiv_comp_discPolar hh, ContinuousLinearMap.comp_apply, ← hG,
      Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, Prod.mk_add_mk, add_zero, zero_add]
  rw [hham, map_add, map_smul, map_smul]
  revert hκ
  generalize fderiv ℝ (discPolar p₀ A B) p (1, 0) = a
  generalize fderiv ℝ (discPolar p₀ A B) p (0, 1) = b
  intro hκ
  have hlin : ∀ w : ℂ, G w = w.re * G 1 + w.im * G Complex.I := fun w => by
    have e : w = w.re • (1 : ℂ) + w.im • Complex.I := by
      apply Complex.ext <;> simp
    conv_lhs => rw [e]
    simp only [map_add, map_smul, smul_eq_mul]
  have hne : 0 < G 1 ^ 2 + G Complex.I ^ 2 := by
    by_contra hle
    have h1 : G 1 = 0 := by nlinarith
    have h2 : G Complex.I = 0 := by nlinarith
    exact h0 (ContinuousLinearMap.ext fun w => by rw [hlin w, h1, h2]; simp)
  rw [hlin (Complex.I * _), hlin a, hlin b]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul, Complex.conj_re,
    Complex.conj_im] at hκ ⊢
  ring_nf at hκ ⊢
  nlinarith [mul_pos hne hκ]

end Kirby.ExoticTrace
