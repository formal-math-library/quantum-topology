/-
A flow on the unit sphere along which the argument of a complex function grows at unit speed.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A flow that turns a complex function

Let `Φ` be a smooth complex function on a finite-dimensional inner product space `E` whose
differential at a point of the unit sphere kills the radial vector.  Suppose that on the sphere
the differential is onto at the zeros of `Φ` and that elsewhere the argument of `Φ` has non-zero
differential.  Then the sphere has a flow that fixes the zeros and turns the argument of `Φ` at
unit speed.

The field of the flow is a convex combination of two solutions of `im (conj Φ * dΦ V) = |Φ| ^ 2`:
the solution of `dΦ V = i Φ` orthogonal to the kernel, weighted by the Gram determinant of
`re dΦ` and `im dΦ`, and a multiple of the gradient `g` of `im (conj Φ * dΦ)`, weighted by
`|g| ^ 2`.  The sum of the weights has no zero on the sphere.

## Main results

* `Knot.exists_angleField`: the field.
* `Knot.exists_angleFlow`: the flow.
-/

open scoped ContDiff ComplexConjugate
open Metric Set

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Φ : E → ℂ}

omit [FiniteDimensional ℝ E] in
/-- Two gradients whose pairing with the vectors `v` and `w` is the identity matrix have positive
Gram determinant. -/
theorem gram_det_pos {G H v w : E} (hv : inner ℝ G v = 1) (hv' : inner ℝ H v = 0)
    (hw' : inner ℝ H w = 1) : 0 < ‖G‖ ^ 2 * ‖H‖ ^ 2 - inner ℝ G H ^ 2 := by
  have hG : 0 < ‖G‖ ^ 2 := by
    refine pow_pos (norm_pos_iff.2 fun h => ?_) 2
    rw [h, inner_zero_left] at hv
    exact zero_ne_one hv
  have key : ‖‖G‖ ^ 2 • H - inner ℝ G H • G‖ ^ 2 =
      ‖G‖ ^ 2 * (‖G‖ ^ 2 * ‖H‖ ^ 2 - inner ℝ G H ^ 2) := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      real_inner_comm G H, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp
    ring
  by_contra hcon
  have h0 : ‖G‖ ^ 2 • H - inner ℝ G H • G = 0 := by
    rw [← norm_eq_zero]
    nlinarith [norm_nonneg (‖G‖ ^ 2 • H - inner ℝ G H • G),
      mul_nonpos_of_nonneg_of_nonpos hG.le (not_lt.1 hcon)]
  have hc : inner ℝ G H = 0 := by
    simpa [inner_sub_left, inner_smul_left, hv, hv'] using congrArg (inner ℝ · v) h0
  have hGG : ‖G‖ ^ 2 = 0 := by
    simpa [inner_sub_left, inner_smul_left, hw', hc] using congrArg (inner ℝ · w) h0
  exact hG.ne' hGG

/-- **The angle field.**  A smooth field with compact support, orthogonal to the radii, that
vanishes at the zeros of `Φ` on the unit sphere and moves the argument of `Φ` at unit speed. -/
theorem exists_angleField (hΦ : ContDiff ℝ ∞ Φ)
    (hrad : ∀ x ∈ sphere (0 : E) 1, fderiv ℝ Φ x x = 0)
    (hsub : ∀ x ∈ sphere (0 : E) 1, Φ x = 0 → Function.Surjective (fderiv ℝ Φ x))
    (hreg : ∀ x ∈ sphere (0 : E) 1, Φ x ≠ 0 → ∃ v, (conj (Φ x) * fderiv ℝ Φ x v).im ≠ 0) :
    ∃ V : E → E, ContDiff ℝ ∞ V ∧ HasCompactSupport V ∧ (∀ x, inner ℝ x (V x) = 0) ∧
      ∀ x ∈ sphere (0 : E) 1, (Φ x = 0 → V x = 0) ∧
        (conj (Φ x) * fderiv ℝ Φ x (V x)).im = ‖Φ x‖ ^ 2 := by
  set G : E → E := fun x =>
    (InnerProductSpace.toDual ℝ E).symm (Complex.reCLM.comp (fderiv ℝ Φ x)) with hGdef
  set H : E → E := fun x =>
    (InnerProductSpace.toDual ℝ E).symm (Complex.imCLM.comp (fderiv ℝ Φ x)) with hHdef
  have hGi : ∀ x v, inner ℝ (G x) v = (fderiv ℝ Φ x v).re := fun x v => by
    simp [hGdef, InnerProductSpace.toDual_symm_apply]
  have hHi : ∀ x v, inner ℝ (H x) v = (fderiv ℝ Φ x v).im := fun x v => by
    simp [hHdef, InnerProductSpace.toDual_symm_apply]
  have hd : ContDiff ℝ ∞ fun x => fderiv ℝ Φ x := hΦ.fderiv_right (by simp)
  have hGs : ContDiff ℝ ∞ G :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (contDiff_const.clm_comp hd)
  have hHs : ContDiff ℝ ∞ H :=
    (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (contDiff_const.clm_comp hd)
  have hre : ContDiff ℝ ∞ fun x => (Φ x).re := Complex.reCLM.contDiff.comp hΦ
  have him : ContDiff ℝ ∞ fun x => (Φ x).im := Complex.imCLM.contDiff.comp hΦ
  set g : E → E := fun x => (-(Φ x).im) • G x + (Φ x).re • H x with hgdef
  have hgi : ∀ x v, inner ℝ (g x) v = (conj (Φ x) * fderiv ℝ Φ x v).im := fun x v => by
    simp [hgdef, inner_add_left, inner_smul_left, hGi, hHi, Complex.mul_im]
    ring
  set D : E → ℝ := fun x => ‖G x‖ ^ 2 * ‖H x‖ ^ 2 - inner ℝ (G x) (H x) ^ 2 with hDdef
  set P : E → E := fun x =>
    (‖H x‖ ^ 2 * -(Φ x).im - inner ℝ (G x) (H x) * (Φ x).re) • G x +
      (‖G x‖ ^ 2 * (Φ x).re - inner ℝ (G x) (H x) * -(Φ x).im) • H x with hPdef
  have hgP : ∀ x, inner ℝ (g x) (P x) = ‖Φ x‖ ^ 2 * D x := fun x => by
    have hn : ‖Φ x‖ ^ 2 = (Φ x).re ^ 2 + (Φ x).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    simp [hgdef, hPdef, hDdef, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, real_inner_comm (G x) (H x), hn]
    ring
  have hD0 : ∀ x, 0 ≤ D x := fun x => by
    have h := real_inner_mul_inner_self_le (G x) (H x)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    simp only [hDdef]
    nlinarith
  set Q : E → ℝ := fun x => D x + ‖g x‖ ^ 2 + (‖x‖ ^ 2 - 1) ^ 2 with hQdef
  have hQ : ∀ x, 0 < Q x := fun x => by
    have h1 := hD0 x
    by_cases hx : x ∈ sphere (0 : E) 1
    · by_cases hx0 : Φ x = 0
      · obtain ⟨v, hv⟩ := hsub x hx hx0 1
        obtain ⟨w, hw⟩ := hsub x hx hx0 Complex.I
        have h2 : 0 < D x := gram_det_pos (v := v) (w := w) (by rw [hGi, hv, Complex.one_re])
          (by rw [hHi, hv, Complex.one_im]) (by rw [hHi, hw, Complex.I_im])
        simp only [hQdef]
        positivity
      · obtain ⟨v, hv⟩ := hreg x hx hx0
        have h2 : 0 < ‖g x‖ := norm_pos_iff.2 fun h => hv (by rw [← hgi, h, inner_zero_left])
        simp only [hQdef]
        positivity
    · have h2 : ‖x‖ ^ 2 - 1 ≠ 0 := fun h => hx <| mem_sphere_zero_iff_norm.2 <| by
        nlinarith [norm_nonneg x]
      simp only [hQdef]
      positivity
  set W : E → E := fun x => (Q x)⁻¹ • (P x + ‖Φ x‖ ^ 2 • g x) with hWdef
  have hgs : ContDiff ℝ ∞ g := (him.neg.smul hGs).add (hre.smul hHs)
  have hWs : ContDiff ℝ ∞ W := by
    have hPs : ContDiff ℝ ∞ P :=
      ((((hHs.norm_sq ℝ).mul him.neg).sub ((hGs.inner ℝ hHs).mul hre)).smul hGs).add
        ((((hGs.norm_sq ℝ).mul hre).sub ((hGs.inner ℝ hHs).mul him.neg)).smul hHs)
    have hDs : ContDiff ℝ ∞ D :=
      ((hGs.norm_sq ℝ).mul (hHs.norm_sq ℝ)).sub ((hGs.inner ℝ hHs).pow 2)
    have hQs : ContDiff ℝ ∞ Q :=
      (hDs.add (hgs.norm_sq ℝ)).add (((contDiff_norm_sq ℝ).sub contDiff_const).pow 2)
    exact (hQs.inv fun x => (hQ x).ne').smul (hPs.add ((hΦ.norm_sq ℝ).smul hgs))
  let bump : ContDiffBump (0 : E) := ⟨2, 3, two_pos, by norm_num⟩
  refine ⟨fun x => bump x • (‖x‖ ^ 2 • W x - inner ℝ x (W x) • x), ?_, ?_, fun x => ?_,
    fun x hx => ?_⟩
  · exact bump.contDiff.smul (((contDiff_norm_sq ℝ).smul hWs).sub
      ((contDiff_id.inner ℝ hWs).smul contDiff_id))
  · exact bump.hasCompactSupport.smul_right
  · simp [inner_smul_right, inner_sub_right]
    ring_nf
    simp
  · have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hb : bump x = 1 := bump.one_of_mem_closedBall (by simp [hn]; norm_num)
    have hxW : inner ℝ x (W x) = 0 := by
      have hG0 : inner ℝ x (G x) = 0 := by
        rw [real_inner_comm, hGi, hrad x hx, Complex.zero_re]
      have hH0 : inner ℝ x (H x) = 0 := by
        rw [real_inner_comm, hHi, hrad x hx, Complex.zero_im]
      simp [hWdef, hPdef, hgdef, inner_smul_right, inner_add_right, hG0, hH0]
    have hV : bump x • (‖x‖ ^ 2 • W x - inner ℝ x (W x) • x) = W x := by
      rw [hb, hn, hxW]
      simp
    dsimp only
    rw [hV]
    refine ⟨fun h0 => ?_, ?_⟩
    · simp [hWdef, hPdef, hgdef, h0]
    · rw [← hgi]
      have hQx : Q x = D x + ‖g x‖ ^ 2 := by simp [hQdef, hn]
      have hne : D x + ‖g x‖ ^ 2 ≠ 0 := hQx ▸ (hQ x).ne'
      simp only [hWdef, inner_smul_right, inner_add_right, hgP, real_inner_self_eq_norm_sq, hQx]
      field_simp

/-- A curve of complex numbers without zeros whose derivative is a real multiple of the curve
keeps its argument. -/
theorem inv_norm_smul_eq_of_hasDerivAt {q : ℝ → ℂ} {ρ : ℝ → ℝ} (hq : ∀ t, q t ≠ 0)
    (h : ∀ t, HasDerivAt q (ρ t • q t) t) (t : ℝ) :
    ‖q t‖⁻¹ • q t = ‖q 0‖⁻¹ • q 0 := by
  have hN : ∀ s, HasDerivAt (fun s => ‖q s‖ ^ 2) (2 * (ρ s * ‖q s‖ ^ 2)) s := fun s => by
    have := (h s).norm_sq
    rwa [inner_smul_right, real_inner_self_eq_norm_sq] at this
  have hd : ∀ s, HasDerivAt (fun s => ‖q s‖⁻¹ • q s) 0 s := fun s => by
    have hpos : 0 < ‖q s‖ := norm_pos_iff.2 (hq s)
    have h1 := ((hN s).sqrt (pow_pos hpos 2).ne').inv (by positivity)
    have h2 := h1.smul (h s)
    have e : (fun s => (Real.sqrt (‖q s‖ ^ 2))⁻¹ • q s) = fun s => ‖q s‖⁻¹ • q s :=
      funext fun s => by rw [Real.sqrt_sq (norm_nonneg _)]
    rw [← e]
    refine h2.congr_deriv ?_
    simp only [Pi.inv_apply]
    rw [Real.sqrt_sq (norm_nonneg _), smul_smul, ← add_smul]
    convert zero_smul ℝ (q s) using 2
    field_simp
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **The angle flow.**  A smooth flow of `E` that preserves the unit sphere, fixes the zeros
of `Φ` on it and turns the argument of `Φ` at unit speed. -/
theorem exists_angleFlow (hΦ : ContDiff ℝ ∞ Φ)
    (hrad : ∀ x ∈ sphere (0 : E) 1, fderiv ℝ Φ x x = 0)
    (hsub : ∀ x ∈ sphere (0 : E) 1, Φ x = 0 → Function.Surjective (fderiv ℝ Φ x))
    (hreg : ∀ x ∈ sphere (0 : E) 1, Φ x ≠ 0 → ∃ v, (conj (Φ x) * fderiv ℝ Φ x v).im ≠ 0) :
    ∃ Θ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧
      (∀ t, ∀ x ∈ sphere (0 : E) 1, Θ t x ∈ sphere (0 : E) 1) ∧
      (∀ t, ∀ x ∈ sphere (0 : E) 1, Φ x = 0 → Θ t x = x) ∧
      ∀ t, ∀ x ∈ sphere (0 : E) 1, Φ x ≠ 0 →
        ∃ r : ℝ, 0 < r ∧ Φ (Θ t x) = r • (((Circle.exp t : Circle) : ℂ) * Φ x) := by
  obtain ⟨V, hV, hsupp, horth, hsph⟩ := exists_angleField hΦ hrad hsub hreg
  obtain ⟨Θ, hΘc, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hV hsupp
  have hnorm : ∀ t x, ‖Θ t x‖ ^ 2 = ‖x‖ ^ 2 := fun t x => by
    have hd' : ∀ s, HasDerivAt (fun s => ‖Θ s x‖ ^ 2) 0 s := fun s => by
      simpa [horth] using (hd s x).norm_sq
    have h := is_const_of_deriv_eq_zero (fun s => (hd' s).differentiableAt)
      (fun s => (hd' s).deriv) t 0
    simpa [h0] using h
  have hmem : ∀ t, ∀ x ∈ sphere (0 : E) 1, Θ t x ∈ sphere (0 : E) 1 := fun t x hx => by
    rw [mem_sphere_zero_iff_norm] at hx ⊢
    nlinarith [hnorm t x, norm_nonneg (Θ t x)]
  have hzero : ∀ t, ∀ x ∈ sphere (0 : E) 1, Φ x = 0 → Θ t x = x :=
    fun t x hx hx0 => hfix t x ((hsph x hx).1 hx0)
  refine ⟨Θ, hΘc, h0, hadd, hmem, hzero, fun t x hx hx0 => ?_⟩
  have hne : ∀ s, Φ (Θ s x) ≠ 0 := fun s hs => by
    have h1 := hzero (-s) _ (hmem s x hx) hs
    rw [← hadd, neg_add_cancel, h0] at h1
    exact hx0 (h1 ▸ hs)
  set q : ℝ → ℂ := fun s => ((Circle.exp (-s) : Circle) : ℂ) * Φ (Θ s x) with hqdef
  set ρ : ℝ → ℝ := fun s =>
    (conj (Φ (Θ s x)) * fderiv ℝ Φ (Θ s x) (V (Θ s x))).re / ‖Φ (Θ s x)‖ ^ 2 with hρdef
  have hq : ∀ s, HasDerivAt q (ρ s • q s) s := fun s => by
    have hexp : HasDerivAt (fun s => ((Circle.exp (-s) : Circle) : ℂ))
        (((Circle.exp (-s) : Circle) : ℂ) * -Complex.I) s := by
      simp only [Circle.coe_exp]
      simpa using (((hasDerivAt_id s).neg.ofReal_comp).mul_const Complex.I).cexp
    have hΦd : HasDerivAt (fun s => Φ (Θ s x)) (fderiv ℝ Φ (Θ s x) (V (Θ s x))) s :=
      (hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hd s x)
    refine (hexp.mul hΦd).congr_deriv ?_
    obtain ⟨z, hz⟩ : ∃ z, z = fderiv ℝ Φ (Θ s x) (V (Θ s x)) := ⟨_, rfl⟩
    have him := (hsph _ (hmem s x hx)).2
    rw [← hz] at him
    have hN : ((‖Φ (Θ s x)‖ ^ 2 : ℝ) : ℂ) = conj (Φ (Θ s x)) * Φ (Θ s x) := by
      rw [Complex.conj_mul']
      push_cast
      rfl
    have hz' : z = (ρ s + Complex.I) * Φ (Θ s x) := by
      have hc : conj (Φ (Θ s x)) ≠ 0 := by simpa using hne s
      refine mul_left_cancel₀ hc ?_
      rw [mul_left_comm, ← hN]
      have hne' : ‖Φ (Θ s x)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hne s))
      have hρN : ρ s * ‖Φ (Θ s x)‖ ^ 2 = (conj (Φ (Θ s x)) * z).re := by
        rw [hz]
        exact div_mul_cancel₀ _ hne'
      generalize ‖Φ (Θ s x)‖ ^ 2 = N at him hρN
      apply Complex.ext
      · rw [← hρN]
        simp
      · rw [him]
        simp
    rw [← hz, hz', hqdef, Complex.real_smul]
    ring
  have hq0 : ∀ s, q s ≠ 0 := fun s => mul_ne_zero (Circle.coe_ne_zero _) (hne s)
  have hconst := inv_norm_smul_eq_of_hasDerivAt hq0 hq t
  have hq00 : q 0 = Φ x := by simp [hqdef, h0]
  rw [hq00] at hconst
  refine ⟨‖q t‖ * ‖Φ x‖⁻¹, mul_pos (norm_pos_iff.2 (hq0 t)) (inv_pos.2 (norm_pos_iff.2 hx0)), ?_⟩
  have hrot : Φ (Θ t x) = ((Circle.exp t : Circle) : ℂ) * q t := by
    rw [hqdef, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
    simp
  rw [hrot, mul_smul, ← mul_smul_comm, ← mul_smul_comm, ← hconst,
    smul_inv_smul₀ (norm_ne_zero_iff.2 (hq0 t))]

end Knot
