/-
The linking number of a knot with its push-offs along the fields normal to a given field.
-/
import Canon.Knot.PairLinkingNumber
import Canon.KnotContact.Conormal
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Knot.GaussLinking

/-!
# Push-offs along normal fields

All nowhere vanishing fields on three-space that are normal to a field `w`, positive on the knot,
push the knot off to curves with the same linking number with it.

## Main results

* `KnotContact.exists_pos_forall_lk_eq_of_family`: a family of fields along the knot.
* `KnotContact.exists_pos_forall_lk_eq`: the statement above.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff
open Real

variable {K : SpaceKnot}

/-- The linking number with small push-offs does not change in a family of fields that are never
tangent to the knot. -/
theorem exists_pos_forall_lk_eq_of_family {V : ℝ → ℝ → Space}
    (hV : ContDiff ℝ ∞ fun p : ℝ × ℝ => V p.1 p.2) (hp : ∀ u, Function.Periodic (V u) (2 * π))
    (hi : ∀ u s, LinearIndependent ℝ ![deriv (K 0) s, V u s]) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, Knot.lk (K 0) (fun s => K 0 s + ε • V 0 s) =
      Knot.lk (K 0) (fun s => K 0 s + ε • V 1 s) := by
  have hK : ContDiff ℝ ∞ (K 0) := K.contDiff 0
  obtain ⟨ε₀, hε₀, hband⟩ := NormalBand.exists_pos_band_family
    (c := fun _ (_ : Fin 1) => K 0) (v := fun u _ => V u) Real.two_pi_pos
    (fun _ => (hK.comp contDiff_snd).of_le (by simp)) (fun _ => hV.of_le (by simp))
    (fun _ _ => K.periodic 0) (fun u _ => hp u)
    (fun _ _ i j s t h => ⟨Subsingleton.elim i j, (K.injective h).2⟩) (fun u _ _ => hi u)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.smoothTransition p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have key := Knot.linkingIntegral_eq_of_contDiff_family (g₁ := fun _ => K 0)
    (g₂ := fun u s => K 0 s + ε • V (Real.smoothTransition u) s)
    ((hK.comp contDiff_snd).of_le ENat.LEInfty.out)
    (((hK.comp contDiff_snd).add ((hV.comp hσ).const_smul ε)).of_le ENat.LEInfty.out)
    (fun _ => K.periodic 0) (fun u s => by simp [K.periodic 0 s, hp _ s])
    (fun u s t h => hε.1.ne' ((hband _ ⟨Real.smoothTransition.nonneg u,
      Real.smoothTransition.le_one u⟩).1 0 0 s t 0 ε (by simpa using hε₀.le)
        (by rw [abs_of_pos hε.1]; exact hε.2.le) (by simpa using h)).2.1.symm) 0 1
  rw [Knot.lk, Knot.lk, Knot.integral_det_eq_linkingIntegral, Knot.integral_det_eq_linkingIntegral]
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one] at key
  rw [key]

private theorem smul_eq_of_inner_eq_zero {v w x : Space} (hv : ⟪v, w⟫ = 0) (hx : ⟪x, w⟫ = 0) :
    (⟪w, w⟫ * ⟪v, v⟫) • x = (⟪x, v⟫ * ⟪w, w⟫) • v + ⟪x, cross w v⟫ • cross w v := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hv hx
  ext i
  fin_cases i <;>
    simp only [cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, Matrix.cons_val, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk]
  · linear_combination ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) * x 0 -
      (x 0 * v 0 + x 1 * v 1 + x 2 * v 2) * w 0 - (w 0 * x 0 + w 1 * x 1 + w 2 * x 2) * v 0) * hv +
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * w 0 * hx
  · linear_combination ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) * x 1 -
      (x 0 * v 0 + x 1 * v 1 + x 2 * v 2) * w 1 - (w 0 * x 0 + w 1 * x 1 + w 2 * x 2) * v 1) * hv +
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * w 1 * hx
  · linear_combination ((w 0 * v 0 + w 1 * v 1 + w 2 * v 2) * x 2 -
      (x 0 * v 0 + x 1 * v 1 + x 2 * v 2) * w 2 - (w 0 * x 0 + w 1 * x 1 + w 2 * x 2) * v 2) * hv +
      (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * w 2 * hx

/-- All nowhere vanishing fields normal to a field that is positive on the knot push it off to
curves with the same linking number. -/
theorem exists_pos_forall_lk_eq {w v v' : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hw0 : ∀ q, w q ≠ 0) (hpos : ∀ s, 0 < ⟪w (K 0 s), deriv (K 0) s⟫) (hv : ContDiff ℝ ∞ v)
    (hvw : ∀ q, v q ≠ 0 ∧ ⟪v q, w q⟫ = 0) (hv' : ContDiff ℝ ∞ v')
    (hvw' : ∀ q, v' q ≠ 0 ∧ ⟪v' q, w q⟫ = 0) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, Knot.lk (K 0) (fun s => K 0 s + ε • v (K 0 s)) =
      Knot.lk (K 0) (fun s => K 0 s + ε • v' (K 0 s)) := by
  -- a second field, normal to `w` and to `v` and of the length of `v`
  set n : Space → Space := fun q => ‖w q‖⁻¹ • cross (w q) (v q) with hn
  have hcross : ContDiff ℝ ∞ fun q => cross (w q) (v q) := by
    have h (i j : Fin 3) : ContDiff ℝ ∞ fun q => w q i * v q j - w q j * v q i :=
      ((contDiff_euclidean.1 hw i).mul (contDiff_euclidean.1 hv j)).sub
        ((contDiff_euclidean.1 hw j).mul (contDiff_euclidean.1 hv i))
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [h 1 2, h 2 0, h 0 1]
  have hns : ContDiff ℝ ∞ n :=
    ((hw.norm ℝ hw0).inv fun q => norm_ne_zero_iff.2 (hw0 q)).smul hcross
  have hc (q : Space) : ⟪cross (w q) (v q), w q⟫ = 0 ∧ ⟪cross (w q) (v q), v q⟫ = 0 ∧
      ⟪cross (w q) (v q), cross (w q) (v q)⟫ = ⟪w q, w q⟫ * ⟪v q, v q⟫ - ⟪v q, w q⟫ ^ 2 := by
    simp only [cross, cross_apply, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial, Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> ring
  have hnw (q : Space) : ⟪n q, w q⟫ = 0 ∧ ⟪n q, v q⟫ = 0 ∧ ⟪n q, n q⟫ = ⟪v q, v q⟫ := by
    have h0 := norm_ne_zero_iff.2 (hw0 q)
    simp only [hn, real_inner_smul_left, real_inner_smul_right, hc q, (hvw q).2]
    refine ⟨by simp, by simp, ?_⟩
    rw [real_inner_self_eq_norm_sq (w q)]
    field_simp
    ring
  -- the coordinates of `v'`
  set f : Space → ℂ := fun q => (⟪v' q, v q⟫ / ⟪v q, v q⟫ : ℝ) +
    (⟪v' q, n q⟫ / ⟪v q, v q⟫ : ℝ) * Complex.I with hf
  have hv0 (q : Space) : ⟪v q, v q⟫ ≠ 0 := inner_self_ne_zero.2 (hvw q).1
  have hfs : ContDiff ℝ ∞ f := by
    have h1 {g : Space → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ fun q => (g q : ℂ) :=
      Complex.ofRealCLM.contDiff.comp hg
    exact (h1 ((hv'.inner ℝ hv).div (hv.inner ℝ hv) hv0)).add
      ((h1 ((hv'.inner ℝ hns).div (hv.inner ℝ hv) hv0)).mul contDiff_const)
  have hfv (q : Space) : (f q).re • v q + (f q).im • n q = v' q := by
    have h0 := norm_ne_zero_iff.2 (hw0 q)
    have h1 : ⟪w q, w q⟫ * ⟪v q, v q⟫ ≠ 0 := mul_ne_zero (inner_self_ne_zero.2 (hw0 q)) (hv0 q)
    refine smul_right_injective _ h1 ?_
    show (⟪w q, w q⟫ * ⟪v q, v q⟫) • _ = (⟪w q, w q⟫ * ⟪v q, v q⟫) • v' q
    rw [smul_eq_of_inner_eq_zero (hvw q).2 (hvw' q).2]
    have h2 := hv0 q
    simp only [hf, hn, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq (w q)]
    match_scalars <;> field_simp <;> ring
  have hf0 (q : Space) : f q ≠ 0 := fun h => (hvw' q).1 (by rw [← hfv q, h]; simp)
  -- the family
  set F : ℝ → ℝ → ℂ := fun u s =>
    f (u • K 0 s) * (f 0)⁻¹ * Complex.exp (u * Complex.log (f 0)) with hF
  have hFs : ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 p.2 :=
    ((hfs.comp (contDiff_fst.smul ((K.contDiff 0).comp contDiff_snd))).mul contDiff_const).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).cexp
  have hF0 (u s : ℝ) : F u s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hf0 _) (inv_ne_zero (hf0 0))) (Complex.exp_ne_zero _)
  have hF1 (s : ℝ) : F 0 s = 1 ∧ F 1 s = f (K 0 s) := by
    constructor
    · simp [hF, hf0 0]
    · simp [hF, Complex.exp_log (hf0 0), hf0 0]
  have hVs : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (F p.1 p.2).re • v (K 0 p.2) + (F p.1 p.2).im • n (K 0 p.2) :=
    ((Complex.reCLM.contDiff.comp hFs).smul (hv.comp ((K.contDiff 0).comp contDiff_snd))).add
      ((Complex.imCLM.contDiff.comp hFs).smul (hns.comp ((K.contDiff 0).comp contDiff_snd)))
  obtain ⟨ε₀, hε₀, h⟩ := exists_pos_forall_lk_eq_of_family (K := K)
    (V := fun u s => (F u s).re • v (K 0 s) + (F u s).im • n (K 0 s)) hVs
    (fun u s => by simp only [hF, K.periodic 0 s])
    fun u s => (LinearIndependent.pair_iff' (K.deriv_ne_zero 0 s)).2 fun a ha => by
      have h1 := congrArg (fun x => ⟪x, w (K 0 s)⟫) ha
      simp only [real_inner_smul_left, inner_add_left, (hvw _).2, (hnw _).1, mul_zero, add_zero]
        at h1
      rw [real_inner_comm] at h1
      have h2 : a = 0 := (mul_eq_zero.1 h1).resolve_right (hpos s).ne'
      have h3 := congrArg (fun x => ⟪x, x⟫) ha
      simp only [h2, zero_smul, inner_zero_left, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, (hnw _).2.1, (hnw _).2.2,
        real_inner_comm (n (K 0 s))] at h3
      have h4 : 0 < ⟪v (K 0 s), v (K 0 s)⟫ := real_inner_self_pos.2 (hvw _).1
      have h5 : 0 < (F u s).re ^ 2 + (F u s).im ^ 2 := by
        have := Complex.normSq_pos.2 (hF0 u s)
        rw [Complex.normSq_apply] at this
        linarith
      nlinarith [mul_pos h4 h5]
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have := h ε hε
  simpa only [(hF1 _).1, (hF1 _).2, hfv, Complex.one_re, Complex.one_im, one_smul, zero_smul,
    add_zero] using this

end KnotContact
