/-
The curve in which a hypersurface round two strands that do not change meets them.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Arc
import Canon.Lemmas.Manifold.EquationIsotopy

/-!
# The curve round two strands

A hypersurface which goes round two strands that do not change meets them in a curve.  In
coordinates of the hypersurface this is the zero set of `strandCurve K s`.  It consists of two
unlinked circles: an isotopy carries two round circles side by side in a plane to it.  The isotopy
follows a path of equations whose zeros stay simple.

## Main definitions

* `FurtherProofs.SingularCube.strandCurve`: the equation of the curve.
* `FurtherProofs.SingularCube.AreIsotopic`: the zeros of two functions are isotopic in a ball.

## Main results

* `FurtherProofs.SingularCube.areIsotopic_of_path`: isotopies follow simple zeros.
* `FurtherProofs.SingularCube.exists_isotopy_strandCurve`: the two circles.
-/

open Function Set Filter Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonFloer.CubeExample

/-- The equation of the curve in which a hypersurface round two strands that do not change meets
them.  The coordinates are the time and the horizontal coordinates of the ball, and `s` is `1` or
`-1`. -/
def strandCurve (K s : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨9 - ‖x‖ ^ 2 - K * (x 1 * x 2 * shear (x 1 ^ 2 + x 2 ^ 2)),
    x 2 ^ 2 - x 1 ^ 2 - s * bend (2 - (x 1 ^ 2 + x 2 ^ 2))⟩

/-- Some isotopy in the ball of radius `4` carries the zeros of `g` to those of `f`. -/
def AreIsotopic (f g : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
    Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ ∧
      (∀ t x, 4 ≤ ‖x‖ → ψ t x = x) ∧ ∀ x, f (ψ 1 x) = 0 ↔ g x = 0

theorem AreIsotopic.congr {f f' g g' : EuclideanSpace ℝ (Fin 3) → ℂ} (h : AreIsotopic f g)
    (hf : ∀ x, f' x = 0 ↔ f x = 0) (hg : ∀ x, g x = 0 ↔ g' x = 0) : AreIsotopic f' g' := by
  obtain ⟨ψ, hψ, hψ4, hψf⟩ := h
  exact ⟨ψ, hψ, hψ4, fun x => (hf _).trans ((hψf x).trans (hg x))⟩

theorem AreIsotopic.trans {f g h : EuclideanSpace ℝ (Fin 3) → ℂ} (h₁ : AreIsotopic f g)
    (h₂ : AreIsotopic g h) : AreIsotopic f h := by
  obtain ⟨ψ, ⟨hψ, hψ0, K, hK, hψK⟩, hψ4, hψf⟩ := h₁
  obtain ⟨φ, ⟨hφ, hφ0, L, hL, hφL⟩, hφ4, hφg⟩ := h₂
  refine ⟨fun t => (φ t).trans (ψ t), ⟨hψ.comp (contMDiff_fst.prodMk hφ), ?_, K ∪ L, hK.union hL,
    fun t x hx => ?_⟩, fun t x hx => ?_, fun x => (hψf (φ 1 x)).trans (hφg x)⟩
  · ext x
    simp [hψ0, hφ0]
  · change ψ t (φ t x) = x
    rw [hφL t x fun h => hx (.inr h), hψK t x fun h => hx (.inl h)]
  · change ψ t (φ t x) = x
    rw [hφ4 t x hx, hψ4 t x hx]

/-- **Isotopies follow simple zeros.** -/
theorem areIsotopic_of_path {H : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ} (hH : ContDiff ℝ ∞ H)
    (hn : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, H (r, x) = 0 → ‖x‖ < 7 / 2)
    (hs : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, H (r, x) = 0 → Surjective (fderiv ℝ (fun y => H (r, y)) x)) :
    AreIsotopic (fun x => H (1, x)) fun x => H (0, x) := by
  have hr (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let G (p : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ := H (Real.smoothTransition p.1, p.2)
  have hG : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, ℂ) ∞ G :=
    hH.contMDiff.comp (((Real.smoothTransition.contDiff (n := ⊤)).contMDiff.comp
      contMDiff_fst).prodMk_space contMDiff_snd)
  have hGx (t : ℝ) : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ fun x : EuclideanSpace ℝ (Fin 3) => (t, x) :=
    contMDiff_const.prodMk contMDiff_id
  have hn {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : G (t, x) = 0) : ‖x‖ < 7 / 2 :=
    hn _ (hr t) x h
  have hs {t : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (h : G (t, x) = 0) :
      Surjective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℂ) (fun y => G (t, y)) x) := by
    rw [mfderiv_eq_fderiv]
    exact hs _ (hr t) x h
  have hsys : Manifold.IsEquationSystem (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) {p | G p = 0}
      (fun i => Prod.snd ⁻¹' (![ball 0 (15 / 4), (closedBall 0 (7 / 2))ᶜ] : Fin 2 → Set _) i)
      ![G, fun _ => 1] := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) 𝓘(ℝ, ℂ) ∞
      fun _ : ℝ × EuclideanSpace ℝ (Fin 3) => (1 : ℂ) := contMDiff_const
    have h0 {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : p.2 ∈ (closedBall 0 (7 / 2))ᶜ) : G p ≠ 0 :=
      fun h => hp (mem_closedBall_zero_iff.2 (hn h).le)
    refine ⟨fun i => ?_, fun i => ?_, fun {i p} hp => ?_, fun {i p} hp h => ?_,
      fun {i j p} hi hj => ?_⟩
    · fin_cases i
      · exact isOpen_ball.preimage continuous_snd
      · exact isClosed_closedBall.isOpen_compl.preimage continuous_snd
    · fin_cases i
      · exact hG.contMDiffOn
      · exact h1.contMDiffOn
    · fin_cases i
      · exact Iff.rfl
      · exact iff_of_false one_ne_zero (h0 hp)
    · fin_cases i
      · refine Surjective.of_comp (g := mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (fun x : EuclideanSpace ℝ (Fin 3) => (p.1, x)) p.2) ?_
        have h2 := mfderiv_comp p.2 (hG.mdifferentiableAt (by simp))
          ((hGx p.1).mdifferentiableAt (by simp))
        have h3 := hs h
        rw [show (fun y => G (p.1, y)) = G ∘ fun x => (p.1, x) from rfl, h2] at h3
        exact h3
      · exact absurd h (h0 hp)
    · fin_cases i <;> fin_cases j
      · exact .refl _ _
      · exact .of_ne_zero (.of_forall hG) (.of_forall h1) (h0 hj) one_ne_zero
      · exact .of_ne_zero (.of_forall h1) (.of_forall hG) one_ne_zero (h0 hi)
      · exact .refl _ _
  obtain ⟨ψ, hψ, hψS, hψZ, -⟩ := hsys.exists_isotopy (K := closedBall 0 (15 / 4))
    (S := ∅) (isClosed_singleton.preimage hG.continuous)
    (fun i p hp h => by
      fin_cases i
      · exact hs h
      · exact absurd h fun h => hp (mem_closedBall_zero_iff.2 (hn h).le))
    (isCompact_closedBall _ _) fun p hp => by
      have h1 : p.2 ∈ ball 0 (15 / 4) := mem_ball_zero_iff.2 ((hn hp).trans (by norm_num))
      refine ⟨0, h1, ?_⟩
      filter_upwards [(isOpen_ball.preimage continuous_snd).mem_nhds h1] with q hq h2
      exact absurd (ball_subset_closedBall hq) (h2.resolve_right id)
  refine ⟨ψ, hψ, fun t x hx => hψS t x (.inl fun h => ?_), fun x => ?_⟩
  · linarith [mem_closedBall_zero_iff.1 h]
  have h := hψZ 1 x
  simp only [G, mem_ofPred_eq] at h
  rwa [Real.smoothTransition.one_of_one_le le_rfl, Real.smoothTransition.zero_of_nonpos le_rfl] at h

/-- The derivative is onto if it has a value off the real line and a value other than zero on it. -/
theorem surjective_fderiv_of_lines {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    {x v w : EuclideanSpace ℝ (Fin 3)} {a b : ℂ} (hf : DifferentiableAt ℝ f x)
    (hv : HasLineDerivAt ℝ f a x v) (hw : HasLineDerivAt ℝ f b x w) (ha : a.im = 0)
    (ha' : a.re ≠ 0) (hb : b.im ≠ 0) : Surjective (fderiv ℝ f x) := fun c => by
  refine ⟨((c.re - c.im / b.im * b.re) / a.re) • v + (c.im / b.im) • w, ?_⟩
  rw [map_add, map_smul, map_smul, ← hf.lineDeriv_eq_fderiv, ← hf.lineDeriv_eq_fderiv,
    hv.lineDeriv, hw.lineDeriv]
  apply Complex.ext <;> simp [ha, ha', hb]

/-- The equation of a circle of radius `√m` in the plane of height `b`. -/
def circleEquation (a b m : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨(x 0 - a) ^ 2 + x 1 ^ 2 - m, x 2 - b⟩

theorem circleEquation_eq_zero_iff {a b m : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    circleEquation a b m x = 0 ↔ x 2 = b ∧ (x 0 - a) ^ 2 + x 1 ^ 2 = m := by
  simp [circleEquation, Complex.ext_iff, sub_eq_zero, and_comm]

theorem hasLineDerivAt_circleEquation (a b m : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    HasLineDerivAt ℝ (circleEquation a b m) ⟨2 * ((x 0 - a) * v 0 + x 1 * v 1), v 2⟩ x v := by
  have hX (i : Fin 3) : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  refine (hasDerivAt_equiv_symm (((((hX 0).sub_const a).pow 2).add ((hX 1).pow 2)).sub_const m)
    ((hX 2).sub_const b)).congr_deriv ?_
  apply Complex.ext <;> simp
  ring

theorem contDiff_circleEquation {a b m : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hm : ContDiff ℝ ∞ m) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      circleEquation (a p.1) (b p.1) (m p.1) p.2 := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  exact Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk
    (((((hc 0).sub (ha.comp contDiff_fst)).pow 2).add ((hc 1).pow 2)).sub (hm.comp contDiff_fst))
    ((hc 2).sub (hb.comp contDiff_fst)))

theorem surjective_fderiv_circleEquation_mul {a b m : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hm : 0 < m) (h : circleEquation a b m x = 0) (h' : circleEquation (-a) (-b) m x ≠ 0) :
    Surjective (fderiv ℝ (fun y => circleEquation a b m y * circleEquation (-a) (-b) m y) x) := by
  have hd (a b : ℝ) := (contDiff_circleEquation (contDiff_const (c := a)) (contDiff_const (c := b))
    (contDiff_const (c := m))).comp (contDiff_prodMk_right (0 : ℝ))
  have h1 (c : ℂ) : ∃ v, HasLineDerivAt ℝ (fun y => circleEquation a b m y *
      circleEquation (-a) (-b) m y) c x v := by
    let d := c / circleEquation (-a) (-b) m x
    let v : EuclideanSpace ℝ (Fin 3) :=
      !₂[(x 0 - a) * (d.re / (2 * m)), x 1 * (d.re / (2 * m)), d.im]
    refine ⟨v, (HasDerivAt.mul (hasLineDerivAt_circleEquation a b m x v)
      (hasLineDerivAt_circleEquation (-a) (-b) m x v)).congr_deriv ?_⟩
    have h1 : (⟨2 * ((x 0 - a) * v 0 + x 1 * v 1), v 2⟩ : ℂ) = d := by
      refine Complex.ext ?_ rfl
      have h2 := (circleEquation_eq_zero_iff.1 h).2
      simp only [v, Matrix.cons_val]
      field_simp
      linear_combination d.re * h2
    rw [zero_smul, add_zero, h, zero_mul, add_zero, h1]
    exact div_mul_cancel₀ c h'
  obtain ⟨v, hv⟩ := h1 1
  obtain ⟨w, hw⟩ := h1 Complex.I
  exact surjective_fderiv_of_lines (((hd a b).mul (hd (-a) (-b))).differentiable (by simp) x) hv hw
    (by simp) (by simp) (by simp)

/-- Two circles of one size in parallel planes or side by side in one plane. -/
theorem areIsotopic_circles : AreIsotopic (fun x => ⟨9 - ‖x‖ ^ 2, x 2 ^ 2 - 4⟩)
    fun x => circleEquation 2 0 1 x * circleEquation (-2) 0 1 x := by
  have h1 := contDiff_circleEquation (a := fun r => 2 * (1 - r)) (b := fun r => 2 * r)
    (m := fun r => 1 + 4 * r) (by fun_prop) (by fun_prop) (by fun_prop)
  have h2 := contDiff_circleEquation (a := fun r => -(2 * (1 - r))) (b := fun r => -(2 * r))
    (m := fun r => 1 + 4 * r) (by fun_prop) (by fun_prop) (by fun_prop)
  refine (areIsotopic_of_path (h1.mul h2) (fun r hr x hx => ?_) fun r hr x hx => ?_).congr
    (fun x => ?_) fun x => ?_
  · have h3 : ‖x‖ ^ 2 ≤ 9 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      obtain h | h := mul_eq_zero.1 hx <;> obtain ⟨h4, h5⟩ := circleEquation_eq_zero_iff.1 h
      · rw [h4]
        nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (sq_nonneg (x 0 - 2 * (1 - r) - 1)),
          mul_nonneg (sub_nonneg.2 hr.2) (sq_nonneg (x 1))]
      · rw [h4]
        nlinarith [mul_nonneg (sub_nonneg.2 hr.2) (sq_nonneg (x 0 + 2 * (1 - r) + 1)),
          mul_nonneg (sub_nonneg.2 hr.2) (sq_nonneg (x 1))]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) (h3.trans_lt (by norm_num))
  · change circleEquation (2 * (1 - r)) (2 * r) (1 + 4 * r) x *
      circleEquation (-(2 * (1 - r))) (-(2 * r)) (1 + 4 * r) x = 0 at hx
    change Surjective (fderiv ℝ (fun y => circleEquation (2 * (1 - r)) (2 * r) (1 + 4 * r) y *
      circleEquation (-(2 * (1 - r))) (-(2 * r)) (1 + 4 * r) y) x)
    have h3 : circleEquation (2 * (1 - r)) (2 * r) (1 + 4 * r) x ≠ 0 ∨
        circleEquation (-(2 * (1 - r))) (-(2 * r)) (1 + 4 * r) x ≠ 0 := by
      by_contra! h
      obtain ⟨h4, h5⟩ := circleEquation_eq_zero_iff.1 h.1
      obtain ⟨h6, h7⟩ := circleEquation_eq_zero_iff.1 h.2
      obtain rfl : r = 0 := by linarith
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hm : 0 < 1 + 4 * r := by linarith [hr.1]
    obtain h | h := mul_eq_zero.1 hx
    · exact surjective_fderiv_circleEquation_mul hm h (h3.resolve_left (not_not.2 h))
    · have h4 := surjective_fderiv_circleEquation_mul (a := -(2 * (1 - r))) (b := -(2 * r)) hm h (by
        rw [neg_neg, neg_neg]
        exact h3.resolve_right (not_not.2 h))
      rw [neg_neg, neg_neg] at h4
      simp_rw [mul_comm (circleEquation (2 * (1 - r)) _ _ _)]
      exact h4
  · rw [mul_eq_zero, circleEquation_eq_zero_iff, circleEquation_eq_zero_iff, Complex.ext_iff,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [Complex.zero_re, Complex.zero_im]
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : x 2 = 2 ∨ x 2 = -2 := sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith)
      exact h5.imp (fun h => ⟨by linarith, by linear_combination -h3 - h4⟩)
        fun h => ⟨by linarith, by linear_combination -h3 - h4⟩
    · rintro (⟨h3, h4⟩ | ⟨h3, h4⟩)
      · exact ⟨by linear_combination -h4 - (x 2 + 2) * h3, by linear_combination (x 2 + 2) * h3⟩
      · exact ⟨by linear_combination -h4 - (x 2 - 2) * h3, by linear_combination (x 2 - 2) * h3⟩
  · simp

/-- A path from two parallel circles (at `r = 0`) to the curve (at `r = 1`). -/
def strandPath (K r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨9 - ‖x‖ ^ 2 - r * K * (x 1 * x 2 * shear (x 1 ^ 2 + x 2 ^ 2)),
    x 2 ^ 2 - r * (x 1 ^ 2 + bend (2 - (x 1 ^ 2 + x 2 ^ 2))) - 4 * (1 - r)⟩

theorem contDiff_strandPath (K : ℝ) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => strandPath K p.1 p.2 := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 1 ^ 2 + p.2 2 ^ 2 :=
    ((hc 1).pow 2).add ((hc 2).pow 2)
  have hμ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => shear (p.2 1 ^ 2 + p.2 2 ^ 2) :=
    contDiff_iff_contDiffAt.2 fun p => ContDiffAt.comp (g := shear) p
      (contDiffAt_shear (by positivity)) hs.contDiffAt
  exact Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk
    ((contDiff_const.sub (contDiff_snd.norm_sq ℝ)).sub ((contDiff_fst.mul contDiff_const).mul
      (((hc 1).mul (hc 2)).mul hμ)))
    ((((hc 2).pow 2).sub (contDiff_fst.mul (((hc 1).pow 2).add
      (contDiff_bend.comp (contDiff_const.sub hs))))).sub
        (contDiff_const.mul (contDiff_const.sub contDiff_fst))))

theorem contDiff_strandPath_apply (K r : ℝ) : ContDiff ℝ ∞ (strandPath K r) := by
  have h := (contDiff_strandPath K).comp (contDiff_prodMk_right r)
  exact h

theorem strandPath_one (K : ℝ) : strandPath K 1 = strandCurve K 1 := by
  ext x
  apply Complex.ext <;> simp [strandPath, strandCurve]
  ring

/-- The derivative of the path in the space directions. -/
theorem hasLineDerivAt_strandPath (K r : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    HasLineDerivAt ℝ (strandPath K r)
      ⟨-(2 * (x 0 * v 0 + x 1 * v 1 + x 2 * v 2)) - r * K *
          ((v 1 * x 2 + x 1 * v 2) * shear (x 1 ^ 2 + x 2 ^ 2) +
            x 1 * x 2 * (deriv shear (x 1 ^ 2 + x 2 ^ 2) * (2 * (x 1 * v 1 + x 2 * v 2)))),
        2 * x 2 * v 2 - r * (2 * x 1 * v 1 -
          deriv bend (2 - (x 1 ^ 2 + x 2 ^ 2)) * (2 * (x 1 * v 1 + x 2 * v 2)))⟩ x v := by
  have hX (i : Fin 3) : HasDerivAt (fun t : ℝ => x i + t * v i) (v i) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v i)).const_add (x i)
  have hS : HasDerivAt (fun t : ℝ => (x 1 + t * v 1) ^ 2 + (x 2 + t * v 2) ^ 2)
      (2 * (x 1 * v 1 + x 2 * v 2)) 0 :=
    (((hX 1).pow 2).add ((hX 2).pow 2)).congr_deriv (by simp; ring)
  have hμ : HasDerivAt (fun t : ℝ => shear ((x 1 + t * v 1) ^ 2 + (x 2 + t * v 2) ^ 2))
      (deriv shear (x 1 ^ 2 + x 2 ^ 2) * (2 * (x 1 * v 1 + x 2 * v 2))) 0 :=
    HasDerivAt.comp (h₂ := shear) (0 : ℝ) (by
      simpa using ((contDiffAt_shear (by positivity)).differentiableAt (by simp)).hasDerivAt) hS
  have hφ : HasDerivAt (fun t : ℝ => bend (2 - ((x 1 + t * v 1) ^ 2 + (x 2 + t * v 2) ^ 2)))
      (deriv bend (2 - (x 1 ^ 2 + x 2 ^ 2)) * -(2 * (x 1 * v 1 + x 2 * v 2))) 0 :=
    HasDerivAt.comp (h₂ := bend) (0 : ℝ) (by
      simpa using ((contDiff_bend.differentiable (by simp)) _).hasDerivAt) (hS.const_sub 2)
  have hn : HasDerivAt (fun t : ℝ => ‖x + t • v‖ ^ 2)
      (2 * (x 0 * v 0 + x 1 * v 1 + x 2 * v 2)) 0 := by
    refine ((((hX 0).pow 2).add hS).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun t => ?_)
    · simp
      ring
    · simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, add_assoc]
  refine (hasDerivAt_equiv_symm
    ((hn.const_sub 9).sub ((((hX 1).mul (hX 2)).mul hμ).const_mul (r * K)))
    ((((hX 2).pow 2).sub ((((hX 1).pow 2).add hφ).const_mul r)).sub_const
      (4 * (1 - r)))).congr_deriv ?_
  apply Complex.ext
  · simp
  · simp
    exact .inl (by ring)

/-- The zeros of the path lie between two spheres. -/
theorem norm_of_strandPath_eq_zero {K r : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hK : |K| ≤ 1 / 10)
    (hr : r ∈ Icc (0 : ℝ) 1) (hx : strandPath K r x = 0) : 8 ≤ ‖x‖ ^ 2 ∧ ‖x‖ < 7 / 2 := by
  have hre := congrArg Complex.re hx
  simp only [strandPath, Complex.zero_re] at hre
  have hS : 0 ≤ x 1 ^ 2 + x 2 ^ 2 := by positivity
  have hn : x 1 ^ 2 + x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith [sq_nonneg (x 0)]
  have hm : |x 1 * x 2 * shear (x 1 ^ 2 + x 2 ^ 2)| ≤ ‖x‖ := by
    refine abs_le_of_sq_le_sq (LE.le.trans ?_ hn) (norm_nonneg x)
    have h1 := shear_radicand_pos hS
    have h2 := bend_nonneg (2 - (x 1 ^ 2 + x 2 ^ 2))
    rw [mul_pow, shear_sq hS, mul_div_assoc', div_le_iff₀ (by linarith)]
    linear_combination sq_nonneg (x 1 ^ 2) + sq_nonneg (x 2 ^ 2) + mul_nonneg hS h2
  have h1 : |r * K * (x 1 * x 2 * shear (x 1 ^ 2 + x 2 ^ 2))| ≤ 1 / 10 * ‖x‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hr.1]
    exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg K) hr.2).trans hK) hm (abs_nonneg _)
      (by norm_num)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have h4 : ‖x‖ < 7 / 2 := by
    by_contra! h
    linarith [mul_nonneg (norm_nonneg x) (sub_nonneg.2 h)]
  exact ⟨by linarith, h4⟩

/-- The zeros stay simple. -/
theorem surjective_fderiv_strandPath {K r : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hK : |K| ≤ 1 / 10)
    (hr : r ∈ Icc (0 : ℝ) 1) (hKx : |K| * (|shear (x 1 ^ 2 + x 2 ^ 2)| +
      13 * |deriv shear (x 1 ^ 2 + x 2 ^ 2)|) ≤ 1 / 2) (hx : strandPath K r x = 0) :
    Surjective (fderiv ℝ (strandPath K r) x) := by
  have hd := (contDiff_strandPath_apply K r).differentiable (by simp) x
  obtain ⟨hn, hn'⟩ := norm_of_strandPath_eq_zero hK hr hx
  obtain ⟨hr0, hr1⟩ := hr
  have him := congrArg Complex.im hx
  simp only [strandPath, Complex.zero_im] at him
  have hb' : 0 ≤ deriv bend (2 - (x 1 ^ 2 + x 2 ^ 2)) := monotone_bend.deriv_nonneg
  have hx2 : 0 < x 2 ^ 2 := by
    refine lt_of_le_of_ne (sq_nonneg _) fun h => ?_
    rw [← h, add_zero] at him
    have h1 := shear_radicand_pos (sq_nonneg (x 1))
    have h2 := mul_nonneg hr0 h1.le
    obtain rfl : r = 1 := le_antisymm hr1 (by linarith)
    linarith
  have hw := hasLineDerivAt_strandPath K r x !₂[0, 0, x 2]
  have hw' : 0 < 2 * x 2 ^ 2 + 2 * (r * deriv bend (2 - (x 1 ^ 2 + x 2 ^ 2)) * x 2 ^ 2) := by
    positivity
  by_cases hx0 : x 0 = 0
  · have hv := hasLineDerivAt_strandPath K r x !₂[0, x 2, r * x 1]
    have hS : ‖x‖ ^ 2 = x 1 ^ 2 + x 2 ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hx0]
    have hS' : ‖x‖ ^ 2 ≤ 13 := (pow_le_pow_left₀ (norm_nonneg x) hn'.le 2).trans (by norm_num)
    rw [hS] at hn hS'
    have hb : bend (2 - (x 1 ^ 2 + x 2 ^ 2)) = 0 := bend_of_le (by linarith)
    have hb0 : deriv bend (2 - (x 1 ^ 2 + x 2 ^ 2)) = 0 :=
      IsLocalMin.deriv_eq_zero (.of_forall fun u => by rw [hb]; exact bend_nonneg u)
    rw [hb, add_zero] at him
    refine surjective_fderiv_of_lines hd hv hw ?_ (fun h => ?_) ?_
    · simp only [Matrix.cons_val, hb0]
      ring
    · simp only [Matrix.cons_val] at h
      set μ := shear (x 1 ^ 2 + x 2 ^ 2)
      set μ' := deriv shear (x 1 ^ 2 + x 2 ^ 2)
      have h1 : 4 ≤ x 1 ^ 2 := le_of_mul_le_mul_left (by linarith) (show 0 < 1 + r by linarith)
      have h2 : 4 ≤ x 2 ^ 2 := by linarith [mul_le_mul_of_nonneg_left h1 hr0]
      have h3 : 4 ≤ |x 1 * x 2| := by
        refine (le_abs_self 4).trans (sq_le_sq.1 ?_)
        rw [mul_pow]
        exact (by norm_num : (4 : ℝ) ^ 2 ≤ 4 * 4).trans (mul_le_mul h1 h2 (by norm_num)
          (by positivity))
      have h4 : |2 * (1 + r) * (x 1 * x 2)| = |r * K * ((x 2 ^ 2 + r * x 1 ^ 2) * μ +
          2 * (1 + r) * (x 1 ^ 2 * x 2 ^ 2) * μ')| := by
        rw [← abs_neg]
        congr 1
        linear_combination h
      have h5 : |(x 2 ^ 2 + r * x 1 ^ 2) * μ + 2 * (1 + r) * (x 1 ^ 2 * x 2 ^ 2) * μ'| ≤
          13 * (|μ| + 13 * |μ'|) := by
        have hA : 0 ≤ x 2 ^ 2 + r * x 1 ^ 2 := by positivity
        have hB : 0 ≤ 2 * (1 + r) * (x 1 ^ 2 * x 2 ^ 2) := by positivity
        have hA' : x 2 ^ 2 + r * x 1 ^ 2 ≤ 13 := by
          linarith [mul_le_of_le_one_left (sq_nonneg (x 1)) hr1]
        have hB' : 2 * (1 + r) * (x 1 ^ 2 * x 2 ^ 2) ≤ 13 ^ 2 := by
          linarith [pow_le_pow_left₀ (by linarith) hS' 2, sq_nonneg (x 1 ^ 2 - x 2 ^ 2),
            mul_le_mul_of_nonneg_right hr1 (show 0 ≤ x 1 ^ 2 * x 2 ^ 2 by positivity)]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hB]
        linarith [mul_le_mul_of_nonneg_right hA' (abs_nonneg μ),
          mul_le_mul_of_nonneg_right hB' (abs_nonneg μ')]
      have h6 : |r * K * ((x 2 ^ 2 + r * x 1 ^ 2) * μ + 2 * (1 + r) * (x 1 ^ 2 * x 2 ^ 2) * μ')| ≤
          |K| * (13 * (|μ| + 13 * |μ'|)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr0]
        exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg K) hr1) h5 (abs_nonneg _) (abs_nonneg _)
      have h7 : 2 * 4 ≤ |2 * (1 + r) * (x 1 * x 2)| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul (by linarith) h3 (by norm_num) (by positivity)
      linarith
    · refine ne_of_gt (hw'.trans_eq ?_)
      simp only [Matrix.cons_val]
      ring
  · have hv := hasLineDerivAt_strandPath K r x !₂[1, 0, 0]
    refine surjective_fderiv_of_lines hd hv hw ?_ ?_ ?_
    · simp
    · simpa using hx0
    · refine ne_of_gt (hw'.trans_eq ?_)
      simp only [Matrix.cons_val]
      ring

/-- The rotation of the last two coordinates by an angle. -/
def turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 0, Real.cos θ * x 1 + Real.sin θ * x 2, Real.cos θ * x 2 - Real.sin θ * x 1]

theorem norm_turn (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ‖turn θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [turn, Matrix.cons_val]
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * Real.cos_sq_add_sin_sq θ

theorem turn_add_smul (θ t : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    turn θ (x + t • turn (-θ) v) = turn θ x + t • v := by
  have h := Real.cos_sq_add_sin_sq θ
  ext i
  fin_cases i <;> simp [turn]
  · linear_combination t * v 1 * h
  · linear_combination t * v 2 * h

/-- A quarter turn carries simple zeros to isotopic ones. -/
theorem areIsotopic_turn {F : EuclideanSpace ℝ (Fin 3) → ℂ} (hF : ContDiff ℝ ∞ F)
    (hn : ∀ x, F x = 0 → ‖x‖ < 7 / 2) (hs : ∀ x, F x = 0 → Surjective (fderiv ℝ F x)) :
    AreIsotopic (fun x => F !₂[x 0, x 2, -x 1]) F := by
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => p.2 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
  have hθ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => Real.pi / 2 * p.1 :=
    contDiff_const.mul contDiff_fst
  have ht : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => turn (Real.pi / 2 * p.1) p.2 :=
    contDiff_euclidean.2 fun i => by
      fin_cases i
      · exact hc 0
      · exact (hθ.cos.mul (hc 1)).add (hθ.sin.mul (hc 2))
      · exact (hθ.cos.mul (hc 2)).sub (hθ.sin.mul (hc 1))
  refine (areIsotopic_of_path (hF.comp ht) (fun r hr x hx => ?_) fun r hr x hx => ?_).congr
    (fun x => ?_) fun x => ?_
  · exact (norm_turn _ x).symm.trans_lt (hn _ hx)
  · have hd := (hF.differentiable (by simp) (turn (Real.pi / 2 * r) x)).hasFDerivAt
    have h1 (c : ℂ) : ∃ v, HasLineDerivAt ℝ (fun y => F (turn (Real.pi / 2 * r) y)) c x v := by
      obtain ⟨v, hv⟩ := hs _ hx c
      refine ⟨turn (-(Real.pi / 2 * r)) v, ?_⟩
      have h2 := hd.hasLineDerivAt v
      rw [hv] at h2
      exact HasDerivAt.congr_of_eventuallyEq h2
        (.of_forall fun t => congrArg F (turn_add_smul _ t x v))
    obtain ⟨v, hv⟩ := h1 1
    obtain ⟨w, hw⟩ := h1 Complex.I
    exact surjective_fderiv_of_lines (((hF.comp ht).comp (contDiff_prodMk_right r)).differentiable
      (by simp) x) hv hw (by simp) (by simp) (by simp)
  · simp [turn]
  · have h0 : turn (Real.pi / 2 * 0) x = x := by
      ext i
      fin_cases i <;> simp [turn]
    exact iff_of_eq (congrArg (F · = 0) h0)

/-- For small `K` the equation with `s = 1` has simple zeros, and the curve consists of two unlinked
circles. -/
theorem exists_areIsotopic_strandCurve_one : ∃ K₀ > 0, ∀ K, |K| ≤ K₀ →
    (∀ x, strandCurve K 1 x = 0 →
      ‖x‖ < 7 / 2 ∧ Surjective (fderiv ℝ (strandCurve K 1) x)) ∧
    AreIsotopic (strandCurve K 1)
      fun x => circleEquation 2 0 1 x * circleEquation (-2) 0 1 x := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun s : ℝ => |shear s| + 13 * |deriv shear s|) (s := Icc 0 13) fun s hs =>
      ((contDiffAt_shear hs.1).continuousAt.abs.add (continuousAt_const.mul ((contDiffAt_shear
        hs.1).derivWithin (m := 0) (by simp)).continuousAt.abs)).continuousWithinAt
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  refine ⟨min (1 / 10) (1 / (2 * (C + 1))), by positivity, fun K hK => ?_⟩
  have hK1 := hK.trans (min_le_left _ _)
  have hK2 := hK.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hK2
  have hn {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)}
      (hx : strandPath K r x = 0) : ‖x‖ < 7 / 2 := (norm_of_strandPath_eq_zero hK1 hr hx).2
  have hs {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)}
      (hx : strandPath K r x = 0) : Surjective (fderiv ℝ (strandPath K r) x) := by
    refine surjective_fderiv_strandPath hK1 hr ?_ hx
    have h1 : x 1 ^ 2 + x 2 ^ 2 ≤ 13 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg x) (hn hr hx).le 2
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h2
      linarith [sq_nonneg (x 0)]
    have h2 := (Real.norm_of_nonneg (by positivity)).symm.trans_le (hC _ ⟨by positivity, h1⟩)
    linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg K), abs_nonneg K]
  rw [← strandPath_one]
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨fun x hx => ⟨hn h01 hx, hs h01 hx⟩, AreIsotopic.trans ?_ areIsotopic_circles⟩
  exact (areIsotopic_of_path (contDiff_strandPath K) (fun r hr x => hn hr)
    fun r hr x => hs hr).congr (fun x => Iff.rfl) fun x => by simp [strandPath]

/-- **The curve consists of two unlinked circles.** -/
theorem exists_isotopy_strandCurve : ∃ K₀ > 0, ∀ K, |K| ≤ K₀ → ∀ s, s = 1 ∨ s = -1 →
    ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3),
      Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ψ ∧
        (∀ t x, 4 ≤ ‖x‖ → ψ t x = x) ∧
        ∀ x, strandCurve K s (ψ 1 x) = 0 ↔
          x 2 = 0 ∧ ((x 0 - 2) ^ 2 + x 1 ^ 2 = 1 ∨ (x 0 + 2) ^ 2 + x 1 ^ 2 = 1) := by
  obtain ⟨K₀, hK₀, h⟩ := exists_areIsotopic_strandCurve_one
  refine ⟨K₀, hK₀, fun K hK s hs => ?_⟩
  have h1 : AreIsotopic (strandCurve K s)
      fun x => circleEquation 2 0 1 x * circleEquation (-2) 0 1 x := by
    obtain rfl | rfl := hs
    · exact (h K hK).2
    · obtain ⟨h2, h3⟩ := h (-K) (by rwa [abs_neg])
      have h4 := contDiff_strandPath_apply (-K) 1
      rw [strandPath_one] at h4
      refine ((areIsotopic_turn h4 (fun x hx => (h2 x hx).1)
        fun x hx => (h2 x hx).2).trans h3).congr (fun x => ?_) fun x => Iff.rfl
      rw [Complex.ext_iff, Complex.ext_iff]
      simp only [strandCurve, Matrix.cons_val, Complex.zero_re, Complex.zero_im,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, neg_sq, add_comm (x 2 ^ 2) (x 1 ^ 2)]
      exact and_congr (iff_of_eq (congrArg (· = 0) (by ring)))
        (neg_eq_zero.symm.trans (iff_of_eq (congrArg (· = 0) (by ring))))
  obtain ⟨ψ, hψ, hψ4, hψ1⟩ := h1
  refine ⟨ψ, hψ, hψ4, fun x => (hψ1 x).trans ?_⟩
  rw [mul_eq_zero, circleEquation_eq_zero_iff, circleEquation_eq_zero_iff, sub_neg_eq_add,
    and_or_left]

end FurtherProofs.SingularCube
