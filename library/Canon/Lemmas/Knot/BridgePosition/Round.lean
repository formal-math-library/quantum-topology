/-
A knot whose height has its largest and its smallest value in standard form is isotopic, keeping
the height, to a knot that is round outside a window.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.StandardCap.Ambient
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Rounding a knot away from a window, keeping the first coordinate

Let the first coordinate of a knot `L` be `cos s` outside the window `0 < sin s`,
`-13/20 < cos s < -7/25`, and lie between `-7/10` and `-1/4` inside, so that every level outside
`[-7/10, -1/4]` meets the knot in at most two points, with parameters `s` and `-s`.  If at these
levels the difference of the two points has a positive component in one fixed direction above the
window and in one below, then `L` is isotopic to a knot with the same first coordinate which is
the unit circle of the plane `z = 0` outside a window.  The isotopy turns every level, moves it so
that the lower half of the knot becomes round, and then pushes the rest outside the window
linearly onto the circle.

## Main results

* `Knot.BridgePosition.exists_round_of_capped`: the statement above.
-/

open Set
open scoped ContDiff Manifold Topology

namespace Knot

namespace BridgePosition

/-- The component in the direction of angle `α` of the plane of the last two coordinates. -/
noncomputable def tilt (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.cos α * v 1 + Real.sin α * v 2

/-- The component in a fixed direction of a smooth curve is smooth. -/
theorem contDiff_tilt (α : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun s => tilt α (γ s) :=
  (contDiff_const.mul (contDiff_euclidean.1 hγ 1)).add
    (contDiff_const.mul (contDiff_euclidean.1 hγ 2))

/-- The product of a cutoff and a function defined near `[-1, 1]` is smooth. -/
theorem contDiff_cutoff_mul {χ f : ℝ → ℝ} {r : ℝ} (hr : r < 1) (hχ : ContDiff ℝ ∞ χ)
    (h0 : ∀ x, r ≤ |x| → χ x = 0) (hf : ∀ x, |x| < 1 → ContDiffAt ℝ ∞ f x) :
    ContDiff ℝ ∞ fun x => χ x * f x := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : |x| < 1
  · exact hχ.contDiffAt.mul (hf x hx)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
      (show r < |x| by linarith [not_lt.1 hx])] with y hy
    rw [h0 y hy.le, zero_mul]

/-- **Making the lower half round.**  A knot with first coordinate `cos s` on the parameters with
`sin s ≤ 0` is moved by an isotopy keeping the first coordinate to one which is the unit circle
there as long as `|cos s| ≤ 9/10`, while at levels at least `-1/4` and at most `-7/10` the
differences of second coordinates of points become their components in the directions `P`, `Q`. -/
theorem exists_round_lower
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (P Q : ℝ)
    (hcos : ∀ s, Real.sin s ≤ 0 → (L 0 s) 0 = Real.cos s) :
    ∃ L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB L₁ ∧ (∀ s, (L₁ 0 s) 0 = (L 0 s) 0) ∧
      (∀ s, Real.sin s ≤ 0 → |Real.cos s| ≤ 9 / 10 →
        L₁ 0 s = !₂[Real.cos s, Real.sin s, 0]) ∧
      ∃ C : ℝ → ℝ, (∀ x, 49 / 50 ≤ |x| → C x = 0) ∧
        (∀ s, -(1 / 4) ≤ (L 0 s) 0 → (L₁ 0 s) 1 = tilt P (L 0 s) - C ((L 0 s) 0)) ∧
        ∀ s, (L 0 s) 0 ≤ -(7 / 10) → (L₁ 0 s) 1 = tilt Q (L 0 s) - C ((L 0 s) 0) := by
  obtain ⟨θ, hθs, hθP, hθQ⟩ : ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧
      (∀ x, -(1 / 4) ≤ x → θ x = P) ∧ ∀ x, x ≤ -(7 / 10) → θ x = Q := by
    refine ⟨fun x => Q + (P - Q) * Real.smoothTransition ((x + 7 / 10) / (9 / 20)),
      contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_id.add contDiff_const).div_const _))), fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Real.smoothTransition.one_of_one_le
        ((one_le_div (by norm_num)).2 (by linarith : (9 : ℝ) / 20 ≤ x + 7 / 10))]
      ring
    · simp only [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith : x + 7 / 10 ≤ 0)
          (by norm_num : (0 : ℝ) ≤ 9 / 20))]
      ring
  obtain ⟨χ, hχs, hχ1, hχ0⟩ : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ x, |x| ≤ 9 / 10 → χ x = 1) ∧ ∀ x, 49 / 50 ≤ |x| → χ x = 0 := by
    refine ⟨fun x => Real.smoothTransition (((49 / 50) ^ 2 - x ^ 2) / ((49 / 50) ^ 2 -
      (9 / 10) ^ 2)), Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub (contDiff_id.pow 2)).div_const _), fun x hx => ?_, fun x hx => ?_⟩
    · apply Real.smoothTransition.one_of_one_le
      rw [one_le_div (by norm_num)]
      nlinarith [sq_abs x, abs_nonneg x]
    · apply Real.smoothTransition.zero_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
      nlinarith [sq_abs x]
  -- the lower half as a function of the level
  have hM : ∀ (i : Fin 3) x, |x| < 1 → ContDiffAt ℝ ∞ (fun x => L 0 (-Real.arccos x) i) x :=
    fun i x hx => (contDiff_euclidean.1 (L.contDiff 0) i).contDiffAt.comp x
      (Real.contDiffAt_arccos (abs_lt.1 hx).1.ne' (abs_lt.1 hx).2.ne).neg
  obtain ⟨c₁, hc₁⟩ : ∃ c : ℝ → ℝ, c = fun x =>
      χ x * (Real.cos (θ x) * L 0 (-Real.arccos x) 1 + Real.sin (θ x) * L 0 (-Real.arccos x) 2 +
        Real.sqrt (1 - x ^ 2)) := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c : ℝ → ℝ, c = fun x =>
      χ x * (-(Real.sin (θ x) * L 0 (-Real.arccos x) 1) +
        Real.cos (θ x) * L 0 (-Real.arccos x) 2) := ⟨_, rfl⟩
  have hc₁s : ContDiff ℝ ∞ c₁ := by
    rw [hc₁]
    refine contDiff_cutoff_mul (by norm_num : (49 : ℝ) / 50 < 1) hχs hχ0 fun x hx => ?_
    refine (((hθs.cos.contDiffAt.mul (hM 1 x hx)).add (hθs.sin.contDiffAt.mul (hM 2 x hx)))).add ?_
    refine (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (ne_of_gt ?_)
    simp only [id_eq]
    nlinarith [(abs_lt.1 hx).1, (abs_lt.1 hx).2]
  have hc₂s : ContDiff ℝ ∞ c₂ := by
    rw [hc₂]
    exact contDiff_cutoff_mul (by norm_num : (49 : ℝ) / 50 < 1) hχs hχ0 fun x hx =>
      (hθs.sin.contDiffAt.mul (hM 1 x hx)).neg.add (hθs.cos.contDiffAt.mul (hM 2 x hx))
  have hθd : Differentiable ℝ θ := hθs.differentiable (by simp)
  have hc₁d : Differentiable ℝ c₁ := hc₁s.differentiable (by simp)
  have hc₂d : Differentiable ℝ c₂ := hc₂s.differentiable (by simp)
  obtain ⟨L₁, hiso, h⟩ := Link.exists_isotopic_of_ambient L
    (fun u v => !₂[v 0, Real.cos (u * θ (v 0)) * v 1 + Real.sin (u * θ (v 0)) * v 2 - u * c₁ (v 0),
      -(Real.sin (u * θ (v 0)) * v 1) + Real.cos (u * θ (v 0)) * v 2 - u * c₂ (v 0)])
    (fun u v => !₂[v 0,
      Real.cos (u * θ (v 0)) * (v 1 + u * c₁ (v 0)) - Real.sin (u * θ (v 0)) * (v 2 + u * c₂ (v 0)),
      Real.sin (u * θ (v 0)) * (v 1 + u * c₁ (v 0)) +
        Real.cos (u * θ (v 0)) * (v 2 + u * c₂ (v 0))])
    (Link.contDiff_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (fun u _ => Link.differentiable_vec3 (by fun_prop) (by fun_prop) (by fun_prop))
    (fun u _ v => by
      have hcs := Real.cos_sq_add_sin_sq (u * θ (v 0))
      ext i
      fin_cases i
      · simp
      · simp
        linear_combination (v 1) * hcs
      · simp
        linear_combination (v 2) * hcs)
    (fun v => by
      ext i
      fin_cases i <;> simp)
  have h0 : ∀ s, (L₁ 0 s) 0 = (L 0 s) 0 := fun s => by rw [h]; simp
  refine ⟨L₁, hiso, h0, fun s hs hc => ?_, c₁, fun x hx => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have hx := hcos s hs
    have hpar : L 0 (-Real.arccos (Real.cos s)) = L 0 s := by
      have hcosp : Real.cos (-Real.arccos (Real.cos s)) = Real.cos s := by
        rw [Real.cos_neg, Real.cos_arccos (Real.neg_one_le_cos s) (Real.cos_le_one s)]
      have hsinp : Real.sin (-Real.arccos (Real.cos s)) = Real.sin s := by
        rw [Real.sin_neg, Real.sin_arccos, ← Real.sin_sq, Real.sqrt_sq_eq_abs, abs_of_nonpos hs,
          neg_neg]
      obtain ⟨k, hk⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hcosp hsinp
      rw [show -Real.arccos (Real.cos s) = s + k * (2 * Real.pi) by linarith]
      exact (L.periodic 0).int_mul k s
    have hsqrt : Real.sqrt (1 - Real.cos s ^ 2) = -Real.sin s := by
      rw [← Real.sin_sq, Real.sqrt_sq_eq_abs, abs_of_nonpos hs]
    rw [h, hx, hc₁, hc₂]
    simp only [hχ1 _ hc, hpar, hsqrt, one_mul]
    ext i
    fin_cases i <;> simp
  · rw [hc₁]
    simp only [hχ0 x hx, zero_mul]
  · rw [h]
    simp [tilt, hθP _ hs]
  · rw [h]
    simp [tilt, hθQ _ hs]

/-- **Pushing onto the circle.**  A knot with first coordinate `cos s` outside the window and
inside `[-7/10, -1/4]` on it, which is round on the lower half as long as `|cos s| ≤ 9/10` and
whose second coordinate separates the two points of the other levels, is isotopic, keeping the
first coordinate, to a knot which is the unit circle outside a larger window. -/
theorem exists_round_of_separated
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hcos : ∀ s, ¬(0 < Real.sin s ∧ -(13 / 20) < Real.cos s ∧ Real.cos s < -(7 / 25)) →
      (L 0 s) 0 = Real.cos s)
    (hwin : ∀ s, 0 < Real.sin s → -(13 / 20) < Real.cos s → Real.cos s < -(7 / 25) →
      -(7 / 10) ≤ (L 0 s) 0 ∧ (L 0 s) 0 ≤ -(1 / 4))
    (hlow : ∀ s, Real.sin s ≤ 0 → |Real.cos s| ≤ 9 / 10 →
      L 0 s = !₂[Real.cos s, Real.sin s, 0])
    (hsep : ∀ s, 0 < Real.sin s → (Real.cos s < -(7 / 10) ∨ -(1 / 4) < Real.cos s) →
      (L 0 (-s)) 1 < (L 0 s) 1)
    (hP : 0 < deriv (fun s => (L 0 s) 1) 0) (hQ : deriv (fun s => (L 0 s) 1) Real.pi < 0) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB k ∧ (∀ s, (k 0 s) 0 = (L 0 s) 0) ∧
      ∀ s, ¬(Real.cos s < 0 ∧ 3 / 5 < Real.sin s ∧ Real.sin s < 99 / 100) →
        k 0 s = unknotCurve s := by
  obtain ⟨β, hβs, hβ0, hβ1, hβin, hβout⟩ : ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ x, 0 ≤ β x) ∧
      (∀ x, β x ≤ 1) ∧ (∀ x, -(7 / 10) ≤ x → x ≤ -(1 / 4) → β x = 0) ∧
      ∀ x, x ≤ -(3 / 4) ∨ -(11 / 50) ≤ x → β x = 1 := by
    refine ⟨fun x => 1 - Real.smoothTransition ((x + 3 / 4) / (1 / 20)) *
      Real.smoothTransition ((-(11 / 50) - x) / (3 / 100)), ?_, fun x => ?_, fun x => ?_,
      fun x hx hx' => ?_, fun x hx => ?_⟩
    · exact contDiff_const.sub ((Real.smoothTransition.contDiff.comp
        ((contDiff_id.add contDiff_const).div_const _)).mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub contDiff_id).div_const _)))
    · nlinarith [Real.smoothTransition.nonneg ((x + 3 / 4) / (1 / 20)),
        Real.smoothTransition.le_one ((x + 3 / 4) / (1 / 20)),
        Real.smoothTransition.nonneg ((-(11 / 50) - x) / (3 / 100)),
        Real.smoothTransition.le_one ((-(11 / 50) - x) / (3 / 100))]
    · nlinarith [Real.smoothTransition.nonneg ((x + 3 / 4) / (1 / 20)),
        Real.smoothTransition.nonneg ((-(11 / 50) - x) / (3 / 100))]
    · simp only [Real.smoothTransition.one_of_one_le
        ((one_le_div (by norm_num)).2 (by linarith : (1 : ℝ) / 20 ≤ x + 3 / 4)),
        Real.smoothTransition.one_of_one_le
        ((one_le_div (by norm_num)).2 (by linarith : (3 : ℝ) / 100 ≤ -(11 / 50) - x))]
      ring
    · rcases hx with hx | hx
      · simp only [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith : x + 3 / 4 ≤ 0)
            (by norm_num : (0 : ℝ) ≤ 1 / 20))]
        ring
      · simp only [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith : -(11 / 50) - x ≤ 0)
            (by norm_num : (0 : ℝ) ≤ 3 / 100))]
        ring
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), Γ = fun u s =>
      !₂[(L 0 s) 0, (L 0 s) 1 + u * β ((L 0 s) 0) * (Real.sin s - (L 0 s) 1),
        (L 0 s) 2 * (1 - u * β ((L 0 s) 0))] := ⟨_, rfl⟩
  have hx : ContDiff ℝ ∞ fun s => (L 0 s) 0 := contDiff_euclidean.1 (L.contDiff 0) 0
  have hy : ContDiff ℝ ∞ fun s => (L 0 s) 1 := contDiff_euclidean.1 (L.contDiff 0) 1
  have hz : ContDiff ℝ ∞ fun s => (L 0 s) 2 := contDiff_euclidean.1 (L.contDiff 0) 2
  have hβx : ContDiff ℝ ∞ fun s => β ((L 0 s) 0) := hβs.comp hx
  have hΓs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Γ p.1 p.2 := by
    rw [hΓ]
    exact Link.contDiff_vec3 (hx.comp contDiff_snd)
      ((hy.comp contDiff_snd).add ((contDiff_fst.mul (hβx.comp contDiff_snd)).mul
        ((Real.contDiff_sin.comp contDiff_snd).sub (hy.comp contDiff_snd))))
      ((hz.comp contDiff_snd).mul
        (contDiff_const.sub (contDiff_fst.mul (hβx.comp contDiff_snd))))
  have hΓu : ∀ u, ContDiff ℝ ∞ (Γ u) := fun u => hΓs.comp (contDiff_const.prodMk contDiff_id)
  have hΓper : ∀ u, Function.Periodic (Γ u) (2 * Real.pi) := fun u s => by
    simp only [hΓ, L.periodic 0 s, Real.sin_add_two_pi]
  -- where the weight is not zero the first coordinate is the cosine
  have hout : ∀ s, β ((L 0 s) 0) ≠ 0 → (L 0 s) 0 = Real.cos s ∧
      (Real.cos s < -(7 / 10) ∨ -(1 / 4) < Real.cos s) := by
    intro s hs
    have h1 : ¬(0 < Real.sin s ∧ -(13 / 20) < Real.cos s ∧ Real.cos s < -(7 / 25)) := fun hw =>
      hs (hβin _ (hwin s hw.1 hw.2.1 hw.2.2).1 (hwin s hw.1 hw.2.1 hw.2.2).2)
    refine ⟨hcos s h1, ?_⟩
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    exact hs (hβin _ (by rw [hcos s h1]; exact hcon.1) (by rw [hcos s h1]; exact hcon.2))
  have hsame : ∀ u s, β ((L 0 s) 0) = 0 → Γ u s = L 0 s := fun u s hs => by
    rw [hΓ]
    ext i
    fin_cases i <;> simp [hs]
  have hderiv : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (Γ u) s ≠ 0 := by
    intro u hu s h
    have hd : HasDerivAt (Γ u) 0 s := h ▸ ((hΓu u).differentiable (by simp) s).hasDerivAt
    have hd0 : HasDerivAt (fun t => (L 0 t) 0) 0 s := by
      have := hasDerivAt_euclidean_iff.1 hd 0
      simpa [hΓ] using this
    by_cases hb : β ((L 0 s) 0) = 0
    · -- the curve has the velocity of the knot
      have hβd : HasDerivAt (fun t => β ((L 0 t) 0)) (deriv β ((L 0 s) 0) * 0) s :=
        ((hβs.differentiable (by simp) _).hasDerivAt).comp s hd0
      refine L.deriv_ne_zero 0 s (HasDerivAt.deriv ?_)
      rw [hasDerivAt_euclidean_iff]
      intro i
      have hyd := (hy.differentiable (by simp) s).hasDerivAt
      have hzd := (hz.differentiable (by simp) s).hasDerivAt
      fin_cases i
      · simpa using hd0
      · have h1 : HasDerivAt (fun t => (L 0 t) 1 + u * β ((L 0 t) 0) *
            (Real.sin t - (L 0 t) 1)) _ s :=
          hyd.add ((hβd.const_mul u).mul ((Real.hasDerivAt_sin s).sub hyd))
        have h2 := hasDerivAt_euclidean_iff.1 hd 1
        have h3 : deriv (fun t => (L 0 t) 1) s = 0 := by
          have h4 := h1.unique (by simpa [hΓ] using h2)
          simpa [hb] using h4
        simpa [h3] using hyd
      · have h1 : HasDerivAt (fun t => (L 0 t) 2 * (1 - u * β ((L 0 t) 0))) _ s :=
          hzd.mul ((hβd.const_mul u).const_sub 1)
        have h2 := hasDerivAt_euclidean_iff.1 hd 2
        have h3 : deriv (fun t => (L 0 t) 2) s = 0 := by
          have h4 := h1.unique (by simpa [hΓ] using h2)
          simpa [hb] using h4
        simpa [h3] using hzd
    · -- a critical point of the cosine
      obtain ⟨hxs, hcase⟩ := hout s hb
      have hev : (fun t => (L 0 t) 0) =ᶠ[𝓝 s] Real.cos := by
        filter_upwards [(isOpen_ne_fun (hβx.continuous) continuous_const).mem_nhds hb] with t ht
        exact (hout t ht).1
      have hsin : Real.sin s = 0 := by
        have := (hd0.congr_of_eventuallyEq hev.symm).unique (Real.hasDerivAt_cos s)
        linarith
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
      have hyd := (hy.differentiable (by simp) s).hasDerivAt
      have hβd : HasDerivAt (fun t => β ((L 0 t) 0)) (deriv β ((L 0 s) 0) * 0) s :=
        ((hβs.differentiable (by simp) _).hasDerivAt).comp s hd0
      have h1 : HasDerivAt (fun t => (L 0 t) 1 + u * β ((L 0 t) 0) *
          (Real.sin t - (L 0 t) 1)) _ s :=
        hyd.add ((hβd.const_mul u).mul ((Real.hasDerivAt_sin s).sub hyd))
      have h4 := h1.unique (by simpa [hΓ] using hasDerivAt_euclidean_iff.1 hd 1)
      have hyper : Function.Periodic (fun t => (L 0 t) 1) (2 * Real.pi) := fun t => by
        simp only [L.periodic 0 t]
      have hyper' : Function.Periodic (deriv fun t => (L 0 t) 1) (2 * Real.pi) := fun t => by
        rw [← deriv_comp_add_const, show (fun t => (L 0 (t + 2 * Real.pi)) 1) =
          fun t => (L 0 t) 1 from funext hyper]
      have h0 : 0 ≤ u * β ((L 0 s) 0) := mul_nonneg hu.1 (hβ0 _)
      have h0' : u * β ((L 0 s) 0) ≤ 1 := mul_le_one₀ hu.2 (hβ0 _) (hβ1 _)
      obtain ⟨m, hm | hm⟩ := Int.even_or_odd' n
      · have hd' : deriv (fun t => (L 0 t) 1) s = deriv (fun t => (L 0 t) 1) 0 := by
          rw [← hn, hm, show (((2 * m : ℤ)) : ℝ) * Real.pi = 0 + m * (2 * Real.pi) by
            push_cast; ring]
          exact hyper'.int_mul m 0
        have hc : Real.cos s = 1 := by
          rw [← hn, hm, show (((2 * m : ℤ)) : ℝ) * Real.pi = (m : ℝ) * (2 * Real.pi) by
            push_cast; ring]
          exact Real.cos_int_mul_two_pi m
        rw [hd', hc] at h4
        simp only [mul_zero, zero_mul, zero_add] at h4
        rcases eq_or_lt_of_le h0 with h5 | h5
        · nlinarith [h4, hP, h5]
        · nlinarith [h4, hP, mul_nonneg (sub_nonneg.2 h0') hP.le]
      · have hd' : deriv (fun t => (L 0 t) 1) s = deriv (fun t => (L 0 t) 1) Real.pi := by
          rw [← hn, hm, show (((2 * m + 1 : ℤ)) : ℝ) * Real.pi = Real.pi + m * (2 * Real.pi) by
            push_cast; ring]
          exact hyper'.int_mul m _
        have hc : Real.cos s = -1 := by
          rw [← hn, hm, show (((2 * m + 1 : ℤ)) : ℝ) * Real.pi = Real.pi + m * (2 * Real.pi) by
            push_cast; ring]
          rw [Real.cos_add_int_mul_two_pi, Real.cos_pi]
        rw [hd', hc] at h4
        simp only [mul_zero, zero_mul, zero_add] at h4
        rcases eq_or_lt_of_le h0 with h5 | h5
        · nlinarith [h4, hQ, h5]
        · nlinarith [h4, hQ, mul_nonneg (sub_nonneg.2 h0') (neg_nonneg.2 hQ.le)]
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s t, Γ u s = Γ u t →
      ∃ n : ℤ, s - t = n * (2 * Real.pi) := by
    intro u hu s t h
    have h0 : (L 0 s) 0 = (L 0 t) 0 := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
      simpa [hΓ] using this
    by_cases hb : β ((L 0 s) 0) = 0
    · rw [hsame u s hb, hsame u t (h0 ▸ hb)] at h
      exact (L.injective h).2
    obtain ⟨hs, hcs⟩ := hout s hb
    obtain ⟨ht, -⟩ := hout t (h0 ▸ hb)
    have hcos' : Real.cos s = Real.cos t := by rw [← hs, h0, ht]
    obtain ⟨n, hn | hn⟩ := Real.cos_eq_cos_iff.1 hcos'
    · exact ⟨-n, by push_cast; linarith⟩
    have h1 : (L 0 s) 1 + u * β ((L 0 s) 0) * (Real.sin s - (L 0 s) 1) =
        (L 0 t) 1 + u * β ((L 0 s) 0) * (Real.sin t - (L 0 t) 1) := by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
      simpa [hΓ, ← h0] using this
    have hLt : L 0 t = L 0 (-s) := by
      rw [show t = -s + n * (2 * Real.pi) by linarith]
      exact (L.periodic 0).int_mul n _
    have hLs : L 0 s = L 0 (-t) := by
      rw [show s = -t + n * (2 * Real.pi) by linarith]
      exact (L.periodic 0).int_mul n _
    have hsin : Real.sin t = -Real.sin s := by
      rw [show t = -s + n * (2 * Real.pi) by linarith, Real.sin_add_int_mul_two_pi, Real.sin_neg]
    rcases lt_trichotomy (Real.sin s) 0 with hs' | hs' | hs'
    · exfalso
      have h2 := hsep t (by linarith) (hcos' ▸ hcs)
      rw [← hLs] at h2
      rw [hsin] at h1
      rcases eq_or_lt_of_le (mul_nonneg hu.1 (hβ0 ((L 0 s) 0))) with h5 | h5
      · rw [← h5] at h1
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 (mul_le_one₀ hu.2 (hβ0 _) (hβ1 ((L 0 s) 0))))
          (sub_nonneg.2 h2.le), mul_neg_of_pos_of_neg h5 hs']
    · exact exists_int_sub_eq_of_cos_eq_of_sin_eq hcos' (by linarith)
    · exfalso
      have h2 := hsep s hs' hcs
      rw [← hLt] at h2
      rw [hsin] at h1
      rcases eq_or_lt_of_le (mul_nonneg hu.1 (hβ0 ((L 0 s) 0))) with h5 | h5
      · rw [← h5] at h1
        linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 (mul_le_one₀ hu.2 (hβ0 _) (hβ1 ((L 0 s) 0))))
          (sub_nonneg.2 h2.le), mul_pos h5 hs']
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨Link.ofContDiff (fun _ => Γ 1) (fun _ => hΓu 1) (fun _ => hΓper 1)
    (fun _ => hderiv 1 h1mem) (fun i j s t h => ⟨Subsingleton.elim i j, hinj 1 h1mem s t h⟩),
    ?_, fun s => ?_, fun s hs => ?_⟩
  · exact Link.isotopic_of_curveFamily L _ (fun u _ => Γ u) (fun _ => hΓs)
      (fun u _ _ => hΓper u) (fun u hu _ => hderiv u hu)
      (fun u hu i j s t h => ⟨Subsingleton.elim i j, hinj u hu s t h⟩)
      (fun i t => by
        rw [Subsingleton.elim i 0, hΓ]
        ext j
        fin_cases j <;> simp)
      (fun i t => rfl)
  · show Γ 1 s 0 = _
    simp [hΓ]
  · show Γ 1 s = _
    by_cases hw : 0 < Real.sin s ∧ -(13 / 20) < Real.cos s ∧ Real.cos s < -(7 / 25)
    · exfalso
      refine hs ⟨by linarith [hw.2.2], ?_, ?_⟩
      · nlinarith [Real.sin_sq_add_cos_sq s]
      · nlinarith [Real.sin_sq_add_cos_sq s]
    have hx0 := hcos s hw
    by_cases hb : β (Real.cos s) = 1
    · rw [hΓ]
      ext i
      fin_cases i <;> simp [unknotCurve, hx0, hb]
    · have hc : -(3 / 4) < Real.cos s ∧ Real.cos s < -(11 / 50) := by
        by_contra hcon
        rw [not_and_or, not_lt, not_lt] at hcon
        exact hb (hβout _ hcon)
      have hsn : Real.sin s ≤ 0 := by
        by_contra hpos
        rw [not_le] at hpos
        refine hs ⟨by linarith [hc.2], ?_, ?_⟩
        · nlinarith [Real.sin_sq_add_cos_sq s]
        · nlinarith [Real.sin_sq_add_cos_sq s]
      rw [hΓ]
      simp only [hlow s hsn (abs_le.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩)]
      ext i
      fin_cases i <;> simp [unknotCurve]

/-- **Rounding.**  A knot with first coordinate `cos s` outside a window of the upper half, inside
`[-7/10, -1/4]` on the window, whose pairs of points on the levels above the window are separated
in the direction `P` and below it in the direction `Q`, is isotopic, keeping the first coordinate,
to a knot which is the unit circle outside a window. -/
theorem exists_round_of_capped
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (P Q : ℝ)
    (hcos : ∀ s, ¬(0 < Real.sin s ∧ -(13 / 20) < Real.cos s ∧ Real.cos s < -(7 / 25)) →
      (L 0 s) 0 = Real.cos s)
    (hwin : ∀ s, 0 < Real.sin s → -(13 / 20) < Real.cos s → Real.cos s < -(7 / 25) →
      -(7 / 10) ≤ (L 0 s) 0 ∧ (L 0 s) 0 ≤ -(1 / 4))
    (htop : ∀ s, 0 < Real.sin s → -(1 / 4) ≤ Real.cos s → tilt P (L 0 (-s)) < tilt P (L 0 s))
    (hbot : ∀ s, 0 < Real.sin s → Real.cos s ≤ -(7 / 10) → tilt Q (L 0 (-s)) < tilt Q (L 0 s))
    (hP : 0 < deriv (fun s => tilt P (L 0 s)) 0)
    (hQ : deriv (fun s => tilt Q (L 0 s)) Real.pi < 0) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L.IsotopicB k ∧ (∀ s, (k 0 s) 0 = (L 0 s) 0) ∧
      ∀ s, ¬(Real.cos s < 0 ∧ 3 / 5 < Real.sin s ∧ Real.sin s < 99 / 100) →
        k 0 s = unknotCurve s := by
  have hlo : ∀ s, Real.sin s ≤ 0 → (L 0 s) 0 = Real.cos s := fun s hs =>
    hcos s fun hw => absurd hw.1 (not_lt.2 hs)
  obtain ⟨L₁, hiso, hx, hround, C, hC, hCP, hCQ⟩ := exists_round_lower L P Q hlo
  have hup : ∀ s, 0 < Real.sin s → (Real.cos s ≤ -(7 / 10) ∨ -(1 / 4) ≤ Real.cos s) →
      (L 0 s) 0 = Real.cos s ∧ (L 0 (-s)) 0 = Real.cos s := by
    intro s hs hcase
    refine ⟨hcos s fun hw => ?_, ?_⟩
    · rcases hcase with h | h
      · linarith [hw.2.1]
      · linarith [hw.2.2]
    · rw [hlo (-s) (by rw [Real.sin_neg]; linarith), Real.cos_neg]
  obtain ⟨k, hk, hkx, hkstd⟩ := exists_round_of_separated L₁
    (fun s hs => (hx s).trans (hcos s hs))
    (fun s h1 h2 h3 => (hx s).symm ▸ hwin s h1 h2 h3) hround
    (fun s hs hcase => by
      obtain ⟨h1, h2⟩ := hup s hs (hcase.imp le_of_lt le_of_lt)
      rcases hcase with h | h
      · rw [hCQ s (by linarith), hCQ (-s) (by linarith), h1, h2]
        linarith [hbot s hs h.le]
      · rw [hCP s (by linarith), hCP (-s) (by linarith), h1, h2]
        linarith [htop s hs h.le])
    (by
      have hev : (fun s => (L₁ 0 s) 1) =ᶠ[𝓝 0] fun s => tilt P (L 0 s) := by
        filter_upwards [(isOpen_lt continuous_const Real.continuous_cos).mem_nhds
          (show (49 : ℝ) / 50 < Real.cos 0 by rw [Real.cos_zero]; norm_num)] with s hs
        have hxs : (L 0 s) 0 = Real.cos s := hcos s fun hw => by linarith [hw.2.2]
        rw [hCP s (by linarith), hC _ (by rw [hxs]; exact le_trans hs.le (le_abs_self _))]
        ring
      rwa [hev.deriv_eq])
    (by
      have hev : (fun s => (L₁ 0 s) 1) =ᶠ[𝓝 Real.pi] fun s => tilt Q (L 0 s) := by
        filter_upwards [(isOpen_lt Real.continuous_cos continuous_const).mem_nhds
          (show Real.cos Real.pi < -(49 / 50) by rw [Real.cos_pi]; norm_num)] with s hs
        have hxs : (L 0 s) 0 = Real.cos s := hcos s fun hw => by linarith [hw.2.1]
        rw [hCQ s (by linarith),
          hC _ (by rw [hxs]; exact le_trans (by linarith) (neg_le_abs _))]
        ring
      rwa [hev.deriv_eq])
  exact ⟨k, hiso.trans hk, fun s => (hkx s).trans (hx s), hkstd⟩

end BridgePosition

end Knot
