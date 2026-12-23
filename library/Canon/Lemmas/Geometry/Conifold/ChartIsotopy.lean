/-
The isotopy in the chart at the ends of the conormal.
-/
import Canon.Lemmas.Analysis.MoserDecay
import Canon.Lemmas.Analysis.PrimitiveDerivBound
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.Geometry.Conifold.EndCoordinates

/-!
# The isotopy in the chart at the ends of the conormal

In the chart `(θ, y, s, z)` the pullback of a Kähler form asymptotic to the cone form differs from
the pullback of the canonical form by a form with a primitive of lower exponential order.  Moser's
method gives an isotopy which, far out on the core `y = 0, |z| ≤ 1`, carries the first form to the
second and tends exponentially to the identity with all derivatives.

## Main results

* `ConifoldTransition.derivBoundOn_exp_neg_smul`: the factor `exp (-s)` lowers the order by one.
* `ConifoldTransition.exists_chartCutoff`: the cut-off of the chart.
* `ConifoldTransition.exists_chartIsotopy`: the isotopy.
-/

open scoped ContDiff
open Real Set

noncomputable section

namespace ConifoldTransition

/-- The projection to the angle `θ` of the chart. -/
def chartAngle : ℝ × ℂ × ℝ × ℂ →L[ℝ] ℝ × ℂ × ℝ × ℂ :=
  (ContinuousLinearMap.inl ℝ ℝ (ℂ × ℝ × ℂ)).comp (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ × ℂ))

/-- Multiplication by `exp (-s)` lowers an exponential weight by one where `s ≥ 0`. -/
theorem derivBoundOn_exp_neg_smul {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : E →L[ℝ] ℝ) {ε : ℝ} {S : Set E}
    (hS : ∀ x ∈ S, 0 ≤ ℓ x) {N : ℕ} {f : E → F} (hf : ContDiff ℝ ∞ f)
    (h : DerivBoundOn N (fun x => exp ((1 - ε) * ℓ x)) f S) :
    DerivBoundOn N (FlowDecay.weight ε ℓ) (fun x => exp (-ℓ x) • f x) S := by
  have hs : ContDiff ℝ ∞ fun x => exp (-ℓ x) := ℓ.contDiff.neg.exp
  have h1 := DerivBoundOn.bilinear isOpen_univ (subset_univ S)
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F) hs.contDiffOn hf.contDiffOn
    (fun x _ => (exp_pos _).le) (fun x _ => (exp_pos _).le)
    (by simpa using DerivBoundOn.exp_clm (-ℓ) N S) h
  refine h1.mono_weight (fun x _ => mul_nonneg (exp_pos _).le (exp_pos _).le) (K := 1)
    fun x hx => ?_
  rw [one_mul, FlowDecay.weight, max_eq_left (hS x hx), ← exp_add]
  exact exp_le_exp.2 (le_of_eq (by ring))

/-- A cut-off of the chart: `1` for `‖y‖ ≤ r / 4`, `‖z‖ ≤ 3 / 2`, and `0` near the points with
`‖y‖ > r / 2` or `‖z‖ > 2`. -/
theorem exists_chartCutoff {r : ℝ} (hr : 0 < r) :
    ∃ χ : ℝ × ℂ × ℝ × ℂ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x t, χ (x + (t, 0, 0, 0)) = χ x) ∧
      (∀ N, DerivBoundOn N (fun _ => 1) χ univ) ∧
      (∀ x : ℝ × ℂ × ℝ × ℂ, (r / 2 < ‖x.2.1‖ ∨ 2 < ‖x.2.2.2‖) → χ =ᶠ[nhds x] 0) ∧
      ∀ x : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ ≤ r / 4 → ‖x.2.2.2‖ ≤ 3 / 2 → χ x = 1 := by
  let fy : ContDiffBump (0 : ℂ) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  let fz : ContDiffBump (0 : ℂ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let Ly : ℝ × ℂ × ℝ × ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℂ (ℝ × ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ × ℂ))
  let Lz : ℝ × ℂ × ℝ × ℂ →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).comp
    ((ContinuousLinearMap.snd ℝ ℂ (ℝ × ℂ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ × ℂ)))
  have hy : ContDiff ℝ ∞ fun x => fy (Ly x) := fy.contDiff.comp Ly.contDiff
  have hz : ContDiff ℝ ∞ fun x => fz (Lz x) := fz.contDiff.comp Lz.contDiff
  have hb : ∀ (f : ContDiffBump (0 : ℂ)) (L : ℝ × ℂ × ℝ × ℂ →L[ℝ] ℂ) (N : ℕ),
      DerivBoundOn N (fun _ => 1) (fun x => f (L x)) univ := fun f L N =>
    DerivBoundOn.comp (v := fun _ => (1 : ℝ)) isOpen_univ Subset.rfl isOpen_univ Subset.rfl
      f.contDiff.contDiffOn L.contDiff.contDiffOn (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun _ _ => zero_le_one) (K := 1) (fun _ _ => by simp)
      (DerivBoundOn.of_hasCompactSupport f.contDiff f.hasCompactSupport univ)
      (DerivBoundOn.fderiv_clm L univ)
  refine ⟨fun x => fy (Ly x) * fz (Lz x), hy.mul hz, fun x t => by simp [Ly, Lz], fun N => ?_,
    fun x hx => ?_, fun x h1 h2 => ?_⟩
  · exact (DerivBoundOn.bilinear isOpen_univ Subset.rfl (ContinuousLinearMap.mul ℝ ℝ)
      hy.contDiffOn hz.contDiffOn (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
      (hb fy Ly N) (hb fz Lz N)).mono_weight (fun _ _ => by norm_num) (K := 1)
      fun _ _ => by norm_num
  · rcases hx with h | h
    · filter_upwards [(isOpen_lt continuous_const Ly.continuous.norm).mem_nhds
        (show r / 2 < ‖Ly x‖ from h)] with w hw
      simp [fy.zero_of_le_dist (x := Ly w) (by simpa [fy] using hw.le)]
    · filter_upwards [(isOpen_lt continuous_const Lz.continuous.norm).mem_nhds
        (show 2 < ‖Lz x‖ from h)] with w hw
      simp [fz.zero_of_le_dist (x := Lz w) (by simpa [fz] using hw.le)]
  · show fy x.2.1 * fz x.2.2.2 = 1
    rw [fy.one_of_mem_closedBall (by simpa [fy] using h1),
      fz.one_of_mem_closedBall (by simpa [fz] using h2), one_mul]

theorem exists_chartIsotopy {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η)
    (hinf : IsAsymptoticToConeForm η) {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hF : IsKnotFrame γ T e₁ e₂) :
    ∃ (r ε C T₁ : ℝ) (Φ : ℝ → ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ), 0 < r ∧
      r ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 ≤ C ∧
      (∀ x : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ < r → Function.Injective (fderiv ℝ (chartMap γ T e₁ e₂) x)) ∧
      (∀ x x' : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ < r → ‖x'.2.1‖ < r →
        chartMap γ T e₁ e₂ x = chartMap γ T e₁ e₂ x' →
          x.2 = x'.2 ∧ ∃ k : ℤ, x.1 - x'.1 = k * (2 * π)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℂ × ℝ × ℂ => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ u x, Φ u (x + (2 * π, 0, 0, 0)) = Φ u x + (2 * π, 0, 0, 0)) ∧
      (∀ u, Function.Injective (Φ u)) ∧ (∀ u x, Function.Injective (fderiv ℝ (Φ u) x)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, ‖Φ u x - x‖ ≤ C * FlowDecay.weight ε chartRadial x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ N,
        DerivBoundOn N (FlowDecay.weight ε chartRadial) (fun x => Φ u x - x) univ) ∧
      ∀ x : ℝ × ℂ × ℝ × ℂ, x.2.1 = 0 → ‖x.2.2.2‖ ≤ 1 → T₁ ≤ x.2.2.1 → ∀ a b,
        η (conifoldMap (chartMap γ T e₁ e₂ (Φ 1 x)))
          ![fderiv ℝ (fun y => conifoldMap (chartMap γ T e₁ e₂ y)) (Φ 1 x) (fderiv ℝ (Φ 1) x a),
            fderiv ℝ (fun y => conifoldMap (chartMap γ T e₁ e₂ y)) (Φ 1 x)
              (fderiv ℝ (Φ 1) x b)] =
          canonicalForm (chartMap γ T e₁ e₂ x)
            ![fderiv ℝ (chartMap γ T e₁ e₂) x a, fderiv ℝ (chartMap γ T e₁ e₂) x b] := by
  obtain ⟨r, ε, Ω₀, β, hr, hr1, hε, hε', himm, hinj, ⟨hΩs, hΩa, hΩc, hΩe⟩,
    ⟨hβs, hβa, hβc, hβe⟩, hΩeq, hsum, hΩb, hnd, hβb⟩ := exists_chartForms hη hinf hF
  set S : Set (ℝ × ℂ × ℝ × ℂ) := {x | 0 ≤ x.2.2.1 ∧ ‖x.2.1‖ ≤ r / 2 ∧ ‖x.2.2.2‖ ≤ 2}
  have hS0 : ∀ x ∈ S, 0 ≤ chartRadial x := fun x hx => hx.1
  -- the primitive of the discrepancy
  obtain ⟨α, hαs, hdα, hαe, hαb⟩ := exists_primitive_derivBoundOn β hβs hβa hβc chartAngle
    (fun x a b => by
      have h : ∀ a : ℝ × ℂ × ℝ × ℂ,
          chartAngle a = a.1 • ((1 : ℝ), (0 : ℂ), (0 : ℝ), (0 : ℂ)) := fun a => by
        simp [chartAngle, Prod.ext_iff]
      rw [h a, h b]
      simp only [map_smul, smul_eq_mul, FunLike.coe_smul, Pi.smul_apply]
      have h0 := hβa x ((1 : ℝ), (0 : ℂ), (0 : ℝ), (0 : ℂ)) ((1 : ℝ), (0 : ℂ), (0 : ℝ), (0 : ℂ))
      rw [show β x ((1 : ℝ), (0 : ℂ), (0 : ℝ), (0 : ℂ)) ((1 : ℝ), (0 : ℂ), (0 : ℝ), (0 : ℂ)) = 0
        by linarith]
      simp)
    chartRadial (fun x => by simp [chartRadial, chartAngle]) S
    (fun x hx t ht => by
      have hy : (chartAngle x + t • (x - chartAngle x)).2.1 = t • x.2.1 := by simp [chartAngle]
      have hs : (chartAngle x + t • (x - chartAngle x)).2.2.1 = t * x.2.2.1 := by simp [chartAngle]
      have hz : (chartAngle x + t • (x - chartAngle x)).2.2.2 = t • x.2.2.2 := by
        simp [chartAngle]
      refine ⟨?_, ?_, ?_⟩
      · rw [hs]; exact mul_nonneg ht.1 hx.1
      · rw [hy, norm_smul, norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx.2.1
      · rw [hz, norm_smul, norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx.2.2)
    hS0 ⟨2, fun x hx => by
      have h : x - chartAngle x = (0, x.2) := by simp [chartAngle, Prod.ext_iff]
      obtain ⟨h1, h2, h3⟩ := hx
      have h1' : (0 : ℝ) ≤ chartRadial x := h1
      rw [h, Prod.norm_def, Prod.norm_def, Prod.norm_def]
      simp only [norm_zero, max_le_iff]
      refine ⟨by positivity, by nlinarith, ?_, by nlinarith⟩
      rw [norm_of_nonneg h1]
      show x.2.2.1 ≤ 2 * (1 + x.2.2.1)
      linarith⟩
    (a := 1 - ε) (by linarith) hβb
  obtain ⟨χ, hχs, hχe, hχb, hχ0, hχ1⟩ := exists_chartCutoff hr
  obtain ⟨Φ, C, T₁, hΦs, hΦ0, hΦe, hΦi, hΦd, hΦC, hΦb, hΦη⟩ :=
    MoserDecay.exists_isotopy Ω₀ β α chartRadial ((2 * π, 0, 0, 0) : ℝ × ℂ × ℝ × ℂ) χ S
      {x | x.2.1 = 0 ∧ ‖x.2.2.2‖ ≤ 1} hε (δ := r / 4) (by linarith) hΩs hβs hαs hχs hΩa hβa
      hΩc hβc hdα hΩe hβe (hαe _ (by simp [chartAngle, Prod.ext_iff]) hβe) (fun x => hχe x _)
      (by simp [chartRadial]) hΩb hnd
      (fun N => derivBoundOn_exp_neg_smul chartRadial hS0 hβs (hβb N))
      (fun N => derivBoundOn_exp_neg_smul chartRadial hS0 hαs (hαb N)) hχb
      (fun x hx hxS => hχ0 x (by
        have hx' : (0 : ℝ) < x.2.2.1 := hx
        by_contra h
        push Not at h
        exact hxS ⟨hx'.le, h.1, h.2⟩))
      (fun x hx y hy => by
        have h1 : ‖y.2.1 - x.2.1‖ ≤ r / 4 :=
          ((norm_fst_le (y - x).2).trans (norm_snd_le (y - x))).trans hy
        have h2 : ‖y.2.2.2 - x.2.2.2‖ ≤ r / 4 :=
          (((norm_snd_le (y - x).2.2).trans (norm_snd_le (y - x).2)).trans
            (norm_snd_le (y - x))).trans hy
        refine hχ1 y (by simpa [hx.1] using h1) ?_
        linarith [norm_le_norm_add_norm_sub' y.2.2.2 x.2.2.2, hx.2])
  refine ⟨r, ε, max C 0, T₁, Φ, hr, hr1, hε, hε', le_max_right _ _, himm, hinj, hΦs, hΦ0, hΦe, hΦi,
    hΦd, fun u hu x => (hΦC u hu x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (FlowDecay.weight_nonneg _ _ x)), hΦb, fun x hy hz hs a b => ?_⟩
  rw [← hsum, ← hΩeq]
  exact hΦη x ⟨hy, hz⟩ hs a b

end ConifoldTransition
