/-
The solid tori given by a decaying isotopy in the chart at the ends.
-/
import Canon.Geometry.Conifold.SolidTorus
import Canon.Lemmas.Analysis.FlowDecay
import Canon.Lemmas.Geometry.Conifold.Basic
import Canon.Lemmas.Geometry.Conifold.Chart
import Canon.Lemmas.Geometry.Conifold.EndCoordinates

/-!
# Solid tori at the end of the resolved conifold

An isotopy `Φ` of the chart at the ends that differs from the identity by a multiple of
`e^{-ε s}` carries the displaced conormal moved out by a large time `τ` to proper solid tori in
the resolved conifold, which after moving back by the radial flow are close to where they were.

## Main definitions

* `ConifoldTransition.endMap`: the chart followed by the conifold transition.
* `ConifoldTransition.endTorus`: the solid tori.

## Main results

* `ConifoldTransition.IsKnotFrame.isProperSolidTorus_endTorus`: they are proper solid tori.
* `ConifoldTransition.IsKnotFrame.exists_endTorus_close`: they are close to the first one.
-/

open scoped ContDiff
open Real Set

noncomputable section

namespace ConifoldTransition

/-- The chart at the ends followed by the conifold transition. -/
def endMap (γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)) (x : ℝ × ℂ × ℝ × ℂ) :
    (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  conifoldMap (chartMap γ T e₁ e₂ x)

/-- The displaced conormal moved out by the time `τ`, moved by the map `φ` of the chart and
carried to the resolved conifold. -/
def endTorus (γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4))
    (φ : ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ) (τ : ℝ) (x : ℝ × ℂ) :
    (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) :=
  endMap γ T e₁ e₂ (φ (endPoint τ x))

variable {γ T e₁ e₂ : ℝ → EuclideanSpace ℝ (Fin 4)}

/-- Moving by the radial flow is translating `s`. -/
theorem conifoldFlow_endMap (σ : ℝ) (x : ℝ × ℂ × ℝ × ℂ) :
    conifoldFlow σ (endMap γ T e₁ e₂ x) = endMap γ T e₁ e₂ (x + (0, 0, σ, 0)) := by
  rw [endMap, endMap, chartMap_add_radial, conifoldMap_liouvilleFlow]

/-- A map commuting with a translation commutes with its integer multiples. -/
theorem apply_add_zsmul {X : Type*} [AddCommGroup X] {φ : X → X} {e : X}
    (h : ∀ x, φ (x + e) = φ x + e) (k : ℤ) (x : X) : φ (x + k • e) = φ x + k • e := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih => rw [add_smul, one_smul, ← add_assoc, h, ih, ← add_assoc]
  | pred n ih =>
    have h' := h (x + ((-n - 1 : ℤ)) • e)
    rw [add_assoc, ← add_one_zsmul, sub_add_cancel, ih] at h'
    rw [eq_sub_of_add_eq h'.symm, sub_smul, one_smul, add_sub_assoc]

namespace IsKnotFrame

variable (hF : IsKnotFrame γ T e₁ e₂)
include hF

theorem endMap_mem (x : ℝ × ℂ × ℝ × ℂ) :
    endMap γ T e₁ e₂ x ∈ resolvedConifold \ zeroSection :=
  conifoldMap_mem (hF.chartMap_mem x).1 (hF.chartMap_snd_ne_zero x)

/-- The end map is smooth everywhere. -/
theorem contDiff_endMap : ContDiff ℝ ∞ (endMap γ T e₁ e₂) :=
  contDiff_iff_contDiffAt.2 fun x =>
    (contDiffAt_conifoldMap (hF.chartMap_mem x).1 (hF.chartMap_snd_ne_zero x)).comp x
      hF.contDiff_chartMap.contDiffAt

theorem endMap_periodic (x : ℝ × ℂ × ℝ × ℂ) :
    endMap γ T e₁ e₂ (x + (2 * π, 0, 0, 0)) = endMap γ T e₁ e₂ x := by
  rw [endMap, endMap, hF.chartMap_periodic]

/-- The derivative of the chart is tangent to the cotangent bundle. -/
theorem fderiv_chartMap_mem (x a : ℝ × ℂ × ℝ × ℂ) :
    fderiv ℝ (chartMap γ T e₁ e₂) x a ∈ cotangentSphereTangent (chartMap γ T e₁ e₂ x) :=
  fderiv_mem_cotangentSphereTangent (hF.contDiff_chartMap.differentiable (by simp) x)
    (Filter.Eventually.of_forall fun y => (hF.chartMap_mem y).1) a

theorem fderiv_endMap (x : ℝ × ℂ × ℝ × ℂ) :
    fderiv ℝ (endMap γ T e₁ e₂) x = (fderiv ℝ conifoldMap (chartMap γ T e₁ e₂ x)).comp
      (fderiv ℝ (chartMap γ T e₁ e₂) x) :=
  fderiv_comp x ((contDiffAt_conifoldMap (hF.chartMap_mem x).1
    (hF.chartMap_snd_ne_zero x)).differentiableAt (by simp))
    (hF.contDiff_chartMap.differentiable (by simp) x)

/-- Where the chart is an immersion so is the end map. -/
theorem injective_fderiv_endMap {x : ℝ × ℂ × ℝ × ℂ}
    (h : Function.Injective (fderiv ℝ (chartMap γ T e₁ e₂) x)) :
    Function.Injective (fderiv ℝ (endMap γ T e₁ e₂) x) := by
  rw [hF.fderiv_endMap]
  exact fun a b hab => h (injOn_fderiv_conifoldMap (hF.chartMap_mem x).1
    (hF.chartMap_snd_ne_zero x) (hF.fderiv_chartMap_mem x a) (hF.fderiv_chartMap_mem x b) hab)

/-- Equal values come from equal points of the cotangent bundle. -/
theorem chartMap_eq_of_endMap_eq {x y : ℝ × ℂ × ℝ × ℂ}
    (h : endMap γ T e₁ e₂ x = endMap γ T e₁ e₂ y) :
    chartMap γ T e₁ e₂ x = chartMap γ T e₁ e₂ y :=
  injOn_conifoldMap ⟨(hF.chartMap_mem x).1, hF.chartMap_snd_ne_zero x⟩
    ⟨(hF.chartMap_mem y).1, hF.chartMap_snd_ne_zero y⟩ h

omit hF in
/-- On each periodic tube all derivatives of a smooth periodic map are bounded. -/
theorem derivBoundOn_periodicTube {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℝ × ℂ × ℝ × ℂ → W} (hf : ContDiff ℝ ∞ f)
    (hper : ∀ x, f (x + (2 * π, 0, 0, 0)) = f x) (R : ℝ) (N : ℕ) :
    DerivBoundOn N (fun _ => 1) f (univ ×ˢ Metric.closedBall 0 R) := by
  refine DerivBoundOn.of_invariant isOpen_univ hf.contDiffOn
    (isCompact_Icc.prod (isCompact_closedBall 0 R))
    (subset_univ (Icc 0 (2 * π) ×ˢ Metric.closedBall 0 R)) fun x hx => ?_
  refine ⟨(toIcoDiv two_pi_pos 0 x.1 * (2 * π), 0), ⟨?_, ?_⟩, fun y => ?_⟩
  · have h := toIcoMod_mem_Ico two_pi_pos 0 x.1
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, zero_add] at h
    exact Ico_subset_Icc_self h
  · simpa using hx.2
  · have h := (Function.Periodic.zsmul
      (f := fun p => f p) (c := ((2 * π, 0, 0, 0) : ℝ × ℂ × ℝ × ℂ))
      hper (toIcoDiv two_pi_pos 0 x.1)) y
    rw [show ((toIcoDiv two_pi_pos 0 x.1 : ℝ) * (2 * π), (0 : ℂ × ℝ × ℂ)) =
      toIcoDiv two_pi_pos 0 x.1 • ((2 * π, 0, 0, 0) : ℝ × ℂ × ℝ × ℂ) by
        simp [← Prod.mk_zero_zero, Prod.smul_mk]]
    exact h

/-- On each periodic tube all derivatives of the end map are bounded. -/
theorem derivBoundOn_endMap (R : ℝ) (N : ℕ) :
    DerivBoundOn N (fun _ => 1) (endMap γ T e₁ e₂) (univ ×ˢ Metric.closedBall 0 R) :=
  derivBoundOn_periodicTube hF.contDiff_endMap hF.endMap_periodic R N

/-- On each periodic tube the end map is Lipschitz. -/
theorem exists_endMap_lipschitz (R : ℝ) :
    ∃ L, 0 ≤ L ∧ ∀ x ∈ univ ×ˢ Metric.closedBall 0 R, ∀ y ∈ univ ×ˢ Metric.closedBall 0 R,
      ‖endMap γ T e₁ e₂ y - endMap γ T e₁ e₂ x‖ ≤ L * ‖y - x‖ := by
  obtain ⟨L, hL0, hL⟩ := (hF.derivBoundOn_endMap R 1).exists_le fun _ _ => zero_le_one
  refine ⟨L, hL0, fun x hx y hy => (convex_univ.prod (convex_closedBall 0 R)
    ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => hF.contDiff_endMap.differentiable (by simp) z) (fun z hz => ?_) hx hy⟩
  have := hL 1 le_rfl z hz
  rwa [norm_iteratedFDeriv_one, mul_one] at this

variable {ℓ : (ℝ × ℂ × ℝ × ℂ) →L[ℝ] ℝ} {ε r C τ : ℝ} {φ : ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ}

omit hF in
/-- The displacement at the end points. -/
theorem norm_apply_endPoint_sub_le (hℓ : ∀ x, ℓ x = x.2.2.1) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hφC : ∀ x, ‖φ x - x‖ ≤ C * FlowDecay.weight ε ℓ x) (x : ℝ × ℂ) :
    ‖φ (endPoint τ x) - endPoint τ x‖ ≤ C * exp (-ε * τ) := by
  refine (hφC _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC)
  rw [hℓ]
  have h := mul_le_mul_of_nonneg_left
    ((endPoint_bounds τ x).1.trans (le_max_left _ (0 : ℝ))) hε
  linarith

omit hF in
/-- The four coordinates are bounded by the norm. -/
theorem coordinate_norm_le (d : ℝ × ℂ × ℝ × ℂ) : ‖d.2.1‖ ≤ ‖d‖ ∧ |d.2.2.1| ≤ ‖d‖ := by
  have h1 := norm_snd_le d
  exact ⟨(norm_fst_le d.2).trans h1,
    ((norm_fst_le d.2.2).trans (norm_snd_le d.2)).trans h1⟩

/-- The end tori are proper solid tori. -/
theorem isProperSolidTorus_endTorus (hℓ : ∀ x, ℓ x = x.2.2.1) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (himm : ∀ x : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ < r →
      Function.Injective (fderiv ℝ (chartMap γ T e₁ e₂) x))
    (hinj : ∀ x x' : ℝ × ℂ × ℝ × ℂ, ‖x.2.1‖ < r → ‖x'.2.1‖ < r →
      chartMap γ T e₁ e₂ x = chartMap γ T e₁ e₂ x' →
        x.2 = x'.2 ∧ ∃ k : ℤ, x.1 - x'.1 = k * (2 * π))
    (hφ : ContDiff ℝ ∞ φ) (hφe : ∀ x, φ (x + (2 * π, 0, 0, 0)) = φ x + (2 * π, 0, 0, 0))
    (hφi : Function.Injective φ) (hφd : ∀ x, Function.Injective (fderiv ℝ φ x))
    (hφC : ∀ x, ‖φ x - x‖ ≤ C * FlowDecay.weight ε ℓ x) (hτ : 0 ≤ τ)
    (hsmall : C * exp (-ε * τ) < r) :
    IsProperSolidTorus (endTorus γ T e₁ e₂ φ τ) := by
  have hd := fun x => norm_apply_endPoint_sub_le (τ := τ) hℓ hε hC hφC x
  have hy : ∀ x, ‖(φ (endPoint τ x)).2.1‖ < r := fun x => by
    refine lt_of_le_of_lt ?_ hsmall
    refine le_trans ?_ ((coordinate_norm_le _).1.trans (hd x))
    simp [endPoint]
  refine ⟨hF.contDiff_endMap.comp (hφ.comp (contDiff_endPoint τ)), fun t v => ?_, fun x => ?_,
    fun x x' h => ?_, fun ρ => ?_⟩
  · rw [endTorus, endTorus, endPoint_periodic, hφe, hF.endMap_periodic]
  · have hE : endTorus γ T e₁ e₂ φ τ = endMap γ T e₁ e₂ ∘ (φ ∘ endPoint τ) := rfl
    rw [hE, fderiv_comp x (hF.contDiff_endMap.differentiable (by simp) _)
      ((hφ.comp (contDiff_endPoint τ)).differentiable (by simp) x),
      fderiv_comp x (hφ.differentiable (by simp) _)
        ((contDiff_endPoint τ).differentiable (by simp) x)]
    exact (hF.injective_fderiv_endMap (himm _ (hy x))).comp
      ((hφd _).comp (injective_fderiv_endPoint τ x))
  · obtain ⟨h2, k, hk⟩ := hinj _ _ (hy x) (hy x') (hF.chartMap_eq_of_endMap_eq h)
    have heq : φ (endPoint τ x) = φ (endPoint τ x') + k • ((2 * π, 0, 0, 0) : ℝ × ℂ × ℝ × ℂ) :=
      Prod.ext (by simp; linarith) (by simp [h2, Prod.smul_mk])
    rw [← apply_add_zsmul hφe] at heq
    have h3 := hφi heq
    have hθ : x.1 = x'.1 + k * (2 * π) := by
      simpa [endPoint] using congrArg (fun p : ℝ × ℂ × ℝ × ℂ => p.1) h3
    refine ⟨?_, k, by linarith⟩
    rw [← endPoint_left_inverse τ x, h3, ← endPoint_left_inverse τ x']
    simp [Prod.smul_mk]
  · refine ((Metric.isBounded_Icc (0 : ℝ) (2 * π)).prod (Metric.isBounded_closedBall (x := (0 : ℂ))
      (r := |ρ| ^ 2 * exp C))).subset ?_
    rintro x ⟨hx, hn⟩
    refine ⟨hx, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    set y := φ (endPoint τ x) with hy'
    have hsum : 4 * exp y.2.2.1 ≤ 4 * |ρ| ^ 2 := by
      have h := sum_normSq_conifoldMap (hF.chartMap_mem y).1 (hF.chartMap_snd_ne_zero y)
      rw [(hF.chartMap_mem y).2] at h
      rw [← h]
      have hb : ∀ i j, Complex.normSq ((conifoldMap (chartMap γ T e₁ e₂ y)).2 i j) ≤ |ρ| ^ 2 :=
        fun i j => by
          rw [← Complex.sq_norm]
          refine pow_le_pow_left₀ (norm_nonneg _) (le_trans ?_ (hn.trans (le_abs_self ρ))) 2
          exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm _ i)).trans (norm_snd_le _)
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      linarith [hb 0 0, hb 0 1, hb 1 0, hb 1 1]
    have hs : (endPoint τ x).2.2.1 - C ≤ y.2.2.1 := by
      have h1 : |(y - endPoint τ x).2.2.1| ≤ C := ((coordinate_norm_le _).2.trans (hd x)).trans
        (mul_le_of_le_one_right hC (exp_le_one_iff.2 (by nlinarith)))
      simp only [Prod.snd_sub, Prod.fst_sub] at h1
      linarith [(abs_le.1 h1).1]
    have hv : ‖x.2‖ ≤ exp (endPoint τ x).2.2.1 := by
      have hpos : (0 : ℝ) < 1 + ‖x.2‖ ^ 2 := by positivity
      calc ‖x.2‖ ≤ √(1 + ‖x.2‖ ^ 2) := le_sqrt_of_sq_le (by linarith)
        _ = exp (log (1 + ‖x.2‖ ^ 2) / 2) := by
          rw [sqrt_eq_rpow, rpow_def_of_pos hpos]; ring_nf
        _ ≤ _ := exp_le_exp.2 (le_add_of_nonneg_left hτ)
    refine hv.trans ((exp_le_exp.2 (show (endPoint τ x).2.2.1 ≤ y.2.2.1 + C by linarith)).trans ?_)
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos C).le

/-- After moving back by the radial flow the end tori are close to the undisplaced one. -/
theorem exists_endTorus_close (hℓ : ∀ x, ℓ x = x.2.2.1) (hε : 0 ≤ ε) (hC : 0 ≤ C) :
    ∃ L, 0 ≤ L ∧ ∀ φ : ℝ × ℂ × ℝ × ℂ → ℝ × ℂ × ℝ × ℂ,
      (∀ x, ‖φ x - x‖ ≤ C * FlowDecay.weight ε ℓ x) → ∀ τ, 0 ≤ τ → ∀ x,
        ‖conifoldFlow (-(endPoint τ x).2.2.1) (endTorus γ T e₁ e₂ φ τ x) -
          conifoldFlow (-(endPoint τ x).2.2.1) (endTorus γ T e₁ e₂ id τ x)‖ ≤
            L * exp (-ε * τ) := by
  obtain ⟨L, hL0, hL⟩ := hF.exists_endMap_lipschitz (C + 1)
  refine ⟨L * C, mul_nonneg hL0 hC, fun φ hφC τ hτ x => ?_⟩
  have hd := norm_apply_endPoint_sub_le (τ := τ) hℓ hε hC hφC x
  set m := endPoint τ x
  have hm : ‖(m + (0, 0, -m.2.2.1, 0)).2‖ ≤ 1 := by
    have h1 : ‖m.2.2.2‖ ≤ 1 := (endPoint_bounds τ x).2.le
    have h2 : (m + (0, 0, -m.2.2.1, 0)).2 = (0, 0, m.2.2.2) := by simp [m, endPoint]
    rw [h2]
    simpa [Prod.norm_def] using h1
  rw [endTorus, endTorus, id_eq, conifoldFlow_endMap, conifoldFlow_endMap]
  refine (hL _ ⟨mem_univ _, by simpa using hm.trans (by linarith)⟩ _ ⟨mem_univ _, ?_⟩).trans ?_
  · rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : (φ m + (0, 0, -m.2.2.1, 0)).2 = (m + (0, 0, -m.2.2.1, 0)).2 + (φ m - m).2 := by
      simp only [Prod.snd_add, Prod.snd_sub]; abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h2 : ‖(φ m - m).2‖ ≤ C := ((norm_snd_le _).trans hd).trans
      (mul_le_of_le_one_right hC (exp_le_one_iff.2 (by nlinarith)))
    linarith
  · rw [add_sub_add_right_eq_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left hd hL0

end IsKnotFrame

end ConifoldTransition
