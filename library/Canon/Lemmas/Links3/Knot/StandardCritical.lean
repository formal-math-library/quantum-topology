/-
The critical points of the time on the cap, the cup and the saddle, with their indices.
-/
import Canon.Lemmas.Knot.Cobordism.HeightHessian
import Canon.Lemmas.Links3.Knot.TimeHessian

/-!
# The critical points of the cap, the cup and the saddle

On each of these three surfaces of the hyperplane `x₂ = 0` the time has one critical point, the
origin of `ℝ³` at the time `1 / 2`.  It is non-degenerate, of index `0` on the cap, `2` on the cup
and `1` on the saddle.

## Main results

* `Knot.IsPositiveChart.morseIndex_of_hessian`: the index at a critical point where the second
  derivative of the time is a combination of the squares of `dx₀` and `dx₁`.
* `Knot.cap_critical_iff`, `Knot.cup_critical_iff`, `Knot.saddle_critical_iff`: the critical
  points of the time on the three surfaces, in any parametrization.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Knot

variable {S : Set (EuclideanSpace ℝ (Fin 3) × ℝ)}
  {co : EuclideanSpace ℝ (Fin 3) × ℝ →
    ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ)}
  {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} {q : ℝ × ℝ}

/-- A critical point of the time on a surface of the hyperplane `x₂ = 0` at which the second
derivative is `u dx₀² + w dx₁²`, with `u` and `w` different from zero, is non-degenerate, and its
index is the number of negative coefficients. -/
theorem IsPositiveChart.morseIndex_of_hessian (h : IsPositiveChart S co V φ) (hq : q ∈ V)
    (hS : ∀ x ∈ S, x.1 2 = 0) (hcrit : fderiv ℝ (fun r => (φ r).2) q = 0) {u w : ℝ} (hu : u ≠ 0)
    (hw : w ≠ 0) (hH : ∀ v v', fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v' =
      u * (fderiv ℝ (fun r => (φ r).1 0) q v * fderiv ℝ (fun r => (φ r).1 0) q v') +
        w * (fderiv ℝ (fun r => (φ r).1 1) q v * fderiv ℝ (fun r => (φ r).1 1) q v')) :
    Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℝ × ℝ) (fun r => (φ r).2) q ∧
      Manifold.morseIndexB 𝓘(ℝ, ℝ × ℝ) (fun r => (φ r).2) q =
        (if u < 0 then 1 else 0) + (if w < 0 then 1 else 0) := by
  set A : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
    (fderiv ℝ (fun r => (φ r).1 0) q : ℝ × ℝ →ₗ[ℝ] ℝ).prod
      (fderiv ℝ (fun r => (φ r).1 1) q : ℝ × ℝ →ₗ[ℝ] ℝ) with hA
  have hsurj : Function.Surjective A := fun y => h.exists_apply_coords hq hS hcrit y
  have hinj : Function.Injective A := LinearMap.injective_iff_surjective.2 hsurj
  refine ⟨Manifold.isNondegenerateCriticalPoint_iff_fderiv.2
    ⟨⟨(h.contDiffAt_time hq).differentiableAt (by simp), hcrit⟩, fun x hx => ?_⟩, ?_⟩
  · have hx' : A x ≠ 0 := fun h0 => hx (hinj (by rw [h0, map_zero]))
    have hx'' : fderiv ℝ (fun r => (φ r).1 0) q x ≠ 0 ∨ fderiv ℝ (fun r => (φ r).1 1) q x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hx' (Prod.ext hcon.1 hcon.2)
    rcases hx'' with h0 | h1
    · obtain ⟨v, hv⟩ := h.exists_apply_coords hq hS hcrit (1, 0)
      simp only [Prod.mk.injEq] at hv
      refine ⟨v, ?_⟩
      rw [hH, hv.1, hv.2]
      simp [hu, h0]
    · obtain ⟨v, hv⟩ := h.exists_apply_coords hq hS hcrit (0, 1)
      simp only [Prod.mk.injEq] at hv
      refine ⟨v, ?_⟩
      rw [hH, hv.1, hv.2]
      simp [hw, h1]
  · have hQ : QuadraticMap.Equivalent (LinearMap.BilinMap.toQuadraticMap
        (fderiv ℝ (fderiv ℝ fun r => (φ r).2) q).toLinearMap₁₂)
        (QuadraticMap.weightedSumSquares ℝ ![u, w]) := by
      refine ⟨⟨(LinearEquiv.ofBijective A ⟨hinj, hsurj⟩).trans (LinearEquiv.finTwoArrow ℝ ℝ).symm,
        fun p => ?_⟩⟩
      have h1 : fderiv ℝ (fderiv ℝ fun r => (φ r).2) q p p = _ := hH p p
      simp [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, h1, hA]
    rw [Manifold.morseIndex_eq_sigNeg_fderiv, QuadraticForm.sigNeg_of_equiv_weightedSumSquares hQ]
    by_cases ha : u < 0 <;> by_cases hb : w < 0
    · have : {i : Fin 2 | ![u, w] i < 0} = univ := by
        ext i; fin_cases i <;> simp [ha, hb]
      rw [this]; simp [ha, hb]
    · have : {i : Fin 2 | ![u, w] i < 0} = {0} := by
        ext i; fin_cases i <;> simp [ha, hb]
      rw [this]; simp [ha, hb]
    · have : {i : Fin 2 | ![u, w] i < 0} = {1} := by
        ext i; fin_cases i <;> simp [ha, hb]
      rw [this]; simp [ha, hb]
    · have : {i : Fin 2 | ![u, w] i < 0} = ∅ := by
        ext i; fin_cases i <;> simp [ha, hb]
      rw [this]; simp [ha, hb]

/-- The time on the cap is critical exactly at the origin of `ℝ³` at the time `1 / 2`. -/
theorem cap_critical_iff (h : IsPositiveChart capCarrier co V φ) (hq : q ∈ V) :
    fderiv ℝ (fun r => (φ r).2) q = 0 ↔ φ q = (0, 1 / 2) := by
  have hC : ∀ x ∈ capCarrier, x.1 2 = 0 ∧ x.1 0 ^ 2 + x.1 1 ^ 2 = capProfile x.2 := fun x hx => hx
  constructor
  · intro hcrit
    obtain ⟨h0, h1⟩ := h.coords_eq_zero_of_circles hq
      (contDiff_capProfile.differentiable (by simp)) hC hcrit
    have hρ : capProfile (φ q).2 = 0 := by
      rw [← (hC _ (h.mapsTo hq)).2, h0, h1]
      norm_num
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact (hC _ (h.mapsTo hq)).1
    · rcases lt_trichotomy (φ q).2 (1 / 2) with h' | h' | h'
      · exact absurd hρ (capProfile_neg h').ne
      · exact h'
      · exact absurd hρ (capProfile_pos h').ne'
  · intro hp
    refine IsLocalMin.fderiv_eq_zero ?_
    filter_upwards [h.isOpen.mem_nhds hq] with r hr
    rw [hp]
    by_contra hcon
    have h1 := capProfile_neg (not_le.1 hcon)
    have h2 := (hC _ (h.mapsTo hr)).2
    nlinarith [sq_nonneg ((φ r).1 0), sq_nonneg ((φ r).1 1)]

/-- The time on the cup is critical exactly at the origin of `ℝ³` at the time `1 / 2`. -/
theorem cup_critical_iff (h : IsPositiveChart cupCobordism.carrier co V φ) (hq : q ∈ V) :
    fderiv ℝ (fun r => (φ r).2) q = 0 ↔ φ q = (0, 1 / 2) := by
  have hC : ∀ x ∈ cupCobordism.carrier,
      x.1 2 = 0 ∧ x.1 0 ^ 2 + x.1 1 ^ 2 = capProfile (1 - x.2) :=
    fun x hx => (mem_image_capFlip_iff x.1 x.2).1 hx
  constructor
  · intro hcrit
    obtain ⟨h0, h1⟩ := h.coords_eq_zero_of_circles hq
      ((contDiff_capProfile.differentiable (by simp)).comp (differentiable_id.const_sub 1)) hC
      hcrit
    have hρ : capProfile (1 - (φ q).2) = 0 := by
      rw [← (hC _ (h.mapsTo hq)).2, h0, h1]
      norm_num
    refine Prod.ext ?_ ?_
    · ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact (hC _ (h.mapsTo hq)).1
    · show (φ q).2 = 1 / 2
      rcases lt_trichotomy (1 - (φ q).2) (1 / 2) with h' | h' | h'
      · exact absurd hρ (capProfile_neg h').ne
      · linarith
      · exact absurd hρ (capProfile_pos h').ne'
  · intro hp
    refine IsLocalMax.fderiv_eq_zero ?_
    filter_upwards [h.isOpen.mem_nhds hq] with r hr
    rw [hp]
    by_contra hcon
    have h1 := capProfile_neg (show 1 - (φ r).2 < 1 / 2 by
      have := not_le.1 hcon
      simp only at this
      linarith)
    have h2 := (hC _ (h.mapsTo hr)).2
    nlinarith [sq_nonneg ((φ r).1 0), sq_nonneg ((φ r).1 1)]

/-- The time on the saddle is critical exactly at the origin of `ℝ³` at the time `1 / 2`. -/
theorem saddle_critical_iff (h : IsPositiveChart saddleCarrier co V φ) (hq : q ∈ V) :
    fderiv ℝ (fun r => (φ r).2) q = 0 ↔ φ q = (0, 1 / 2) := by
  obtain ⟨hc, ht⟩ := h.contDiffAt_coords hq
  have ha := ((hc 0).differentiableAt (by simp)).hasFDerivAt
  have hb := ((hc 1).differentiableAt (by simp)).hasFDerivAt
  have hev0 : (fun r => (φ r).1 0 ^ 2) =ᶠ[𝓝 q] fun r => saddleProfile ((φ r).1 1) (φ r).2 := by
    filter_upwards [h.isOpen.mem_nhds hq] with r hr
    exact (h.mapsTo hr).2
  have hR : HasFDerivAt (fun r => saddleProfile ((φ r).1 1) (φ r).2)
      ((fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) ((φ q).1 1, (φ q).2)).comp
        ((fderiv ℝ (fun r => (φ r).1 1) q).prod (fderiv ℝ (fun r => (φ r).2) q))) q :=
    (contDiff_saddleProfile.differentiable (by simp) _).hasFDerivAt.comp
      (f := fun r => ((φ r).1 1, (φ r).2)) q
      (hb.prodMk (ht.differentiableAt (by simp)).hasFDerivAt)
  have hD := (ha.pow 2).unique (hR.congr_of_eventuallyEq hev0)
  have hlin : ∀ x y, fderiv ℝ (fun x : ℝ × ℝ => saddleProfile x.1 x.2) ((φ q).1 1, (φ q).2) (x, y) =
      x * saddleProfileQ ((φ q).1 1) (φ q).2 + y * saddleProfileT ((φ q).1 1) (φ q).2 := by
    intro x y
    have hv : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [hv, map_add, map_smul, map_smul, saddleProfileQ_eq_fderiv, saddleProfileT_eq_fderiv]
    rfl
  have key : ∀ x, 2 * (φ q).1 0 * fderiv ℝ (fun r => (φ r).1 0) q x =
      fderiv ℝ (fun r => (φ r).1 1) q x * saddleProfileQ ((φ q).1 1) (φ q).2 +
        fderiv ℝ (fun r => (φ r).2) q x * saddleProfileT ((φ q).1 1) (φ q).2 := by
    intro x
    have := DFunLike.congr_fun hD x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hlin] at this
    rw [← this]
    simp [mul_assoc]
  constructor
  · intro hcrit
    obtain ⟨x, hx⟩ := h.exists_apply_coords hq (fun x hx => hx.1) hcrit (1, 0)
    obtain ⟨y, hy⟩ := h.exists_apply_coords hq (fun x hx => hx.1) hcrit (0, 1)
    simp only [Prod.mk.injEq] at hx hy
    have h0 : (φ q).1 0 = 0 := by simpa [hx.1, hx.2, hcrit] using key x
    have h1 : saddleProfileQ ((φ q).1 1) (φ q).2 = 0 := by
      simpa [hy.1, hy.2, hcrit] using (key y).symm
    have hγ : saddleProfile ((φ q).1 1) (φ q).2 = 0 := by
      rw [← (h.mapsTo hq).2, h0]
      norm_num
    obtain ⟨h2, h3⟩ := saddleProfile_regular hγ h1
    refine Prod.ext ?_ h3
    ext i
    fin_cases i
    · exact h0
    · exact h2
    · exact (h.mapsTo hq).1
  · intro hp
    have hT : saddleProfileT 0 (1 / 2) < 0 := by
      rw [saddleProfileT, (hasDerivAt_saddleProfile_snd 0 (by norm_num) (by norm_num)).deriv,
        saddleBump_of_sq_le (by norm_num)]
      norm_num
    have hQ : saddleProfileQ 0 (1 / 2) = 0 := by
      rw [saddleProfileQ, (hasDerivAt_saddleProfile_fst (by norm_num) _).deriv]
      norm_num
    refine ContinuousLinearMap.ext fun x => ?_
    have h1 := key x
    simp only [hp, PiLp.zero_apply, mul_zero, zero_mul, hQ, zero_add] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hT.ne

end Knot
