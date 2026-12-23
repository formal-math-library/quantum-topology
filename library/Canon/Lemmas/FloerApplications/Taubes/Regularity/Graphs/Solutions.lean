/-
The maps near a holomorphic curve as graphs over it.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.Equation

/-!
# Maps near a holomorphic curve are graphs

The small solutions of the equation of a graph exist at all points at which the curve is immersed.
They are smooth functions of the point, and their derivatives are small.

## Main definitions

* `FarFloer.Taubes.IsGraphSolution`: the small solutions at a point.

## Main results

* `FarFloer.Taubes.HasGraphBounds.exists_isGraphSolution`: the solutions exist.
* `FarFloer.Taubes.HasGraphBounds.eq_of_isGraphSolution`: there is only one at each point.
* `FarFloer.Taubes.HasGraphBounds.contMDiffAt_solution`: the solutions are smooth.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {N n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)} {E : TangentBundle (𝓡 3) M → M}
  {G : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ × EuclideanSpace ℝ (Fin N) →
    ℝ × EuclideanSpace ℝ (Fin N)}
  {P : M → ℝ × EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {v : Parametrisation M}
  {e : v.Domain → ℝ × Space} {j : v.Domain → EuclideanSpace ℝ (Fin n)} {Z : Finset v.Domain}
  {B : Set v.Domain} {K ρ δ t c R C : ℝ} {D m : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)}
  {U : v.Domain → ℂ}

variable (ι G α J v e j Z) in
/-- The point `z'` near `z` of the changed curve is the point `z` of `v`, moved along the small
multiple `u` of the section. -/
structure IsGraphSolution (r R c : ℝ) (D m : v.Domain → ℝ × EuclideanSpace ℝ (Fin N))
    (z z' : v.Domain) (u : ℂ) : Prop where
  isClose : IsClose j Z r z z'
  norm_lt : ‖u‖ < R
  apply_eq : ambientCurve ι v z' + D z' + (c, 0) =
    G (ambientCurve ι v z, ambientFrame ι α J v e z u + m z)

variable (hR : IsSmallRadius K ρ R) (h : HasGraphBounds ι E G P α J v e j Z B K ρ δ)
  (hE : IsLocalAddition E) (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
  (hC : 5 * K ^ 4 + K * (3 * K + Real.exp (2 * K * δ)) ≤ C) (ht : 8 * K ^ 6 * C * t < R)
  (hq : IsGraphEquation ι G α J v e δ t c D m U) {z : v.Domain} (hz : z ∈ immersedPart v)
include hR h hι

/-- **Comparison of solutions**, for two translations and the same motion. -/
theorem HasGraphBounds.norm_solution_sub_le (htR : t ≤ R)
    (hq : IsGraphEquation ι G α J v e δ t c D m U) (hz : z ∈ immersedPart v) {b : ℂ → v.Domain}
    {l : ℝ} (hb : IsSurfaceBox j Z K z b) (hl : IsCurveBox ι v K l b) {c' : ℝ} {z₁ z₂ : v.Domain}
    {u₁ u₂ : ℂ}
    (h1 : IsGraphSolution ι G α J v e j Z (R / K) R c D m z z₁ u₁)
    (h2 : IsGraphSolution ι G α J v e j Z (R / K) R c' D m z z₂ u₂) :
    ‖u₁ - u₂‖ ≤ 2 * K ^ 2 * |c - c'| ∧ (c = c' → z₁ = z₂) := by
  have hK := h.isLineAddition.one_le
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hr : K * (R / K) = R := mul_div_cancel₀ R hK0.ne'
  obtain ⟨ξ₁, h3, rfl⟩ := hb.exists_eq (hr.trans_lt (h.radius_lt_one hR)) h1.isClose
  obtain ⟨ξ₂, h4, rfl⟩ := hb.exists_eq (hr.trans_lt (h.radius_lt_one hR)) h2.isClose
  rw [hr] at h3 h4
  have h5 := h.le_norm_difference hR hι hq htR hz hb hl (mem_ball_zero_iff.2 h3)
    (mem_ball_zero_iff.2 h4) (mem_ball_zero_iff.2 h1.norm_lt) (mem_ball_zero_iff.2 h2.norm_lt)
  have h6 : ambientCurve ι v (b ξ₂) + D (b ξ₂) + (c, 0) -
      G (ambientCurve ι v z, ambientFrame ι α J v e z u₂ + m z) = (c - c', 0) := by
    rw [← h2.apply_eq, add_sub_add_left_eq_sub]
    simp
  rw [h1.apply_eq, sub_self, zero_sub, norm_neg, h6, Prod.norm_mk, norm_zero,
    max_eq_left (norm_nonneg _), Real.norm_eq_abs] at h5
  have h7 := mul_nonneg hl.pos.le (norm_nonneg (ξ₁ - ξ₂))
  refine ⟨by linarith, ?_⟩
  rintro rfl
  rw [sub_self, abs_zero, mul_zero] at h5
  have h8 : l * ‖ξ₁ - ξ₂‖ = 0 := le_antisymm (by linarith [norm_nonneg (u₁ - u₂)]) h7
  rw [sub_eq_zero.1 (norm_eq_zero.1 ((mul_eq_zero.1 h8).resolve_left hl.pos.ne'))]

include hE hC ht hq

/-- **Solutions exist**: the map is a graph. -/
theorem HasGraphBounds.exists_isGraphSolution (hz : z ∈ immersedPart v) :
    ∃ z' u, IsGraphSolution ι G α J v e j Z (R / K) R c D m z z' u := by
  have hK := h.isLineAddition.one_le
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨b, l, hb, -, -, ξ, u, h1, h2, h3, -, -⟩ := h.exists_solution hR hE hι hC ht hq hz
  have h4 : K * ‖ξ‖ < R / K := by
    rw [lt_div_iff₀ hK0]
    linarith
  have h5 : ‖ξ‖ < 1 := by
    have h6 := h.radius_lt_one hR
    have h7 : ‖ξ‖ ≤ K ^ 2 * ‖ξ‖ := le_mul_of_one_le_left (norm_nonneg ξ) (one_le_pow₀ hK)
    linarith
  exact ⟨b ξ, u, hb.isClose h5 h4, h2, h3⟩

omit hR hE hC ht in
/-- The moved points are smooth functions. -/
theorem HasGraphBounds.contDiffAt_motion {b : ℂ → v.Domain}
    (hb : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b 0) (hb0 : b 0 ∈ v.interior) {u₁ : ℂ}
    (hu : ‖ambientFrame ι α J v e (b 0) u₁ + m (b 0)‖ < ρ) :
    ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => G (ambientCurve ι v (b q.1),
      ambientFrame ι α J v e (b q.1) q.2 + m (b q.1))) (0, u₁) := by
  have h1 {F : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)}
      (hF : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin N)) ∞ F v.interior) :
      ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => F (b q.1)) (0, u₁) :=
    ContDiffAt.comp (g := fun ξ => F (b ξ)) (0, u₁)
      ((hF.contMDiffAt (h.isOpen.mem_nhds hb0)).comp 0 hb).contDiffAt contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ambientFrame ι α J v e (b q.1) q.2) (0, u₁) := by
    have h3 := (reCLM.contDiff.contDiffAt.comp ((0, u₁) : ℂ × ℂ) contDiffAt_snd).smul
      (h1 (h.contMDiffOn_frame 1))
    have h4 := (imCLM.contDiff.contDiffAt.comp ((0, u₁) : ℂ × ℂ) contDiffAt_snd).smul
      (h1 (h.contMDiffOn_frame I))
    refine (h3.add h4).congr_of_eventuallyEq (.of_forall fun q => ?_)
    exact congrFun (ambientFrame_eq J q.2) (b q.1)
  exact (h.isLineAddition.contDiffAt _ _ hu).comp ((0, u₁) : ℂ × ℂ)
    ((h1 (contMDiffOn_ambientCurve hι h.contMDiffOn)).prodMk (h2.add (h1 hq.contMDiffOn_right)))

omit hE hC ht hq in
/-- There is only one solution. -/
theorem HasGraphBounds.eq_of_isGraphSolution (htR : t ≤ R)
    (hq : IsGraphEquation ι G α J v e δ t c D m U) (hz : z ∈ immersedPart v) {z₁ z₂ : v.Domain}
    {u₁ u₂ : ℂ} (h1 : IsGraphSolution ι G α J v e j Z (R / K) R c D m z z₁ u₁)
    (h2 : IsGraphSolution ι G α J v e j Z (R / K) R c D m z z₂ u₂) : z₁ = z₂ ∧ u₁ = u₂ := by
  obtain ⟨b, l, hb, hl, -⟩ := h.hasBox z hz
  obtain ⟨h3, h4⟩ := h.norm_solution_sub_le hR hι htR hq hz hb hl h1 h2
  rw [sub_self, abs_zero, mul_zero] at h3
  exact ⟨h4 rfl, sub_eq_zero.1 (norm_le_zero_iff.1 h3)⟩

omit hι hE hR ht hq in
theorem HasGraphBounds.one_le_constant : 1 ≤ C := by
  have hK := h.isLineAddition.one_le
  have h1 : 1 ≤ K ^ 4 := one_le_pow₀ hK
  have h2 : 0 ≤ K * (3 * K + Real.exp (2 * K * δ)) := by positivity
  linarith

omit hι hE hR in
theorem HasGraphBounds.le_radius : t ≤ R := by
  have ht0 := (abs_nonneg c).trans hq.abs_le
  have h1 : 1 * 1 * t ≤ K ^ 6 * C * t := by
    gcongr
    exacts [one_le_pow₀ h.isLineAddition.one_le, h.one_le_constant hC]
  linarith

omit hι hE in
theorem HasGraphBounds.norm_motion_lt (hz : z ∈ v.interior) {u : ℂ} (hu : ‖u‖ < R) :
    ‖ambientFrame ι α J v e z u + m z‖ < ρ := by
  have hK := h.isLineAddition.one_le
  have ht0 := (abs_nonneg c).trans hq.abs_le
  have h1 := mul_le_of_le_one_right ht0 (heightWeight_le_one h.nonneg z)
  have h2 := mul_le_mul_of_nonneg_left hu.le (zero_le_one.trans hK)
  have h3 := mul_le_mul_of_nonneg_right (le_self_pow₀ hK two_ne_zero) hR.pos.le
  linarith [h.norm_motion_le hq hz u, h.le_radius hC ht hq, hR.lt,
    le_mul_of_one_le_left hR.pos.le hK, mul_nonneg (zero_le_one.trans hK) hR.pos.le]

/-- The derivatives of the two sides of the equation are nearly equal. -/
theorem HasGraphBounds.norm_fderiv_sub_fderiv_le (hz : z ∈ immersedPart v) {b : ℂ → v.Domain}
    {l : ℝ} (hb : IsSurfaceBox j Z K z b) (hl : IsCurveBox ι v K l b) {ξ₁ u₁ : ℂ}
    (hξ : ‖ξ₁‖ < 1) (hu : ‖u₁‖ < R) (h4 : ‖u₁‖ ≤ 3 * K ^ 5 * C * (t * heightWeight v δ z))
    (h5 : ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ₁ -
      fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0‖ ≤
        3 * K ^ 5 * C * (t * heightWeight v δ z) * l) (a : ℂ) :
    ‖fderiv ℝ (fun q : ℂ × ℂ => G (ambientCurve ι v (b q.1),
        ambientFrame ι α J v e (b q.1) q.2 + m (b q.1))) (0, u₁) (a, 0) -
      fderiv ℝ (fun ξ => ambientCurve ι v (b ξ) + D (b ξ) + (c, 0)) ξ₁ a‖ ≤
        13 * K ^ 7 * C * (t * heightWeight v δ z) *
          ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 a‖ := by
  have hG := h.isLineAddition
  have hK1 := hG.one_le
  have hK0 := zero_le_one.trans hK1
  have hC1 := h.one_le_constant hC
  have hR0 := hR.pos
  have ht0 := (abs_nonneg c).trans hq.abs_le
  have htR := h.le_radius hC ht hq
  set s := t * heightWeight v δ z
  have hs0 : 0 ≤ s := mul_nonneg ht0 (Real.exp_pos _).le
  have hst : s ≤ t := mul_le_of_le_one_right ht0 (heightWeight_le_one h.nonneg z)
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  obtain ⟨-, -, hb0, -⟩ := h.hasFDerivAt hι hb h0
  obtain ⟨-, -, hbξ, -⟩ := h.hasFDerivAt hι hb hξ
  have hb1 := hb.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h0))
  have h1 : K * ‖u₁‖ + s ≤ 2 * K * R := by
    have h2 := mul_le_mul_of_nonneg_left hu.le hK0
    linarith [le_mul_of_one_le_left hR0.le hK1]
  have h2 : 2 * K * R ≤ 1 := by
    have h3 : K * R ≤ K ^ 7 * R :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hK1 (by norm_num)) hR0.le
    linarith [hR.le_one, mul_nonneg hK0 hR0.le]
  have h3 : 2 * K * R < ρ := by
    have h3 := mul_le_mul_of_nonneg_right (le_self_pow₀ hK1 two_ne_zero) hR0.le
    linarith [hR.lt, mul_nonneg hK0 hR0.le]
  -- the moved curve
  have hD := hG.isTameAt hE hι ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds
    hz.1)).mdifferentiableAt (by simp)) ((h.isTameAt z hz.1 u₁).add (hq.isTameAt_right z hz.1))
      (h1.trans_lt h3) (h1.trans h2)
  obtain ⟨D₂, hD₂, hD₂'⟩ := h.exists_hasFDerivAt hι hb h0 (hb.apply_zero.symm ▸ hD)
  have h6 : fderiv ℝ (fun q : ℂ × ℂ => G (ambientCurve ι v (b q.1),
      ambientFrame ι α J v e (b q.1) q.2 + m (b q.1))) (0, u₁) (a, 0) =
        fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 a + D₂ a := by
    have h7 := h.contDiffAt_motion hι hq hb1 hb0.1 (h.norm_motion_lt hR hC ht hq hb0.1 hu)
    have h8 := HasFDerivAt.comp (f := fun ξ : ℂ => (ξ, u₁)) 0
      (h7.differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left 0 u₁)
    have h9 := (hl.differentiableAt h0).hasFDerivAt.add hD₂
    refine DFunLike.congr_fun (h8.unique (h9.congr_of_eventuallyEq (.of_forall fun ξ => ?_))) a
    exact (add_sub_cancel _ _).symm
  -- the changed curve
  obtain ⟨D₁, hD₁, hD₁'⟩ := h.exists_hasFDerivAt hι hb hξ (hq.isTameAt_left _ hbξ.1)
  have h7 : fderiv ℝ (fun ξ => ambientCurve ι v (b ξ) + D (b ξ) + (c, 0)) ξ₁ a =
      fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ₁ a + D₁ a :=
    DFunLike.congr_fun (((hl.differentiableAt hξ).hasFDerivAt.add hD₁).add_const (c, 0)).fderiv a
  set w := fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 a
  have h8 : l * ‖a‖ ≤ K * ‖w‖ := hl.le_norm_fderiv a
  have hsw : 0 ≤ s * ‖w‖ := mul_nonneg hs0 (norm_nonneg w)
  have e1 : ‖D₂ a‖ ≤ (6 * K ^ 7 * C + 2 * K) * (s * ‖w‖) := by
    have h9 := hD₂' a
    rw [hb.apply_zero] at h9
    calc ‖D₂ a‖ ≤ 2 * K * (K * ‖u₁‖ + s) * ‖w‖ := h9
      _ ≤ 2 * K * (K * (3 * K ^ 5 * C * s) + s) * ‖w‖ := by gcongr
      _ = _ := by ring
  have e2 : ‖D₁ a‖ ≤ 2 * K ^ 2 * C * (s * ‖w‖) := by
    have h9 : t * heightWeight v δ (b ξ₁) ≤ C * s := by
      have h10 := mul_le_mul_of_nonneg_left (hl.heightWeight_le hK0 h.nonneg hξ) ht0
      rw [hb.apply_zero] at h10
      have h11 : Real.exp (2 * K * δ) ≤ C := by
        have h12 := le_mul_of_one_le_left (Real.exp_pos (2 * K * δ)).le hK1
        have h13 : 0 ≤ 5 * K ^ 4 + K * (3 * K) := by positivity
        linarith
      calc _ ≤ Real.exp (2 * K * δ) * s := by linarith
        _ ≤ C * s := by gcongr
    calc ‖D₁ a‖ ≤ t * heightWeight v δ (b ξ₁) *
          ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ₁ a‖ := hD₁' a
      _ ≤ C * s * (2 * K * (K * ‖w‖)) := by
        refine mul_le_mul h9 ((hl.norm_fderiv_apply_le hξ a).trans ?_) (norm_nonneg _)
          (by positivity)
        rw [mul_assoc (2 * K)]
        gcongr
      _ = _ := by ring
  have e3 : ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ₁ a - w‖ ≤
      3 * K ^ 6 * C * (s * ‖w‖) := by
    calc _ ≤ 3 * K ^ 5 * C * s * l * ‖a‖ := ContinuousLinearMap.le_of_opNorm_le _ h5 a
      _ = 3 * K ^ 5 * C * s * (l * ‖a‖) := by ring
      _ ≤ 3 * K ^ 5 * C * s * (K * ‖w‖) := by gcongr
      _ = _ := by ring
  rw [h6, h7, show w + D₂ a - (fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ₁ a + D₁ a) =
    D₂ a - D₁ a - (fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ₁ a - w) by abel]
  have e4 : 2 * K * (s * ‖w‖) ≤ 2 * K ^ 7 * C * (s * ‖w‖) := by
    refine mul_le_mul_of_nonneg_right ?_ hsw
    calc 2 * K = 2 * K ^ 1 * 1 := by ring
      _ ≤ _ := by gcongr; norm_num
  have e5 : 2 * K ^ 2 * C * (s * ‖w‖) ≤ 2 * K ^ 7 * C * (s * ‖w‖) := by gcongr; norm_num
  have e6 : 3 * K ^ 6 * C * (s * ‖w‖) ≤ 3 * K ^ 7 * C * (s * ‖w‖) := by gcongr; norm_num
  have e7 := (norm_sub_le (D₂ a - D₁ a) (fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) ξ₁ a -
    w)).trans (add_le_add_left (norm_sub_le _ _) _)
  linarith

/-- **Solutions are smooth**, and their derivatives are small. -/
theorem HasGraphBounds.contMDiffAt_solution (hj : Continuous j) {χ : v.Domain → v.Domain}
    {f : v.Domain → ℂ} (hχ : ∀ z ∈ immersedPart v,
      IsGraphSolution ι G α J v e j Z (R / K) R c D m z (χ z) (f z)) (hz : z ∈ immersedPart v) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ χ z ∧ ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f z ∧
      ‖f z‖ ≤ 3 * K ^ 5 * C * (t * heightWeight v δ z) ∧
      ∀ a, ‖(show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) a‖ ≤
        26 * K ^ 11 * C * (t * heightWeight v δ z) *
          ‖ambientVector ι (v.map z).2 (curveDeriv v z a)‖ := by
  have hG := h.isLineAddition
  have hK1 := hG.one_le
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have htR := h.le_radius hC ht hq
  obtain ⟨b, l, hb, hl, -, ξ₁, u₁, h1, h2, h3, h4, h5⟩ := h.exists_solution hR hE hι hC ht hq hz
  have h6 : K * ‖ξ₁‖ < R / K := by
    rw [lt_div_iff₀ hK0]
    linarith
  have h7 : ‖ξ₁‖ < R := (le_mul_of_one_le_left (norm_nonneg ξ₁) (one_le_pow₀ hK1)).trans_lt h1
  have h8 : ‖ξ₁‖ < 1 := h7.trans (h.radius_lt_one hR)
  obtain ⟨hχz, hfz⟩ := h.eq_of_isGraphSolution hR hι htR hq hz (hχ z hz)
    ⟨hb.isClose h8 h6, h2, h3⟩
  -- the smooth solution
  have hb1 {ξ : ℂ} (hξ : ‖ξ‖ < 1) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ b ξ :=
    hb.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hξ))
  have hbi {ξ : ℂ} (hξ : ‖ξ‖ < 1) : b ξ ∈ immersedPart v :=
    let ⟨_, _, h, _⟩ := h.hasFDerivAt hι hb hξ
    h
  set g := fun ξ => ambientCurve ι v (b ξ) + D (b ξ) + (c, 0)
  set Θ := fun q : ℂ × ℂ => G (ambientCurve ι v (b q.1),
    ambientFrame ι α J v e (b q.1) q.2 + m (b q.1))
  have hg : ContDiffAt ℝ ∞ g ξ₁ := by
    have h9 := h.isOpen.mem_nhds (hbi h8).1
    exact ((((contMDiffOn_ambientCurve hι h.contMDiffOn).contMDiffAt h9).comp ξ₁
      (hb1 h8)).contDiffAt.add ((hq.contMDiffOn_left.contMDiffAt h9).comp ξ₁
        (hb1 h8)).contDiffAt).add contDiffAt_const
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  have hΘ : ContDiffAt ℝ ∞ Θ (0, u₁) := by
    exact h.contDiffAt_motion hι hq (hb1 h0) (hbi h0).1
      (h.norm_motion_lt hR hC ht hq (hbi h0).1 h2)
  have hg' : ‖fderiv ℝ g ξ₁ - fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0‖ ≤ 3 * K ^ 3 * R * l :=
    (h.norm_fderiv_sub_le' hR hι hq htR hb hl (mem_ball_zero_iff.2 h7)).2
  have hΘ' (a : ℂ) : ‖fderiv ℝ Θ (0, u₁) (0, a) - ambientFrame ι α J v e z a‖ ≤
      3 * K ^ 3 * R * ‖a‖ := by
    have h9 := h.norm_fderiv_motion_sub_le' hR hq htR hz (mem_ball_zero_iff.2 h2)
    have h10 := ((hΘ.differentiableAt (by simp)).hasFDerivAt.comp u₁
      (hasFDerivAt_prodMk_right (0 : ℂ) u₁)).fderiv
    simp only [Function.comp_def, Θ, hb.apply_zero] at h10
    rw [h10] at h9
    exact ContinuousLinearMap.le_of_opNorm_le _ h9.2 a
  obtain ⟨ψ, hψ0, hψ, hψP, hψ'⟩ := (h.isPlanePair hι hz hb hl).exists_smooth_solution hg hΘ
    hg' hΘ' (by linarith [hR.le_one]) (by simp only [Θ, hb.apply_zero]; exact h3)
  have hψc := hψ.continuousAt
  have hψ1 : ContinuousAt (fun ξ => b (ψ ξ).1) 0 := by
    refine ContinuousAt.comp (g := b) ?_ hψc.fst
    rw [hψ0]
    exact (hb1 h8).continuousAt
  have h9 : ‖(G (ambientCurve ι v z, ambientFrame ι α J v e z u₁ + m z)).2 - ι (v.map z).2‖ < ρ :=
    ((norm_snd_le _).trans (h.norm_motion_sub_le hR hE hι hq htR hz
      (mem_ball_zero_iff.2 h2))).trans_lt hR.lt
  have hS : ∀ᶠ ξ in 𝓝 0, χ (b ξ) = b (ψ ξ).1 ∧ f (b ξ) = (ψ ξ).2 := by
    have e1 : ∀ᶠ ξ : ℂ in 𝓝 0, ‖ξ‖ < 1 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with ξ hξ using mem_ball_zero_iff.1 hξ
    have e2 : ∀ᶠ ξ in 𝓝 0, IsClose j Z (R / K) (b ξ) (b (ψ ξ).1) := by
      refine ((hb1 h0).continuousAt.prodMk hψ1).preimage_mem_nhds
        ((isOpen_isClose hj (R / K)).mem_nhds ?_)
      change IsClose j Z (R / K) (b 0) (b (ψ 0).1)
      rw [hb.apply_zero, hψ0]
      exact hb.isClose h8 h6
    have e3 : ∀ᶠ ξ in 𝓝 0, ‖(ψ ξ).2‖ < R :=
      hψc.snd.norm.eventually_lt_const (by simpa [hψ0] using h2)
    have e4 : ∀ᶠ ξ in 𝓝 0, ‖(g (ψ ξ).1).2 - ι (v.map z).2‖ < ρ := by
      have h10 : ContinuousAt (fun ξ => g (ψ ξ).1) 0 := by
        refine ContinuousAt.comp (g := g) ?_ hψc.fst
        rw [hψ0]
        exact hg.continuousAt
      refine (h10.snd.sub continuousAt_const).norm.eventually_lt_const ?_
      change ‖(g (ψ 0).1).2 - ι (v.map z).2‖ < ρ
      rw [hψ0, show g ξ₁ = _ from h3]
      exact h9
    have e5 : ∀ᶠ ξ in 𝓝 0, ‖(Θ (ξ, (ψ ξ).2)).2 - ι (v.map z).2‖ < ρ := by
      have h10 : ContinuousAt (fun ξ => Θ (ξ, (ψ ξ).2)) 0 := by
        refine ContinuousAt.comp (g := Θ) ?_ (continuousAt_id.prodMk hψc.snd)
        rw [hψ0]
        exact hΘ.continuousAt
      refine (h10.snd.sub continuousAt_const).norm.eventually_lt_const ?_
      change ‖(Θ (0, (ψ 0).2)).2 - ι (v.map z).2‖ < ρ
      rw [hψ0]
      simp only [Θ, hb.apply_zero]
      exact h9
    filter_upwards [e1, e2, e3, e4, e5, hψP] with ξ h1 h2 h3 h4 h5 h6
    exact h.eq_of_isGraphSolution hR hι htR hq (hbi h1) (hχ _ (hbi h1))
      ⟨h2, h3, h.eq_of_apply_eq_zero_of_lt hq (v.map z).2 h4 h5 h6⟩
  -- the solution in the coordinate
  obtain ⟨Φ, hΦ0, hΦ, hΦb⟩ := hb.exists_inverse
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ z L :=
    ⟨_, (hΦ.mdifferentiableAt (by simp)).hasMFDerivAt⟩
  have hS' : ∀ᶠ y in 𝓝 z, χ y = b (ψ (Φ y)).1 ∧ f y = (ψ (Φ y)).2 := by
    have h10 : Tendsto Φ (𝓝 z) (𝓝 0) := hΦ0 ▸ hΦ.continuousAt.tendsto
    filter_upwards [h10.eventually hS, hΦb] with y hy hy'
    rwa [hy'] at hy
  have hψΦ : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun y => ψ (Φ y)) z :=
    ContMDiffAt.comp (g := ψ) z (by rw [hΦ0]; exact hψ.contMDiffAt) hΦ
  refine ⟨?_, ?_, ?_, fun a => ?_⟩
  · refine (ContMDiffAt.comp (g := b) z ?_ (contDiff_fst.contMDiff.contMDiffAt.comp z
      hψΦ)).congr_of_eventuallyEq (hS'.mono fun y hy => hy.1)
    simp only [Function.comp_apply, hΦ0, hψ0]
    exact hb1 h8
  · exact (contDiff_snd.contMDiff.contMDiffAt.comp z hψΦ).congr_of_eventuallyEq
      (hS'.mono fun y hy => hy.2)
  · rw [hfz]
    exact h4
  · have h10 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
        (((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (fderiv ℝ ψ 0)).comp L) := by
      have h11 : HasFDerivAt (fun ξ => (ψ ξ).2) ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
          (fderiv ℝ ψ 0)) (Φ z) := by
        rw [hΦ0]
        exact (hψ.differentiableAt (by simp)).hasFDerivAt.snd
      exact (h11.hasMFDerivAt.comp z hL).congr_of_eventuallyEq (hS'.mono fun y hy => hy.2)
    have h11 : ambientVector ι (v.map z).2 (curveDeriv v z a) =
        fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 (L a) := by
      have h12 := hasMFDerivAt_ambientCurve hι ((h.contMDiffOn.contMDiffAt (h.isOpen.mem_nhds
        hz.1)).mdifferentiableAt (by simp))
      have h13 : HasFDerivAt (fun ξ => ambientCurve ι v (b ξ))
          (fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0) (Φ z) := by
        rw [hΦ0]
        exact (hl.differentiableAt h0).hasFDerivAt
      exact DFunLike.congr_fun (hasMFDerivAt_unique h12
        ((h13.hasMFDerivAt.comp z hL).congr_of_eventuallyEq (hΦb.mono fun y hy =>
          congrArg (ambientCurve ι v) hy.symm))) a
    rw [h10.mfderiv, h11]
    refine (hψ' (L a)).trans ?_
    have h12 := h.norm_fderiv_sub_fderiv_le hR hE hι hC ht hq hz hb hl h8 h2 h4 h5 (L a)
    calc 2 * (K ^ 2) ^ 2 * _ ≤ 2 * (K ^ 2) ^ 2 * (13 * K ^ 7 * C * (t * heightWeight v δ z) *
          ‖fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 (L a)‖) := by gcongr
      _ = _ := by ring

end FarFloer.Taubes
