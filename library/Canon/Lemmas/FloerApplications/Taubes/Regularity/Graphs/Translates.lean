/-
Graphs over a holomorphic curve and its translates.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Graphs.Solutions
import Canon.Lemmas.FloerApplications.Taubes.Regularity.StructureFields
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Variations
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Graphs and translations

The translates of a curve are graphs over it.  To first order they are the multiples of the section
that differ from the translation by tangent vectors of the curve.

## Main results

* `FarFloer.Taubes.HasGraphBounds.norm_solution_sub_normalQuotient_le`: the solutions to first
  order.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {N n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : M → EuclideanSpace ℝ (Fin N)} {E : TangentBundle (𝓡 3) M → M}
  {G : (ℝ × EuclideanSpace ℝ (Fin N)) × ℝ × EuclideanSpace ℝ (Fin N) →
    ℝ × EuclideanSpace ℝ (Fin N)}
  {P : M → ℝ × EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin N)}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {e : v.Domain → ℝ × Space}
  {j : v.Domain → EuclideanSpace ℝ (Fin n)} {Z : Finset v.Domain} {B : Set v.Domain}
  {K ρ δ t c R s : ℝ} {D m : v.Domain → ℝ × EuclideanSpace ℝ (Fin N)} {U : v.Domain → ℂ}

/-- The normal quotient is the coefficient of the section. -/
theorem normalQuotient_curveDeriv_add (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {z : v.Domain} (hz : v.IsHolomorphicAt α J z) (h0 : curveDeriv v z 1 ≠ 0)
    (hn : normalPart α J v z (e z) ≠ 0) (a q : ℂ) : normalQuotient α J v e z
      (curveDeriv v z a + complexLine α J (v.map z).2 (e z) q) = q := by
  have h := normalQuotient_eq_quotientMap (e := e) hα hJ hz h0
  rw [h, map_add, ← h, ← h, normalQuotient_curveDeriv hα hJ hz h0,
    normalQuotient_complexLine hα hJ hz, normalQuotient_self hα hJ hz h0 hn, zero_add, mul_one]

/-- The translation is the sum of a tangent vector of the curve and a multiple of the section. -/
theorem HasGraphBounds.exists_translation_eq (h : HasGraphBounds ι E G P α J v e j Z B K ρ δ)
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) {z : v.Domain} (hz : z ∈ immersedPart v)
    (hzv : v.IsHolomorphicAt α J z) (hn : normalPart α J v z (e z) ≠ 0) {b : ℂ → v.Domain} {l : ℝ}
    (hb : IsSurfaceBox j Z K z b) (hl : IsCurveBox ι v K l b) : ∃ a : ℂ,
      fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 a +
          ambientFrame ι α J v e z (normalQuotient α J v e z (1, 0)) = (1, 0) ∧
        l * ‖a‖ + ‖normalQuotient α J v e z (1, 0)‖ ≤ K ^ 2 := by
  have hT := h.isPlanePair hι hz hb hl
  obtain ⟨a, q, h1⟩ := hT.exists_eq (1, 0)
  have h2 : ambientVector ι (v.map z).2 (1, 0) = (1, 0) :=
    Prod.ext rfl (map_zero (ambientDeriv ι _))
  have h3 : P (v.map z).2 (1, 0) = (1, 0) := by
    rw [← h2, h.isLineAddition.apply_vector]
  rw [h3] at h1
  obtain ⟨L, hL, -, h4⟩ := h.hasFDerivAt hι hb (ξ := 0) (by simp)
  rw [hb.apply_zero] at h4
  have h5 : curveDeriv v z (L a) + complexLine α J (v.map z).2 (e z) q = (1, 0) := by
    refine ambientVector_injective hι2 (v.map z).2 ?_
    rw [map_add, h2, h1, h4.fderiv]
    rfl
  have h7 : normalQuotient α J v e z (1, 0) = q := by
    rw [← h5]
    exact normalQuotient_curveDeriv_add hα hJ hzv
      (fun h0 => one_ne_zero (hz.2 (h0.trans (map_zero (curveDeriv v z)).symm))) hn _ _
  rw [h7]
  refine ⟨a, h1.symm, ?_⟩
  have h8 := hT.le_norm a q
  rwa [← h1, Prod.norm_mk, norm_zero, norm_one, max_eq_left zero_le_one, mul_one] at h8

/-- **The solutions and the translation**: to first order the solution is the multiple of the
section in the translation. -/
theorem HasGraphBounds.norm_solution_sub_normalQuotient_le
    (h : HasGraphBounds ι E G P α J v e j Z B K ρ δ) (hR : IsSmallRadius K ρ R)
    (hE : IsLocalAddition E) (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hι : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ ι)
    (hι2 : ∀ x, Function.Injective (ambientDeriv ι x)) (htR : t ≤ R)
    (hq : IsGraphEquation ι G α J v e δ t c D m U) {z : v.Domain} (hz : z ∈ immersedPart v)
    (hzv : v.IsHolomorphicAt α J z) (hn : normalPart α J v z (e z) ≠ 0) (hzB : z ∈ B)
    (hm : m z = 0) (hc : K ^ 3 * |c| < R) (hs : ∀ y ∈ v.interior, ‖D y‖ ≤ s) {z' : v.Domain}
    {u : ℂ} (h1 : IsGraphSolution ι G α J v e j Z (R / K) R c D m z z' u) :
    ‖u - c • normalQuotient α J v e z (1, 0)‖ ≤ 2 * K ^ 2 * (s + 2 * K ^ 7 * c ^ 2) := by
  have hG := h.isLineAddition
  have hK1 := hG.one_le
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hr : K * (R / K) = R := mul_div_cancel₀ R hK0.ne'
  obtain ⟨b, l, hb, hl, h2⟩ := h.hasBox z hz
  have hKl : 1 ≤ K * l := h2.elim And.left fun h2 => absurd hzB h2.1
  obtain ⟨ξ, h3, rfl⟩ := hb.exists_eq (hr.trans_lt (h.radius_lt_one hR)) h1.isClose
  rw [hr] at h3
  obtain ⟨a, h4, h5⟩ := h.exists_translation_eq hα hJ hι hι2 hz hzv hn hb hl
  set q := normalQuotient α J v e z (1, 0)
  have ha : ‖a‖ ≤ K ^ 3 := by
    have h6 : 1 * ‖a‖ ≤ K * l * ‖a‖ := by gcongr
    have h7 : K * (l * ‖a‖) ≤ K * K ^ 2 := by gcongr; exact
        (le_add_of_nonneg_right (norm_nonneg q)).trans h5
    linarith
  have hq2 : ‖q‖ ≤ K ^ 2 := (le_add_of_nonneg_left (mul_nonneg hl.pos.le (norm_nonneg a))).trans h5
  have h6 : ‖-(c • a)‖ ≤ K ^ 3 * |c| := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_comm]
    gcongr
  have h7 : ‖c • q‖ ≤ K ^ 2 * |c| := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    gcongr
  have h8 : K ^ 2 * |c| ≤ K ^ 3 * |c| := by gcongr; norm_num
  have h9 := h.le_norm_difference hR hι hq htR hz hb hl (mem_ball_zero_iff.2 h3)
    (mem_ball_zero_iff.2 (h6.trans_lt hc)) (mem_ball_zero_iff.2 h1.norm_lt)
    (mem_ball_zero_iff.2 (h7.trans_lt (h8.trans_lt hc)))
  rw [h1.apply_eq, sub_self, zero_sub, norm_neg, hm, add_zero] at h9
  have hξ : ‖-(c • a)‖ < 1 := (h6.trans_lt hc).trans (h.radius_lt_one hR)
  have h10 : ‖ambientCurve ι v (b (-(c • a))) - ambientCurve ι v z +
      c • fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 a‖ ≤ K ^ 7 * c ^ 2 := by
    have e1 (ξ : ℂ) (hξ' : ξ ∈ closedBall (0 : ℂ) ‖-(c • a)‖) : ‖ξ‖ < 1 :=
      (mem_closedBall_zero_iff.1 hξ').trans_lt hξ
    have e2 := (convex_closedBall (0 : ℂ) ‖-(c • a)‖).norm_image_sub_le_of_norm_fderiv_le'
      (φ := fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0) (C := K * ‖-(c • a)‖)
      (fun ξ hξ' => hl.differentiableAt (e1 ξ hξ')) (fun ξ hξ' => ?_)
      (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_zero_iff.2 le_rfl)
    · rw [sub_zero, map_neg, map_smul, sub_neg_eq_add, hb.apply_zero] at e2
      refine e2.trans ?_
      calc K * ‖-(c • a)‖ * ‖-(c • a)‖ ≤ K * (K ^ 3 * |c|) * (K ^ 3 * |c|) := by gcongr
        _ = K ^ 7 * |c| ^ 2 := by ring
        _ = _ := by rw [sq_abs]
    · refine (hl.norm_fderiv_sub_le (e1 ξ hξ') (by simp)).trans ?_
      have e3 := mem_closedBall_zero_iff.1 hξ'
      have e4 : K * l ≤ K := mul_le_of_le_one_right hK0.le hl.le_one
      rw [sub_zero]
      gcongr
  have h11 : ‖ambientFrame ι α J v e z (c • q)‖ ≤ K ^ 3 * |c| := by
    refine (h.isTameAt z hz.1 (c • q)).norm_le.trans ?_
    calc K * ‖c • q‖ ≤ K * (K ^ 2 * |c|) := by gcongr
      _ = _ := by ring
  have h12 : ‖G (ambientCurve ι v z, ambientFrame ι α J v e z (c • q)) - ambientCurve ι v z -
      c • ambientFrame ι α J v e z q‖ ≤ K ^ 7 * c ^ 2 := by
    have e1 : R < ρ := by
      have e2 : 1 * R ≤ K ^ 2 * R := by
        have := hR.pos
        gcongr
        exact one_le_pow₀ hK1
      linarith [hR.lt, hR.pos]
    have e2 := hG.norm_sub_sub_le hE (v.map z).1 (v.map z).2 ((h11.trans_lt hc).trans e1)
    have e3 : P (v.map z).2 (ambientFrame ι α J v e z (c • q)) =
        ambientFrame ι α J v e z (c • q) := hG.apply_vector _ _
    rw [e3] at e2
    rw [← map_smul]
    refine e2.trans ?_
    calc _ ≤ K * (K ^ 3 * |c|) * (K ^ 3 * |c|) := by gcongr
      _ = K ^ 7 * |c| ^ 2 := by ring
      _ = _ := by rw [sq_abs]
  have h13 : ‖D (b (-(c • a)))‖ ≤ s := by
    obtain ⟨-, -, e1, -⟩ := h.hasFDerivAt hι hb hξ
    exact hs _ e1.1
  have h14 : ((c, 0) : ℝ × EuclideanSpace ℝ (Fin N)) =
      c • fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 a + c • ambientFrame ι α J v e z q := by
    rw [← smul_add, h4, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  have h15 : ‖ambientCurve ι v (b (-(c • a))) + D (b (-(c • a))) + (c, 0) -
      G (ambientCurve ι v z, ambientFrame ι α J v e z (c • q))‖ ≤ s + 2 * K ^ 7 * c ^ 2 := by
    rw [h14, show ambientCurve ι v (b (-(c • a))) + D (b (-(c • a))) +
        (c • fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 a + c • ambientFrame ι α J v e z q) -
          G (ambientCurve ι v z, ambientFrame ι α J v e z (c • q)) =
        D (b (-(c • a))) + (ambientCurve ι v (b (-(c • a))) - ambientCurve ι v z +
          c • fderiv ℝ (fun ξ => ambientCurve ι v (b ξ)) 0 a) -
        (G (ambientCurve ι v z, ambientFrame ι α J v e z (c • q)) - ambientCurve ι v z -
          c • ambientFrame ι α J v e z q) by abel]
    refine ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans ?_
    linarith
  have h16 := mul_le_mul_of_nonneg_left h15 (show 0 ≤ 2 * K ^ 2 by positivity)
  linarith [mul_nonneg hl.pos.le (norm_nonneg (ξ - -(c • a)))]

end FarFloer.Taubes
