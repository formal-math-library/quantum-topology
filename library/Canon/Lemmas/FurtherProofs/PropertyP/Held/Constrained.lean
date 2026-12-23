/-
Small solutions of an equation with conditions, if the linearised problem is invertible in a space
with weights.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Intertwined
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Approximate
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.BorderPerturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Intertwined
import Mathlib.Analysis.Convex.Integral

/-!
# Equations with conditions and weights

A Fredholm operator `D` may have an inverse of large norm while its conjugate with a weight,
`D + R`, has a small one.  Then the solutions of a nonlinear equation near the origin are still
determined by finitely many conditions, and there is a solution if the error is small with the
weight.

## Main definition

* `FurtherProofs.PropertyP.weightedOperators D₀ v u R`: the operators which differ from `D₀` by a
  compact one and whose conjugate is the sum with `R`.

## Main results

* `FurtherProofs.PropertyP.index_of_border`: the index from an invertible problem with conditions.
* `FurtherProofs.PropertyP.isInvertible_border_of_mem_weightedOperators`: operators with an
  invertible conjugate.
* `FurtherProofs.PropertyP.exists_weighted_solution`: the solutions near the origin.
-/

open Function Set MeasureTheory Module
open ContinuousLinearMap (IsFredholm)

namespace FurtherProofs.PropertyP

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {D D₀ D₁ : E →L[ℝ] F} {v : E →L[ℝ] E} {u : F →L[ℝ] F}
  {R : E →L[ℝ] F} {l : E →L[ℝ] V} {m : W →L[ℝ] V}

variable (D₀ v u R) in
/-- The operators which differ from `D₀` by a limit of operators of finite rank and which `v` and
`u` intertwine with their sum with `R`. -/
def weightedOperators : Set (E →L[ℝ] F) :=
  {D | D - D₀ ∈ approximable E F ∧ ∀ x, D (v x) = u (D x + R x)}

theorem isClosed_weightedOperators : IsClosed (weightedOperators D₀ v u R) := by
  refine ((Submodule.isClosed_topologicalClosure _).preimage (continuous_sub_right D₀)).inter ?_
  change IsClosed {D : E →L[ℝ] F | ∀ x, D (v x) = u (D x + R x)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)

theorem convex_weightedOperators : Convex ℝ (weightedOperators D₀ v u R) := by
  rintro D ⟨h1, h2⟩ D' ⟨h1', h2'⟩ a b ha hb hab
  refine ⟨?_, fun x => ?_⟩
  · have h3 : a • D + b • D' - D₀ = a • (D - D₀) + b • (D' - D₀) := by
      nth_rw 1 [← one_smul ℝ D₀, ← hab]
      module
    rw [h3]
    exact add_mem (Submodule.smul_mem _ a h1) (Submodule.smul_mem _ b h1')
  · have h3 : (a • D + b • D') x + R x = a • (D x + R x) + b • (D' x + R x) :=
      calc _ = a • D x + b • D' x + (a + b) • R x := by rw [hab, one_smul]; rfl
        _ = _ := by module
    rw [h3, map_add, map_smul, map_smul, ← h2, ← h2']
    rfl

omit [NormedSpace ℝ W] in
/-- Pairs of which the first component is mapped by `v`. -/
theorem norm_map_fst_le (v : E →L[ℝ] E) (p : E × W) : ‖(v p.1, p.2)‖ ≤ (‖v‖ + 1) * ‖p‖ := by
  refine norm_prod_le_iff.2 ⟨(v.le_opNorm _).trans ?_, ?_⟩
  · nlinarith [norm_fst_le p, norm_nonneg p, norm_nonneg v]
  · nlinarith [norm_snd_le p, norm_nonneg p, norm_nonneg v]

/-- The mean of operators in a closed convex set. -/
theorem intervalIntegral_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {s : Set X} (hs : Convex ℝ s) (hc : IsClosed s) {f : ℝ → X} (hf : Continuous f)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ s) : (∫ t in (0 : ℝ)..1, f t) ∈ s := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact hs.integral_mem hc ((ae_restrict_iff' measurableSet_Ioc).2
    (.of_forall fun t ht => h t (Ioc_subset_Icc_self ht))) hf.integrableOn_Ioc

section Linear

/-- **The index** of an operator which is invertible with finitely many further unknowns and
conditions. -/
theorem index_of_border [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (h : (border D l m).IsInvertible) :
    D.toLinearMap.index = (finrank ℝ V : ℤ) - finrank ℝ W := by
  have := finiteDimensional_ker_of_border h
  have h1 : Surjective D := fun y => by
    obtain ⟨z, hz⟩ := h.surjective (y, 0)
    exact ⟨z.1, congrArg Prod.fst hz⟩
  let f : D.ker × W →ₗ[ℝ] V := (l.toLinearMap ∘ₗ D.ker.subtype).coprod m.toLinearMap
  have hf : ∀ z, border D l m (z.1, z.2) = (0, f z) := fun z => Prod.ext z.1.2 rfl
  have h2 : Bijective f := by
    refine ⟨(injective_iff_map_eq_zero f).2 fun z hz => ?_, fun y => ?_⟩
    · have h3 := h.injective (a₁ := (z.1, z.2)) (a₂ := 0) (by rw [hf, hz, map_zero]; rfl)
      exact Prod.ext (Subtype.ext (congrArg (fun p : E × W => p.1) h3))
        (congrArg (fun p : E × W => p.2) h3)
    · obtain ⟨z, hz⟩ := h.surjective (0, y)
      exact ⟨(⟨z.1, congrArg Prod.fst hz⟩, z.2), congrArg Prod.snd hz⟩
  have h3 := (LinearEquiv.ofBijective f h2).finrank_eq
  rw [finrank_prod] at h3
  rw [LinearMap.index_of_surjective h1]
  omega

variable [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  (hv : Injective v) (hu : DenseRange u) (hF : IsFredholm D₀)
  (hi : D₀.toLinearMap.index = (finrank ℝ V : ℤ) - finrank ℝ W) {T : (E × W) ≃L[ℝ] F × V}
  (hT : border D₁ (l ∘L v) m = T) {c θ : ℝ} (hc : 0 < c) (hTc : ∀ y, ‖T.symm y‖ ≤ c * ‖y‖)

include hv hu hF hi hT hc hTc

/-- **Operators with an invertible conjugate.**  The operator `D` with the conditions is invertible
if its conjugate is close to `D₁`, and the elements of its kernel have a weight and are determined
by the conditions. -/
theorem isInvertible_border_of_mem_weightedOperators (hD : D ∈ weightedOperators D₀ v u R)
    (hDθ : ‖D + R - D₁‖ ≤ θ) (hθ : 2 * (c * θ) ≤ 1) : (border D l m).IsInvertible ∧
      ∀ x w, D x = 0 → ∃ y, v y = x ∧ ‖(y, w)‖ ≤ 2 * c * ‖l x + m w‖ ∧
        ‖(y, w) - T.symm (0, l x + m w)‖ ≤ 2 * (c ^ 2 * θ) * ‖l x + m w‖ := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  obtain ⟨T', hT', -⟩ := exists_equiv_border_of_near hT hc hTc hDθ hθ
  obtain ⟨h3, h4⟩ := FloerAnalysis.isFredholm_add_compact hF
    (isCompactOperator_of_mem_approximable hD.1)
  rw [add_sub_cancel] at h3 h4
  have h6 : D.toLinearMap.index = (D + R).toLinearMap.index :=
    h4.trans (hi.trans (index_of_border ⟨T', hT'.symm⟩).symm)
  have h7 : (border (D + R) (l ∘L v) m).IsInvertible := ⟨T', hT'.symm⟩
  refine ⟨isInvertible_border_of_intertwined hD.2 hv hu h3 h6 h7, fun x w hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := (surjective_of_intertwined hD.2 hv hu h3 (isInvertible_border_iff.1 h7).1
    h6).2 x hx
  refine ⟨y, rfl, norm_sub_symm_le_of_border hT hc.le hTc ((norm_nonneg _).trans hDθ) hθ ?_⟩
  have h9 : D₁ y = -((D + R - D₁) y) := by
    rw [eq_neg_iff_add_eq_zero, ← hy, sub_apply]
    abel
  rw [h9, norm_neg]
  exact ContinuousLinearMap.le_of_opNorm_le _ hDθ y

end Linear

section Nonlinear

variable [CompleteSpace F] {S : E → F} {S' : E → E →L[ℝ] F} {b r : ℝ}

/-- Differences of values near the origin. -/
theorem exists_mem_weightedOperators (hS : ∀ x, HasFDerivAt S (S' x) x) (hb : 0 ≤ b)
    (hS' : ∀ x y, ‖S' x - S' y‖ ≤ b * ‖x - y‖) (hw : ∀ x, S' x ∈ weightedOperators (S' 0) v u R)
    {x y : E} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ∃ D ∈ weightedOperators (S' 0) v u R, ‖D - S' 0‖ ≤ b * r ∧ D (x - y) = S x - S y := by
  have hc : Continuous S' := by
    refine (LipschitzWith.of_dist_le_mul (K := b.toNNReal) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact (hS' x y).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal b) (norm_nonneg _))
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, ‖y + t • (x - y)‖ ≤ r := fun t ht => mem_closedBall_zero_iff.1
    ((convex_closedBall 0 r).add_smul_sub_mem (mem_closedBall_zero_iff.2 hy)
      (mem_closedBall_zero_iff.2 hx) ht)
  have h0 : Convex ℝ (weightedOperators (S' 0) v u R ∩ Metric.closedBall (S' 0) (b * r)) :=
    convex_weightedOperators.inter (convex_closedBall _ _)
  have h0' : IsClosed (weightedOperators (S' 0) v u R ∩ Metric.closedBall (S' 0) (b * r)) :=
    isClosed_weightedOperators.inter Metric.isClosed_closedBall
  have h0'' : Continuous fun t : ℝ => S' (y + t • (x - y)) := hc.comp (by fun_prop)
  have h1 := intervalIntegral_mem h0 h0' h0'' fun t ht => by
    refine ⟨hw _, mem_closedBall_iff_norm.2 ((hS' _ _).trans ?_)⟩
    rw [sub_zero]
    exact mul_le_mul_of_nonneg_left (hline t ht) hb
  have h2 := integral_deriv_segment_eq hS hc y (x - y)
  rw [add_sub_cancel] at h2
  exact ⟨_, h1.1, mem_closedBall_iff_norm.1 h1.2, h2⟩

variable [CompleteSpace E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] {c θ : ℝ}
  {T : (E × W) ≃L[ℝ] F × V} {a : F} {g : E × W → V}

/-- **Solutions with conditions and weights.**  If the conjugate of the linearised problem is close
to an operator with a small inverse and the error is small with the weight, then there is exactly
one small solution with the conditions, and it has the weight. -/
theorem exists_weighted_solution (hS : ∀ x, HasFDerivAt S (S' x) x) (hb : 0 ≤ b)
    (hS' : ∀ x y, ‖S' x - S' y‖ ≤ b * ‖x - y‖) (hS0 : S 0 = 0)
    (hw : ∀ x, S' x ∈ weightedOperators (S' 0) v u R) (hv : Injective v) (hu : Injective u)
    (hd : DenseRange u) (hF : IsFredholm (S' 0))
    (hi : (S' 0).toLinearMap.index = (finrank ℝ V : ℤ) - finrank ℝ W)
    (hT : border D₁ (l ∘L v) m = T) (hc : 0 < c) (hTc : ∀ y, ‖T.symm y‖ ≤ c * ‖y‖)
    (hθ : ‖S' 0 + R - D₁‖ ≤ θ) (hsmall : 8 * (c * (θ + b * r)) ≤ 1)
    (ha : 4 * (c * ‖a‖) * (‖v‖ + 1) ≤ r)
    (hg : ∀ z z', ‖z‖ ≤ r → ‖z'‖ ≤ r → S z.1 = u a → S z'.1 = u a →
      ‖g z - g z' - (l (z.1 - z'.1) + m (z.2 - z'.2))‖ ≤
        1 / 2 * ‖l (z.1 - z'.1) + m (z.2 - z'.2)‖)
    (h0 : ∀ y w, ‖(y, w)‖ ≤ 4 * (c * ‖a‖) → S (v y) = u a →
      8 * (c * ‖g (v y, w)‖) * (‖v‖ + 1) ≤ r) :
    ∃ y w, ‖(v y, w)‖ ≤ r ∧ S (v y) = u a ∧ g (v y, w) = 0 ∧
      ∀ z, ‖z‖ ≤ r → S z.1 = u a → g z = 0 → z = (v y, w) := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  obtain ⟨N, hN, hN'⟩ := exists_conjugate hS hb hS' hu fun x => (hw x).2
  simp only [hS0, sub_zero] at hN
  have hNu : ∀ y, N y = a ↔ S (v y) = u a := fun y => by rw [← hN, hu.eq_iff]
  have hκ : 0 < ‖v‖ + 1 := by positivity
  have hr : ∀ {z : E × W}, ‖z‖ ≤ r / (‖v‖ + 1) → ‖(v z.1, z.2)‖ ≤ r := fun {z} hz => by
    rw [le_div_iff₀' hκ] at hz
    exact (norm_map_fst_le v z).trans hz
  have hr0 : 0 ≤ r := (by positivity : 0 ≤ 4 * (c * ‖a‖) * (‖v‖ + 1)).trans ha
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans hθ
  have hsm : 8 * (c * θ) + 8 * (c * (b * r)) ≤ 1 := by linarith
  have hbr : 0 ≤ c * (b * r) := by positivity
  have hcθ : 0 ≤ c * θ := by positivity
  obtain ⟨T', hT', hTc', -⟩ := exists_equiv_border_of_near hT hc hTc hθ (by linarith)
  have hNb : ∀ x y, ‖S' (v x) + R - (S' (v y) + R)‖ ≤ b * ‖v‖ * ‖x - y‖ := fun x y => by
    rw [add_sub_add_right_eq_sub, mul_assoc]
    refine (hS' _ _).trans (mul_le_mul_of_nonneg_left ?_ hb)
    rw [← map_sub]
    exact v.le_opNorm _
  have hN0 : N 0 = 0 := hu (by rw [hN, map_zero, hS0, map_zero])
  have hsmall' : 4 * (2 * c * (b * ‖v‖) * (r / (‖v‖ + 1))) ≤ 1 := by
    refine le_trans (le_of_eq_of_le (by ring : _ = 8 * (c * (b * r)) * (‖v‖ / (‖v‖ + 1))) ?_)
      (by linarith : 8 * (c * (b * r)) ≤ 1)
    exact mul_le_of_le_one_right (by positivity) ((div_le_one₀ hκ).2 (by linarith))
  have h2c : 2 * (2 * c * ‖a‖) = 4 * (c * ‖a‖) := by ring
  obtain ⟨z, hz, hza, hzg, -⟩ := exists_constrained_solution (g := fun z => g (v z.1, z.2)) hN'
    (by positivity) hNb hN0 (T := T') (by rwa [map_zero]) (by positivity) hTc' hsmall'
    (by rwa [le_div_iff₀ hκ, h2c])
    (fun z z' hz hz' h h' => by
      simpa using hg _ _ (hr hz) (hr hz') ((hNu _).1 h) ((hNu _).1 h'))
    fun z hz h => by
      rw [le_div_iff₀ hκ]
      refine le_of_eq_of_le ?_ (h0 _ _ (hz.trans_eq h2c) ((hNu _).1 h))
      ring
  refine ⟨z.1, z.2, hr hz, (hNu _).1 hza, hzg, fun z' hz' hza' hzg' => ?_⟩
  obtain ⟨D, hD, hDr, hDS⟩ := exists_mem_weightedOperators hS hb hS' hw
    ((norm_fst_le z').trans hz') ((norm_fst_le (v z.1, z.2)).trans (hr hz))
  have h1 := hg z' (v z.1, z.2) hz' (hr hz) hza' ((hNu _).1 hza)
  rw [hzg', hzg, sub_zero, zero_sub, norm_neg] at h1
  have h2 : l (z'.1 - v z.1) + m (z'.2 - z.2) = 0 := norm_le_zero_iff.1 (by linarith)
  have hDθ : ‖D + R - D₁‖ ≤ θ + b * r := by
    rw [show D + R - D₁ = S' 0 + R - D₁ + (D - S' 0) by abel]
    exact norm_add_le_of_le hθ hDr
  have h3 := (isInvertible_border_of_mem_weightedOperators hv hd hF hi hT hc hTc hD hDθ
    (by linarith)).1.injective (a₁ := z' - (v z.1, z.2)) (a₂ := 0) (by
      rw [map_zero]
      exact Prod.ext (hDS.trans (sub_eq_zero.2 (hza'.trans ((hNu _).1 hza).symm))) h2)
  exact sub_eq_zero.1 h3

end Nonlinear

end FurtherProofs.PropertyP
