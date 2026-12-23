/-
Connections on product ends whose slices are close to a constant path.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.QuietEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTransform
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietSlices

/-!
# Quiet slices of product ends

On a product end of a framed four-manifold let the slices of a connection be close to a form on the
three-manifold, in a gauge in which the connection has no component in the direction of time.  Then
the connection is close to the constant connection with this form.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_near_of_isQuietSlice`: the bound at each point.
* `FurtherProofs.PropertyP.IsProductEnd.exists_isQuiet_of_isQuietSlice`: if the distance decays
  exponentially, then the connection is quiet.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {O : Set ℝ}

omit [FiniteDimensional ℝ E'] in
/-- A larger distance. -/
theorem IsQuietSlice.mono {B : Fin 4 → ℝ × N → ℍ[ℝ]} {w : ℝ → N → ℍ[ℝ]} {x : Fin 3 → N → ℍ[ℝ]}
    {t r r' : ℝ} (h : IsQuietSlice hf B w x t r) (hr : r ≤ r') : IsQuietSlice hf B w x t r' where
  hasDerivAt := h.hasDerivAt
  norm_sub_le i y := (h.norm_sub_le i y).trans hr
  sqrt_energyDensity_le y := (h.sqrt_energyDensity_le y).trans hr

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The distance from a constant connection. -/
theorem IsProductPart.norm_toForm_sub_le (h : IsProductPart G f e O τ R j)
    {w : ℝ → N → ℍ[ℝ]} (hw : ∀ t, w t ∈ gaugeGroup J q) {v : M → ℍ[ℝ]}
    (hv : ∀ p : ℝ × N, p.1 ∈ O → v (j p) = w p.1 p.2 ∧ ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v (j p))
    {A X : Fin 4 → M → ℍ[ℝ]} {x : Fin 3 → N → ℍ[ℝ]} {t r : ℝ} (ht : t ∈ O)
    (hq : IsQuietSlice hf (productForm R j A) w x t r) (hX : IsConstantAt R j X x t) (y : N) :
    ‖toForm (gaugeTransform e v A - X) (j (t, y))‖ ≤ 2 * r := by
  have hr : 0 ≤ r := (norm_nonneg _).trans (hq.norm_sub_le 0 y)
  have hvd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) v (j (t, y)) := (hv (t, y) ht).2.mdifferentiableAt
    (by simp)
  have hvj : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p => v (j p)) (t, y) :=
    hvd.comp (t, y) ((h.contMDiffAt ht).mdifferentiableAt (by simp))
  have hw0 : w t y ≠ 0 := ne_zero_of_mem_gaugeGroup (hw t) y
  have h1 : ∀ l, productForm R j (gaugeTransform e v A - X) l (t, y) =
      gaugeTransform (cylinderFrame f) (fun p => v (j p)) (productForm R j A) l (t, y) -
        productForm R j X l (t, y) := fun l => by
    rw [h.gaugeTransform_productForm hf ht hvd]
    simp only [productForm, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  have h2 : productForm R j (gaugeTransform e v A - X) 0 (t, y) = 0 := by
    have h3 : deriv (fun s => v (j (s, y))) t = deriv (fun s => w s y) t := by
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
        (h.eventually_mem (p := (t, y)) ht)] with s hs using (hv (s, y) hs).1
    rw [h1, (hX y).1, sub_zero, gaugeTransform, frameDeriv_cylinderFrame_zero hvj, h3,
      (hq.hasDerivAt y).deriv, (hv (t, y) ht).1]
    simp only [neg_mul, mul_neg, mul_assoc, add_neg_cancel]
  have h3 : ∀ i : Fin 3, ‖productForm R j (gaugeTransform e v A - X) i.succ (t, y)‖ ≤ r :=
    fun i => by
      have h4 : (fun y => v (j (t, y))) = w t := funext fun y => (hv (t, y) ht).1
      rw [h1, (hX y).2, gaugeTransform, frameDeriv_cylinderFrame_succ hvj, h4, (hv (t, y) ht).1]
      exact hq.norm_sub_le i y
  rw [← h.norm_toForm_productForm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, toForm_apply, h2, norm_zero]
  refine (add_le_add_right (Finset.sum_le_card_nsmul _ _ (r ^ 2) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h3 i) 2) _).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg r]

/-- **A connection with quiet slices** is close to the constant connections on a product. -/
theorem IsProductPart.exists_near_of_isQuietSlice (h : IsProductPart G f e O τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht' : IsTwist f q) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : IsConnection I q A) {w : ℝ → N → ℍ[ℝ]}
    (hws : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × N => w p.1 p.2)
    (hw : ∀ t, w t ∈ gaugeGroup J q) {x : Fin 3 → N → ℍ[ℝ]} {Z : Set ℝ} (hZ : Z ⊆ O)
    {r : ℝ → ℝ} (hq : ∀ t ∈ Z, IsQuietSlice hf (productForm R j A) w x t (r t)) :
    ∃ v : M → ℍ[ℝ], IsTwisted q v ∧ ∀ X z, τ z ∈ Z → IsConstantAt R j X x (τ z) →
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v z ∧ ‖v z‖ = 1 ∧
        ‖toForm (gaugeTransform e v A - X) z‖ ≤ 2 * r (τ z) ∧
        √(energyDensity he A z) ≤ 2 * r (τ z) := by
  obtain ⟨v, hvt, -, hv⟩ := h.exists_isTwisted (q := q) (w := fun p => w p.1 p.2)
    (fun p _ => hws p) fun t _ g y => isTwisted_of_mem_gaugeGroup ht' (hw t) g y
  refine ⟨v, hvt, fun X z hz hX => ?_⟩
  obtain ⟨y, hy⟩ := h.exists_eq (hZ hz)
  have h1 := h.norm_toForm_sub_le hw hv (hZ hz) (hq _ hz) hX y
  have h2 := (hq _ hz).sqrt_energyDensity_le y
  rw [h.energyDensity_productForm hf he (p := (τ z, y)) (hZ hz)
    fun k => (hA k).1.mdifferentiable (by simp) _, hy] at h2
  rw [hy] at h1
  refine ⟨hy ▸ (hv (τ z, y) (hZ hz)).2, ?_, h1, h2.trans (le_mul_of_one_le_left ?_ one_le_two)⟩
  · rw [← hy, (hv (τ z, y) (hZ hz)).1, (hw _).2.1]
  · exact (Real.sqrt_nonneg _).trans h2

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j) (he : IsLocalFrameOn I E ∞ e univ) (ht' : IsTwist f q)
include h he ht'

/-- **Connections whose slices tend to a form** exponentially are quiet. -/
theorem exists_isQuiet_of_isQuietSlice [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
    [BoundarylessManifold J N] [CompactSpace N] (hf : IsLocalFrameOn J E' ∞ f univ)
    (hτ : Measurable τ) {m : ℝ} (hm : 0 < m) :
    ∃ K : ℝ≥0, ∀ {𝓑 : Set (Fin 4 → M → ℍ[ℝ])} {A X : Fin 4 → M → ℍ[ℝ]} {w : ℝ → N → ℍ[ℝ]}
      {x : Fin 3 → N → ℍ[ℝ]} {a : ℝ} {r : ℝ≥0}, IsConnection I q A → X ∈ 𝓑 → 0 ≤ a →
      ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × N => w p.1 p.2) →
      (∀ t, w t ∈ gaugeGroup J q) → (∀ t > a, IsConstantAt R j X x t) →
      (∀ t > a, IsQuietSlice hf (productForm R j A) w x t (r * Real.exp (-m * (t - a)))) →
      IsQuiet he q τ 𝓑 A a (K * r) := by
  obtain ⟨C, hC⟩ := h.exists_eLpNorm_le_of_exp hf he hτ hm
  refine ⟨2 * (1 + C), fun {𝓑 A X w x a r} hA hX ha hws hw hXx hq => ?_⟩
  obtain ⟨v, hv, hv1⟩ := h.isProductPart.exists_near_of_isQuietSlice he ht' hA hws hw
    (Ioi_subset_Ioi ha) hq
  have h1 : ∀ z, a < τ z → 2 * (r * Real.exp (-m * (τ z - a))) ≤ 2 * (1 + C) * r := fun z hz => by
    have h2 : Real.exp (-m * (τ z - a)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have h3 : (0 : ℝ) ≤ C * r := by positivity
    nlinarith [r.coe_nonneg]
  have h2 := fun z (hz : a < τ z) => hv1 X z hz (hXx _ hz)
  refine ⟨fun z hz => (h2 z hz).2.2.2.trans (h1 z hz), X, hX, v, hv, fun z hz =>
    ⟨(h2 z hz).1, (h2 z hz).2.1, (h2 z hz).2.2.1.trans (h1 z hz)⟩, fun p hp => ?_⟩
  refine (hC _ (Ioi a) (2 * r) a a measurableSet_Ioi (Ioi_subset_Ioi ha) (by positivity)
    (fun z hz => (h2 z hz).2.2.1.trans ?_) p hp).trans ?_
  · rw [abs_of_pos (sub_pos.2 hz)]
    have h3 := Real.exp_pos (-m * (τ z - a))
    nlinarith [mul_nonneg r.coe_nonneg h3.le]
  · rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    nlinarith [r.coe_nonneg]

end IsProductEnd

end FurtherProofs.PropertyP
