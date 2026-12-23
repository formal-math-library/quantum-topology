/-
Estimates for the linearised equation at the trivial connection on a product end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Support
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.DecayingForm
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.SliceVariation

/-!
# The linearised equation at the trivial connection with a slice term

On a manifold with a product end the equation of anti-self-duality is perturbed by a slice term of
the end.  For one-forms of compact support the mixed part of the exterior derivative on the end is
bounded by the linearised equation at the trivial connection and the slice term, since the product
of the exterior derivative with itself has the integral zero; so is the whole exterior derivative.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.setIntegral_le_of_forall`: comparison of integrals.
* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.mixed_le`: the bound for the mixed part.
* `FurtherProofs.PropertyP.Perturbation.IsEndTerm.setIntegral_sum_norm_sq_le`: the bound for the
  exterior derivative.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The product of a two-form with itself is bounded by the mixed part and the equation. -/
theorem sum_inner_le_of_selfDual {F : Fin 4 → Fin 4 → ℍ[ℝ]} (s : Fin 3 → ℍ[ℝ]) :
    ∑ i : Fin 3, ⟪F 0 i.succ, F (i + 1).succ (i + 2).succ⟫ ≤
      ∑ i, ‖selfDual F i + s i‖ ^ 2 - 3 / 4 * ∑ i : Fin 3, ‖F 0 i.succ‖ ^ 2 -
        ∑ i : Fin 3, ⟪s i, F 0 i.succ⟫ := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  set u := F 0 i.succ
  set v := F (i + 1).succ (i + 2).succ
  have h1 := norm_sub_sq_real (u + v + s i) ((1 / 2 : ℝ) • u)
  rw [real_inner_smul_right, norm_smul, mul_pow, inner_add_left, inner_add_left,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, real_inner_comm u v] at h1
  have h2 := sq_nonneg ‖u + v + s i - (1 / 2 : ℝ) • u‖
  show ⟪u, v⟫ ≤ ‖u + v + s i‖ ^ 2 - 3 / 4 * ‖u‖ ^ 2 - ⟪s i, u⟫
  linarith

/-- The square of a two-form is bounded by the mixed part and the equation. -/
theorem sum_norm_sq_le_of_selfDual {F : Fin 4 → Fin 4 → ℍ[ℝ]} (hF : ∀ i j, F i j = -F j i)
    (s : Fin 3 → ℍ[ℝ]) : ∑ i, ∑ j, ‖F i j‖ ^ 2 ≤
      8 * ∑ i : Fin 3, ‖F 0 i.succ‖ ^ 2 + 6 * ∑ i, ‖selfDual F i + s i‖ ^ 2 +
        6 * ∑ i, ‖s i‖ ^ 2 := by
  rw [sum_norm_sq_eq_of_neg hF]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  set u := F 0 i.succ
  set v := F (i + 1).succ (i + 2).succ
  have h1 : ‖v‖ ≤ ‖u + v + s i‖ + ‖u‖ + ‖s i‖ := by
    have h2 := norm_sub_le (u + v + s i - u) (s i)
    have h3 := norm_sub_le (u + v + s i) u
    rw [show u + v + s i - u - s i = v by abel] at h2
    linarith
  show 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) ≤ 8 * ‖u‖ ^ 2 + 6 * ‖u + v + s i‖ ^ 2 + 6 * ‖s i‖ ^ 2
  have h2 := pow_le_pow_left₀ (norm_nonneg v) h1 2
  nlinarith [sq_nonneg (‖u + v + s i‖ - ‖u‖), sq_nonneg (‖u + v + s i‖ - ‖s i‖),
    sq_nonneg (‖u‖ - ‖s i‖)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {hf : IsLocalFrameOn J E' ∞ f univ} {he : IsLocalFrameOn I E ∞ e univ} {S : SliceTerm hf q}
  {P : Perturbation (I := I) e q} {ρ : ℝ → ℝ} {a : Fin 4 → M → ℍ[ℝ]}

/-- Integrals over a part of a cylinder. -/
theorem integral_restrict_prod_eq (hf : IsLocalFrameOn J E' ∞ f univ) {F : ℝ × N → ℝ} {s t : ℝ}
    (hst : s ≤ t) (hF : ∀ p : ℝ × N, p.1 ∈ Icc s t → ContinuousAt F p) :
    ∫ p, F p ∂((volume.restrict (Ioc s t)).prod (frameVolume f)) =
      ∫ r in s..t, ∫ y, F (r, y) ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume hf
  rw [integral_prod _ (integrable_restrict_prod hf hF), intervalIntegral.integral_of_le hst]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- Comparison of integrals over a part of a manifold with a product end. -/
theorem IsProductEnd.setIntegral_le_of_forall (h : IsProductEnd G f e τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (he : IsLocalFrameOn I E ∞ e univ) (hτ : Continuous τ)
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hK : IsCompact {x | τ x ≤ t}) {F u : M → ℝ}
    (hF : Continuous F) (hu : Continuous u) {v : ℝ × N → ℝ}
    (hv : ∀ p : ℝ × N, p.1 ∈ Icc s t → ContinuousAt v p) (hFu : ∀ x, τ x ≤ s → F x ≤ u x)
    (hFv : ∀ p : ℝ × N, p.1 ∈ Icc s t → F (j p) ≤ v p) :
    ∫ x in {x | τ x ≤ t}, F x ∂frameVolume e ≤ (∫ x in {x | τ x ≤ s}, u x ∂frameVolume e) +
      ∫ p, v p ∂((volume.restrict (Ioc s t)).prod (frameVolume f)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hi : IntegrableOn F {x | τ x ≤ t} (frameVolume e) := hF.continuousOn.integrableOn_compact hK
  have h1 : {x | τ x ≤ t} = {x | τ x ≤ s} ∪ τ ⁻¹' Ioc s t := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_preimage, mem_Ioc]
    constructor
    · intro hx
      exact (le_or_gt (τ x) s).imp id fun h => ⟨h, hx⟩
    · rintro (h | h)
      exacts [h.trans hst, h.2]
  have h2 : τ ⁻¹' Ioc s t ⊆ {x | τ x ≤ t} := fun x hx => hx.2
  have h3 : {x | τ x ≤ s} ⊆ {x | τ x ≤ t} := fun x (hx : τ x ≤ s) => hx.trans hst
  have h4 : Disjoint {x | τ x ≤ s} (τ ⁻¹' Ioc s t) :=
    disjoint_left.2 fun x hx hx' => (show τ x ≤ s from hx).not_gt hx'.1
  have hK' : IsCompact {x | τ x ≤ s} := hK.of_isClosed_subset (isClosed_le hτ continuous_const) h3
  have hj : ∀ p : ℝ × N, p.1 ∈ Icc s t → ContinuousAt (fun p => F (j p)) p := fun p hp =>
    hF.continuousAt.comp (h.contMDiffAt (hs.trans_le hp.1)).continuousAt
  rw [h1, setIntegral_union h4 (measurableSet_Ioc.preimage hτ.measurable) (hi.mono_set h3)
    (hi.mono_set h2), (h.setIntegral_eq hf he measurableSet_Ioc (fun r hr => hs.trans hr.1)
      hτ.measurable (hi.mono_set h2)).2, ← intervalIntegral.integral_of_le hst,
    ← integral_restrict_prod_eq hf hst hj]
  refine add_le_add (setIntegral_mono_on (hi.mono_set h3) (hu.continuousOn.integrableOn_compact hK')
    hK'.measurableSet hFu) (integral_mono_ae (integrable_restrict_prod hf hj)
      (integrable_restrict_prod hf hv) ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
    with p hp using hFv p (Ioc_subset_Icc_self hp)

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold J N]
  [CompactSpace N] [T2Space N] in
/-- The derivative at the trivial connection on the end in the frame of the cylinder. -/
theorem Perturbation.IsEndTerm.deriv_zero_eq (hP : P.IsEndTerm S τ R j ρ) (ha : IsConnection I q a)
    {t : ℝ} (ht : 0 < t) (y : N) (i : Fin 3) :
    ∑ k, selfDualTurn (R y) i k • P.deriv 0 a k (j (t, y)) =
      ρ t • S.deriv 0 (fun i y => productForm R j a i.succ (t, y)) i y := by
  have h1 := hP.deriv_eq i y (isConnection_zero _) ha ht
  have h2 : sliceForm R j (0 : Fin 4 → M → ℍ[ℝ]) t = 0 := funext fun i => funext fun y => by
    simp [sliceForm, productForm]
  rwa [h2] at h1

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold J N]
  [CompactSpace N] [T2Space N] in
/-- The equation on the end in the frame of the cylinder. -/
theorem Perturbation.IsEndTerm.selfDual_add (hP : P.IsEndTerm S τ R j ρ)
    (h : IsProductEnd G f e τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
    (he : IsLocalFrameOn I E ∞ e univ) (ha : IsConnection I q a) {t : ℝ} (ht : 0 < t) (y : N)
    (i : Fin 3) :
    selfDual (fun k l => extDeriv (isLocalFrameOn_cylinderFrame hf) (productForm R j a) k l (t, y))
        i + ρ t • S.deriv 0 (fun i y => productForm R j a i.succ (t, y)) i y =
      ∑ k, selfDualTurn (R y) i k •
        (selfDual (fun k l => extDeriv he a k l (j (t, y))) k + P.deriv 0 a k (j (t, y))) := by
  simp only [smul_add, Finset.sum_add_distrib, hP.deriv_zero_eq ha ht]
  congr 1
  have h3 : (fun k l => extDeriv (isLocalFrameOn_cylinderFrame hf) (productForm R j a) k l (t, y)) =
      rotated (R y) fun k l => extDeriv he a k l (j (t, y)) := funext fun k => funext fun l =>
    h.extDeriv_productForm hf he (p := (t, y)) ht
      (fun i => (ha i).1.mdifferentiable (by simp) _) k l
  rw [h3, selfDual_rotated_eq (h.turn_mem y) fun i k => extDeriv_swap he a i k _]

namespace Perturbation.IsEndTerm

variable (hP : P.IsEndTerm S τ R j ρ) (h : IsProductEnd G f e τ R j) (hτ : Continuous τ)
  (hP0 : P.support ⊆ {x | 0 < τ x}) (hρc : Continuous ρ) {t₀ t₁ T : ℝ} (ht₀ : 0 < t₀)
  (ht₁ : t₀ < t₁) (hρ : ∀ t < t₁, ρ t = 0) (hT : t₀ ≤ T) (hK : IsCompact {x | τ x ≤ T})
  (ht : IsTwist e q) (ht' : IsTwist f q) (ha : IsConnection I q a)
include hP h hτ hP0 hρc ht₀ ht₁ hρ hT hK ht ht' ha

/-- **The mixed part** of the exterior derivative is bounded by the equation and the slice term. -/
theorem mixed_le (hac : ∀ i, HasCompactSupport (a i)) (haT : ∀ i, tsupport (a i) ⊆ {x | τ x ≤ T}) :
    3 / 4 * ((∫ x in {x | τ x ≤ t₀}, ∑ i : Fin 3, ‖extDeriv he a 0 i.succ x‖ ^ 2 ∂frameVolume e) +
        ∫ t in t₀..T, ∫ y, ∑ i : Fin 3, ‖extDeriv (isLocalFrameOn_cylinderFrame hf)
          (productForm R j a) 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f) ≤
      (∫ x in {x | τ x ≤ T}, ∑ i, ‖selfDual (fun k l => extDeriv he a k l x) i +
          P.deriv 0 a i x‖ ^ 2 ∂frameVolume e) -
        ∫ t in t₀..T, ρ t * ∫ y, ∑ i : Fin 3,
          ⟪S.deriv 0 (fun i y => productForm R j a i.succ (t, y)) i y,
            extDeriv (isLocalFrameOn_cylinderFrame hf) (productForm R j a) 0 i.succ (t, y)⟫
              ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume he
  have has : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i) := fun i => (ha i).1
  have hB := h.isProductPart.isConnectionOver he ht ht' ha
  have hpos : ∀ p : ℝ × N, p.1 ∈ Icc t₀ T → 0 < p.1 := fun p hp => ht₀.trans_le hp.1
  have hEc : ∀ i k, Continuous (extDeriv he a i k) := fun i k =>
    ((isClosedTwoForm_extDeriv he has).contMDiff i k).continuous
  have hDc : Continuous fun x => ∑ i, ‖selfDual (fun k l => extDeriv he a k l x) i +
      P.deriv 0 a i x‖ ^ 2 := continuous_finsetSum _ fun i _ => (((hEc _ _).add (hEc _ _)).add
        (P.contMDiff_deriv i (isConnection_zero _) ha).continuous).norm.pow 2
  have hpc : Continuous fun x => ∑ i : Fin 3,
      ⟪extDeriv he a 0 i.succ x, extDeriv he a (i + 1).succ (i + 2).succ x⟫ :=
    continuous_finsetSum _ fun i _ => (hEc _ _).inner (hEc _ _)
  have hmc : Continuous fun x => ∑ i : Fin 3, ‖extDeriv he a 0 i.succ x‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (hEc _ _).norm.pow 2
  have hcE : ∀ p : ℝ × N, p.1 ∈ Icc t₀ T → ∀ i k, ContinuousAt
      (extDeriv (isLocalFrameOn_cylinderFrame hf) (productForm R j a) i k) p := fun p hp i k =>
    hB.continuousAt_extDeriv hf isOpen_Ioi (hpos p hp) i k
  have hc1 : ∀ p : ℝ × N, p.1 ∈ Icc t₀ T → ContinuousAt (fun p => ∑ i : Fin 3,
      ‖extDeriv (isLocalFrameOn_cylinderFrame hf) (productForm R j a) 0 i.succ p‖ ^ 2) p :=
    fun p hp => tendsto_finsetSum _ fun i _ => Filter.Tendsto.pow (hcE p hp 0 i.succ).norm 2
  have hc2 : ∀ p : ℝ × N, p.1 ∈ Icc t₀ T → ContinuousAt (fun p : ℝ × N => ∑ i : Fin 3,
      ⟪S.deriv 0 (fun i y => productForm R j a i.succ (p.1, y)) i p.2,
        extDeriv (isLocalFrameOn_cylinderFrame hf) (productForm R j a) 0 i.succ p⟫) p :=
    fun p hp => tendsto_finsetSum _ fun i _ =>
      (hB.continuousAt_deriv isOpen_Ioi S (hpos p hp) i).inner (hcE p hp 0 i.succ)
  have hc3 : ∀ p : ℝ × N, p.1 ∈ Icc t₀ T → ContinuousAt (fun p : ℝ × N => ρ p.1 * ∑ i : Fin 3,
      ⟪S.deriv 0 (fun i y => productForm R j a i.succ (p.1, y)) i p.2,
        extDeriv (isLocalFrameOn_cylinderFrame hf) (productForm R j a) 0 i.succ p⟫) p :=
    fun p hp => (hρc.comp continuous_fst).continuousAt.mul (hc2 p hp)
  -- the integral of the product
  have hE0 : ∀ x, T < τ x → ∀ i k, extDeriv he a i k x = 0 := fun x hx i k => by
    refine (extDeriv_congr he (b := 0) (fun i => notMem_tsupport_iff_eventuallyEq.1 fun h =>
      (show τ x ≤ T from haT i h).not_gt hx) i k).trans ?_
    have h0 : ∀ k, frameDeriv e k (0 : M → ℍ[ℝ]) x = 0 := fun k => frameDeriv_fun_const e k 0 x
    simp [extDeriv, h0]
  have h1 : ∫ x in {x | τ x ≤ T}, ∑ i : Fin 3,
      ⟪extDeriv he a 0 i.succ x, extDeriv he a (i + 1).succ (i + 2).succ x⟫ ∂frameVolume e = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_]
    · exact integral_inner_extDeriv_eq_zero he has hac
    · simp [hE0 x (not_le.1 hx)]
  have h2 := h.setIntegral_le_of_forall hf he hτ ht₀ hT hK (hpc.sub hDc)
    (u := fun x => -(3 / 4) * ∑ i : Fin 3, ‖extDeriv he a 0 i.succ x‖ ^ 2)
    (continuous_const.mul hmc)
    (fun p hp => (continuousAt_const (y := -(3 / 4 : ℝ)).mul (hc1 p hp)).sub (hc3 p hp))
    (fun x hx => ?_) fun p hp => ?_
  · simp only [Pi.sub_apply, Pi.mul_apply] at h2
    rw [integral_sub (hpc.continuousOn.integrableOn_compact hK)
      (hDc.continuousOn.integrableOn_compact hK), h1, integral_const_mul,
      integral_sub ((integrable_restrict_prod hf hc1).const_mul _)
        (integrable_restrict_prod hf hc3), integral_const_mul, integral_restrict_prod_eq hf hT hc1,
      integral_restrict_prod_eq hf hT hc3] at h2
    dsimp only at h2
    simp only [integral_const_mul] at h2
    linarith
  · have h3 := sum_inner_le_of_selfDual (F := fun k l => extDeriv he a k l x)
      fun i => P.deriv 0 a i x
    have h4 : ∀ i, P.deriv 0 a i x = 0 := fun i =>
      hP.deriv_eq_zero h he hτ hP0 hρ (isConnection_zero _) ha (hx.trans_lt ht₁) i
    simp only [h4, inner_zero_left, Finset.sum_const_zero, sub_zero] at h3
    simp only [h4, Pi.sub_apply]
    linarith
  · have h4 := sum_inner_le_of_selfDual (F := fun k l =>
      extDeriv (isLocalFrameOn_cylinderFrame hf) (productForm R j a) k l p)
      fun i => ρ p.1 • S.deriv 0 (fun i y => productForm R j a i.succ (p.1, y)) i p.2
    have h5 := sum_inner_rotated (h.turn_mem p.2) fun i k => extDeriv_swap he a i k (j p)
    simp only [← h.extDeriv_productForm hf he (hpos p hp)
      (fun i => (has i).mdifferentiable (by simp) _)] at h5
    simp only [hP.selfDual_add h hf he ha (hpos p hp), sum_norm_selfDualTurn_sq (h.turn_mem p.2),
      h5, real_inner_smul_left, ← Finset.mul_sum] at h4
    simp only [Pi.sub_apply, Pi.mul_apply]
    linarith

omit hρc in
omit [SigmaCompactSpace M] in
/-- **The exterior derivative** is bounded by its mixed part, the equation and the slice term. -/
theorem setIntegral_sum_norm_sq_le (hρ1 : ∀ t, |ρ t| ≤ 1) :
    ∫ x in {x | τ x ≤ T}, ∑ i, ∑ k, ‖extDeriv he a i k x‖ ^ 2 ∂frameVolume e ≤
      8 * ((∫ x in {x | τ x ≤ t₀}, ∑ i : Fin 3, ‖extDeriv he a 0 i.succ x‖ ^ 2 ∂frameVolume e) +
        ∫ t in t₀..T, ∫ y, ∑ i : Fin 3, ‖extDeriv (isLocalFrameOn_cylinderFrame hf)
          (productForm R j a) 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f) +
      6 * (∫ x in {x | τ x ≤ T}, ∑ i, ‖selfDual (fun k l => extDeriv he a k l x) i +
          P.deriv 0 a i x‖ ^ 2 ∂frameVolume e) +
        6 * ∫ t in t₀..T, ∫ y, ∑ i, ‖S.deriv 0 (fun i y => productForm R j a i.succ (t, y)) i y‖ ^ 2
          ∂frameVolume f := by
  have := isLocallyFiniteMeasure_frameVolume he
  have has : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i) := fun i => (ha i).1
  have hB := h.isProductPart.isConnectionOver he ht ht' ha
  have hpos : ∀ p : ℝ × N, p.1 ∈ Icc t₀ T → 0 < p.1 := fun p hp => ht₀.trans_le hp.1
  have hEc : ∀ i k, Continuous (extDeriv he a i k) := fun i k =>
    ((isClosedTwoForm_extDeriv he has).contMDiff i k).continuous
  have hDc : Continuous fun x => 6 * ∑ i, ‖selfDual (fun k l => extDeriv he a k l x) i +
      P.deriv 0 a i x‖ ^ 2 := continuous_const.mul (continuous_finsetSum _ fun i _ =>
    (((hEc _ _).add (hEc _ _)).add
      (P.contMDiff_deriv i (isConnection_zero _) ha).continuous).norm.pow 2)
  have hsc : Continuous fun x => ∑ i, ∑ k, ‖extDeriv he a i k x‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => (hEc i k).norm.pow 2
  have hmc : Continuous fun x => ∑ i : Fin 3, ‖extDeriv he a 0 i.succ x‖ ^ 2 :=
    continuous_finsetSum _ fun i _ => (hEc _ _).norm.pow 2
  have hc1 : ∀ p : ℝ × N, p.1 ∈ Icc t₀ T → ContinuousAt (fun p => ∑ i : Fin 3,
      ‖extDeriv (isLocalFrameOn_cylinderFrame hf) (productForm R j a) 0 i.succ p‖ ^ 2) p :=
    fun p hp => tendsto_finsetSum _ fun i _ =>
      Filter.Tendsto.pow (hB.continuousAt_extDeriv hf isOpen_Ioi (hpos p hp) 0 i.succ).norm 2
  have hc2 : ∀ p : ℝ × N, p.1 ∈ Icc t₀ T → ContinuousAt (fun p : ℝ × N => ∑ i : Fin 3,
      ‖S.deriv 0 (fun i y => productForm R j a i.succ (p.1, y)) i p.2‖ ^ 2) p :=
    fun p hp => tendsto_finsetSum _ fun i _ =>
      Filter.Tendsto.pow (hB.continuousAt_deriv isOpen_Ioi S (hpos p hp) i).norm 2
  have h2 := h.setIntegral_le_of_forall hf he hτ ht₀ hT hK (hsc.sub hDc)
    (u := fun x => 8 * ∑ i : Fin 3, ‖extDeriv he a 0 i.succ x‖ ^ 2) (continuous_const.mul hmc)
    (fun p hp => (continuousAt_const (y := (8 : ℝ)).mul (hc1 p hp)).add
      (continuousAt_const (y := (6 : ℝ)).mul (hc2 p hp))) (fun x hx => ?_) fun p hp => ?_
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply] at h2
    rw [integral_sub (hsc.continuousOn.integrableOn_compact hK)
      (hDc.continuousOn.integrableOn_compact hK), integral_const_mul, integral_const_mul,
      integral_add ((integrable_restrict_prod hf hc1).const_mul _)
        ((integrable_restrict_prod hf hc2).const_mul _),
      integral_const_mul, integral_const_mul, integral_restrict_prod_eq hf hT hc1,
      integral_restrict_prod_eq hf hT hc2] at h2
    linarith
  · have h3 := sum_norm_sq_le_of_selfDual (fun i k => extDeriv_swap he a i k x)
      fun i => P.deriv 0 a i x
    have h4 : ∀ i, P.deriv 0 a i x = 0 := fun i =>
      hP.deriv_eq_zero h he hτ hP0 hρ (isConnection_zero _) ha (hx.trans_lt ht₁) i
    simp only [h4, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero, add_zero] at h3
    simp only [h4, Pi.sub_apply, add_zero]
    linarith
  · have h4 := sum_norm_sq_le_of_selfDual (fun i k => extDeriv_swap
      (isLocalFrameOn_cylinderFrame hf) (productForm R j a) i k p)
      fun i => ρ p.1 • S.deriv 0 (fun i y => productForm R j a i.succ (p.1, y)) i p.2
    have h5 := sum_norm_rotated_sq (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem p.2)).1
      fun i k => extDeriv he a i k (j p)
    simp only [← h.extDeriv_productForm hf he (hpos p hp)
      (fun i => (has i).mdifferentiable (by simp) _)] at h5
    simp only [hP.selfDual_add h hf he ha (hpos p hp), sum_norm_selfDualTurn_sq (h.turn_mem p.2),
      h5, norm_smul, mul_pow, ← Finset.mul_sum] at h4
    have h6 : ‖ρ p.1‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hρ1 _)
    have h7 := mul_le_of_le_one_left (Finset.univ.sum_nonneg fun (i : Fin 3) _ => sq_nonneg
      ‖S.deriv 0 (fun i y => productForm R j a i.succ (p.1, y)) i p.2‖) h6
    simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    linarith

omit hρc in
omit [SigmaCompactSpace M] in
/-- **The derivative of the whole term** is bounded by that of the slice term. -/
theorem setIntegral_sum_norm_deriv_sq_le (he : IsLocalFrameOn I E ∞ e univ)
    (hρ1 : ∀ t, |ρ t| ≤ 1) :
    ∫ x in {x | τ x ≤ T}, ∑ i, ‖P.deriv 0 a i x‖ ^ 2 ∂frameVolume e ≤
      ∫ t in t₀..T, ∫ y, ∑ i, ‖S.deriv 0 (fun i y => productForm R j a i.succ (t, y)) i y‖ ^ 2
        ∂frameVolume f := by
  have hB := h.isProductPart.isConnectionOver he ht ht' ha
  have hcS : ∀ p : ℝ × N, p.1 ∈ Icc t₀ T → ContinuousAt (fun p : ℝ × N =>
      ∑ i, ‖S.deriv 0 (fun i y => productForm R j a i.succ (p.1, y)) i p.2‖ ^ 2) p := fun p hp =>
    tendsto_finsetSum Finset.univ fun i _ => Filter.Tendsto.pow
      (hB.continuousAt_deriv isOpen_Ioi S (ht₀.trans_le hp.1) i).norm 2
  have h1 := h.setIntegral_le_of_forall hf he hτ ht₀ hT hK
    (F := fun x => ∑ i, ‖P.deriv 0 a i x‖ ^ 2) (u := fun _ => 0)
    (continuous_finsetSum _ fun i _ =>
      (P.contMDiff_deriv i (isConnection_zero _) ha).continuous.norm.pow 2)
    continuous_const hcS (fun x hx => ?_) fun p hp => ?_
  · rwa [integral_zero, zero_add, integral_restrict_prod_eq hf hT hcS] at h1
  · refine (Finset.sum_eq_zero fun i _ => ?_).le
    rw [hP.deriv_eq_zero h he hτ hP0 hρ (isConnection_zero _) ha (hx.trans_lt ht₁) i, norm_zero,
      zero_pow two_ne_zero]
  · show ∑ i, ‖P.deriv 0 a i (j p)‖ ^ 2 ≤ _
    rw [← sum_norm_selfDualTurn_sq (h.turn_mem p.2)]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [hP.deriv_zero_eq ha (ht₀.trans_le hp.1) p.2, norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 _)

end Perturbation.IsEndTerm

end FurtherProofs.PropertyP
