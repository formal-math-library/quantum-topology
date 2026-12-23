/-
The extended Hessian over a bifold on completions of the smooth pairs.
-/
import Canon.Lemmas.InstantonFloer.Admissible.SobolevSections.SliceNorms
import Canon.Lemmas.InstantonFloer.Webs.CompactParts
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.ScaleNorms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.DecayingPath
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PairComponents
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.ComponentNorms
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The extended Hessian on completions

Over a closed bifold let the smooth pairs of a section and a one-form be completed in a norm which
is equivalent to that of class `L²_k`.  The extended Hessian of the perturbed Chern-Simons function
extends to the completions, with the loss of one order.  A connection is non-degenerate exactly if
this extension is injective.

## Main definitions

* `FurtherProofs.Orbifold.Official.IsPairCompletion`: the completions.
* `FurtherProofs.Orbifold.Official.ExtendsHessian`: extensions of the extended Hessian.

## Main result

* `FurtherProofs.Orbifold.Official.exists_hessian_of_convex`: the extended Hessian, over charts
  with convex domains.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible
open FarTopology.Excision (restrictToCharts)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {K : Set M} {A A' : BifoldAtlas 3 I M K}
  {P : BifoldBundle A} {P' : BifoldBundle A'} {k : ℕ} {E E' : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']

/-- The smooth pairs are dense in the normed space `E`, and its norm is on them equivalent to that
of class `L²_k`. -/
structure IsPairCompletion (k : ℕ) (J : pairForms P →ₗ[ℝ] E) : Prop where
  denseRange : DenseRange J
  exists_enorm_sq_le : ∃ C ∈ compactCovers A, ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ u : pairForms P,
    ‖J u‖ₑ ^ 2 ≤ c * ∑ i ∈ C.1, sliceNormSq k i (C.2 i) u.1 ∧
      ∑ i ∈ C.1, sliceNormSq k i (C.2 i) u.1 ≤ c * ‖J u‖ₑ ^ 2

/-- The map `T` between completions is the extended Hessian on the smooth pairs. -/
def ExtendsHessian {U w : Set M} (g : BifoldMetric A) (π : InstantonWeb.Perturbation A U w)
    (L : SpinLift P (U \ (K ∪ w))) (B : FrameOneForm A) (J : pairForms P →ₗ[ℝ] E)
    (J' : pairForms P →ₗ[ℝ] E') (T : E →L[ℝ] E') : Prop :=
  ∀ u, ∃ v, (∀ i, ∀ x ∈ A.domain i, (extendedHessian g π L B u.1).1 i x = v.1.1 i x ∧
    (extendedHessian g π L B u.1).2 i x = v.1.2 i x) ∧ T (J u) = J' v

omit [NormedSpace ℝ E] [NormedSpace ℝ E'] in
/-- Bounds for the squares of norms are bounds for the norms. -/
private theorem exists_norm_le {α : Type*} {p : α → E} {q : α → E'} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : ∀ u, ‖p u‖ₑ ^ 2 ≤ c * ‖q u‖ₑ ^ 2) : ∃ r : ℝ, ∀ u, ‖p u‖ ≤ r * ‖q u‖ := by
  refine ⟨√c.toReal, fun u => ?_⟩
  have h1 := ENNReal.toReal_mono (by finiteness) (h u)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, toReal_enorm, toReal_enorm] at h1
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (h1.trans_eq ?_)
  rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]

namespace IsPairCompletion

variable {J : pairForms P →ₗ[ℝ] E} [T2Space M]

/-- The norm is equivalent to those of all covers. -/
private theorem exists_of_mem (h : IsPairCompletion k J)
    {C : Finset A.Index × (A.Index → Set (Coord 3))} (hC : C ∈ compactCovers A) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ u : pairForms P, ‖J u‖ₑ ^ 2 ≤ c * ∑ i ∈ C.1, sliceNormSq k i (C.2 i) u.1 ∧
      ∑ i ∈ C.1, sliceNormSq k i (C.2 i) u.1 ≤ c * ‖J u‖ₑ ^ 2 := by
  obtain ⟨D, hD, c, hc, h1⟩ := h.exists_enorm_sq_le
  have hle {C D : Finset A.Index × (A.Index → Set (Coord 3))} (hC : C ∈ compactCovers A)
      (hD : D ∈ compactCovers A) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ u ∈ pairForms P,
        ∑ i ∈ C.1, sliceNormSq k i (C.2 i) u ≤ c * ∑ i ∈ D.1, sliceNormSq k i (D.2 i) u := by
    have h (i) (hi : i ∈ C.1) := exists_sliceNormSq_le P hD (hC.1 i hi).1 (hC.1 i hi).2 k
    choose! a ha h using h
    refine ⟨∑ i ∈ C.1, a i, ENNReal.sum_ne_top.2 ha, fun u hu => ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => h i hi u hu
  obtain ⟨a, ha, h2⟩ := hle hD hC
  obtain ⟨b, hb, h3⟩ := hle hC hD
  refine ⟨c * a + b * c, by finiteness, fun u => ⟨(h1 u).1.trans ?_, (h3 u u.2).trans ?_⟩⟩
  · refine (mul_le_mul_right (h2 u u.2) c).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_self_add _
  · refine (mul_le_mul_right (h1 u).2 b).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left le_add_self _

/-- Isomorphic spaces of pairs with equal norms have the same completions. -/
theorem comp_equiv (h : IsPairCompletion k J) (e : pairForms P' ≃ₗ[ℝ] pairForms P)
    (he : ∃ C ∈ compactCovers A, ∃ C' ∈ compactCovers A', ∀ u : pairForms P',
      ∑ i ∈ C.1, sliceNormSq k i (C.2 i) (e u).1 = ∑ i ∈ C'.1, sliceNormSq k i (C'.2 i) u.1) :
    IsPairCompletion k (J ∘ₗ e.toLinearMap) := by
  obtain ⟨C, hC, C', hC', he⟩ := he
  obtain ⟨c, hc, h1⟩ := h.exists_of_mem hC
  refine ⟨?_, C', hC', c, hc, fun u => he u ▸ h1 (e u)⟩
  rw [DenseRange, LinearMap.coe_comp, LinearEquiv.coe_coe, e.surjective.range_comp]
  exact h.denseRange

end IsPairCompletion

variable [CompactSpace M] [T2Space M] (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The square of the norm of the derivatives of a pair up to the order `m`. -/
private def orderNormSq [MeasurableSpace M] [BorelSpace M] (m : ℕ) (u : pairForms P) : ℝ≥0∞ :=
  ∫⁻ x, (quaternionBundle g ho hA hB).imaginaryPairs.orderSize m (pairEquiv g ho hA hB u) x ^ 2
    ∂(metricFrame g ho hA).volume

/-- The norms of a pair over a cover are those of its derivatives. -/
private theorem exists_orderNormSq_le [MeasurableSpace M] [BorelSpace M]
    {C : Finset A.Index × (A.Index → Set (Coord 3))} (hC : C ∈ compactCovers A) (m : ℕ) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ u : pairForms P,
      ∑ i ∈ C.1, sliceNormSq m i (C.2 i) u.1 ≤ c * orderNormSq g ho hA hB m u ∧
        orderNormSq g ho hA hB m u ≤ c * ∑ i ∈ C.1, sliceNormSq m i (C.2 i) u.1 := by
  have hs (u : pairForms P) := (pairEquiv g ho hA hB u).isSmooth
  have hr (i) (z) (hz : z ∈ A.domain i) := isReadAt_toPair g ho hA hB (P := P) hz
  have h1 (i) (hi : i ∈ C.1) := MetricBundle.exists_lintegral_components_le (μ := volume)
    (hC.1 i hi).1 (fun z hz => hr i z ((hC.1 i hi).2 hz)) hs m
  choose! a ha using h1
  obtain ⟨t, D, hD, hDt⟩ := exists_compactParts A
  have h2 (i) := MetricBundle.exists_lintegral_orderSize_le (μ := volume) (A.isOpen_domain i)
    (hD i).1 (hD i).2 (hr i) hs m
  choose D' hD' hD'' b hb using h2
  have h3 (i) := exists_sliceNormSq_le P hC (hD'' i) (hD' i) m
  choose d hd hd' using h3
  refine ⟨∑ i ∈ C.1, (a i : ℝ≥0∞) + ∑ i ∈ t, b i * d i, ENNReal.add_ne_top.2
    ⟨ENNReal.sum_ne_top.2 fun i _ => ENNReal.coe_ne_top, ENNReal.sum_ne_top.2 fun i _ =>
      ENNReal.mul_ne_top ENNReal.coe_ne_top (hd i)⟩, fun u => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (mul_le_mul_left le_self_add _)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => le_trans (Finset.sum_le_sum fun l _ =>
      lintegral_mono_set (subset_inter subset_rfl fun _ _ => mem_univ _))
        ((ha i hi u univ MeasurableSet.univ).trans_eq ?_)
    rw [setLIntegral_univ]
    rfl
  · refine le_trans ?_ (mul_le_mul_left le_add_self _)
    have h4 : (univ : Set (Bifold A)) ⊆ ⋃ i : t, (fun z => (A.chart i z : Bifold A)) '' D i :=
      fun p _ => by
        obtain ⟨i, hi, x, hx, e⟩ := hDt p
        exact mem_iUnion.2 ⟨⟨i, hi⟩, x, hx, e⟩
    rw [orderNormSq, ← setLIntegral_univ, Finset.sum_mul, ← Finset.sum_coe_sort]
    refine ((lintegral_mono_set h4).trans (lintegral_iUnion_le _ _)).trans
      ((tsum_fintype _).trans_le (Finset.sum_le_sum fun i _ => ?_))
    rw [mul_assoc]
    refine (lintegral_mono_set (subset_inter subset_rfl fun _ _ => mem_univ _)).trans
      ((hb i u univ MeasurableSet.univ).trans (mul_le_mul_right (le_trans (Finset.sum_le_sum
        fun l _ => lintegral_mono_set inter_subset_left) (hd' i u.1 u.2)) _))

/-- The norm of a completion is that of the derivatives. -/
private theorem IsPairCompletion.exists_orderNormSq_le [MeasurableSpace M] [BorelSpace M]
    {J : pairForms P →ₗ[ℝ] E} (h : IsPairCompletion k J) : ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ ∀ u,
      ‖J u‖ₑ ^ 2 ≤ c * orderNormSq g ho hA hB k u ∧
        orderNormSq g ho hA hB k u ≤ c * ‖J u‖ₑ ^ 2 := by
  obtain ⟨C, hC, c, hc, h1⟩ := h.exists_enorm_sq_le
  obtain ⟨d, hd, h2⟩ := Official.exists_orderNormSq_le g ho hA hB hC k
  refine ⟨c * d, by finiteness, fun u => ⟨?_, ?_⟩⟩
  · rw [mul_assoc]
    exact (h1 u).1.trans (mul_le_mul_right (h2 u).1 c)
  · rw [mul_comm c, mul_assoc]
    exact (h2 u).2.trans (mul_le_mul_right (h1 u).2 d)

include ho hA in
/-- **The extended Hessian on completions**, over charts with convex domains. -/
theorem exists_hessian_of_convex [IsManifold I ∞ M] [BoundarylessManifold I M] [CompleteSpace E']
    {U w : Set M} {π : InstantonWeb.Perturbation A U w} {L : SpinLift P (U \ (K ∪ w))}
    (hB : P.IsConnection B) {J : pairForms P →ₗ[ℝ] E} {J' : pairForms P →ₗ[ℝ] E'}
    (hJ : IsPairCompletion (k + 1) J) (hJ' : IsPairCompletion k J') :
    ∃ T : E →L[ℝ] E', ExtendsHessian g π L B J J' T ∧
      (IsNondegenerate g π L B ↔ Function.Injective T) := by
  borelize M
  obtain ⟨S, -, hS⟩ := exists_isSmoothTerm g ho hA (π := π) (L := L) hB
  have hB0 := isConnection_toForm g ho hA hB (isOneForm_sub hB hB)
  obtain ⟨c, hc, h1⟩ := hJ.exists_orderNormSq_le g ho hA hB
  obtain ⟨c', hc', h2⟩ := hJ'.exists_orderNormSq_le g ho hA hB
  obtain ⟨⟨a, ha⟩, hker⟩ := S.exists_lintegral_orderSize_hessian_le hB0 k
  set e := pairEquiv g ho hA hB
  let D : pairForms P →ₗ[ℝ] pairForms P :=
    e.symm.toLinearMap ∘ₗ S.hessian hB0 ∘ₗ e.toLinearMap
  have hD (u : pairForms P) : e (D u) = S.hessian hB0 (e u) := e.apply_symm_apply _
  have hN (m : ℕ) {v : SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs}
      {u : pairForms P} (h : e u = v) : orderNormSq g ho hA hB m u = ∫⁻ x,
        (quaternionBundle g ho hA hB).imaginaryPairs.orderSize m v x ^ 2
          ∂(metricFrame g ho hA).volume := by
    rw [← h]
    rfl
  have h3 (u : pairForms P) : orderNormSq g ho hA hB k (D u) ≤
      a * orderNormSq g ho hA hB (k + 1) u := (hN k (hD u)).trans_le (ha (e u))
  have h4 (u : pairForms P) : ‖J' (D u)‖ₑ ^ 2 ≤ c' * a * c * ‖J u‖ₑ ^ 2 := by
    rw [mul_assoc, mul_assoc]
    exact (h2 _).1.trans (mul_le_mul_right ((h3 u).trans (mul_le_mul_right (h1 u).2 _)) _)
  obtain ⟨r, hr⟩ := exists_norm_le (by finiteness) h4
  have hT (u : pairForms P) : (J' ∘ₗ D).extendOfNorm J (J u) = J' (D u) :=
    LinearMap.extendOfNorm_eq hJ.denseRange ⟨r, hr⟩ u
  refine ⟨(J' ∘ₗ D).extendOfNorm J, fun u => ⟨D u, fun i x hx => ?_, hT u⟩, fun hn => ?_, fun hi =>
    (isNondegenerate_iff g ho hA hB hS hB).2 fun v hv => ?_⟩
  · have h5 : restrictToCharts (extendedHessian g π L B u.1) = (D u).1 := Eq.trans (congrArg
      (fun v : pairForms P => restrictToCharts (extendedHessian g π L B v.1))
        (e.symm_apply_apply u).symm) (restrictToCharts_extendedHessian g ho hA hB hS hB (e u))
    rw [← h5, restrictToCharts_eq_indicator]
    exact ⟨(indicator_of_mem hx _).symm, (indicator_of_mem hx _).symm⟩
  · obtain ⟨b, hb⟩ := hker fun v hv => (isNondegenerate_iff g ho hA hB hS hB).1 hn v fun p =>
      congrArg Subtype.val (DFunLike.congr_fun hv p)
    have h5 (u : pairForms P) : ‖J u‖ₑ ^ 2 ≤ c * b * c' * ‖J' (D u)‖ₑ ^ 2 := by
      rw [mul_assoc, mul_assoc]
      exact (h1 u).1.trans (mul_le_mul_right ((hb (e u)).trans (mul_le_mul_right
        ((hN k (hD u)).symm.trans_le (h2 _).2) _)) _)
    obtain ⟨r', hr'⟩ := exists_norm_le (by finiteness) h5
    refine (injective_iff_map_eq_zero _).2 fun x hx => norm_le_zero_iff.1 ?_
    have h6 := hJ.denseRange.induction_on
      (p := fun x => ‖x‖ ≤ r' * ‖(J' ∘ₗ D).extendOfNorm J x‖) x
        (isClosed_le continuous_norm (by fun_prop)) fun u => (hr' u).trans_eq (by rw [hT])
    rwa [hx, norm_zero, mul_zero] at h6
  · have h5 : S.hessian hB0 v = 0 := DFunLike.ext _ _ fun p => Subtype.ext (hv p)
    have h6 : J (e.symm v) = 0 := hi <| (hT _).trans <| Eq.trans (congrArg J' (e.injective
      ((hD _).trans (by rw [e.apply_symm_apply, h5, map_zero])))) ((map_zero J').trans
        (map_zero _).symm)
    have h7 := (h1 (e.symm v)).2
    rw [h6, enorm_zero, zero_pow two_ne_zero, mul_zero, hN _ (e.apply_symm_apply v)] at h7
    have h8 : ‖v‖ₑ ^ 2 = ∫⁻ x, ‖v x‖ₑ ^ 2 ∂(metricFrame g ho hA).volume := by
      rw [← v.eLpNorm_eq]
      simpa using eLpNorm_nnreal_pow_eq_lintegral (μ := (metricFrame g ho hA).volume) (f := v)
        (p := 2) two_ne_zero
    have h9 := h8.trans_le ((lintegral_mono fun x => pow_le_pow_left'
      (MetricBundle.enorm_le_orderSize _ (k + 1) v x) 2).trans h7)
    simpa using h9

end FurtherProofs.Orbifold.Official
