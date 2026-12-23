/-
Bounds for the derivative of perturbations that act slice by slice.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Dimension.CommonEnds

/-!
# The norm of the derivative of the perturbations

A neck may cover the whole four-manifold, and the perturbations of a family of equations may act on
bounded fields slice by slice.  If their derivatives are small at all slices of a field, then the
derivative of the perturbations of the family at this field is a small operator.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_isTermDeriv_norm_le`: one neck.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_isTermDeriv_norm_le_card`: several necks.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MonopoleFloer MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {u w : M → PairSpace}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : S.Family Λ} {l : Λ} (N : S.Neck)
  {p : ℝ → MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}

/-- The derivative of perturbations that act slice by slice. -/
private theorem Family.hasDerivAt_term (hp : ∀ t, IsSmoothMap (p t)) (hPp : ∀ v,
      S.theory.IsField v → ∀ t ∈ N.times, ∀ y, P.term l v (N.map (t, y)) =
        N.datum.pathEquiv (0, fun _ => p t (N.slice v t)) (t, y)) (hu : S.theory.IsField u)
    (hw : S.pairs.IsSmooth w) {t : ℝ} (ht : t ∈ N.times) (y : N.datum.Slice) :
    HasDerivAt (fun s : ℝ => P.term l (u + s • w) (N.map (t, y))) (N.datum.pathEquiv
      (0, fun _ => fieldDerivative (p t) ![N.slice w t] (N.slice u t)) (t, y)) 0 := by
  obtain ⟨Q, hQ, h1⟩ := P.exists_isCompact_term_eq l (isCompact_singleton (x := N.map (t, y)))
  have hc : IsCompact (N.map '' ({t} ×ˢ univ)) :=
    (isCompact_singleton.prod isCompact_univ).image_of_continuousOn (N.map.continuousOn.mono
      (N.source_map ▸ prod_mono_left (singleton_subset_iff.2 ht)))
  obtain ⟨θ, hθ, hθc, hθ1⟩ := T.exists_isBoundedCutoff (hQ.union hc)
  -- the variation may be cut off
  obtain ⟨w', hw'⟩ : ∃ w', w' = fun x => θ x • w x := ⟨_, rfl⟩
  have h2 {x : M} (hx : x ∈ Q ∪ N.map '' ({t} ×ˢ univ)) : w' x = w x :=
    (congrFun hw' x).trans ((congrArg (· • w x) (hθ1 x hx).self_of_nhds).trans (one_smul ℝ _))
  have hw's : S.pairs.IsSmooth w' := hw' ▸ hw.smul hθ.1
  have h3 (s : ℝ) : S.theory.IsField (u + s • w') := by
    obtain ⟨C, hC⟩ := hu.2
    obtain ⟨K, hK⟩ := HasCompactSupport.exists_bound_of_continuous
      (HasCompactSupport.norm (hθc.mono fun x hx h => hx (by simp [hw', h]))) hw's.continuous_norm
    refine ⟨hu.1.add (hw's.const_smul s), C + ‖s‖ * K, fun x => (norm_add_le _ _).trans
      (add_le_add (hC x) ((norm_smul s (w' x)).trans_le (mul_le_mul_of_nonneg_left ?_
        (norm_nonneg s))))⟩
    simpa using hK x
  have h4 : N.slice w' t = N.slice w t :=
    N.slice_congr fun y => h2 (.inr ⟨(t, y), ⟨rfl, trivial⟩, rfl⟩)
  obtain ⟨L, hL⟩ := SliceDatum.exists_pathEquiv_eq (D := N.datum) (t, y)
  have h5 (s : ℝ) : P.term l (u + s • w) (N.map (t, y)) =
      L ((p t (N.slice u t + s • N.slice w t)).1 y, (p t (N.slice u t + s • N.slice w t)).2 y) := by
    rw [h1 _ rfl _ (u + s • w') fun z hz => by simp [h2 (.inl hz)], hPp _ (h3 s) t ht, hL,
      N.slice_add_smul, h4]
  have h6 := (hp t).hasDerivAt_line (N.isSmoothField_slice hu.1 ht) (N.isSmoothField_slice hw ht) y
  simp only [h5, hL]
  exact L.hasFDerivAt.comp_hasDerivAt _ (h6.1.prodMk h6.2)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M]

/-- Linear maps on smooth sections extend with their bound in square mean. -/
private theorem exists_extension_norm_le (A : S.pairs.smoothSections →ₗ[ℝ] (M → PairSpace))
    (hA : ∀ w, AEStronglyMeasurable (A w) T.volume) {c : ℝ≥0}
    (h : ∀ w, eLpNorm (A w) 2 T.volume ≤ c * eLpNorm w.1 2 T.volume) :
    ∃ B : Lp PairSpace 2 T.volume →L[ℝ] Lp PairSpace 2 T.volume, (∀ (J : S.pairs.jets) w
      (hJ : S.pairs.IsJet J.1 w), B (S.pairs.jetValue J) =ᵐ[T.volume] A ⟨w, J, hJ⟩) ∧ ‖B‖ ≤ c := by
  obtain ⟨B, hB⟩ := S.pairs.exists_extension A hA h
  refine ⟨B, fun J w hJ => ?_, B.opNorm_le_bound (by positivity) fun f => ?_⟩
  · have h3 := hB ⟨w, J, hJ⟩
    rwa [Subtype.ext ((MetricBundle.isJet_smoothJet ⟨w, J, hJ⟩).eq hJ)] at h3
  · refine (S.pairs.denseRange_jetValue.comp S.pairs.denseRange_smoothJet
      S.pairs.jetValue.continuous).induction_on f (isClosed_le (by fun_prop) (by fun_prop))
        fun w => ?_
    have h3 := h w
    rw [← eLpNorm_congr_ae (hB w), ← eLpNorm_congr_ae (MetricBundle.isJet_smoothJet w).fst_ae_eq]
      at h3
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top _)) h3
    rwa [ENNReal.toReal_mul, ENNReal.coe_toReal] at h4

/-- **The derivative of perturbations that act slice by slice** is small if their derivatives at the
slices are. -/
theorem Family.exists_isTermDeriv_norm_le (hN : N.map.target = univ) (hp : ∀ t, IsSmoothMap (p t))
    (hPp : ∀ v, S.theory.IsField v → ∀ t ∈ N.times, ∀ y, P.term l v (N.map (t, y)) =
      N.datum.pathEquiv (0, fun _ => p t (N.slice v t)) (t, y)) (hu : S.theory.IsField u) {c : ℝ≥0}
    (hc : ∀ t ∈ N.times, ∀ x, IsSmoothField x → fieldNorm N.datum.frame 0
      (fieldDerivative (p t) ![x] (N.slice u t)) ≤ c * fieldNorm N.datum.frame 0 x) :
    ∃ B, P.IsTermDeriv l u B ∧ ‖B‖ ≤ 2 * c := by
  choose A hA using fun m => (P.neckTerm m).exists_deriv hu.1
  let A' : S.pairs.smoothSections →ₗ[ℝ] (M → PairSpace) := ∑ m, P.coefficient m l • A m
  have h1 (w : S.pairs.smoothSections) (x : M) :
      HasDerivAt (fun s : ℝ => P.term l (u + s • w.1) x) (A' w x) 0 := by
    refine ((HasDerivAt.fun_sum fun m _ => ((hA m w).2 x).const_smul (P.coefficient m l)).const_add
      _).congr_deriv ?_
    simp [A']
  have hA' (w : S.pairs.smoothSections) : AEStronglyMeasurable (A' w) T.volume :=
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ =>
      (hA m w).1.stronglyMeasurable.aestronglyMeasurable.const_smul (P.coefficient m l)).congr
        (.of_forall fun x => by simp [A'])
  have h2 (w : S.pairs.smoothSections) :
      eLpNorm (A' w) 2 T.volume ≤ (2 * c : ℝ≥0) * eLpNorm w.1 2 T.volume := by
    have hw := w.2.choose_spec.isSmooth
    refine N.eLpNorm_le (hA' w) hw.stronglyMeasurable.aestronglyMeasurable
      (fun x hx => absurd (hN ▸ mem_univ x) hx) fun t ht => ?_
    have hwt := N.isSmoothField_slice hw ht
    exact (N.lintegral_le hw ht (isSmoothField_fieldDerivative (hp t)
      (N.isSmoothField_slice hu.1 ht) hwt) (fun y => (h1 w _).unique
        (Family.hasDerivAt_term N hp hPp hu hw ht y)) (hc t ht _ hwt)).trans_eq (by push_cast; rfl)
  obtain ⟨B, hB, hBc⟩ := exists_extension_norm_le A' hA' h2
  refine ⟨B, fun J w hJ => ?_, hBc⟩
  filter_upwards [hB J w hJ] with x hx
  exact hx ▸ h1 ⟨w, J, hJ⟩ x

/-- **The derivative of perturbations on necks** is small if their derivatives at the slices are. -/
theorem Family.exists_isTermDeriv_norm_le_card {κ : Type*} [Fintype κ] (N : κ → S.NeckTerm)
    {r : M → PairSpace} (hP : ∀ v, P.term l v = r + ∑ k, (N k).term (N k).weight v)
    (hu : S.pairs.IsSmooth u) {c : ℝ≥0} (hc : ∀ k, ∀ t ∈ (N k).times, ∀ x, IsSmoothField x →
      |(N k).weight t| * fieldNorm (N k).datum.frame 0
        (fieldDerivative (N k).datum.perturbation ![x] ((N k).slice u t)) ≤
          c * fieldNorm (N k).datum.frame 0 x) :
    ∃ B, P.IsTermDeriv l u B ∧ ‖B‖ ≤ Fintype.card κ * (2 * c) := by
  choose A hA using fun k => (N k).exists_deriv hu
  have h1 (w : S.pairs.smoothSections) (x : M) :
      HasDerivAt (fun s : ℝ => P.term l (u + s • w.1) x) ((∑ k, A k) w x) 0 := by
    simp only [hP, Pi.add_apply, Finset.sum_apply, LinearMap.sum_apply]
    exact (HasDerivAt.fun_sum fun k _ => (hA k w).2 x).const_add (r x)
  have hm (k) (w : S.pairs.smoothSections) : AEStronglyMeasurable (A k w) T.volume :=
    (hA k w).1.stronglyMeasurable.aestronglyMeasurable
  have h2 (k) (w : S.pairs.smoothSections) :
      eLpNorm (A k w) 2 T.volume ≤ (2 * c : ℝ≥0) * eLpNorm w.1 2 T.volume := by
    have hw := w.2.choose_spec.isSmooth
    refine (N k).eLpNorm_le (hm k w) hw.stronglyMeasurable.aestronglyMeasurable
      (fun x hx => ((hA k w).2 x).unique ?_) fun t ht => ?_
    · simpa only [Neck.term, if_neg hx] using hasDerivAt_const (0 : ℝ) (0 : PairSpace)
    · have hwt := (N k).isSmoothField_slice hw ht
      have hd := isSmoothField_fieldDerivative (N k).datum.isTame.smooth
        ((N k).isSmoothField_slice hu ht) hwt
      refine ((N k).lintegral_le hw ht (isSmoothField_smul hd ((N k).weight t)) (fun y => ?_)
        ?_).trans_eq (by push_cast; rfl)
      · obtain ⟨L, hL⟩ := SliceDatum.exists_pathEquiv_eq (D := (N k).datum) (t, y)
        rw [((hA k w).2 _).unique ((N k).hasDerivAt_term (N k).weight hu hw ht y), hL, hL,
          ← map_smul]
        rfl
      · rw [fieldNorm_smul (N k).datum.isLocalFrameOn 0 hd]
        exact hc k t ht _ hwt
  obtain ⟨B, hB, hBc⟩ := exists_extension_norm_le (∑ k, A k)
    (fun w => by
      rw [LinearMap.sum_apply]
      exact Finset.aestronglyMeasurable_sum Finset.univ fun k _ => hm k w)
    (c := Fintype.card κ * (2 * c)) fun w => by
      rw [LinearMap.sum_apply]
      refine (eLpNorm_sum_le (fun k _ => hm k w) one_le_two).trans
        ((Finset.sum_le_sum fun k _ => h2 k w).trans_eq ?_)
      simp [mul_assoc]
  refine ⟨B, fun J w hJ => ?_, hBc.trans_eq (by push_cast; rfl)⟩
  filter_upwards [hB J w hJ] with x hx
  exact hx ▸ h1 ⟨w, J, hJ⟩ x

end FurtherProofs.MonopoleKnot.SpincBundle
