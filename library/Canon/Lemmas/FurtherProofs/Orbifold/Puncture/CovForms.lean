/-
Limits of covariant derivatives on four-orbifolds without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PartialCutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.CovForms
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.EndGap
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.CurvatureFamily

/-!
# Covariant derivatives without finitely many points

On a four-orbifold without finitely many points the square integrable one-forms are fewer, since the
metric has ends in the place of the points.  If one of them is a limit of covariant derivatives of
test sections on the orbifold with the points, it is such a limit without the points, too: on the
slices near the points the sections are bounded by their covariant derivatives, so they can be cut
off there.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.mem_closure_covForms`
-/

open scoped ENNReal NNReal Quaternion Topology
open Set Filter MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm formMap re_apply_of_map_mul toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

/-- The covariant derivative of a test section as a square integrable form. -/
private theorem IsTest.exists_mem_covForms {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
    {T : MetricFrame I M n} {F : QuaternionBundle T} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) {φ : M → ℍ[ℝ]} (hφ : F.IsTest φ) :
    ∃ b ∈ F.covForms A, ∀ᵐ x ∂T.volume, toForm (b x) = F.covForm A φ x := by
  have h1 := (hφ.memLp_covForm (fun K hK => hA.1.memLp_restrict _ hK) 2).continuousLinearMap_comp
    (InstantonKnot.imaginaryPart (n := n))
  have h2 : ∀ᵐ x ∂T.volume, toForm (h1.toLp _ x) = F.covForm A φ x := by
    filter_upwards [h1.coeFn_toLp] with x hx
    rw [hx]
    exact InstantonKnot.toForm_imaginaryPart (re_covForm A (hφ.isSmooth.isDiffAt x) hφ.re_eq_zero)
  exact ⟨_, ⟨φ, hφ, h2⟩, h2⟩

/-- The distance of square integrable forms. -/
private theorem edist_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {n : ℕ}
    {f b : Lp (ImaginaryForm n) 2 μ} {g : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hb : ∀ᵐ x ∂μ, toForm (b x) = g x) :
    edist f b = eLpNorm (fun x => toForm (f x) - g x) 2 μ := by
  rw [Lp.edist_def]
  refine eLpNorm_congr_norm_ae (hb.mono fun x hx => ?_)
  rw [← hx, Pi.sub_apply, ← map_sub, LinearIsometry.norm_map]

namespace Ends.Puncture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M'] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ ι : Type*}
  {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4}
  {T' : MetricFrame I M' 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)

/-- The new ends. -/
private def newEnds (_ : Puncture W' W j q K) : Set M' := ⋃ i, (W'.endAt (.inr i)).map.target

private theorem isOpen_newEnds : IsOpen p.newEnds :=
  isOpen_iUnion fun i => (W'.endAt (.inr i)).map.open_target

private theorem exists_map_inl_eq {y : M'} (hy : 0 < W'.time y) (hy' : y ∉ p.newEnds) :
    ∃ k z, 0 < ε k * z.1 ∧ (W'.endAt (.inl k)).map z = y := by
  obtain ⟨k | i, z, hz, rfl⟩ := W'.isEndSystem.exists_map_eq hy
  · exact ⟨k, z, ((W'.endAt (.inl k)).mem_source_map z).1 hz, rfl⟩
  · exact (hy' (mem_iUnion.2 ⟨i, (W'.endAt (.inr i)).map.map_source hz⟩)).elim

/-- The other ends are open. -/
private theorem isOpen_diff_newEnds : IsOpen ({y | 0 < W'.time y} \ p.newEnds) := by
  convert isOpen_iUnion fun k => (W'.endAt (.inl k)).map.open_target using 1
  refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun k y hy => ?_)
  · obtain ⟨k, z, hz, rfl⟩ := p.exists_map_inl_eq hy.1 hy.2
    exact mem_iUnion.2 ⟨k, (W'.endAt (.inl k)).map.map_source
      (((W'.endAt (.inl k)).mem_source_map z).2 hz)⟩
  · refine ⟨W'.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨.inl k, hy⟩), fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (W'.isEndSystem.disjoint (Sum.inl_ne_inr : Sum.inl k ≠ .inr i)) hy hi

/-- The times on the other ends agree. -/
private theorem time_eq {y : M'} (hy : 0 < W'.time y) (hy' : y ∉ p.newEnds) :
    W.time (j y) = W'.time y := by
  obtain ⟨k, z, hz, rfl⟩ := p.exists_map_inl_eq hy hy'
  rw [p.apply_inl k z hz]
  exact (W.isEndSystem.apply_map k z (((W.endAt k).mem_source_map z).2 hz)).trans
    (W'.isEndSystem.apply_map (.inl k) z (((W'.endAt (.inl k)).mem_source_map z).2 hz)).symm

variable [I.Boundaryless] {φ : M → ℍ[ℝ]}

/-- Smooth sections without the points. -/
private theorem isSmooth_turn_symm (hφ : F.IsSmooth φ) :
    F'.IsSmooth fun y => (p.turn y).symm (φ (j y)) :=
  MetricBundle.isSmooth_iff.2 fun y => p.isBundleMap.isSmoothAt_comp
    (p.source_eq ▸ mem_univ y) (hφ.isSmoothAt _)

/-- **Test sections without the points**, if they are cut off on the new ends. -/
private theorem isTest_smul [T2Space M'] (hφ : F.IsTest φ) {θ : M' → ℝ} (hθ : IsSmoothFunction I θ)
    {R : ℝ} (h0 : ∀ y ∈ p.newEnds, R ≤ W'.time y → θ y = 0) :
    F'.IsTest fun y => θ y • (p.turn y).symm (φ (j y)) where
  isSmooth := MetricBundle.IsSmooth.smul hθ (p.isSmooth_turn_symm hφ.isSmooth)
  hasCompactSupport := by
    obtain ⟨S, hS⟩ := (hφ.hasCompactSupport.isCompact.image
      W.isEndSystem.contMDiff.continuous).bddAbove
    refine .intro (W'.isEndSystem.isCompact_le (max (max R S) 0)) fun y hy => ?_
    obtain ⟨h1, h2⟩ := max_lt_iff.1 (not_le.1 (show ¬W'.time y ≤ _ from hy))
    by_cases hy' : y ∈ p.newEnds
    · rw [h0 y hy' ((le_max_left R S).trans h1.le), zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport (f := φ) fun h => ?_, map_zero, smul_zero]
      refine ((le_max_right R S).trans_lt h1).not_ge ?_
      exact (p.time_eq h2 hy').symm.trans_le (hS (mem_image_of_mem _ h))
  re_eq_zero y := by
    rw [Quaternion.re_smul, re_apply_of_map_mul fun a b => ?_, hφ.re_eq_zero, smul_zero]
    exact (p.turn y).injective (by simp [p.isBundleMap.map_mul])

/-- The factor between the lengths is bounded below away from the points. -/
private theorem exists_le_factor (r : ℝ) :
    ∃ c, 0 < c ∧ ∀ y, (y ∈ p.newEnds → W'.time y ≤ r) → c ≤ p.factor y := by
  obtain ⟨c, hc, h1⟩ := (W'.isEndSystem.isCompact_le (max r 0)).exists_forall_le'
    p.continuous_factor.continuousOn (a := 0) fun y _ => p.factor_pos y
  refine ⟨min c 1, lt_min hc zero_lt_one, fun y hy => ?_⟩
  by_cases h2 : j y ∈ K
  · refine (min_le_left _ _).trans (h1 y ?_)
    by_cases h3 : y ∈ p.newEnds
    · exact (hy h3).trans (le_max_left _ _)
    · refine (not_lt.1 fun h4 => ?_ : W'.time y ≤ 0).trans (le_max_right _ _)
      exact (p.time_nonpos h2).not_gt (h4.trans_eq (p.time_eq h4 h3).symm)
  · have h3 := congrFun (congrFun (p.matrix_mul_transpose y) 0) 0
    rw [(p.eq_of_notMem h2).2.1, Matrix.transpose_one, mul_one, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h3
    exact (min_le_right _ _).trans_eq
      ((pow_eq_one_iff_of_nonneg (p.factor_pos y).le two_ne_zero).1 h3.symm).symm

/-- Forms without the points. -/
private def form (y : M') : FormSpace →L[ℝ] FormSpace := formMap (p.matrix y) (p.turn y).symm

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M'] [BorelSpace M']

/-- Test sections are bounded by their derivatives between two times on the new ends. -/
private theorem eLpNorm_indicator_le [J.Boundaryless] [Countable κ] [Countable ι] [T2Space M']
    {A : M' → FormSpace} (hA : F'.IsConnection A) {C : ℝ≥0} {r s : ℝ} (hr : 0 < r)
    (hC : ∀ t, r ≤ t → ∀ i, (N₀ i).bundle.HasGap (fun y => WithLp.toLp 2 fun m : Fin 3 =>
      A ((W'.endAt (.inr i)).map (t, y)) m.succ) C) {v : M' → ℍ[ℝ]} (hv : F'.IsTest v) :
    eLpNorm ((p.newEnds ∩ W'.time ⁻¹' Icc r s).indicator v) 2 T'.volume ≤
      C * eLpNorm ((p.newEnds ∩ W'.time ⁻¹' Icc r s).indicator (F'.covForm A v)) 2 T'.volume := by
  set Z : Set M' := p.newEnds ∩ W'.time ⁻¹' Icc r s
  have hZ : MeasurableSet Z := p.isOpen_newEnds.measurableSet.inter
    (isClosed_Icc.preimage W'.isEndSystem.contMDiff.continuous).measurableSet
  have h1 := PropertyP.eLpNorm_pow_eq_lintegral (Z.indicator v) T'.volume 2
  have h2 := PropertyP.eLpNorm_pow_eq_lintegral (Z.indicator (F'.covForm A v)) T'.volume 2
  have h3 := hv.memLp 2
  have h4 := hv.memLp_covForm (fun K hK => hA.1.memLp_restrict _ hK) 2
  rw [Nat.cast_ofNat] at h1 h2
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [mul_pow, h1, h2, ← ENNReal.coe_pow]
  have h5 : (fun y => ‖Z.indicator v y‖ₑ ^ 2).support ⊆ {y | r / 2 < W'.time y} := fun y hy =>
    (half_lt_self hr).trans_le (by_contra fun h => hy (by
      simp [indicator_of_notMem (show y ∉ Z from fun h' => h h'.2.1)]))
  rw [← setLIntegral_eq_of_support_subset h5]
  refine le_trans ?_ (mul_le_mul' le_rfl (setLIntegral_le_lintegral {y | r / 2 < W'.time y} _))
  refine W'.isEndSystem.setLIntegral_le (half_pos hr).le ((h3.1.indicator hZ).enorm.pow_const 2)
    ((h4.1.indicator hZ).enorm.pow_const 2) fun k t ht => ?_
  have hs (y) : (t, y) ∈ (W'.endAt k).map.source :=
    ((W'.endAt k).mem_source_map (t, y)).2 ((half_pos hr).trans ht)
  have h6 (y) : W'.time ((W'.endAt k).map (t, y)) = Sum.elim ε (fun _ => 1) k * t :=
    W'.isEndSystem.apply_map k (t, y) (hs y)
  by_cases hk : ∃ i, k = .inr i ∧ t ∈ Icc r s
  · obtain ⟨i, rfl, ht'⟩ := hk
    have h7 (y) : (W'.endAt (.inr i)).map (t, y) ∈ Z :=
      ⟨mem_iUnion.2 ⟨i, (W'.endAt (.inr i)).map.map_source (hs y)⟩,
        (congrArg (· ∈ Icc r s) ((h6 y).trans (one_mul t))).mpr ht'⟩
    have h8 := (hC t ht'.1 i).lintegral_slice_le (e := (W'.toEnd (.inr i)).toEnd)
      (W'.endAt (.inr i)).isIdentification ((half_pos hr).trans ht) hv
    refine (lintegral_congr fun y => ?_).trans_le (h8.trans_eq
      (congrArg _ (lintegral_congr fun y => ?_)))
    · exact congrArg (fun q : ℍ[ℝ] => ‖q‖ₑ ^ 2) (indicator_of_mem (h7 y) v)
    · exact congrArg (fun a : FormSpace => ‖a‖ₑ ^ 2) (indicator_of_mem (h7 y) _).symm
  · have h7 (y) : (W'.endAt k).map (t, y) ∉ Z := fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h.1
      obtain rfl : k = .inr i := by_contra fun h8 =>
        disjoint_left.1 (W'.isEndSystem.disjoint h8) ((W'.endAt k).map.map_source (hs y)) hi
      exact hk ⟨i, rfl, (congrArg (· ∈ Icc r s) ((h6 y).trans (one_mul t))).mp h.2⟩
    refine (lintegral_congr fun y => ?_).trans_le (lintegral_zero.trans_le zero_le)
    exact (congrArg (fun q : ℍ[ℝ] => ‖q‖ₑ ^ 2) (indicator_of_notMem (h7 y) v)).trans (by simp)

/-- The error of a test section which is cut off on the new ends. -/
private theorem exists_eLpNorm_sub_le [J.Boundaryless] [Countable κ] [Countable ι] [T2Space M']
    {A : M → FormSpace} (hA : F.IsConnection A) {C : ℝ≥0} : ∃ D : ℝ, 0 ≤ D ∧ ∀ r, 0 < r →
      (∀ t, r ≤ t → ∀ i, (N₀ i).bundle.HasGap (fun y => WithLp.toLp 2 fun m : Fin 3 =>
        p.pull A ((W'.endAt (.inr i)).map (t, y)) m.succ) C) → ∀ φ, F.IsTest φ →
      ∃ ψ, F'.IsTest ψ ∧ ∀ f : M' → FormSpace, AEStronglyMeasurable f T'.volume →
        eLpNorm (fun y => f y - F'.covForm (p.pull A) ψ y) 2 T'.volume ≤
          (1 + ENNReal.ofReal (2 * D) * C) *
            (eLpNorm ((p.newEnds ∩ {y | r ≤ W'.time y}).indicator f) 2 T'.volume +
            eLpNorm ({y | y ∈ p.newEnds → W'.time y ≤ r + 1}.indicator
              fun y => f y - p.form y (F.covForm A φ (j y))) 2 T'.volume) := by
  have hA' := p.isConnection_pull hA
  obtain ⟨D, hD0, hD⟩ := W'.isEndSystem.isExhaustion.exists_partialCutoff p.isOpen_newEnds
    p.isOpen_diff_newEnds
  refine ⟨D, hD0, fun r hr hC φ hφ => ?_⟩
  obtain ⟨θ, hθ, hθ1, hθ0, hθr, hθD⟩ := hD r hr
  refine ⟨_, p.isTest_smul hφ hθ hθ0, fun f hf => ?_⟩
  set u : M' → ℍ[ℝ] := fun y => (p.turn y).symm (φ (j y))
  have hu : F'.IsSmooth u := p.isSmooth_turn_symm hφ.isSmooth
  have hg (y : M') : F'.covForm (p.pull A) u y = p.form y (F.covForm A φ (j y)) :=
    p.isBundleMap.covForm_comp (p.source_eq ▸ mem_univ y) (hφ.isSmooth.isDiffAt _)
  simp only [← hg]
  set g : M' → FormSpace := F'.covForm (p.pull A) u
  set Z : Set M' := p.newEnds ∩ W'.time ⁻¹' Icc r (r + 1)
  set S : Set M' := p.newEnds ∩ {y | r ≤ W'.time y}
  set L : Set M' := {y | y ∈ p.newEnds → W'.time y ≤ r + 1}
  have hsmul {θ : M' → ℝ} (hθ : IsSmoothFunction I θ) (y : M') :
      F'.covForm (p.pull A) (fun y => θ y • u y) y =
        θ y • g y + T'.tensorDeriv ℍ[ℝ] θ y (u y) :=
    covForm_fun_smul ((hθ.isSmoothFunctionAt y).isDiffFunctionAt) (hu.isDiffAt y) _
  have h1 : eLpNorm (Z.indicator u) 2 T'.volume ≤ C * eLpNorm (Z.indicator g) 2 T'.volume := by
    obtain ⟨θ', hθ', -, hθ0', hθr', -⟩ := hD (r + 2) (by linarith)
    have h2 := p.eLpNorm_indicator_le hA' (s := r + 1) hr hC (p.isTest_smul hφ hθ' hθ0')
    have h3 (y) (hy : y ∈ Z) : θ' =ᶠ[𝓝 y] fun _ => 1 :=
      hθr' y fun _ => hy.2.2.trans_lt (by linarith)
    rwa [indicator_congr (g := u) fun y hy => by rw [(h3 y hy).eq_of_nhds, one_smul],
      indicator_congr (g := g) fun y hy => by
        rw [hsmul hθ', (h3 y hy).eq_of_nhds, one_smul, T'.tensorDeriv_eq_zero (h3 y hy),
          zero_apply, add_zero]] at h2
  have h2 (y : M') : ‖f y - F'.covForm (p.pull A) (fun y => θ y • u y) y‖ ≤
      ‖S.indicator f y‖ + ‖L.indicator (fun y => f y - g y) y‖ + 2 * D * ‖Z.indicator u y‖ := by
    have h3 : ‖(1 - θ y) • f y‖ ≤ ‖S.indicator f y‖ := by
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy, norm_smul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_of_nonneg (sub_nonneg.2 (hθ1 y).2)]
        exact sub_le_self _ (hθ1 y).1
      · rw [(hθr y fun h => not_le.1 fun h' => hy ⟨h, h'⟩).eq_of_nhds, sub_self, zero_smul,
          norm_zero]
        exact norm_nonneg _
    have h4 : ‖θ y • (f y - g y)‖ ≤ ‖L.indicator (fun y => f y - g y) y‖ := by
      by_cases hy : y ∈ L
      · rw [indicator_of_mem hy, norm_smul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_of_nonneg (hθ1 y).1]
        exact (hθ1 y).2
      · obtain ⟨h5, h6⟩ := Classical.not_imp.1 hy
        rw [hθ0 y h5 (not_le.1 h6).le, zero_smul, norm_zero]
        exact norm_nonneg _
    have h5 : ‖T'.tensorDeriv ℍ[ℝ] θ y (u y)‖ ≤ 2 * D * ‖Z.indicator u y‖ := by
      refine (ContinuousLinearMap.le_of_opNorm_le _ (T'.norm_tensorDeriv_le (V := ℍ[ℝ])
        (indicator_nonneg (fun _ _ => hD0) y) (hθD y)) (u y)).trans_eq ?_
      rw [show ((3 + 1 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      by_cases hy : y ∈ Z
      · rw [indicator_of_mem hy, indicator_of_mem hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy]
        simp
    rw [hsmul hθ]
    refine le_trans (le_of_eq (congrArg norm ?_)) ((norm_add₃_le).trans
      (add_le_add (add_le_add h3 h4) ((norm_neg _).trans_le h5)))
    module
  have ht := W'.isEndSystem.contMDiff.continuous
  have hO := p.isOpen_newEnds.measurableSet
  have hL : MeasurableSet L := by
    convert hO.compl.union (isClosed_le ht continuous_const).measurableSet using 1
    exact ext fun y => imp_iff_not_or
  have h3 : AEStronglyMeasurable (S.indicator f) T'.volume :=
    hf.indicator (hO.inter (isClosed_le continuous_const ht).measurableSet)
  have h4 : AEStronglyMeasurable (L.indicator fun y => f y - g y) T'.volume :=
    (hf.sub (isSmooth_covForm hA'.1 hu).stronglyMeasurable.aestronglyMeasurable).indicator hL
  have hZ : MeasurableSet Z := hO.inter (isClosed_Icc.preimage ht).measurableSet
  have h5 : AEStronglyMeasurable (Z.indicator u) T'.volume :=
    hu.stronglyMeasurable.aestronglyMeasurable.indicator hZ
  have h6 : eLpNorm (fun y => ‖S.indicator f y‖ + ‖L.indicator (fun y => f y - g y) y‖) 2
      T'.volume ≤ eLpNorm (S.indicator f) 2 T'.volume +
        eLpNorm (L.indicator fun y => f y - g y) 2 T'.volume :=
    (eLpNorm_add_le h3.norm h4.norm one_le_two).trans_eq
      (congrArg₂ (· + ·) (eLpNorm_norm _) (eLpNorm_norm _))
  have h7 : eLpNorm (Z.indicator g) 2 T'.volume ≤ eLpNorm (S.indicator f) 2 T'.volume +
      eLpNorm (L.indicator fun y => f y - g y) 2 T'.volume := by
    refine (eLpNorm_mono_real fun y => ?_).trans h6
    by_cases hy : y ∈ Z
    · rw [indicator_of_mem hy, indicator_of_mem (show y ∈ S from ⟨hy.1, hy.2.1⟩),
        indicator_of_mem (show y ∈ L from fun _ => hy.2.2)]
      exact norm_le_norm_add_norm_sub (f y) (g y)
    · rw [indicator_of_notMem hy, norm_zero]
      positivity
  refine (eLpNorm_mono_real h2).trans ((eLpNorm_add_le (h3.norm.add h4.norm) (h5.norm.const_mul _)
    one_le_two).trans ?_)
  rw [add_mul, one_mul]
  refine add_le_add h6 ((eLpNorm_const_smul (2 * D) (fun y => ‖Z.indicator u y‖) 2
    T'.volume).trans_le ?_)
  rw [eLpNorm_norm, Real.enorm_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl h7))

omit [I.Boundaryless] in
/-- Square integrable forms are small far out on the new ends. -/
private theorem tendsto_eLpNorm {f : M' → FormSpace} (hf : MemLp f 2 T'.volume) :
    Tendsto (fun r : ℝ => eLpNorm ((p.newEnds ∩ {y | r ≤ W'.time y}).indicator f) 2 T'.volume) atTop
      (𝓝 0) := by
  have hS (r : ℝ) : MeasurableSet (p.newEnds ∩ {y | r ≤ W'.time y}) :=
    p.isOpen_newEnds.measurableSet.inter
      (isClosed_le continuous_const W'.isEndSystem.contMDiff.continuous).measurableSet
  have h1 (μ : Measure M') := PropertyP.eLpNorm_pow_eq_lintegral f μ 2
  simp only [Nat.cast_ofNat] at h1
  have h2 (r : ℝ) : eLpNorm ((p.newEnds ∩ {y | r ≤ W'.time y}).indicator f) 2 T'.volume ^ 2 =
      T'.volume.withDensity (fun y => ‖f y‖ₑ ^ 2) (p.newEnds ∩ {y | r ≤ W'.time y}) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hS r), h1, withDensity_apply _ (hS r)]
  have h3 := tendsto_measure_iInter_atTop (μ := T'.volume.withDensity fun y => ‖f y‖ₑ ^ 2)
    (fun r => (hS r).nullMeasurableSet)
    (fun r s hrs => inter_subset_inter_right _ fun y => hrs.trans) ⟨0, by
      rw [← h2]
      exact ENNReal.pow_ne_top (hf.indicator (hS 0)).2.ne⟩
  have h4 : ⋂ r : ℝ, p.newEnds ∩ {y | r ≤ W'.time y} = ∅ := eq_empty_of_forall_notMem fun y hy =>
    (lt_add_one (W'.time y)).not_ge (mem_iInter.1 hy (W'.time y + 1)).2
  rw [h4, measure_empty] at h3
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  filter_upwards [ENNReal.tendsto_nhds_zero.1 h3 (δ ^ 2) (by positivity)] with r hr
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ((h2 r).trans_le hr)

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [Finite ι]

/-- **Square integrable forms without the points**, away from the points. -/
private theorem exists_eLpNorm_le (r : ℝ) : ∃ C : ℝ≥0, ∀ v : M → FormSpace,
    AEStronglyMeasurable v T.volume → eLpNorm ({y | y ∈ p.newEnds → W'.time y ≤ r}.indicator
      fun y => p.form y (v (j y))) 2 T'.volume ≤ C * eLpNorm v 2 T.volume := by
  obtain ⟨c, hc, h1⟩ := p.exists_le_factor r
  refine ⟨c⁻¹.toNNReal, fun v hv => (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_⟩
  have h2 := PropertyP.eLpNorm_pow_eq_lintegral v T.volume 2
  have h3 := PropertyP.eLpNorm_pow_eq_lintegral ({y | y ∈ p.newEnds → W'.time y ≤ r}.indicator
      fun y => p.form y (v (j y))) T'.volume 2
  rw [Nat.cast_ofNat] at h2 h3
  rw [mul_pow, h2, h3, ← p.lintegral_comp (hv.enorm.pow_const 2), ← lintegral_const_mul' _ _
    (by finiteness)]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ {y | y ∈ p.newEnds → W'.time y ≤ r}
  · rw [indicator_of_mem hy]
    have h4 : ‖p.form y (v (j y))‖ ≤ c⁻¹ * (p.factor y ^ 2 * ‖v (j y)‖) := by
      refine (p.norm_formMap y (p.turn y).symm (v (j y))).trans_le ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ hc).2 ?_) (norm_nonneg _)
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h1 y hy) (p.factor_pos y).le
    rw [← ofReal_norm]
    refine (pow_le_pow_left' (ENNReal.ofReal_le_ofReal h4) 2).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm,
      ENNReal.ofReal_pow (p.factor_pos y).le, mul_pow, mul_pow, ← pow_mul]
    rfl
  · rw [indicator_of_notMem hy]
    simp

/-- **Limits of covariant derivatives.**  Let the slices of a connection near the points bound the
sections by their covariant derivatives.  If a square integrable form without the points is a limit
of covariant derivatives on the orbifold with the points, it is one without the points. -/
theorem mem_closure_covForms [J.Boundaryless] [Finite κ] [T2Space M']
    {A : M → FormSpace} (hA : F.IsConnection A) {C : ℝ≥0} (hC : ∀ᶠ t in atTop, ∀ i,
      (N₀ i).bundle.HasGap (fun y => WithLp.toLp 2 fun m : Fin 3 =>
        p.pull A ((W'.endAt (.inr i)).map (t, y)) m.succ) C)
    {f : Lp (ImaginaryForm 4) 2 T'.volume} {a : Lp (ImaginaryForm 4) 2 T.volume}
    (ha : a ∈ (F.covForms A).topologicalClosure) (h : ∀ᵐ y ∂T'.volume, toForm (f y) =
      formMap (p.matrix y) (p.turn y).symm (toForm (a (j y)))) :
    f ∈ (F'.covForms (p.pull A)).topologicalClosure := by
  obtain ⟨D, -, hD⟩ := p.exists_eLpNorm_sub_le hA (C := C)
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 hC
  set f' : M' → FormSpace := fun y => toForm (f y)
  have hf' : MemLp f' 2 T'.volume := (Lp.memLp f).continuousLinearMap_comp
    (toForm (n := 4)).toContinuousLinearMap
  set c : ℝ≥0∞ := 1 + ENNReal.ofReal (2 * D) * C
  have hc : c ≠ ⊤ := by finiteness
  have h1 : Tendsto (fun r : ℝ => c * eLpNorm ((p.newEnds ∩ {y | r ≤ W'.time y}).indicator f') 2
      T'.volume) atTop (𝓝 0) := by
    rw [← mul_zero c]
    exact ENNReal.Tendsto.const_mul (p.tendsto_eLpNorm hf') (.inr hc)
  refine EMetric.mem_closure_iff.2 fun δ hδ => ?_
  obtain ⟨r, hr, hr1⟩ := ((h1.eventually_lt_const (ENNReal.half_pos hδ.ne')).and
    (eventually_ge_atTop (max t₀ 1))).exists
  obtain ⟨B, hB⟩ := p.exists_eLpNorm_le (r + 1)
  obtain ⟨b, ⟨φ, hφ, hb⟩, hab⟩ := EMetric.mem_closure_iff.1 ha (δ / 2 / (c * B))
    (ENNReal.div_pos (ENNReal.half_pos hδ.ne').ne' (by finiteness))
  obtain ⟨ψ, hψ, h2⟩ := hD r (zero_lt_one.trans_le ((le_max_right _ _).trans hr1))
    (fun t ht => ht₀ t ((le_max_left _ _).trans (hr1.trans ht))) φ hφ
  obtain ⟨b', hb', h3⟩ := hψ.exists_mem_covForms (p.isConnection_pull hA)
  refine ⟨b', hb', ?_⟩
  have h4 : eLpNorm ({y | y ∈ p.newEnds → W'.time y ≤ r + 1}.indicator
      fun y => f' y - p.form y (F.covForm A φ (j y))) 2 T'.volume ≤ B * edist a b := by
    rw [edist_eq hb]
    refine (eLpNorm_congr_ae (EventuallyEq.indicator (h.mono fun y hy => ?_))).trans_le (hB _ ?_)
    · exact (congrArg (· - _) hy).trans (map_sub (p.form y) _ _).symm
    · have h5 (a : Lp (ImaginaryForm 4) 2 T.volume) :
          AEStronglyMeasurable (fun x => toForm (a x)) T.volume :=
        (toForm (n := 4)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable a)
      exact (h5 a).sub ((h5 b).congr hb)
  rw [edist_eq h3, ← ENNReal.add_halves δ]
  refine (h2 f' hf'.1).trans_lt ?_
  rw [mul_add]
  refine ENNReal.add_lt_add hr ((mul_le_mul' le_rfl h4).trans_lt ?_)
  rw [← mul_assoc]
  exact ENNReal.mul_lt_of_lt_div' hab

end Ends.Puncture

end FurtherProofs.Orbifold.QuaternionBundle
