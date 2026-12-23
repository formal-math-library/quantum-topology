/-
Density of the sections with support away from a thin subset of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.ThinCutoff
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
# Sections with support away from a thin set

The smooth sections with compact support away from a set whose compact subsets are thin are dense
in the sections of class `L²_1`.  For the products of a section with cut-offs of bounded energy
converge weakly to the section.  Over the cylinder of a closed orbifold this holds for the lines
over a thin set.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.dense_isJet_of_isCompact`: density.
* `FurtherProofs.Orbifold.MetricBundle.dense_isJet_of_isThin`: density over cylinders.
-/

open scoped Manifold ENNReal Topology NNReal RealInnerProductSpace
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (IsThin)

/-- The scalar product with a function which vanishes outside a set. -/
private theorem abs_inner_le_of_ae_eq_zero {α W : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (f g : Lp W 2 μ) {A : Set α}
    (hA : MeasurableSet A) (hg : ∀ᵐ x ∂μ, x ∉ A → g x = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hf : eLpNorm (A.indicator f) 2 μ ≤ ENNReal.ofReal ε) : |⟪f, g⟫| ≤ ε * ‖g‖ := by
  set k := ((Lp.memLp f).indicator hA).toLp
  have h1 : ⟪f, g⟫ = ⟪k, g⟫ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg, ((Lp.memLp f).indicator hA).coeFn_toLp] with x hx hx'
    rw [hx']
    by_cases h2 : x ∈ A
    · rw [indicator_of_mem h2]
    · rw [hx h2, inner_zero_right, inner_zero_right]
  rw [h1]
  refine (abs_real_inner_le_norm k g).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg g))
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hε hf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

section Cutoffs

variable {M : Type*} [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M n} {F : MetricBundle T V} {u : M → V}

/-- The pairs of the smooth sections with compact support in an open set. -/
private def openJets (F : MetricBundle T V) (U : Set M) : Submodule ℝ F.jets where
  carrier := {J | ∃ u, F.IsJet J.1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ U}
  add_mem' := fun ⟨_, hu, hc, hU⟩ ⟨_, hv, hc', hU'⟩ =>
    ⟨_, hu.add hv, hc.add hc', (tsupport_add _ _).trans (union_subset hU hU')⟩
  zero_mem' := ⟨0, .zero, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' := fun c _ ⟨_, hu, hc, hU⟩ =>
    ⟨_, hu.smul c, hc.smul_left (f := fun _ => c), (tsupport_smul_subset_right _ _).trans hU⟩

omit [I.Boundaryless] [T2Space M] in
/-- The derivatives of a smooth function are measurable. -/
private theorem aemeasurable_frameDeriv {η : M → ℝ} (hη : IsSmoothFunction I η) (i : Fin n) :
    AEMeasurable (fun x => ‖T.frameDeriv i η x‖ₑ ^ 2) T.volume := by
  have h1 := (MetricBundle.isSmooth_trivial (T := T).2 hη).stronglyMeasurable_deriv i
  have h2 := (funext (MetricBundle.deriv_trivial (T := T) i η)) ▸ h1
  exact h2.aestronglyMeasurable.enorm.pow_const 2

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ V] in
/-- The energy of the product of a section with the derivative of a function. -/
private theorem lintegral_tensorDeriv_le {B C : ℝ≥0} {K : Set M} (hK : MeasurableSet K)
    (hB : ∀ x, ‖u x‖ₑ ≤ K.indicator (fun _ => (B : ℝ≥0∞)) x) {η : M → ℝ}
    (hη : IsSmoothFunction I η) (hC : ∀ i, ∫⁻ x in K, ‖T.frameDeriv i η x‖ₑ ^ 2 ∂T.volume ≤ C) :
    ∫⁻ x, ‖T.tensorDeriv V η x (u x)‖ₑ ^ 2 ∂T.volume ≤ (B ^ 2 * (n * C) : ℝ≥0) := by
  have h1 (x : M) : ‖T.tensorDeriv V η x (u x)‖ₑ ^ 2 ≤
      K.indicator (fun x => (B : ℝ≥0∞) ^ 2 * ∑ i, ‖T.frameDeriv i η x‖ₑ ^ 2) x := by
    rw [enorm_eq_nnnorm, ← ENNReal.coe_pow, PiLp.nnnorm_eq_of_L2, NNReal.sq_sqrt,
      ENNReal.ofNNReal_finsetSum]
    simp only [ENNReal.coe_pow, ← enorm_eq_nnnorm, MetricFrame.tensorDeriv_apply, enorm_smul,
      mul_pow, ← Finset.sum_mul]
    rw [mul_comm]
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      gcongr
      exact (hB x).trans_eq (indicator_of_mem hx _)
    · have h2 := hB x
      rw [indicator_of_notMem hx, nonpos_iff_eq_zero] at h2
      simp [h2]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_indicator hK, lintegral_const_mul' _ _ (by simp),
    lintegral_finsetSum' _ fun i _ => (aemeasurable_frameDeriv hη i).restrict]
  have h4 := Finset.sum_le_card_nsmul Finset.univ _ _ fun i _ => hC i
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  push_cast
  gcongr

/-- The products of a section with functions of bounded energy are bounded. -/
private theorem exists_norm_le (hu : F.IsSmooth u) (hc : HasCompactSupport u) (C : ℝ≥0) :
    ∃ D : ℝ, ∀ η : M → ℝ, IsSmoothFunction I η → (∀ x, η x ∈ Icc 0 1) →
      (∀ i, ∫⁻ x in tsupport u, ‖T.frameDeriv i η x‖ₑ ^ 2 ∂T.volume ≤ C) →
        ∀ J : MetricBundle.JetSpace T V, F.IsJet J (fun x => η x • u x) →
          ‖J.fst‖ ≤ D ∧ ‖J.snd‖ ≤ D := by
  obtain ⟨B, hB⟩ := hc.isCompact.exists_bound_of_continuousOn hu.continuous_norm.continuousOn
  have h1 := (hu.memLp 2 hc).eLpNorm_ne_top
  have h2 := (hu.memLp_gradient hc 2).eLpNorm_ne_top
  set Q : ℝ≥0 := B.toNNReal ^ 2 * (n * C)
  refine ⟨(eLpNorm u 2 T.volume + (eLpNorm (F.gradient u) 2 T.volume + NNReal.sqrt Q)).toReal,
    fun η hη hη1 hηC J hJ => ?_⟩
  have h3 := ENNReal.add_ne_top.2 ⟨h1, ENNReal.add_ne_top.2
    ⟨h2, (ENNReal.coe_ne_top : (NNReal.sqrt Q : ℝ≥0∞) ≠ _)⟩⟩
  rw [Lp.norm_def, Lp.norm_def]
  refine ⟨ENNReal.toReal_mono h3 (le_trans ?_ le_self_add),
    ENNReal.toReal_mono h3 (le_trans ?_ le_add_self)⟩
  · rw [eLpNorm_congr_ae hJ.fst_ae_eq]
    refine eLpNorm_mono fun p => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((Real.norm_of_nonneg (hη1 _).1).trans_le (hη1 _).2)
  · have h4 : F.gradient (fun p => η p • u p) = (fun p => η p • F.gradient u p) + fun p =>
        T.tensorDeriv V η p (u p) := funext fun p =>
      MetricBundle.gradient_smul (hη.isDiffFunctionAt p) (hu.isDiffAt p)
    have h5 := hη.continuous.aestronglyMeasurable.smul (hu.memLp_gradient hc 2).1
    have h6 := ((Lp.aestronglyMeasurable J.snd).congr hJ.snd_ae_eq).sub h5
    rw [eLpNorm_congr_ae hJ.snd_ae_eq, h4]
    rw [h4] at h6
    refine (eLpNorm_add_le h5 ?_ one_le_two).trans (add_le_add ?_ ?_)
    · exact h6.congr (.of_forall fun p => add_sub_cancel_left _ _)
    · refine eLpNorm_mono fun p => (norm_smul (η p) (F.gradient u p)).trans_le ?_
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((Real.norm_of_nonneg (hη1 _).1).trans_le (hη1 _).2)
    · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [InstantonKnot.eLpNorm_two_sq, ← ENNReal.coe_pow, NNReal.sq_sqrt]
      refine lintegral_tensorDeriv_le (isClosed_tsupport u).measurableSet (fun x => ?_) hη hηC
      by_cases hx : x ∈ tsupport u
      · rw [indicator_of_mem hx, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB x hx))
      · rw [image_eq_zero_of_notMem_tsupport hx, enorm_zero]
        exact zero_le

/-- **Density**: the smooth sections with compact support away from a set are dense in those of
class `L²_1`, if on each compact set there are cut-offs of bounded energy. -/
theorem MetricBundle.dense_isJet_of_cutoff (F : MetricBundle T V) {S : Set M}
    (hS : ∀ K, IsCompact K → ∃ C : ℝ≥0, ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : M → ℝ, IsSmoothFunction I η ∧
      (∀ x, η x ∈ Icc 0 1) ∧ (∀ x ∈ K ∩ S, ∀ᶠ y in 𝓝 x, η y = 0) ∧
      T.volume (K ∩ tsupport fun x => 1 - η x) ≤ ε ∧
      ∀ i, ∫⁻ x in K, ‖T.frameDeriv i η x‖ₑ ^ 2 ∂T.volume ≤ C) :
    Dense {J : F.jets | ∃ u, F.IsJet J.1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ Sᶜ} := by
  suffices h : Dense (openJets F Sᶜ : Set F.jets) from h
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro w hw
  suffices h : ∀ J : F.jets, ⟪w, J⟫ = 0 from inner_self_eq_zero.1 (h w)
  refine jets_induction (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    fun J u hc hJ => abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (abs_nonneg _))
  obtain ⟨C, hC⟩ := hS _ hc.isCompact
  obtain ⟨D, hD⟩ := exists_norm_le hJ.isSmooth hc C
  set R : ℝ := (‖J.1.fst‖ + |D|) + (‖J.1.snd‖ + |D|) + 1
  have hR : 0 < R := by positivity
  obtain ⟨δ, hδ, h1⟩ := (Lp.memLp w.1.fst).eLpNorm_indicator_le one_le_two ENNReal.ofNat_ne_top
    (div_pos hε hR)
  obtain ⟨δ', hδ', h2⟩ := (Lp.memLp w.1.snd).eLpNorm_indicator_le one_le_two ENNReal.ofNat_ne_top
    (div_pos hε hR)
  obtain ⟨η, hη, hη1, hη0, hηv, hηC⟩ := hC (ENNReal.ofReal (min δ δ'))
    (ENNReal.ofReal_pos.2 (lt_min hδ hδ'))
  set A : Set M := tsupport u ∩ tsupport fun x => 1 - η x
  have hA : IsClosed A := (isClosed_tsupport _).inter (isClosed_tsupport _)
  obtain ⟨L, hL⟩ := (hJ.isSmooth.smul hη).exists_isJet (hc.smul_left (f := η))
  have hLU : L ∈ openJets F Sᶜ := by
    refine ⟨_, hL, hc.smul_left (f := η), fun x hx hxS => ?_⟩
    refine notMem_tsupport_iff_eventuallyEq.2 ?_ hx
    filter_upwards [hη0 x ⟨tsupport_smul_subset_right η u hx, hxS⟩] with y hy
    rw [hy, zero_smul, Pi.zero_apply]
  have h3 := hJ.sub hL
  have h4 : tsupport (fun x => u x - η x • u x) ⊆ A := by
    refine closure_minimal (fun x hx => ⟨subset_tsupport _ fun h4 => hx ?_,
      subset_tsupport _ fun h4 => hx ?_⟩) hA
    · simp [h4]
    · simp [(sub_eq_zero.1 h4).symm]
  have h5 : ⟪w, J⟫ = ⟪w.1.fst, J.1.fst - L.1.fst⟫ + ⟪w.1.snd, J.1.snd - L.1.snd⟫ := by
    have h6 : ⟪w, J⟫ = ⟪w, J - L⟫ := by
      rw [inner_sub_right, (Submodule.mem_orthogonal' _ _).1 hw L hLU, sub_zero]
    rw [h6]
    exact WithLp.prod_inner_apply w.1 (J.1 - L.1)
  have h6 := abs_inner_le_of_ae_eq_zero w.1.fst (J.1.fst - L.1.fst) hA.measurableSet
    (h3.fst_ae_eq.mono fun p hp hpA => hp.trans
      (image_eq_zero_of_notMem_tsupport (f := fun p => u p - η p • u p)
        fun h => hpA (h4 h))) (div_pos hε hR).le
    (h1 A hA.measurableSet (hηv.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))))
  have h7 := abs_inner_le_of_ae_eq_zero w.1.snd (J.1.snd - L.1.snd) hA.measurableSet
    (h3.snd_ae_eq.mono fun p hp hpA => hp.trans
      (gradient_eq_zero_of_notMem_tsupport fun h => hpA (h4 h))) (div_pos hε hR).le
    (h2 A hA.measurableSet (hηv.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))))
  have h8 := hD η hη hη1 hηC L.1 hL
  have h9 : ‖J.1.fst - L.1.fst‖ ≤ ‖J.1.fst‖ + |D| :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (h8.1.trans (le_abs_self D)))
  have h10 : ‖J.1.snd - L.1.snd‖ ≤ ‖J.1.snd‖ + |D| :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (h8.2.trans (le_abs_self D)))
  rw [h5, zero_add]
  calc _ ≤ ε / R * (‖J.1.fst‖ + |D|) + ε / R * (‖J.1.snd‖ + |D|) :=
        (abs_add_le _ _).trans (add_le_add (h6.trans (by gcongr)) (h7.trans (by gcongr)))
    _ ≤ ε / R * R := by
        rw [← mul_add]
        gcongr
        exact le_add_of_nonneg_right zero_le_one
    _ = ε := div_mul_cancel₀ _ hR.ne'

/-- **Density** for a set whose compact subsets are thin. -/
theorem MetricBundle.dense_isJet_of_isCompact (F : MetricBundle T V) {S : Set M}
    (hS : ∀ {K}, IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ S))) :
    Dense {J : F.jets | ∃ u, F.IsJet J.1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ Sᶜ} := by
  refine F.dense_isJet_of_cutoff fun K hK => ?_
  obtain ⟨C, hC⟩ := T.exists_cutoff_of_isThin (hS hK)
    (hK.of_isClosed_subset (isClosed_of_isThin (hS hK)) inter_subset_left)
  refine ⟨C, fun ε hε => ?_⟩
  obtain ⟨η, h2, h3, h4, h5, h6⟩ := hC ε hε
  exact ⟨η, h2, h3, eventually_nhdsSet_iff_forall.1 h4, (measure_mono inter_subset_right).trans h5,
    fun i => (setLIntegral_le_lintegral _ _).trans (h6 i)⟩

end Cutoffs

section Cylinder

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] in
/-- A function on the slice as a function on the cylinder. -/
private theorem isSmoothFunction_comp_snd {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    {η : X → ℝ} (hη : IsSmoothFunction I η) :
    IsSmoothFunction (𝓘(ℝ, ℝ).prod I) fun p : ℝ × X => η p.2 :=
  ContMDiff.comp (M' := Cover I X) (I' := I) (g := η ∘ proj) hη contMDiff_snd

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X n}

/-- **Density**: the smooth sections over a cylinder with compact support away from the lines over a
thin set are dense in those of class `L²_1`. -/
theorem MetricBundle.dense_isJet_of_isThin (F : MetricBundle T.cylinder V)
    {S : Set X} (hS : IsThin T.cover (proj ⁻¹' S)) :
    Dense {J : F.jets | ∃ u, F.IsJet J.1 u ∧ HasCompactSupport u ∧ tsupport u ⊆ univ ×ˢ Sᶜ} := by
  rw [univ_prod, preimage_compl]
  refine F.dense_isJet_of_cutoff fun K hK => ?_
  obtain ⟨C, hC⟩ := T.exists_cutoff_of_isThin hS (isClosed_of_isThin hS).isCompact
  have hK' := hK.image continuous_fst
  set m : ℝ≥0 := (volume (Prod.fst '' K)).toNNReal
  have hm : volume (Prod.fst '' K) = m := (ENNReal.coe_toNNReal hK'.measure_lt_top.ne).symm
  have hKm : K ⊆ (Prod.fst '' K) ×ˢ univ := fun p hp => ⟨⟨p, hp, rfl⟩, mem_univ _⟩
  refine ⟨m * C, fun ε hε => ?_⟩
  obtain ⟨η, hη, hη1, hη0, hηv, hηC⟩ := hC (ε / (m + 1)) (ENNReal.div_pos hε.ne' (by simp))
  refine ⟨fun p => η p.2, isSmoothFunction_comp_snd hη, fun p => hη1 p.2, fun p hp =>
    continuous_snd.continuousAt.eventually (eventually_nhdsSet_iff_forall.1 hη0 p.2 hp.2),
    ?_, fun i => ?_⟩
  · have h1 : tsupport (fun p : ℝ × X => 1 - η p.2) ⊆ Prod.snd ⁻¹' tsupport fun x => 1 - η x :=
      closure_minimal (preimage_mono (subset_tsupport fun x => 1 - η x))
        ((isClosed_tsupport _).preimage continuous_snd)
    refine (measure_mono (t := (Prod.fst '' K) ×ˢ tsupport fun x => 1 - η x)
      fun p hp => ⟨⟨p, hp.1, rfl⟩, h1 hp.2⟩).trans ?_
    rw [T.volume_cylinder, Measure.prod_prod, hm]
    exact (mul_le_mul' le_self_add hηv).trans ENNReal.mul_div_le
  · refine (lintegral_mono_set hKm).trans ?_
    rw [T.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ]
    have h1 := (isSmoothFunction_comp_snd hη).isDiffFunctionAt
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [T.frameDeriv_cylinder_zero (h1 _)]
    · simp only [T.frameDeriv_cylinder_succ i (h1 _)]
      rw [lintegral_prod _ (aemeasurable_frameDeriv hη i).comp_snd]
      simp only [lintegral_const, Measure.restrict_apply_univ, hm]
      rw [mul_comm]
      push_cast
      gcongr
      exact hηC i

end Cylinder

end FurtherProofs.Orbifold
