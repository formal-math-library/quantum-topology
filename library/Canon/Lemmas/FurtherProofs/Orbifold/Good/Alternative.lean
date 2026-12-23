/-
Instantons of bounded energy over three-orbifolds converge or lose energy.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Bubbling
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.EndExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.RegularEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Good.LineEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Good.QuietEnds
import Canon.FurtherNotions.InstantonFloer.Instanton

/-!
# Limits of instantons of bounded energy over orbifolds

Let small multiples of directions be added to a regular perturbation of the Chern-Simons function
of a closed three-orbifold, and let the coefficients tend to zero.  Instantons of bounded energy
converge to an instanton of the given perturbation, or their limit after they are cut off has less
energy.

## Main result

* `FurtherProofs.Orbifold.SliceTerm.IsRegular.exists_isClose_or_isBubbleLimit`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace
open InstantonKnot (headForm norm_headForm timeSlice translate)

namespace SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F} {ι : Type*} [Fintype ι]
  {R : ι → SliceTerm F} {A A' B : ℝ × N → FormSpace} {e : ℝ}

/-- The density of the energy in the slices. -/
private abbrev density (F : QuaternionBundle T) : (ℝ × N → FormSpace) → ℝ × N → ℝ≥0∞ :=
  F.cylinder.endDensity fun _ => 1

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] [SecondCountableTopology N] in
private theorem density_apply (A : ℝ × N → FormSpace) (p : ℝ × N) : density F A p =
    ENNReal.ofReal (∑ i : Fin 3, ‖F.cylinder.curvature A 0 i.succ p‖ ^ 2) :=
  congrArg ENNReal.ofReal (if_pos one_pos)

omit [T2Space N] in
/-- The energy of an instanton over the cylinder. -/
private theorem lintegral_density_le (hA : S.IsInstanton A) (he : ∫ t, F.sliceEnergy A t ≤ e) :
    ∫⁻ p, density F A p ∂T.cylinder.volume ≤ ENNReal.ofReal e := by
  simp only [density_apply]
  rw [QuaternionBundle.lintegral_curvature_eq hA.isConnection,
    ← ofReal_integral_eq_lintegral_ofReal hA.integrable
      (ae_of_all _ fun t => F.sliceEnergy_nonneg A t)]
  exact ENNReal.ofReal_le_ofReal he

/-- **The energy of a limit** is at most the limit of the energies. -/
private theorem integral_sliceEnergy_le (hB : F.cylinder.IsConnection B) (he : 0 ≤ e)
    (h : ∀ δ : ℝ≥0∞, 0 < δ → ∃ A K, F.cylinder.IsConnection A ∧
      (∃ g ∈ F.cylinder.gaugeGroup, T.cylinder.IsClose K (F.cylinder.gaugeTransform g A) B δ) ∧
        ∫⁻ p, density F A p ∂T.cylinder.volume ≤ ENNReal.ofReal e + δ) :
    Integrable (F.sliceEnergy B) ∧ ∫ t, F.sliceEnergy B t ≤ e := by
  have h0 (n : ℕ) : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ := ENNReal.inv_pos.2 (by finiteness)
  choose A K hA hK hE using fun n => h _ (h0 n)
  choose g hg hK using hK
  have ht : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
    simpa using h1
  refine QuaternionBundle.integrable_sliceEnergy_of_le hB he
    ((lintegral_curvature_le_liminf F (l := atTop) (fun n => (hA n).gaugeTransform (hg n)) hB
      fun p hp => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => zero_le) fun n => (hK n).eLpNorm_le p hp).trans ?_)
  have h1 := tendsto_const_nhds (x := ENNReal.ofReal e).add ht
  rw [add_zero] at h1
  refine (liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq h1.liminf_eq
  refine le_trans (le_of_eq (lintegral_congr fun p => ?_)) (hE n)
  rw [density_apply]
  simp only [QuaternionBundle.norm_curvature_gaugeTransform ((hA n).1.isDiffAt p)
    ((hg n).1.isSmoothAt p) (QuaternionBundle.ne_zero_of_mem_gaugeGroup (hg n) p)]

omit [T2Space N] [CompactSpace N] [SecondCountableTopology N] in
/-- The self-dual part of the curvature of a solution is bounded. -/
private theorem IsSolutionOn.norm_selfDualCurvature_le (h : S.IsSolutionOn univ A) (p : ℝ × N)
    (i : Fin 3) : ‖F.cylinder.selfDualCurvature A i p‖ ≤ S.bound := by
  rw [eq_neg_of_add_eq_zero_left (h.selfDualCurvature_add p.1 (mem_univ _) p.2 i), norm_neg]
  exact (PiLp.norm_apply_le _ i).trans (enorm_le_coe.1 (S.enorm_le p.2
    (h.isConnection.isConnectionPath_timeSlice.isConnection p.1)))

omit [T2Space N] in
/-- The error of the equation at a solution for small multiples of other terms. -/
private theorem enorm_equation_le {c : ι → ℝ} (h : (S + combination R c).IsSolutionOn univ A)
    (p : ℝ × N) : ‖S.line.equation A p‖ₑ ≤ (∑ j, ‖c j‖₊ * (R j).bound : ℝ≥0) := by
  have h1 : (S + combination R c).line.equation A p = 0 :=
    (line_equation_eq_zero_iff p).2 fun i => h.selfDualCurvature_add p.1 (mem_univ _) p.2 i
  have hA := h.isConnection.isConnectionPath_timeSlice.isConnection p.1
  have h2 : S.line.equation A p =
      -headForm 3 ℍ[ℝ] (∑ j, c j • (R j).toFun (timeSlice A p.1) p.2) := by
    have h3 : (S + combination R c).line.equation A p = S.line.equation A p +
        headForm 3 ℍ[ℝ] (∑ j, c j • (R j).toFun (timeSlice A p.1) p.2) := by
      rw [Perturbation.equation, Perturbation.equation, Pi.add_apply, Pi.add_apply, line_toFun,
        line_toFun, add_assoc, ← map_add]
      congr 2
      refine congrArg (S.toFun (timeSlice A p.1) p.2 + ·) ?_
      rw [combination_toFun, Finset.sum_apply]
      rfl
    exact eq_neg_of_add_eq_zero_left (h3.symm.trans h1)
  rw [h2, enorm_neg, enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm,
    norm_headForm]
  push_cast
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (enorm_le_coe.1 ((R j).enorm_le p.2 hA)) (norm_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace N] [BorelSpace N]
  [T2Space N] [CompactSpace N] [SecondCountableTopology N] in
/-- The energy which counts on the ends is bounded by that in the slices. -/
private theorem endDensity_le {τ : ℝ × N → ℝ} {K : ℝ≥0} {p : ℝ × N}
    (h : ∀ i, ‖F.cylinder.selfDualCurvature A i p‖ ≤ K) : F.cylinder.endDensity τ A p ≤
      3 * density F A p + {p | τ p ≤ 0}.indicator (fun _ => ((6 * K ^ 2 : ℝ≥0) : ℝ≥0∞)) p := by
  by_cases h0 : 0 < τ p
  · rw [indicator_of_notMem (show p ∉ {p | τ p ≤ 0} from not_le.2 h0), add_zero, density_apply,
      QuaternionBundle.endDensity, if_pos h0]
    exact le_mul_of_one_le_left zero_le (by norm_num)
  · rw [indicator_of_mem (show p ∈ {p | τ p ≤ 0} from not_lt.1 h0)]
    refine ((F.cylinder.isEnergyPart_endDensity τ).le A p).trans
      ((QuaternionBundle.energyDensity_le (fun _ => 1) A p).trans (add_le_add le_rfl ?_))
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    push_cast
    rw [Fin.sum_univ_three]
    have h1 (i) := pow_le_pow_left₀ (norm_nonneg _) (h i) 2
    linarith [h1 0, h1 1, h1 2]

omit [T2Space N] [SecondCountableTopology N] in
/-- The self-dual parts of the curvature of solutions for small multiples of terms are bounded. -/
private theorem exists_norm_selfDualCurvature_le (S : SliceTerm F) (R : ι → SliceTerm F) :
    ∃ K : ℝ≥0, ∀ {κ : Type*} {l : Filter κ} {c : κ → ι → ℝ} {A : κ → ℝ × N → FormSpace},
      Tendsto c l (𝓝 0) → (∀ n, (S + combination R (c n)).IsInstanton (A n)) →
        ∀ᶠ n in l, ∀ p i, ‖F.cylinder.selfDualCurvature (A n) i p‖ ≤ K := by
  obtain ⟨K, hK⟩ := exists_add_combination_bound_le R S
  refine ⟨K, fun {κ l c A} hc hA => ?_⟩
  filter_upwards [hc.norm.eventually_le_const (by rw [norm_zero]; exact one_pos)] with n hn p i
  exact ((hA n).toIsSolutionOn.norm_selfDualCurvature_le p i).trans
    (NNReal.coe_le_coe.2 (hK _ hn).1)

variable {κ : Type*} {c : κ → ι → ℝ} {C : κ → ℝ × N → FormSpace} {τ : ℝ × N → ℝ}

/-- **Instantons for small multiples of terms are approximate solutions.** -/
private theorem isApproximateSolution {l : Filter κ} (hτ : IsCompact {p | τ p ≤ 0})
    {V : Set (ι → ℝ)} (hV : V ∈ 𝓝 0) (hc : Tendsto c l (𝓝 0))
    (hC : ∀ n, (S + combination R (c n)).IsInstanton (C n))
    (he : ∀ n, ∫ t, F.sliceEnergy (C n) t ≤ e) :
    S.line.IsApproximateSolution ((fun c => (S + combination R c).line) '' V) τ l C := by
  obtain ⟨K, hK⟩ := exists_norm_selfDualCurvature_le S R
  have hF := hK hc hC
  refine ⟨fun n => (hC n).isConnection, ?_, fun x ε hε => ⟨K, univ, univ_mem, hF.mono
    fun n hn y _ i => (hn y i).trans (le_add_of_nonneg_right (by positivity))⟩, fun x _ => ?_, 0,
    fun t => ?_⟩
  · have hv : T.cylinder.volume {p | τ p ≤ 0} ≠ ⊤ := hτ.measure_ne_top
    lift T.cylinder.volume {p | τ p ≤ 0} to ℝ≥0 using hv with v hv'
    refine ⟨3 * e.toNNReal + 6 * K ^ 2 * v, hF.mono fun n hn => ?_⟩
    refine (lintegral_mono fun p => endDensity_le (hn p)).trans ?_
    rw [lintegral_add_right _ (measurable_const.indicator hτ.measurableSet),
      lintegral_const_mul' _ _ (by simp), lintegral_indicator hτ.measurableSet, setLIntegral_const,
      ← hv']
    push_cast
    exact add_le_add (mul_le_mul_right (lintegral_density_le (hC n) (he n)) _) le_rfl
  · obtain ⟨W, hW, hWv⟩ := T.cylinder.exists_volume_le x one_pos
    refine ⟨W, hW, fun p hp => ?_⟩
    have h1 : Continuous fun c : ι → ℝ => ((∑ j, ‖c j‖₊ * (R j).bound : ℝ≥0) : ℝ≥0∞) := by fun_prop
    have h2 := (h1.tendsto' 0 0 (by simp)).comp hc
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
      fun n => ?_
    refine (eLpNorm_le_of_ae_enorm_bound (ae_of_all _ (enorm_equation_le
      (hC n).toIsSolutionOn))).trans (mul_le_of_le_one_right zero_le ?_)
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_le_one hWv (by positivity)
  · filter_upwards [hc.eventually_mem hV] with n hn
    exact ⟨_, mem_image_of_mem _ hn, fun x _ _ => (line_equation_eq_zero_iff x).2 fun i =>
      (hC n).selfDualCurvature_add x.1 (mem_univ _) x.2 i⟩

/-- **The energy of a limit with bubbles** is smaller. -/
private theorem exists_integral_sliceEnergy_le {l : Ultrafilter κ} {𝓑 : Set (ℝ × N → FormSpace)}
    {ε : ℝ} (hε : 0 < ε) (hτ : Continuous τ) {Z : Set (ℝ × N)}
    (hB : S.line.IsBubbleLimit τ 𝓑 ε l C Z B) (hc : Tendsto c l (𝓝 0))
    (hC : ∀ n, (S + combination R (c n)).IsInstanton (C n))
    (he : ∀ n, ∫ t, F.sliceEnergy (C n) t ≤ e)
    (h : ∀ W, Z ⊆ interior W → IsCompact (interior W)ᶜ → ∀ᶠ n in (l : Filter κ),
      ENNReal.ofReal ε < ∫⁻ y in W, F.cylinder.endDensity τ (C n) y ∂T.cylinder.volume) :
    Integrable (F.sliceEnergy B) ∧ ∫ t, F.sliceEnergy B t < e := by
  obtain ⟨K, hK⟩ := exists_norm_selfDualCurvature_le S R
  have hF := hK hc hC
  obtain ⟨_, hcut⟩ := hB.exists_isCutNear
  -- a small neighbourhood of the points
  obtain ⟨W, hW, hWv⟩ : ∃ W ∈ 𝓝ˢ Z, (6 * K ^ 2 : ℝ≥0) * T.cylinder.volume W ≤
      ENNReal.ofReal (ε / 2) := by
    have h1 : (0 : ℝ≥0∞) <
        ENNReal.ofReal (ε / 2) / ((6 * K ^ 2 + 1 : ℝ≥0) * (hB.finite.toFinset.card + 1)) :=
      ENNReal.div_pos (ENNReal.ofReal_pos.2 (half_pos hε)).ne' (by finiteness)
    choose V hV hVv using fun x => T.cylinder.exists_volume_le x h1
    refine ⟨⋃ x ∈ hB.finite.toFinset, V x, mem_nhdsSet_iff_forall.2 fun x hx =>
      mem_of_superset (hV x) (subset_biUnion_of_mem (u := V) (by simpa using hx)), ?_⟩
    refine (mul_le_mul_right ((measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun x _ => hVv x)) _).trans ?_
    rw [nsmul_eq_mul, ← mul_assoc]
    exact (mul_le_mul_left (mul_le_mul' (ENNReal.coe_le_coe.2 (le_self_add (b := 1)))
      (le_self_add (b := 1))) _).trans ENNReal.mul_div_le
  have key (δ : ℝ≥0∞) (hδ : 0 < δ) : ∃ A K', F.cylinder.IsConnection A ∧
      (∃ g ∈ F.cylinder.gaugeGroup, T.cylinder.IsClose K' (F.cylinder.gaugeTransform g A) B δ) ∧
        ε / 6 ≤ e ∧ ∫⁻ p, density F A p ∂T.cylinder.volume ≤ ENNReal.ofReal (e - ε / 6) + δ := by
    obtain ⟨K', Z', -, hZ', hZ, hZW, hn⟩ := hcut δ hδ W hW 1
    obtain ⟨n, ⟨A', hA', -⟩, h1, h2⟩ := (hn.and ((h Z' hZ hZ').and hF)).exists
    have hm := hA'.isClosed.measurableSet
    have h3 := lintegral_density_le (hC n) (he n)
    rw [← lintegral_add_compl _ hm] at h3
    have h4 : ENNReal.ofReal (ε / 6) ≤ ∫⁻ p in Z', density F (C n) p ∂T.cylinder.volume := by
      by_contra! h4
      refine h1.not_ge ((lintegral_mono fun p => endDensity_le (τ := τ) (h2 p)).trans ?_)
      have h5 : MeasurableSet {p | τ p ≤ 0} := (isClosed_le hτ continuous_const).measurableSet
      rw [lintegral_add_right _ (measurable_const.indicator h5), lintegral_const_mul' _ _ (by simp),
        lintegral_indicator h5, setLIntegral_const, Measure.restrict_apply h5]
      have h6 : {p | τ p ≤ 0} ∩ Z' ⊆ W := fun p hp => (hZW hp.2).resolve_right fun h7 =>
        (show τ p < 1 from hp.1.trans_lt one_pos).not_ge h7
      refine (add_le_add (mul_le_mul_right h4.le _)
        ((mul_le_mul_right (measure_mono h6) _).trans hWv)).trans_eq ?_
      rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    have h5 : F.cylinder.IsCut (density F) S.line.equation (C n) A' Z' δ :=
      { hA'.toIsCut with
        lintegral_le := (lintegral_mono fun p => ?_).trans hA'.lintegral_le }
    · refine ⟨A', K', hA'.isConnection, hA'.exists_isClose, ?_, ?_⟩
      · exact (ENNReal.ofReal_le_ofReal_iff'.1 ((h4.trans le_self_add).trans h3)).resolve_right
          (by linarith)
      · have h6 := h5.setLIntegral_le (F.cylinder.isEnergyPart_endDensity _) (hC n).isConnection
          MeasurableSet.univ
        rw [Measure.restrict_univ, ← compl_eq_univ_sdiff] at h6
        refine h6.trans (add_le_add ?_ le_rfl)
        rw [ENNReal.ofReal_sub _ (by positivity)]
        exact ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top
          ((add_le_add h4 le_rfl).trans h3)
    · rw [density_apply]
      by_cases h0 : 0 < τ p
      · rw [QuaternionBundle.endDensity, if_pos h0]
      · rw [QuaternionBundle.endDensity, if_neg h0]
        exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
          le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨-, -, -, -, he', -⟩ := key 1 one_pos
  have h1 := integral_sliceEnergy_le hB.isSolution.isConnection (sub_nonneg.2 he') fun δ hδ =>
    let ⟨A, K, hA, hK, _, hE⟩ := key δ hδ
    ⟨A, K, hA, hK, hE⟩
  exact ⟨h1.1, h1.2.trans_lt (by linarith)⟩

end SliceTerm

section Datum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless]

omit [J.Boundaryless] in
/-- The time on the ends of a cylinder. -/
private theorem SliceDatum.time_eq (N : SliceDatum J) {p : ℝ × N.Slice} (hp : 1 < |p.1|) :
    N.cylinder.time p = |p.1| + -1 := by
  rcases lt_abs.1 hp with h1 | h1
  · have h2 := N.cylinder.isEndSystem.apply_map (.inr 0) (p.1 - 1, p.2)
      ((MetricFrame.End.mem_source_map _ _).2 (by
        show 0 < (1 : ℝ) * (p.1 - 1)
        linarith))
    have h3 : (N.cylinder.toEnd (.inr 0)).toEnd.map (p.1 - 1, p.2) = p :=
      Prod.ext (sub_add_cancel _ _) rfl
    rw [abs_of_pos (one_pos.trans h1), ← sub_eq_add_neg]
    exact (congrArg N.cylinder.time h3.symm).trans (h2.trans (one_mul _))
  · have h2 := N.cylinder.isEndSystem.apply_map (.inl 0) (p.1 + 1, p.2)
      ((MetricFrame.End.mem_source_map _ _).2 (by
        show 0 < (-1 : ℝ) * (p.1 + 1)
        linarith))
    have h3 : (N.cylinder.toEnd (.inl 0)).toEnd.map (p.1 + 1, p.2) = p :=
      Prod.ext (add_neg_cancel_right _ _) rfl
    rw [abs_of_neg (by linarith), ← neg_add]
    exact (congrArg N.cylinder.time h3.symm).trans (h2.trans (neg_one_mul _))

omit [J.Boundaryless] in
/-- All strata of the cylinder have ends. -/
private theorem SliceDatum.exists_pos (N : SliceDatum J) (U : Set (ℝ × N.Slice))
    (hU : IsClopenOnStrata (𝓘(ℝ, ℝ).prod J) U) (hne : U.Nonempty) :
    ∃ p ∈ U, 0 < N.cylinder.time p := by
  obtain ⟨p, hp⟩ := hne
  refine ⟨(2, p.2), (hU.mem_iff p.2 _ _).1 hp, ?_⟩
  rw [N.time_eq (by norm_num)]
  norm_num

/-- The ends of a cylinder are quiet. -/
private theorem SliceDatum.exists_hasQuietEnds (N : SliceDatum J) [ConnectedSpace N.Slice]
    (hN : N.term.IsRegular) {ι : Type*} [Fintype ι] {R : ι → SliceTerm N.bundle}
    (hR : ∀ j, N.term.IsDirection (R j)) :
    ∃ 𝓑, ∃ V ∈ 𝓝 (0 : ι → ℝ), N.term.line.HasQuietEnds
      ((fun c => (N.term + SliceTerm.combination R c).line) '' V) N.cylinder.time 𝓑 := by
  have hC (k : Fin 1 ⊕ Fin 1) : ConnectedSpace (N.cylinder.toEnd k).toEnd.Slice := by
    rcases k with k | k <;> exact inferInstanceAs (ConnectedSpace N.Slice)
  obtain ⟨𝓑, h𝓑, hQ⟩ := N.cylinder.isEndSystem.exists_hasQuietEnds (Φ := N.cylinder.toEnd)
    (fun k => by rcases k with k | k <;> exact hN) fun U hU => N.exists_pos U (isClopenOnStrata hU)
  obtain ⟨R₀, hR₀⟩ := N.isAdapted_family ℝ
  -- only the perturbation itself counts
  have hQ' (P : Perturbation N.bundle.cylinder) (R : ℝ)
      (h : ∀ k, (N.cylinder.toEnd k).IsSliceTermAfter P.toFun R) :
      P.HasQuietEnds {P} N.cylinder.time 𝓑 :=
    have hP : {P} ⊆ {Q : Perturbation N.bundle.cylinder |
      ∀ k, (N.cylinder.toEnd k).IsSliceTermAfter Q.toFun R} := singleton_subset_iff.2 h
    { hQ P R h with
      exists_toFun_eq := fun r => ((hQ P R h).exists_toFun_eq r).imp fun _ h' Q hQ => h' Q (hP hQ)
      exists_toFun_eq_of_isQuiet := (hQ P R h).exists_toFun_eq_of_isQuiet.imp fun _ h' =>
        ⟨h'.1, h'.2.imp fun _ h' Q hQ => h' Q (hP hQ)⟩
      exists_isQuiet := (hQ P R h).exists_isQuiet.imp fun _ h' =>
        ⟨h'.1, fun δ hδ => (h'.2 δ hδ).imp fun _ h' Q hQ => h' Q (hP hQ)⟩
      exists_isCut := (hQ P R h).exists_isCut.imp fun _ h' =>
        ⟨h'.1, h'.2.imp fun _ h' η hη Q hQ => h' η hη Q (hP hQ)⟩ }
  refine ⟨𝓑, hN.exists_hasQuietEnds_add hR N.cylinder.isEndSystem.contMDiff.continuous
    (fun p hp => N.time_eq hp) (fun B hB => ⟨2, fun t ht => ?_⟩) (hQ' N.term.line R₀ hR₀)⟩
  obtain ⟨x, hx⟩ := h𝓑.exists_eq hB
  suffices h : ∃ X, N.term.IsCritical X ∧ timeSlice B t = X from h.elim fun X hX => hX.2 ▸ hX.1
  rcases lt_abs.1 ht with h1 | h1
  · refine ⟨(x (.inr 0)).out.1, (x (.inr 0)).out.2, funext fun y => PiLp.ext fun i => ?_⟩
    have h2 := hx (.inr 0) (t - 1) y (show 1 < (1 : ℝ) * (t - 1) by linarith)
    have h3 : (N.cylinder.toEnd (.inr 0)).toEnd.map (t - 1, y) = (t, y) :=
      Prod.ext (sub_add_cancel _ _) rfl
    exact congrArg (fun a : FormSpace => a i.succ) ((congrArg B h3.symm).trans h2)
  · refine ⟨(x (.inl 0)).out.1, (x (.inl 0)).out.2, funext fun y => PiLp.ext fun i => ?_⟩
    have h2 := hx (.inl 0) (t + 1) y (show 1 < (-1 : ℝ) * (t + 1) by linarith)
    have h3 : (N.cylinder.toEnd (.inl 0)).toEnd.map (t + 1, y) = (t, y) :=
      Prod.ext (add_neg_cancel_right _ _) rfl
    exact congrArg (fun a : FormSpace => a i.succ) ((congrArg B h3.symm).trans h2)

open SliceTerm in
/-- Instantons of bounded energy converge or lose energy. -/
private theorem SliceDatum.exists_isClose_or_isBubbleLimit {N : SliceDatum J}
    [ConnectedSpace N.Slice] (hE : finrank ℝ E = 3) (hN : N.term.IsRegular) {ι : Type*} [Fintype ι]
    {R : ι → SliceTerm N.bundle} (hR : ∀ j, N.term.IsDirection (R j)) (e : ℝ) :
    ∃ τ : ℝ × N.Slice → ℝ, Continuous τ ∧ ∃ (𝓑 : Set (ℝ × N.Slice → FormSpace)) (ε : ℝ),
      ∀ {κ : Type*} {l : Ultrafilter κ} {c : κ → ι → ℝ} {A : κ → ℝ × N.Slice → FormSpace},
        Tendsto c l (𝓝 0) → (∀ n, (N.term + combination R (c n)).IsInstanton (A n)) →
        (∀ n, ∫ t, N.bundle.sliceEnergy (A n) t ≤ e) →
        (∃ B, N.term.IsInstanton B ∧ (∃ K, ∀ x, ‖B x‖ ≤ K) ∧ ∫ t, N.bundle.sliceEnergy B t ≤ e ∧
          ∀ δ : ℝ≥0∞, 0 < δ → ∃ K, IsCompact K ∧ ∀ᶠ n in (l : Filter κ),
            ∃ g ∈ N.bundle.cylinder.gaugeGroup,
              N.frame.cylinder.IsClose K (N.bundle.cylinder.gaugeTransform g (A n)) B δ) ∨
        ∃ Z B, N.term.line.IsBubbleLimit τ 𝓑 ε l A Z B ∧ N.term.IsInstanton B ∧
          ∫ t, N.bundle.sliceEnergy B t < e := by
  obtain ⟨𝓑, V, hV, hQ⟩ := N.exists_hasQuietEnds hN hR
  have hF (c : ℝ) : N.bundle.cylinder.imaginaryForms.IsIdentification
      N.bundle.cylinder.imaginaryForms (translate N.Slice c) :=
    (N.bundle.toMetricBundle.isIdentification_translate c).forms.restrict _ _
  obtain ⟨K, hK⟩ : ∃ K, N.bundle.cylinder.imaginaryForms.IsCurvatureBound K := by
    obtain ⟨C, hC⟩ := N.bundle.cylinder.imaginaryForms.exists_norm_curvatureMap_le
      (isCompact_singleton.prod isCompact_univ :
        IsCompact (({0} : Set ℝ) ×ˢ (univ : Set N.Slice)))
    open MetricBundle in
    refine ⟨|C|, isCurvatureBound_of_curvatureMap (abs_nonneg C) fun p i j => ?_⟩
    rw [(hF (-p.1)).curvatureMap_eq (mem_univ p)]
    exact (hC _ ⟨mem_singleton_iff.2 (add_neg_cancel p.1), mem_univ _⟩ i j).trans (le_abs_self C)
  obtain ⟨ε, hε, h⟩ := Perturbation.HasQuietEnds.exists_isClose_or_isBubbleLimit
    (M := ℝ × N.Slice) hQ N.cylinder.isEndSystem (by simp [hE])
    N.hasIndexStep.prod hK
    (N.cylinder.isEndSystem.hasOuterExtension N.exists_pos fun k =>
      (N.cylinder.toEnd k).isIdentification)
  refine ⟨N.cylinder.time, N.cylinder.isEndSystem.contMDiff.continuous, 𝓑, ε,
    fun {κ l c A} hc hA he => ?_⟩
  have h1 := isApproximateSolution (N.cylinder.isEndSystem.isCompact_le 0) hV hc hA he
  have h2 {B} (hB : N.bundle.cylinder.IsSolution N.term.line.toFun B) :
      N.term.IsSolutionOn univ B :=
    ⟨hB.isConnection, fun t _ y i => (line_equation_eq_zero_iff (t, y)).1
      (congrFun (Perturbation.isSolution_iff.1 hB).2 _) i⟩
  have h3 : ∃ t : ℝ, ∀ᶠ n in (l : Filter κ), ∃ Q ∈ (fun c => (N.term + combination R c).line) '' V,
      ∀ x, t < N.cylinder.time x → Q.equation (A n) x = 0 := by
    refine ⟨0, (hc.eventually_mem hV).mono fun n hn => ⟨_, mem_image_of_mem _ hn, fun x _ => ?_⟩⟩
    exact (line_equation_eq_zero_iff x).2 fun i =>
      (hA n).selfDualCurvature_add x.1 (mem_univ _) x.2 i
  rcases h ε ⟨hε, le_rfl⟩ h1 h3 with ⟨B, hB, hb, -, hn⟩ | ⟨Z, B, hB, hn⟩
  · obtain ⟨n, -⟩ := (hc.eventually_mem hV).exists
    have he0 : 0 ≤ e := (integral_nonneg (N.bundle.sliceEnergy_nonneg (A n))).trans (he n)
    have h4 := integral_sliceEnergy_le hB.isConnection he0 fun δ hδ => by
      obtain ⟨K, -, hK⟩ := hn δ hδ
      obtain ⟨n, hn⟩ := hK.exists
      exact ⟨A n, K, (hA n).isConnection, hn,
        (lintegral_density_le (hA n) (he n)).trans le_self_add⟩
    exact .inl ⟨B, ⟨h2 hB, h4.1⟩, hb, h4.2, hn⟩
  · have h4 := exists_integral_sliceEnergy_le hε N.cylinder.isEndSystem.contMDiff.continuous hB hc
      hA he hn
    exact .inr ⟨Z, B, hB, ⟨h2 hB.isSolution, h4.1⟩, h4.2⟩

end Datum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N]
  [IsNearlyDouble I N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [SecondCountableTopology N] [ConnectedSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {S : SliceTerm F} {ι : Type*} [Fintype ι] {R : ι → SliceTerm F}

open SliceTerm in
/-- **Instantons of bounded energy converge or lose energy**, if the coefficients of the other terms
tend to zero. -/
theorem SliceTerm.IsRegular.exists_isClose_or_isBubbleLimit (hE : finrank ℝ E = 3)
    (hS : S.IsRegular) (hR : ∀ j, S.IsDirection (R j)) (e : ℝ) :
    ∃ τ : ℝ × N → ℝ, Continuous τ ∧ ∃ (𝓑 : Set (ℝ × N → FormSpace)) (ε : ℝ),
      ∀ {κ : Type*} {l : Ultrafilter κ} {c : κ → ι → ℝ} {A : κ → ℝ × N → FormSpace},
        Tendsto c l (𝓝 0) → (∀ n, (S + combination R (c n)).IsInstanton (A n)) →
        (∀ n, ∫ t, F.sliceEnergy (A n) t ≤ e) →
        (∃ B, S.IsInstanton B ∧ (∃ K, ∀ x, ‖B x‖ ≤ K) ∧ ∫ t, F.sliceEnergy B t ≤ e ∧
          ∀ δ : ℝ≥0∞, 0 < δ → ∃ K, IsCompact K ∧ ∀ᶠ n in (l : Filter κ),
            ∃ g ∈ F.cylinder.gaugeGroup,
              T.cylinder.IsClose K (F.cylinder.gaugeTransform g (A n)) B δ) ∨
        ∃ Z B, S.line.IsBubbleLimit τ 𝓑 ε l A Z B ∧ S.IsInstanton B ∧
          ∫ t, F.sliceEnergy B t < e := by
  obtain rfl := BorelSpace.measurable_eq (α := N)
  exact SliceDatum.exists_isClose_or_isBubbleLimit (N := ⟨N, T, F, S⟩) hE hS hR e

end FurtherProofs.Orbifold
