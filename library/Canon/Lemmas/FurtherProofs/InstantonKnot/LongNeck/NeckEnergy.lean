/-
The energy of solutions on necks and ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Solution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationVolume

/-!
# The energy on necks and ends

On a neck or an end of a four-manifold let the perturbation be a slice term.  The charge of a
solution bounds the square of its curvature in the direction of the time, whatever the length of the
neck.  This also bounds the energy of the solution on the rest of the manifold.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSolution.setIntegral_sum_sq_le`: the bound on a
  neck.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSolution.energy_le`: the bound on a manifold
  with necks and ends.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {A : M → FormSpace}
  {P : (M → FormSpace) → M → FormSpace}

section Neck

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {T' : MetricFrame J N 3} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph (ℝ × N) M}
  {O : Set ℝ}

/-- **Connections on a neck** are connections on the cylinder near any closed set of times. -/
theorem exists_isConnection_cylinder (hj : F'.toMetricBundle.cylinder.IsIdentification
    F.toMetricBundle j) (hO : j.source = O ×ˢ univ) (hA : F.IsConnection A) {K : Set ℝ}
    (hK : IsClosed K) (hKO : K ⊆ O) :
    ∃ B, F'.cylinder.IsConnection B ∧ ∀ p : ℝ × N, p.1 ∈ K → B =ᶠ[𝓝 p] A ∘ j := by
  rcases isEmpty_or_nonempty N with hN | ⟨⟨y₀⟩⟩
  · exact ⟨0, isConnection_zero, fun p => (hN.false p.2).elim⟩
  have hOo : IsOpen O := by
    have h1 : O = (fun t => (t, y₀)) ⁻¹' j.source := by ext t; simp [hO]
    rw [h1]
    exact j.open_source.preimage (Continuous.prodMk_left y₀)
  obtain ⟨U, hU, hKU, hUO⟩ := normal_exists_closure_subset hK hOo hKO
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ) hK
    (hKU.trans (interior_maximal subset_closure hU))
  refine ⟨fun p => f p.1 • A (j p), ⟨MetricBundle.isSmooth_iff.2 fun p => ?_, fun p i => ?_⟩,
    fun p hp => ?_⟩
  · by_cases hp : p.1 ∈ O
    · exact MetricBundle.IsSmoothAt.smul (f.contMDiff.comp contMDiff_fst).contMDiffAt
        ((hj.forms.isSmoothAt_comp_iff (hO ▸ ⟨hp, mem_univ _⟩)).2 (hA.1.isSmoothAt _))
    · refine (MetricBundle.isSmooth_zero.isSmoothAt p).congr_of_eventuallyEq ?_
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (isClosed_closure.isOpen_compl.mem_nhds fun h => hp (hUO h))] with q hq
      rw [hf0 _ hq, zero_smul, Pi.zero_apply]
  · rw [PiLp.smul_apply, Quaternion.re_smul, hA.2, smul_zero]
  · filter_upwards [continuous_fst.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.1 hf1 p.1 hp)] with q hq
    rw [hq, one_smul, Function.comp_apply]

variable [BoundarylessManifold I M] [BoundarylessManifold J N]

/-- The length of the curvature in the direction of the time is continuous on a neck. -/
private theorem continuousOn_sum_sq_curvature
    (hj : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hO : j.source = O ×ˢ univ) (hA : F.IsConnection A) :
    ContinuousOn (fun x => ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2) j.target := by
  refine fun x hx => ContinuousAt.continuousWithinAt ?_
  obtain ⟨B, hB, hBA⟩ := exists_isConnection_cylinder hj hO hA
    (isClosed_singleton (x := (j.symm x).1)) (singleton_subset_iff.2
      (mem_prod.1 (hO ▸ j.map_target hx)).1)
  have h1 := hB.continuous_sum_sq_curvature_zero
  refine (h1.continuousAt.comp (j.symm.continuousAt hx)).congr ?_
  filter_upwards [(j.symm.continuousAt hx).eventually (hBA _ rfl).eventually_nhds,
    j.open_target.mem_nhds hx] with y hy hy'
  simp only [Function.comp_apply, curvature_congr hy]
  have h2 := curvature_comp (F' := F'.cylinder) hj (j.map_target hy') (hA.1.isDiffAt _)
  simp only [h2, j.right_inv hy']

variable [MeasurableSpace E'] [BorelSpace E'] [T2Space N] [CompactSpace N] [MeasurableSpace N]
  [BorelSpace N]

/-- The energy on a compact piece of a neck. -/
private theorem IsSolution.setIntegral_Icc_le (h : F.IsSolution P A)
    (hj : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hO : j.source = O ×ˢ univ) (S : SliceTerm F')
    (hP : ∀ p ∈ j.source, ∀ i : Fin 3,
      P A (j p) i.succ = S.toFun (timeSlice (A ∘ j) p.1) p.2 i) {a b : ℝ} (hab : a ≤ b)
    (hK : Icc a b ⊆ O) :
    IntegrableOn (fun p => ∑ i : Fin 3, ‖F.curvature A 0 i.succ (j p)‖ ^ 2) (Icc a b ×ˢ univ)
        T'.cylinder.volume ∧
      ∫ p in Icc a b ×ˢ univ, ∑ i : Fin 3, ‖F.curvature A 0 i.succ (j p)‖ ^ 2
          ∂T'.cylinder.volume ≤
        (∫ p in Icc a b ×ˢ univ, F.chargeDensity A (j p) ∂T'.cylinder.volume) + 2 * S.bound := by
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' N
  obtain ⟨B, hB, hBA⟩ := exists_isConnection_cylinder hj hO h.isConnection isClosed_Icc hK
  have hc (p : ℝ × N) (hp : p.1 ∈ Icc a b) (i k : Fin 4) :
      F'.cylinder.curvature B i k p = F.curvature A i k (j p) := by
    rw [curvature_congr (hBA p hp)]
    exact curvature_comp hj (hO ▸ ⟨hK hp, mem_univ _⟩) (h.isConnection.1.isDiffAt _) i k
  have hi {f : ℝ × N → ℝ} (hf : Continuous f) :
      IntegrableOn f (Icc a b ×ˢ univ) T'.cylinder.volume ∧
        ∫ p in Icc a b ×ˢ univ, f p ∂T'.cylinder.volume =
          ∫ t in a..b, ∫ y, f (t, y) ∂T'.volume := by
    have h1 := hf.continuousOn.integrableOn_compact (μ := T'.cylinder.volume)
      ((isCompact_Icc (a := a) (b := b)).prod (isCompact_univ (X := N)))
    refine ⟨h1, ?_⟩
    rw [MetricFrame.volume_cylinder] at h1 ⊢
    rw [setIntegral_prod _ h1, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    simp
  have h1 := hB.continuous_sum_sq_curvature_zero
  have h2 := S.integral_sum_sq_le hB hab fun t ht y i => by
    have h3 : timeSlice B t = timeSlice (A ∘ j) t := funext fun y => by
      rw [timeSlice, (hBA (t, y) ht).eq_of_nhds, timeSlice]
    rw [h3, ← hP (t, y) (hO ▸ ⟨hK ht, mem_univ _⟩) i, ← h.selfDualCurvature_add i (j (t, y))]
    simp only [selfDualCurvature, hc (t, y) ht]
  rw [← (hi h1).2, ← (hi (continuous_chargeDensity hB)).2] at h2
  have hm : MeasurableSet (Icc a b ×ˢ (univ : Set N)) := measurableSet_Icc.prod .univ
  have h3 : EqOn (fun p => ∑ i : Fin 3, ‖F'.cylinder.curvature B 0 i.succ p‖ ^ 2)
      (fun p => ∑ i : Fin 3, ‖F.curvature A 0 i.succ (j p)‖ ^ 2) (Icc a b ×ˢ univ) :=
    fun p hp => by simp only [hc p hp.1]
  have h4 : EqOn (F'.cylinder.chargeDensity B) (fun p => F.chargeDensity A (j p))
      (Icc a b ×ˢ univ) := fun p hp => by simp only [chargeDensity, hc p hp.1]
  rw [setIntegral_congr_fun hm h3, setIntegral_congr_fun hm h4] at h2
  exact ⟨(hi h1).1.congr_fun h3 hm, h2⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The energy on a neck or an end.**  The charge bounds the square of the curvature in the
direction of the time. -/
theorem IsSolution.setIntegral_sum_sq_le (h : F.IsSolution P A)
    (hi : IntegrableOn (F.chargeDensity A) j.target T.volume)
    (hj : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hO : j.source = O ×ˢ univ) (hO' : O.OrdConnected) (S : SliceTerm F')
    (hP : ∀ p ∈ j.source, ∀ i : Fin 3,
      P A (j p) i.succ = S.toFun (timeSlice (A ∘ j) p.1) p.2 i) :
    IntegrableOn (fun x => ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2) j.target T.volume ∧
      ∫ x in j.target, ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume ≤
        (∫ x in j.target, F.chargeDensity A x ∂T.volume) + 2 * S.bound := by
  rcases O.eq_empty_or_nonempty with rfl | hne
  · have h1 : j.target = ∅ := by
      rw [← j.image_source_eq_target, hO, empty_prod, image_empty]
    simp [h1]
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' N
  have := hne.to_subtype
  have : OrderTopology O := orderTopology_of_ordConnected
  have hmap := hj.map_restrict
  have hae := hj.aemeasurable
  set μ := T'.cylinder.volume.restrict j.source with hμ
  set l : Filter (O × O) := atBot ×ˢ atTop
  have hcov : AECover μ l fun q : O × O => Icc (q.1 : ℝ) q.2 ×ˢ (univ : Set N) := by
    refine ⟨(ae_restrict_mem j.open_source.measurableSet).mono fun p hp => ?_,
      fun q => measurableSet_Icc.prod .univ⟩
    rw [hO] at hp
    filter_upwards [prod_mem_prod (Iic_mem_atBot (⟨p.1, hp.1⟩ : O))
      (Ici_mem_atTop (⟨p.1, hp.1⟩ : O))] with q hq
    exact ⟨⟨hq.1, hq.2⟩, mem_univ _⟩
  have hr (q : O × O) : μ.restrict (Icc (q.1 : ℝ) q.2 ×ˢ (univ : Set N)) =
      T'.cylinder.volume.restrict (Icc (q.1 : ℝ) q.2 ×ˢ univ) := by
    rw [hμ, Measure.restrict_restrict (measurableSet_Icc.prod .univ), hO,
      inter_eq_left.2 (prod_mono_left (hO'.out q.1.2 q.2.2))]
  have hq : Integrable (fun p => F.chargeDensity A (j p)) μ := by
    rw [IntegrableOn, ← hmap] at hi
    exact (integrable_map_measure hi.aestronglyMeasurable hae).1 hi
  have hle : ∀ᶠ q : O × O in l, (q.1 : ℝ) ≤ q.2 := by
    obtain ⟨t, ht⟩ := hne
    filter_upwards [prod_mem_prod (Iic_mem_atBot (⟨t, ht⟩ : O)) (Ici_mem_atTop (⟨t, ht⟩ : O))]
      with q hq
    exact le_trans (b := t) hq.1 hq.2
  have hb (q : O × O) (hq : (q.1 : ℝ) ≤ q.2) :=
    h.setIntegral_Icc_le hj hO S hP hq (hO'.out q.1.2 q.2.2)
  simp only [IntegrableOn, ← hr] at hb
  have h1 := hcov.integral_tendsto_of_countably_generated hq
  have h2 : Integrable (fun p => ∑ i : Fin 3, ‖F.curvature A 0 i.succ (j p)‖ ^ 2) μ := by
    refine hcov.integrable_of_integral_bounded_of_nonneg_ae _ (fun q => ?_)
      (.of_forall fun p => Finset.sum_nonneg fun i _ => sq_nonneg _)
      ((hle.and (h1.eventually_le_const (lt_add_one _))).mono fun q hq =>
        (hb q hq.1).2.trans (add_le_add_left hq.2 _))
    by_cases hq : (q.1 : ℝ) ≤ q.2
    · exact (hb q hq).1
    · simp [Icc_eq_empty hq]
  have h3 := le_of_tendsto_of_tendsto (hcov.integral_tendsto_of_countably_generated h2)
    (h1.add_const (2 * (S.bound : ℝ))) (hle.mono fun q hq => (hb q hq).2)
  have h4 := (continuousOn_sum_sq_curvature hj hO h.isConnection).aestronglyMeasurable
    (μ := T.volume) j.open_target.measurableSet
  rw [IntegrableOn, ← hmap] at hi ⊢
  rw [← hmap] at h4
  rw [integral_map hae h4, integral_map hae hi.aestronglyMeasurable, integrable_map_measure h4 hae]
  exact ⟨h2, h3⟩

end Neck

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace E'] [BorelSpace E']
  {κ : Type*} [Fintype κ] {N : κ → Type*} [∀ k, TopologicalSpace (N k)]
  [∀ k, ChartedSpace H' (N k)] [∀ k, IsManifold J ∞ (N k)] [∀ k, BoundarylessManifold J (N k)]
  [∀ k, T2Space (N k)] [∀ k, CompactSpace (N k)] [∀ k, MeasurableSpace (N k)]
  [∀ k, BorelSpace (N k)] {T' : ∀ k, MetricFrame J (N k) 3} {F' : ∀ k, QuaternionBundle (T' k)}
  {j : ∀ k, OpenPartialHomeomorph (ℝ × N k) M} {O : κ → Set ℝ}

/-- **The energy of a solution on a manifold with necks and ends.**  The charge bounds the energy
off the necks and ends, and the square of the curvature in the direction of the time on them. -/
theorem IsSolution.energy_le (h : F.IsSolution P A) (hi : Integrable (F.chargeDensity A) T.volume)
    (hj : ∀ k, (F' k).toMetricBundle.cylinder.IsIdentification F.toMetricBundle (j k))
    (hO : ∀ k, (j k).source = O k ×ˢ univ) (hO' : ∀ k, (O k).OrdConnected)
    (hd : Pairwise fun k l => Disjoint (j k).target (j l).target) (S : ∀ k, SliceTerm (F' k))
    (hP : ∀ k, ∀ p ∈ (j k).source, ∀ i : Fin 3,
      P A (j k p) i.succ = (S k).toFun (timeSlice (A ∘ j k) p.1) p.2 i) {K : Set M}
    (hK : K = (⋃ k, (j k).target)ᶜ) (hPi : IntegrableOn (fun x => ∑ i : Fin 3, ‖P A x i.succ‖ ^ 2)
      K T.volume) :
    (∫ x in K, F.energyDensity A x ∂T.volume) / 2 +
        ∑ k, ∫ x in (j k).target, ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume ≤
      2 * Real.pi ^ 2 * F.charge A + (∫ x in K, ∑ i : Fin 3, ‖P A x i.succ‖ ^ 2 ∂T.volume) / 2 +
        2 * ∑ k, ((S k).bound : ℝ) := by
  have hm : MeasurableSet K := by
    rw [hK]
    exact (isOpen_iUnion fun k => (j k).open_target).measurableSet.compl
  have h1 := integral_add_compl hm hi
  have h2 : Kᶜ = ⋃ k, (j k).target := by rw [hK, compl_compl]
  rw [h2, integral_iUnion_fintype (fun k => (j k).open_target.measurableSet) hd
    fun k => hi.integrableOn] at h1
  have h3 : ∫ x in K, F.energyDensity A x ∂T.volume =
      ∫ x in K, ∑ i : Fin 3, ‖P A x i.succ‖ ^ 2 ∂T.volume +
        2 * ∫ x in K, F.chargeDensity A x ∂T.volume := by
    simp only [h.energyDensity_eq]
    rw [integral_add hPi (hi.integrableOn.const_mul 2), integral_const_mul]
  have h4 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
    (h.setIntegral_sum_sq_le hi.integrableOn (hj k) (hO k) (hO' k) (S k) (hP k)).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h4
  rw [charge, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, ← h1, h3]
  linarith

end FurtherProofs.InstantonKnot.QuaternionBundle
