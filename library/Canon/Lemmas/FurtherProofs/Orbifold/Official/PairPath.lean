/-
Paths of pairs of forms of a bifold bundle as paths of smooth sections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Framings.BundlePath
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Hessian

/-!
# Paths of pairs

A path of pairs of a section and a one-form of a marked bundle over a closed bifold is bounded by a
weight in the charts of the bifold if and only if it is in the charts of the bundle of pairs.

## Main result

* `FurtherProofs.Orbifold.Official.isReadingPath_pairEquiv_iff`: weighted paths of pairs.
-/

open scoped ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis
open FurtherProofs.InstantonKnot (pairsIn valuesIn imaginary IsWeightedOn)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [CompactSpace M] [T2Space M] {K : Set M} {A : BifoldAtlas 3 I M K} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B) {w : ℝ → ℝ} {u : ℝ → pairForms P}

/-- The section of a pair of forms in a chart. -/
theorem isWeightedOn_fst (hw : ∀ t, 0 ≤ w t) (h : IsReadingPath
      (quaternionBundle g ho hA hB).imaginaryPairs.readings w
        fun t => pairEquiv g ho hA hB (u t)) (i : A.Index) :
    IsWeightedOn w (A.domain i) fun z : ℝ × Coord 3 => (u z.1).1.1 i z.2 := by
  refine .of_forall_exists hw fun x hx => ?_
  obtain ⟨c, v, hv, hvx⟩ := (metricFrame g ho hA).exists_mem_window (A.chart i x)
  obtain ⟨U, φ, L, hU, hxU, -, hφx, hφ, -, hL, e⟩ := exists_ofSection_eq g ho hA hB
    ((metricFrame g ho hA).window_subset_gauge c hv) hx hvx
  have hO := hφ.continuousOn.isOpen_inter_preimage hU
    ((metricFrame g ho hA).isUniformized_window (c : Bifold A)).isOpen
  refine ⟨_, hO, ⟨hxU, by rwa [mem_preimage, hφx]⟩, (h.isWeightedOn hw c hO
    (hφ.mono inter_subset_left) (fun z hz => hz.2) (L := fun z => L z ∘L
      (WithLp.fstL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) ∘L Submodule.subtypeL _)
        ((hL.mono inter_subset_left).clm_comp contDiffOn_const)).congr hO fun t z hz => ?_⟩
  refine (congrFun (congrFun (ofSection_toSection (u t).2.1) i) z).symm.trans
    (e _ (isSmooth_toSection g ho hA hB (u t).2.1) z hz.1)

/-- The one-form of a pair of forms in a chart. -/
theorem isWeightedOn_snd (hw : ∀ t, 0 ≤ w t) (h : IsReadingPath
      (quaternionBundle g ho hA hB).imaginaryPairs.readings w
        fun t => pairEquiv g ho hA hB (u t)) (i : A.Index) (μ : Fin 3) :
    IsWeightedOn w (A.domain i) fun z : ℝ × Coord 3 => (u z.1).1.2 i z.2 μ := by
  refine .of_forall_exists hw fun x hx => ?_
  obtain ⟨c, v, hv, hvx⟩ := (metricFrame g ho hA).exists_mem_window (A.chart i x)
  obtain ⟨U, φ, L, hU, hxU, -, hφx, hφ, -, hL, e⟩ := exists_ofForm_eq g ho hA hB
    ((metricFrame g ho hA).window_subset_gauge c hv) hx hvx
  have hO := hφ.continuousOn.isOpen_inter_preimage hU
    ((metricFrame g ho hA).isUniformized_window (c : Bifold A)).isOpen
  refine ⟨_, hO, ⟨hxU, by rwa [mem_preimage, hφx]⟩, (h.isWeightedOn hw c hO
    (hφ.mono inter_subset_left) (fun z hz => hz.2) (L := fun z => (ContinuousLinearMap.proj μ ∘L
      L z) ∘L (WithLp.sndL 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) ∘L Submodule.subtypeL _)
        ((contDiffOn_const.clm_comp (hL.mono inter_subset_left)).clm_comp
          contDiffOn_const)).congr hO fun t z hz => ?_⟩
  refine (congrFun (congrFun (congrFun (ofForm_toForm g hA (u t).2.2) i) z) μ).symm.trans
    (congrFun (e _ (isSmooth_toForm g ho hA hB (u t).2.2) z hz.1) μ)

/-- **The bounds of the components and of the readings.** -/
theorem isReadingPath_pairEquiv_iff (hw : ∀ t, 0 ≤ w t) : IsReadingPath
      (quaternionBundle g ho hA hB).imaginaryPairs.readings w
        (fun t => pairEquiv g ho hA hB (u t)) ↔
      ∀ i, IsWeightedOn w (A.domain i) (fun z : ℝ × Coord 3 => (u z.1).1.1 i z.2) ∧
        ∀ μ, IsWeightedOn w (A.domain i) fun z : ℝ × Coord 3 => (u z.1).1.2 i z.2 μ := by
  refine ⟨fun h i => ⟨isWeightedOn_fst g ho hA hB hw h i, isWeightedOn_snd g ho hA hB hw h i⟩,
    fun h => isReadingPath_of_forall (E' := Coord 3) (G := End3 × (Fin 3 → End3)) hw fun c
      (v : Over A) hv => ?_⟩
  have h2 (i : A.Index) : IsWeightedOn w (A.domain i) fun z : ℝ × Coord 3 =>
      ((u z.1).1.1 i z.2, (u z.1).1.2 i z.2) := by
    have hO := A.isOpen_domain i
    have hid : ContDiffOn ℝ ∞ (fun y : Coord 3 => y) (A.domain i) := contDiffOn_id
    have h1 := (h i).1.transfer hO hw hO hid (mapsTo_id _) (L := fun _ =>
      ContinuousLinearMap.inl ℝ End3 (Fin 3 → End3)) contDiffOn_const
    have h2 (μ : Fin 3) := ((h i).2 μ).transfer hO hw hO hid (mapsTo_id _) (L := fun _ =>
      ContinuousLinearMap.inr ℝ End3 (Fin 3 → End3) ∘L
        ContinuousLinearMap.single ℝ (fun _ : Fin 3 => End3) μ) contDiffOn_const
    refine (h1.add hO (.sum (s := Finset.univ) hO fun μ _ => h2 μ)).congr hO fun t y hy => ?_
    refine Prod.ext ?_ (funext fun ν => ?_)
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  obtain ⟨W, L, hW, hvW, -, hL, e⟩ := exists_read_toSection g ho hA hB (P := P)
    ((metricFrame g ho hA).window_subset_gauge c hv)
  obtain ⟨W', L', hW', hvW', -, hL', e'⟩ := exists_read_toForm g ho hA hB (P := P)
    ((metricFrame g ho hA).window_subset_gauge c hv)
  obtain ⟨O, hOi, hO, hvO⟩ := eventually_nhds_iff.1 v.eventually_index
  let J := WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] (PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
  let Q := (pairsIn imaginary (valuesIn 3 imaginary)).orthogonalProjectionOnto ∘L
    J.symm.toContinuousLinearMap
  have hWO := (hW.inter hW').inter hO
  have hWO' : W ∩ W' ∩ O ⊆ W := fun z hz => hz.1.1
  refine ⟨W ∩ W' ∩ O, Over.coord, A.domain v.index, _, fun z =>
    Q ∘L (ContinuousLinearMap.inl ℝ _ _ ∘L L z ∘L ContinuousLinearMap.fst ℝ _ _ +
      ContinuousLinearMap.inr ℝ _ _ ∘L L' z ∘L ContinuousLinearMap.snd ℝ _ _), hWO,
        ⟨⟨hvW, hvW'⟩, hvO⟩, A.isOpen_domain _, Over.contMDiff_coord.contMDiffOn, fun z hz => ?_,
          h2 v.index, ?_, fun t z hz => ?_⟩
  · exact hOi z hz.2 ▸ Over.coord_mem z
  · exact contMDiffOn_const.clm_comp ((contMDiffOn_const.clm_comp
      ((hL.mono fun z hz => hz.1.1).clm_comp contMDiffOn_const)).add
        (contMDiffOn_const.clm_comp ((hL'.mono fun z hz => hz.1.2).clm_comp contMDiffOn_const)))
  · have h3 := e _ (u t).2.1 z hz.1.1
    have h4 := e' _ (u t).2.2 z hz.1.2
    rw [hOi z hz.2] at h3 h4
    refine (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _).symm.trans
      (congrArg _ (WithLp.ofLp_injective 2 (Prod.ext (h3.trans ?_) (h4.trans ?_))))
    · exact (add_zero _).symm
    · exact (zero_add _).symm

end FurtherProofs.Orbifold.Official
