/-
The volume of a product of two Riemannian manifolds.
-/
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Canon.Manifold.Orientation.Prod

/-!
# The volume of a product

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.volume_prod`: the volume of a product of two
  Riemannian manifolds is the product of their volumes.
-/

open scoped Manifold ContDiff ENNReal
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The parallelepiped of the vectors of two factors. -/
theorem parallelepiped_append {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {m n : ℕ} (u : Fin m → E) (v : Fin n → E') :
    parallelepiped (Fin.append (fun i => (u i, 0)) fun j => (0, v j) : Fin (m + n) → E × E') =
      parallelepiped u ×ˢ parallelepiped v := by
  have h (c : Fin (m + n) → ℝ) :
      ∑ i, c i • (Fin.append (fun i => (u i, 0)) fun j => (0, v j) : Fin (m + n) → E × E') i =
        (∑ i, c (Fin.castAdd n i) • u i, ∑ j, c (Fin.natAdd m j) • v j) := by
    rw [Fin.sum_univ_add]
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  ext ⟨x, y⟩
  simp only [mem_parallelepiped_iff, mem_prod, h, Prod.ext_iff]
  constructor
  · rintro ⟨c, hc, rfl, rfl⟩
    exact ⟨⟨fun i => c (Fin.castAdd n i), ⟨fun i => hc.1 _, fun i => hc.2 _⟩, rfl⟩,
      fun j => c (Fin.natAdd m j), ⟨fun i => hc.1 _, fun i => hc.2 _⟩, rfl⟩
  · rintro ⟨⟨c, hc, rfl⟩, d, hd, rfl⟩
    refine ⟨Fin.append c d, ⟨fun i => ?_, fun i => ?_⟩, ?_, ?_⟩
    · exact Fin.addCases (fun i => by simpa using hc.1 i) (fun i => by simpa using hd.1 i) i
    · exact Fin.addCases (fun i => by simpa using hc.2 i) (fun i => by simpa using hd.2 i) i
    · simp
    · simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] [BoundarylessManifold I' N] [MeasurableSpace N] [BorelSpace N]
  [SecondCountableTopology N] {m n : ℕ} (T : MetricFrame I M m) (T' : MetricFrame I' N n)

namespace MetricFrame

/-- The volume of a rectangle in the domain of a chart. -/
theorem volume_prod_apply (b : M) (c : N) {s : Set M} {t : Set N} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hsub : s ⊆ (chartAt H b).source) (htub : t ⊆ (chartAt H' c).source) :
    (T.prod T').volume (s ×ˢ t) = T.volume s * T'.volume t := by
  have hS := measurableSet_extChartAt_target_inter_preimage (I := I) b hs
  have hS' := measurableSet_extChartAt_target_inter_preimage (I := I') c ht
  have hp : (extChartAt (I.prod I') (b, c)).target ∩
      (extChartAt (I.prod I') (b, c)).symm ⁻¹' (s ×ˢ t) =
      ((extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' s) ×ˢ
        ((extChartAt I' c).target ∩ (extChartAt I' c).symm ⁻¹' t) := by
    rw [extChartAt_prod]
    exact Set.ext fun _ => and_and_and_comm
  rw [frameVolume_apply_of_subset _ (b, c) (hs.prod ht) (by simpa using prod_mono hsub htub),
    frameVolume_apply_of_subset _ b hs hsub, frameVolume_apply_of_subset _ c ht htub,
    chartVolume_apply _ _ (hs.prod ht), chartVolume_apply _ _ hs, chartVolume_apply _ _ ht, hp]
  set S := (extChartAt I b).target ∩ (extChartAt I b).symm ⁻¹' s
  set S' := (extChartAt I' c).target ∩ (extChartAt I' c).symm ⁻¹' t
  set μ := (finBasis ℝ E).addHaar
  set μ' := (finBasis ℝ E').addHaar
  set ν := (finBasis ℝ (E × E')).addHaar
  let u (x : E) (i : Fin m) : E := tangentCoordChange I ((extChartAt I b).symm x) b
    ((extChartAt I b).symm x) (T.frame i ((extChartAt I b).symm x))
  let v (y : E') (j : Fin n) : E' := tangentCoordChange I' ((extChartAt I' c).symm y) c
    ((extChartAt I' c).symm y) (T'.frame j ((extChartAt I' c).symm y))
  let w (p : E × E') : Fin (m + n) → E × E' :=
    Fin.append (fun i => (u p.1 i, 0)) fun j => (0, v p.2 j)
  calc ∫⁻ p in S ×ˢ S', chartDensity (T.prod T').frame (b, c) p ∂ν
      = ∫⁻ p in S ×ˢ S', (ν (parallelepiped (w p)))⁻¹ ∂ν := by
        refine setLIntegral_congr_fun (hS.prod hS') fun p h => ?_
        refine congrArg (fun v => (ν (parallelepiped v))⁻¹) (funext fun i => ?_)
        have hp' : (extChartAt (I.prod I') (b, c)).symm p =
            ((extChartAt I b).symm p.1, (extChartAt I' c).symm p.2) := by
          rw [extChartAt_prod]
          rfl
        rw [hp']
        refine (congrArg (fun A : E × E' →L[ℝ] E × E' => A (productFrame T.frame T'.frame i
          ((extChartAt I b).symm p.1, (extChartAt I' c).symm p.2))) (tangentCoordChange_prod
            (p := ((extChartAt I b).symm p.1, (extChartAt I' c).symm p.2)) (q := (b, c))
            (z := ((extChartAt I b).symm p.1, (extChartAt I' c).symm p.2)) (I := I) (J := I')
            ⟨mem_extChartAt_source _, (extChartAt I b).map_target h.1.1⟩
            ⟨mem_extChartAt_source _, (extChartAt I' c).map_target h.2.1⟩)).trans ?_
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · have hw : w p (Fin.castAdd n i) = (u p.1 i, 0) := Fin.append_left _ _ i
          rw [productFrame_castAdd, hw]
          exact Prod.ext rfl (map_zero (tangentCoordChange I' ((extChartAt I' c).symm p.2) c
            ((extChartAt I' c).symm p.2)))
        · have hw : w p (Fin.natAdd m j) = (0, v p.2 j) := Fin.append_right _ _ j
          rw [productFrame_natAdd, hw]
          exact Prod.ext (map_zero (tangentCoordChange I ((extChartAt I b).symm p.1) b
            ((extChartAt I b).symm p.1))) rfl
    _ = ∫⁻ p in S ×ˢ S', ((μ.prod μ') (parallelepiped (w p)))⁻¹ ∂(μ.prod μ') := by
        rw [← withDensity_apply _ (hS.prod hS'), ← withDensity_apply _ (hS.prod hS')]
        exact congrArg (fun m : Measure (E × E') => m (S ×ˢ S'))
          (withDensity_inv_parallelepiped_eq (μ.prod μ') ν fun i p => w p i)
    _ = ∫⁻ p in S ×ˢ S', chartDensity T.frame b p.1 * chartDensity T'.frame c p.2
          ∂(μ.prod μ') := by
        refine setLIntegral_congr_fun (hS.prod hS') fun p h => ?_
        rw [parallelepiped_append, Measure.prod_prod]
        exact ENNReal.mul_inv (Or.inl fun h0 => T.chartDensity_ne_top b h.1.1
          (ENNReal.inv_eq_top.2 h0)) (Or.inr fun h0 => T'.chartDensity_ne_top c h.2.1
            (ENNReal.inv_eq_top.2 h0))
    _ = (∫⁻ x in S, chartDensity T.frame b x ∂μ) * ∫⁻ y in S', chartDensity T'.frame c y ∂μ' := by
        rw [← Measure.prod_restrict]
        exact lintegral_prod_mul
          (((T.continuousOn_chartDensity b).mono inter_subset_left).aemeasurable hS)
          (((T'.continuousOn_chartDensity c).mono inter_subset_left).aemeasurable hS')

/-- **The volume of a product** is the product of the volumes. -/
theorem volume_prod [SecondCountableTopology M] : (T.prod T').volume = T.volume.prod T'.volume := by
  obtain ⟨K, hK, hKu⟩ := TopologicalSpace.countable_cover_nhds fun c : M × N =>
    chart_source_mem_nhds (ModelProd H H') c
  refine (Measure.ext_iff_of_biUnion_eq_univ hK hKu).2 fun c _ => ?_
  have h1 := (chartAt H c.1).open_source.measurableSet
  have h2 := (chartAt H' c.2).open_source.measurableSet
  rw [prodChartedSpace_chartAt, OpenPartialHomeomorph.prod_source, ← Measure.prod_restrict]
  refine (Measure.prod_eq fun s t hs ht => ?_).symm
  rw [Measure.restrict_apply (hs.prod ht), Measure.restrict_apply hs, Measure.restrict_apply ht,
    prod_inter_prod]
  exact T.volume_prod_apply T' c.1 c.2 (hs.inter h1) (ht.inter h2) inter_subset_right
    inter_subset_right

end MetricFrame

end FurtherProofs.InstantonKnot
