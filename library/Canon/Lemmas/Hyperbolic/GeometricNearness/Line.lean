/-
The volume of the hyperbolic line and of its open subsets.
-/
import Canon.Hyperbolic.GeometricNearness
import Canon.Lemmas.Hyperbolic.GeometricNearness.Circle
import Canon.Lemmas.Hyperbolic.SpaceStructure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# The volume of the hyperbolic line

In the parameter `u ↦ exp u` the form `dx / x` of the hyperbolic line is Lebesgue measure, and the
charts of an open subset of the line are, near each point, isometries. So the volumes of the
pieces of a countable covering of an open subset of infinite length have an infinite sum.

## Main results

* `Hyperbolic.ManifoldStructure.not_hasFiniteVolume_of_isOpenEmbedding`: an open subset of the
  line of infinite length is not of finite volume.
* `Hyperbolic.ManifoldStructure.not_hasFiniteVolume_selfStructure_one`: the hyperbolic line is
  not of finite volume.
-/

open Set Topology Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Hyperbolic

open GeodesicCircle

/-- The volume of a set of points of the hyperbolic line is at least the length of the set of
their parameters. -/
theorem volume_logHeight_image_le (B : Set (Space 1)) :
    volume (logHeight '' B) ≤ (volume.withDensity fun z : EuclideanSpace ℝ (Fin 1) =>
      ENNReal.ofReal ((z (Fin.last 0)) ^ (0 + 1))⁻¹) (Space.coord (n := 0) '' B) := by
  let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun z => z (Fin.last 0)
  have hπ : MeasurePreserving π volume volume :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp (Fin 1))
  set ν : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal x⁻¹ with hν
  have hdens : (volume.withDensity fun z : EuclideanSpace ℝ (Fin 1) =>
      ENNReal.ofReal ((z (Fin.last 0)) ^ (0 + 1))⁻¹).map π = ν := by
    ext T hT
    rw [Measure.map_apply hπ.measurable hT, withDensity_apply _ (hπ.measurable hT), hν,
      withDensity_apply _ hT, ← hπ.setLIntegral_comp_preimage hT (by fun_prop)]
    simp [π]
  have hle : ν (π '' (Space.coord (n := 0) '' B)) ≤ (volume.withDensity fun z :
      EuclideanSpace ℝ (Fin 1) => ENNReal.ofReal ((z (Fin.last 0)) ^ (0 + 1))⁻¹)
        (Space.coord (n := 0) '' B) := by
    have hinj : Function.Injective π := fun z w h => by
      ext i
      obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
      exact h
    have hme : MeasurableEmbedding π := Continuous.measurableEmbedding (by fun_prop) hinj
    rw [← hdens, hme.map_apply, hinj.preimage_image]
  refine le_trans ?_ hle
  set T := toMeasurable ν (π '' (Space.coord (n := 0) '' B)) with hT_def
  rw [← measure_toMeasurable (π '' (Space.coord (n := 0) '' B))]
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  set E := Real.exp ⁻¹' T with hE
  have hEm : MeasurableSet E := Real.measurable_exp hTm
  have hsub : logHeight '' B ⊆ E := by
    rintro _ ⟨p, hp, rfl⟩
    refine subset_toMeasurable _ _ ⟨_, mem_image_of_mem _ hp, ?_⟩
    exact (Real.exp_log (Space.toHalfSpaceModel p).2).symm
  refine (measure_mono hsub).trans ?_
  calc volume E = ∫⁻ u in E, ENNReal.ofReal |Real.exp u| * ENNReal.ofReal (Real.exp u)⁻¹ := by
        rw [← setLIntegral_one]
        refine setLIntegral_congr_fun hEm fun u _ => ?_
        rw [← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (Real.exp_pos u),
          mul_inv_cancel₀ (Real.exp_ne_zero u), ENNReal.ofReal_one]
    _ = ∫⁻ x in Real.exp '' E, ENNReal.ofReal x⁻¹ :=
        (lintegral_image_eq_lintegral_abs_deriv_mul hEm
          (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
          fun x => ENNReal.ofReal x⁻¹).symm
    _ ≤ ∫⁻ x in T, ENNReal.ofReal x⁻¹ := lintegral_mono_set (image_preimage_subset _ _)
    _ = ν T := (withDensity_apply _ hTm).symm

namespace ManifoldStructure

/-- A hyperbolic manifold given by an open embedding into the hyperbolic line onto a set of
infinite length is not of finite volume. -/
theorem not_hasFiniteVolume_of_isOpenEmbedding {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] {ι : M → Space 1} (hι : IsOpenEmbedding ι)
    (hlen : volume (logHeight '' range ι) = ⊤) :
    ¬ HasFiniteVolume (n := 0) (ofStructure
      (GX.Structure.ofLocalHomeomorph (Space 1 ≃ᵢ Space 1) hι.isLocalHomeomorph)) := by
  rintro ⟨c, hc, hmem, hcov, hsum⟩
  refine hsum.ne (top_le_iff.1 ?_)
  have hle : ∀ p : c,
      volume (logHeight '' (ι '' p.1.2)) ≤ volume (logHeight '' (p.1.1 '' p.1.2)) := by
    rintro ⟨⟨φ₀, A₀⟩, hp⟩
    obtain ⟨hφ₀, hA₀⟩ := hmem _ hp
    change volume (logHeight '' (ι '' A₀)) ≤ volume (logHeight '' (φ₀ '' A₀))
    rcases A₀.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
    · exact (measure_mono (by rintro _ ⟨_, ⟨_, h, _⟩, _⟩; exact absurd h (notMem_empty _))).trans
        (zero_le.trans' (measure_empty (μ := volume)).le)
    have : Nonempty M := ⟨a₀⟩
    let i := hι.toOpenPartialHomeomorph ι
    have hi : i ∈ (ofStructure (GX.Structure.ofLocalHomeomorph (Space 1 ≃ᵢ Space 1)
        hι.isLocalHomeomorph)).atlas :=
      GX.Structure.mem_atlas_ofLocalHomeomorph hι.isLocalHomeomorph fun _ _ => rfl
    -- the chart read in the coordinate of the line
    let φ : OpenPartialHomeomorph (Space 1) (Space 1) := i.symm.trans φ₀
    let A : Set (Space 1) := ι '' A₀
    have hA : A ⊆ φ.source := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨i.map_source (mem_univ a), by
        change i.symm (i a) ∈ φ₀.source
        rw [i.left_inv (mem_univ a)]
        exact hA₀ ha⟩
    have himg : φ '' A = φ₀ '' A₀ := by
      change φ '' (ι '' A₀) = _
      rw [image_image]
      refine image_congr fun a _ => ?_
      exact congrArg φ₀ (i.left_inv (mem_univ a))
    refine le_of_le_of_eq (b := volume (logHeight '' (φ '' A))) ?_
      (congrArg (fun B : Set (Space 1) => volume (logHeight '' B)) himg)
    change volume (logHeight '' A) ≤ volume (logHeight '' (φ '' A))
    have hcomp : ∀ y ∈ φ.source, ∃ g : Space 1 ≃ᵢ Space 1, ∀ᶠ z in 𝓝 y, φ z = g • z := by
      rintro y ⟨hy, hy'⟩
      obtain ⟨g, hg⟩ := (ofStructure (GX.Structure.ofLocalHomeomorph (Space 1 ≃ᵢ Space 1)
        hι.isLocalHomeomorph)).compatible i hi φ₀ hφ₀ (i.symm y) ⟨mem_univ _, hy'⟩
      refine ⟨g, ?_⟩
      filter_upwards [(i.symm.continuousAt hy).eventually hg, i.open_target.mem_nhds hy]
        with z hz hzr
      exact hz.trans (congrArg (g • ·) (i.right_inv hzr))
    let f : ℝ → ℝ := fun u => logHeight (φ (linePoint u))
    let e : ℝ ≃ᵢ HalfSpaceModel 0 :=
      IsometryEquiv.mk' linePoint logHeight linePoint_logHeight isometry_linePoint
    let P : Set ℝ := linePoint ⁻¹' φ.source
    have hP : IsOpen P := φ.open_source.preimage isometry_linePoint.continuous
    have hinj : InjOn f P := fun u hu v hv h => by
      rw [← logHeight_linePoint u, ← logHeight_linePoint v, φ.injOn hu hv (ext_logHeight h)]
    have hloc : ∀ u : P, ∃ g : ℝ ≃ᵢ ℝ, ∀ᶠ v in 𝓝 (u : ℝ), f v = g v := fun ⟨u, hu⟩ => by
      obtain ⟨g, hg⟩ := hcomp (linePoint u) hu
      exact ⟨(e.trans g).trans e.symm,
        ((isometry_linePoint.continuous.tendsto u).eventually hg).mono fun v hv =>
          congrArg logHeight hv⟩
    choose g hg using hloc
    choose V hVsub hVo hVu using fun u : P => mem_nhds_iff.1 (hg u)
    obtain ⟨t, htc, htU⟩ := TopologicalSpace.isOpen_iUnion_countable V hVo
    have hcover : P ⊆ ⋃ u ∈ t, V u := fun u hu => by
      rw [htU]
      exact mem_iUnion.2 ⟨⟨u, hu⟩, hVu ⟨u, hu⟩⟩
    rcases t.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · have : logHeight '' A = ∅ := eq_empty_of_forall_notMem fun u hu => by
        obtain ⟨q, hq, rfl⟩ := hu
        have hq' : logHeight q ∈ P := by
          change linePoint (logHeight q) ∈ φ.source
          rw [linePoint_logHeight]
          exact hA hq
        simpa using hcover hq'
      rw [this, measure_empty]
      exact zero_le
    obtain ⟨seq, rfl⟩ := htc.exists_eq_range ⟨u₀, hu₀⟩
    let D : ℕ → Set ℝ := disjointed fun k => P ∩ V (seq k)
    have hDm : ∀ k, MeasurableSet (D k) :=
      MeasurableSet.disjointed fun k => (hP.inter (hVo _)).measurableSet
    have hDsub : ∀ k, D k ⊆ P ∩ V (seq k) := disjointed_subset _
    set L := logHeight '' (φ '' A)
    set W := toMeasurable volume L
    have hgm : ∀ k, Measurable (g (seq k)) := fun k => (g (seq k)).continuous.measurable
    have hstep : logHeight '' A ⊆ ⋃ k, D k ∩ g (seq k) ⁻¹' W := by
      rintro _ ⟨q, hq, rfl⟩
      have hqP : logHeight q ∈ P := by
        change linePoint (logHeight q) ∈ φ.source
        rw [linePoint_logHeight]
        exact hA hq
      have hq' : logHeight q ∈ ⋃ k, D k := by
        rw [iUnion_disjointed]
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ := mem_iUnion₂.1 (hcover hqP)
        exact mem_iUnion.2 ⟨k, hqP, hk⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 hq'
      refine mem_iUnion.2 ⟨k, hk, subset_toMeasurable _ _ ⟨φ q, mem_image_of_mem _ hq, ?_⟩⟩
      rw [← (hVsub _ (hDsub k hk).2 : f (logHeight q) = g (seq k) (logHeight q))]
      exact congrArg (fun z => logHeight (φ z)) (linePoint_logHeight q).symm
    have hdisj : Pairwise
        (Function.onFun Disjoint fun k => g (seq k) '' (D k ∩ g (seq k) ⁻¹' W)) := by
      intro i j hij
      refine disjoint_left.2 ?_
      rintro _ ⟨v, ⟨hv, -⟩, rfl⟩ ⟨w, ⟨hw, -⟩, hwv⟩
      rw [← (hVsub _ (hDsub i hv).2 : f v = g (seq i) v),
        ← (hVsub _ (hDsub j hw).2 : f w = g (seq j) w)] at hwv
      have := hinj (hDsub j hw).1 (hDsub i hv).1 hwv
      subst this
      exact disjoint_left.1 (disjoint_disjointed _ hij) hv hw
    calc volume (logHeight '' A) ≤ volume (⋃ k, D k ∩ g (seq k) ⁻¹' W) := measure_mono hstep
      _ ≤ ∑' k, volume (D k ∩ g (seq k) ⁻¹' W) := measure_iUnion_le _
      _ = ∑' k, volume (g (seq k) '' (D k ∩ g (seq k) ⁻¹' W)) := by
          refine tsum_congr fun k => ?_
          rw [← hausdorffMeasure_real, IsometryEquiv.hausdorffMeasure_image]
      _ = volume (⋃ k, g (seq k) '' (D k ∩ g (seq k) ⁻¹' W)) := by
          refine (measure_iUnion hdisj fun k => ?_).symm
          exact (g (seq k)).toHomeomorph.measurableEmbedding.measurableSet_image.2
            ((hDm k).inter (hgm k (measurableSet_toMeasurable _ _)))
      _ ≤ volume W := measure_mono (iUnion_subset fun k => image_subset_iff.2 inter_subset_right)
      _ = volume L := measure_toMeasurable L
  calc ⊤ = volume (logHeight '' range ι) := hlen.symm
    _ ≤ volume (⋃ p : c, logHeight '' (ι '' p.1.2)) := by
        refine measure_mono ?_
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 (hcov.symm.subset (mem_univ x))
        exact mem_iUnion.2 ⟨⟨p, hp⟩, mem_image_of_mem _ (mem_image_of_mem _ hx)⟩
    _ ≤ ∑' p : c, volume (logHeight '' (ι '' p.1.2)) :=
        have := hc.to_subtype
        measure_iUnion_le _
    _ ≤ _ := ENNReal.tsum_le_tsum fun p => (hle p).trans (volume_logHeight_image_le _)

/-- The hyperbolic line is not of finite volume. -/
theorem not_hasFiniteVolume_selfStructure_one :
    ¬ HasFiniteVolume (n := 0) (Space.selfStructure 1) := by
  refine not_hasFiniteVolume_of_isOpenEmbedding (Homeomorph.refl (Space 1)).isOpenEmbedding ?_
  refine (congrArg volume (eq_univ_of_forall fun u => ?_)).trans Real.volume_univ
  exact ⟨linePoint u, ⟨linePoint u, rfl⟩, logHeight_linePoint u⟩

end ManifoldStructure

end Hyperbolic

end
