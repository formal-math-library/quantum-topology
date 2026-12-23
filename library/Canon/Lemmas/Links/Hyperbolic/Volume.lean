/-
The volume of hyperbolic space in all dimensions.
-/
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Links.Hyperbolic.HalfSpace
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.MeasureTheory.UniformlyDistributed
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The volume of hyperbolic space

The hyperbolic volume of a set of points of the upper half-space is its measure for the density
`1 / xₙⁿ⁺¹`. The similarities preserve it and act transitively, so that all balls of one radius have
the same volume. Hence every isometry preserves the volume.

## Main results

* `Published.Hyperbolic.hyperbolicVolume_eq`: the volume in the coordinates of `ℝⁿ⁺¹`.
* `Published.Hyperbolic.hyperbolicVolume_image`: the isometries preserve the volume.
-/

noncomputable section

open Hyperbolic MeasureTheory Metric Set
open scoped ENNReal

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The hyperbolic volume of a set of points of the upper half-space model. -/
def hyperbolicVolume (D : Set (HalfSpaceModel n)) : ℝ≥0∞ :=
  UpperHalfSpace.hyperbolicMeasure {p : UpperHalfSpace n | (⟨p.1, p.2⟩ : HalfSpaceModel n) ∈ D}

/-- The inclusion of the upper half-space in `ℝⁿ⁺¹`. -/
def inclusion (x : HalfSpaceModel n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  x.1

/-- The measure of `ℝⁿ⁺¹` with the density `1 / xₙⁿ⁺¹`. -/
def densityMeasure (n : ℕ) : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
  volume.withDensity fun z => ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹

/-- The hyperbolic volume is given by the density `1 / xₙⁿ⁺¹` in `ℝⁿ⁺¹`. -/
theorem hyperbolicVolume_eq (D : Set (HalfSpaceModel n)) :
    hyperbolicVolume D = densityMeasure n (inclusion '' D) := by
  let j : UpperHalfSpace n → EuclideanSpace ℝ (Fin (n + 1)) := fun p => p.1
  have hj : MeasurableEmbedding j := by
    have hr : range j = {v | 0 < v (Fin.last n)} := by
      ext v
      exact ⟨fun ⟨p, hp⟩ => hp ▸ p.last_pos, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
    have ho : IsOpen {v : EuclideanSpace ℝ (Fin (n + 1)) | 0 < v (Fin.last n)} :=
      isOpen_lt continuous_const (by fun_prop)
    refine ⟨fun p q h => UpperHalfSpace.ext h, Measurable.of_comap_le le_rfl, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [image_preimage_eq_inter_range, hr]
    exact ht.inter ho.measurableSet
  have hσ : SigmaFinite (volume.comap j) := ⟨⟨⟨fun i => j ⁻¹' spanningSets volume i,
    fun _ => trivial, fun i => ?_, by rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]⟩⟩⟩
  swap
  · rw [hj.comap_apply]
    exact (measure_mono (image_preimage_subset j _)).trans_lt (measure_spanningSets_lt_top volume i)
  have himg : inclusion '' D =
      j '' {p : UpperHalfSpace n | (⟨p.1, p.2⟩ : HalfSpaceModel n) ∈ D} := by
    ext v
    exact ⟨fun ⟨x, hx, hv⟩ => ⟨⟨x.1, x.2⟩, hx, hv⟩, fun ⟨p, hp, hv⟩ => ⟨_, hp, hv⟩⟩
  rw [himg, hyperbolicVolume, UpperHalfSpace.hyperbolicMeasure, densityMeasure]
  set A := {p : UpperHalfSpace n | (⟨p.1, p.2⟩ : HalfSpaceModel n) ∈ D}
  rw [withDensity_apply', withDensity_apply']
  have h1 : (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (j '' A) =
      ((volume.comap j).map j).restrict (j '' A) := by
    rw [hj.map_comap, Measure.restrict_restrict_of_subset (image_subset_range j A)]
  rw [h1, hj.restrict_map, hj.lintegral_map, preimage_image_eq _ hj.injective]
  rfl

/-- The multiplication by `s > 0` followed by a horizontal translation preserves the density
`1 / xₙⁿ⁺¹`. -/
theorem measurePreserving_densityMeasure {s : ℝ} (hs : 0 < s) (b : EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (fun v => s • v + vector b 0) (densityMeasure n) (densityMeasure n) := by
  set T : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun v => s • v + vector b 0
  have hT : Measurable T := by fun_prop
  have hsn : 0 < s ^ (n + 1) := pow_pos hs _
  have hmap : volume.map T = ENNReal.ofReal (s ^ (n + 1))⁻¹ • volume := by
    have h1 := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) hs.ne'
    rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 hsn)] at h1
    have h2 : T = (fun v => v + vector b 0) ∘ (fun v => s • v) := rfl
    rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), h1, Measure.map_smul,
      map_add_right_eq_self]
  set f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ≥0∞ :=
    fun z => ENNReal.ofReal ((z (Fin.last n)) ^ (n + 1))⁻¹
  have hf : Measurable f := by fun_prop
  have hfT : ∀ v, f v = ENNReal.ofReal (s ^ (n + 1)) * f (T v) := fun v => by
    simp only [f, T]
    rw [← ENNReal.ofReal_mul hsn.le]
    congr 1
    rw [PiLp.add_apply, PiLp.smul_apply, vector_last, add_zero, smul_eq_mul, mul_pow, mul_inv,
      mul_inv_cancel_left₀ hsn.ne']
  refine ⟨hT, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hT hA, densityMeasure, withDensity_apply _ (hT hA), withDensity_apply _ hA]
  calc ∫⁻ v in T ⁻¹' A, f v = ∫⁻ v in T ⁻¹' A, ENNReal.ofReal (s ^ (n + 1)) * f (T v) := by
        simp_rw [← hfT]
    _ = ENNReal.ofReal (s ^ (n + 1)) * ∫⁻ v in T ⁻¹' A, f (T v) :=
        lintegral_const_mul _ (hf.comp hT)
    _ = ENNReal.ofReal (s ^ (n + 1)) * ∫⁻ v in A, f v ∂(volume.map T) := by
        rw [setLIntegral_map hA hf hT]
    _ = ∫⁻ v in A, f v := by
        rw [hmap, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
          ← ENNReal.ofReal_mul hsn.le, mul_inv_cancel₀ hsn.ne', ENNReal.ofReal_one, one_mul]

/-- The Borel sets of the upper half-space model. -/
local instance : MeasurableSpace (HalfSpaceModel n) := borel _

local instance : BorelSpace (HalfSpaceModel n) := ⟨rfl⟩

/-- The inclusion of the upper half-space in `ℝⁿ⁺¹` is a measurable embedding. -/
theorem measurableEmbedding_inclusion : MeasurableEmbedding (inclusion (n := n)) :=
  have h : Topology.IsOpenEmbedding (inclusion (n := n)) := HalfSpaceModel.isOpenEmbedding_val
  h.measurableEmbedding

/-- The hyperbolic volume as a measure on the upper half-space model. -/
def volumeMeasure (n : ℕ) : Measure (HalfSpaceModel n) :=
  (densityMeasure n).comap inclusion

/-- The value of the measure is the hyperbolic volume. -/
theorem volumeMeasure_apply (D : Set (HalfSpaceModel n)) :
    volumeMeasure n D = hyperbolicVolume D := by
  rw [hyperbolicVolume_eq]
  exact measurableEmbedding_inclusion.comap_apply _ D

/-- The hyperbolic volume of a compact set is finite. -/
theorem hyperbolicVolume_lt_top {K : Set (HalfSpaceModel n)} (hK : IsCompact K) :
    hyperbolicVolume K < ∞ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · rw [hyperbolicVolume_eq, image_empty, measure_empty]
    exact ENNReal.zero_lt_top
  have hh : Continuous fun x : HalfSpaceModel n => x.height :=
    (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last n)).continuous.comp continuous_subtype_val
  obtain ⟨x₀, -, hmin⟩ := hK.exists_isMinOn hne hh.continuousOn
  have h0 : 0 < x₀.height := x₀.2
  have hK' : IsCompact (inclusion '' K) := hK.image continuous_subtype_val
  rw [hyperbolicVolume_eq, densityMeasure, withDensity_apply _ hK'.measurableSet]
  calc ∫⁻ v in inclusion '' K, ENNReal.ofReal ((v (Fin.last n)) ^ (n + 1))⁻¹
      ≤ ∫⁻ _ in inclusion '' K, ENNReal.ofReal (x₀.height ^ (n + 1))⁻¹ := by
        refine setLIntegral_mono measurable_const ?_
        rintro _ ⟨x, hx, rfl⟩
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ (pow_pos h0 _)
          (pow_le_pow_left₀ h0.le (hmin hx) _))
    _ < ∞ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK'.measure_lt_top

/-- A nonempty open set has positive hyperbolic volume. -/
theorem hyperbolicVolume_pos {U : Set (HalfSpaceModel n)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < hyperbolicVolume U := by
  have hV : IsOpen (inclusion '' U) := HalfSpaceModel.isOpenEmbedding_val.isOpenMap _ hU
  rw [hyperbolicVolume_eq, densityMeasure, pos_iff_ne_zero, Ne,
    withDensity_apply_eq_zero (by fun_prop)]
  have h : {v : EuclideanSpace ℝ (Fin (n + 1)) |
      ENNReal.ofReal ((v (Fin.last n)) ^ (n + 1))⁻¹ ≠ 0} ∩ inclusion '' U = inclusion '' U := by
    refine inter_eq_right.2 ?_
    rintro _ ⟨x, -, rfl⟩
    exact (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos x.2 _))).ne'
  rw [h]
  exact (hV.measure_pos volume (hne.image _)).ne'

/-- The similarities with trivial linear part preserve the hyperbolic volume. -/
theorem hyperbolicVolume_image_similarity {s : ℝ} (hs : 0 < s) (b : EuclideanSpace ℝ (Fin n))
    (D : Set (HalfSpaceModel n)) :
    hyperbolicVolume (similarity s hs (.refl ℝ _) b '' D) = hyperbolicVolume D := by
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
    (MeasurableEquiv.smul₀ s hs.ne').trans (MeasurableEquiv.addRight (vector b 0))
  have h : inclusion '' (similarity s hs (.refl ℝ _) b '' D) = e '' (inclusion '' D) := by
    rw [image_image, image_image]
    exact image_congr fun x _ => coe_similarity hs b x
  rw [hyperbolicVolume_eq, hyperbolicVolume_eq, h,
    ← (measurePreserving_densityMeasure hs b).measure_preimage_emb e.measurableEmbedding]
  exact congrArg _ (e.injective.preimage_image _)

/-- The isometries of hyperbolic space preserve the volume. -/
theorem measurePreserving_volumeMeasure (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    MeasurePreserving g (volumeMeasure n) (volumeMeasure n) := by
  refine IsometryEquiv.measurePreserving_of_forall_measure_ball_eq _
    (fun r => volumeMeasure n (ball (point 0 1 one_pos) r)) (fun r hr => ?_) (fun r => ?_)
    (fun x r => ?_) g
  · rw [volumeMeasure_apply]
    exact (hyperbolicVolume_pos isOpen_ball (nonempty_ball.2 hr)).ne'
  · refine ((measure_mono ball_subset_closedBall).trans_lt ?_).ne
    rw [volumeMeasure_apply]
    exact hyperbolicVolume_lt_top (isCompact_closedBall _ r)
  · have hx : 0 < x.height := x.2
    rw [volumeMeasure_apply, volumeMeasure_apply,
      ← hyperbolicVolume_image_similarity hx (base x) (ball (point 0 1 one_pos) r),
      IsometryEquiv.image_ball, similarity_point x hx]

/-- The image of a set under an isometry has the volume of the set. -/
theorem hyperbolicVolume_image (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n)
    (D : Set (HalfSpaceModel n)) : hyperbolicVolume (g '' D) = hyperbolicVolume D := by
  rw [← volumeMeasure_apply, ← volumeMeasure_apply,
    ← (measurePreserving_volumeMeasure g).measure_preimage_emb g.toHomeomorph.measurableEmbedding,
    g.injective.preimage_image]

/-- Hyperbolic space has infinite volume. -/
theorem hyperbolicVolume_univ : hyperbolicVolume (univ : Set (HalfSpaceModel n)) = ∞ := by
  by_contra hfin
  let x : ℕ → HalfSpaceModel n := fun k => point 0 (Real.exp (2 * k)) (Real.exp_pos _)
  have hdist : ∀ k l, k < l → 2 ≤ dist (x l) (x k) := fun k l hkl => by
    have h1 := HalfSpaceModel.height_mul_exp_neg_dist_le (x l) (x k)
    rw [height_point, height_point, ← Real.exp_add, Real.exp_le_exp] at h1
    have h2 : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    linarith
  have hdisj : Pairwise (Function.onFun Disjoint fun k => ball (x k) 1) := fun k l hkl => by
    refine ball_disjoint_ball ?_
    rw [one_add_one_eq_two]
    rcases hkl.lt_or_gt with h | h
    · exact dist_comm (x l) (x k) ▸ hdist k l h
    · exact hdist l k h
  have hball : ∀ k, volumeMeasure n (ball (x k) 1) = volumeMeasure n (ball (x 0) 1) := fun k => by
    obtain ⟨g, hg⟩ := exists_apply_eq (x 0) (x k)
    rw [volumeMeasure_apply, volumeMeasure_apply, ← hyperbolicVolume_image g (ball (x 0) 1),
      IsometryEquiv.image_ball, hg]
  have h0 : 0 < volumeMeasure n (ball (x 0) 1) := by
    rw [volumeMeasure_apply]
    exact hyperbolicVolume_pos isOpen_ball (nonempty_ball.2 one_pos)
  have h1 := Measure.finite_const_le_meas_of_disjoint_iUnion (volumeMeasure n) h0
    (fun k => measurableSet_ball) hdisj (ne_top_of_le_ne_top (by rwa [volumeMeasure_apply])
      (measure_mono (subset_univ _)))
  exact infinite_univ (h1.subset fun k _ => (hball k).ge)

end Published.Hyperbolic

end
