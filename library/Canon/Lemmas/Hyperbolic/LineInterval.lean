/-
An open interval of the hyperbolic line: of finite volume and not complete.
-/
import Canon.Lemmas.Hyperbolic.HyperbolicLine
import Canon.Lemmas.Hyperbolic.PathDistance
import Canon.Lemmas.Hyperbolic.PathDistanceTopology
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# An open interval of the hyperbolic line

The points of `U¹` of height between 1 and 2 form a connected hyperbolic manifold whose volume
`∫ dx / x` is finite. It is not complete: the points of height `1 + 1 / (k + 2)` form a Cauchy
sequence without a limit.

## Main results

* `Hyperbolic.LineInterval.not_completeSpace`: the interval is not complete.
* `Hyperbolic.LineInterval.exists_finite_cover`: a covering by one chart of finite volume.
-/

open Set Topology Filter MeasureTheory
open scoped ENNReal

noncomputable section

namespace Hyperbolic.LineInterval

open HalfSpaceModel

/-- The points of the hyperbolic line of height between 1 and 2. -/
def carrier : Set (Space 1) :=
  {p : HalfSpaceModel 0 | 1 < p.height ∧ p.height < 2}

theorem isOpen_carrier : IsOpen carrier :=
  (isOpen_lt continuous_const continuous_height).inter
    (isOpen_lt continuous_height continuous_const)

/-- The hyperbolic structure of the interval. -/
def hypStructure : ManifoldStructure 1 carrier :=
  Space.openStructure isOpen_carrier

/-- The interval is connected. -/
theorem connectedSpace : ConnectedSpace carrier := by
  let f : Ioo (1 : ℝ) 2 → carrier := fun t =>
    ⟨axisPoint 0 t.1 (one_pos.trans t.2.1), by
      change 1 < (axisPoint 0 t.1 _).height ∧ (axisPoint 0 t.1 _).height < 2
      rw [height_axisPoint]
      exact t.2⟩
  have : ConnectedSpace (Ioo (1 : ℝ) 2) :=
    Subtype.connectedSpace (isConnected_Ioo one_lt_two)
  refine Function.Surjective.connectedSpace (f := f) (fun p => ?_) ?_
  · exact ⟨⟨(p.1 : HalfSpaceModel 0).height, p.2⟩,
      Subtype.ext (axisPoint_height (p.1 : HalfSpaceModel 0) (p.1 : HalfSpaceModel 0).2)⟩
  · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_subtype_val.smul
      (continuous_const (y := EuclideanSpace.single (𝕜 := ℝ) (Fin.last 0) (1 : ℝ)))).congr
      fun t => by
        ext i
        obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
        simp

/-- The interval is not complete for the distance of its paths. -/
theorem not_completeSpace : ¬ CompleteSpace hypStructure.Metrized := by
  intro hcomp
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 + 1 / (k + 2) := fun k => by positivity
  have hmem : ∀ k : ℕ, (axisPoint 0 (1 + 1 / (k + 2)) (hpos k) : Space 1) ∈ carrier := fun k => by
    change 1 < (axisPoint 0 _ (hpos k)).height ∧ (axisPoint 0 _ (hpos k)).height < 2
    rw [height_axisPoint]
    have h1 : (0 : ℝ) < 1 / (k + 2) := by positivity
    have h2 : (1 : ℝ) / (k + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [k.cast_nonneg (α := ℝ)]
    exact ⟨by linarith, by linarith⟩
  let u : ℕ → carrier := fun k => ⟨_, hmem k⟩
  have hlim : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k + 2)) atTop (𝓝 1) := by
    have h := (tendsto_add_atTop_iff_nat 1).2
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa [add_assoc, one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add h
  have hle : ∀ j k : ℕ, hypStructure.pathEDist (u j) (u k) ≤
      edist (Real.log (1 + 1 / (j + 2))) (Real.log (1 + 1 / (k + 2))) := by
    intro j k
    have hseg : ∀ t, segment (u j).1 (u k).1 t ∈ (carrier : Set (HalfSpaceModel 0)) := fun t => by
      refine ⟨lt_of_lt_of_le (lt_min (u j).2.1 (u k).2.1)
        (min_height_le_segment (u j).1 (u k).1 t), ?_⟩
      change (segment (u j).1 (u k).1 t).1 (Fin.last 0) < 2
      rw [segment_apply_coe]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      set a := ((u j).1 : HalfSpaceModel 0).1 (Fin.last 0)
      set b := ((u k).1 : HalfSpaceModel 0).1 (Fin.last 0)
      have hm : max a b < 2 := max_lt (u j).2.2 (u k).2.2
      have h1 : (1 - (t : ℝ)) * a ≤ (1 - (t : ℝ)) * max a b :=
        mul_le_mul_of_nonneg_left (le_max_left a b) (sub_nonneg.2 t.2.2)
      have h2 : (t : ℝ) * b ≤ (t : ℝ) * max a b :=
        mul_le_mul_of_nonneg_left (le_max_right a b) t.2.1
      linarith
    refine ((pathEDist_openStructure_le (n := 0) isOpen_carrier hseg).trans
      (eVariationOn_segment_le_edist_log _ _)).trans (le_of_eq ?_)
    change edist (Real.log (axisPoint 0 _ (hpos j)).height)
      (Real.log (axisPoint 0 _ (hpos k)).height) = _
    rw [height_axisPoint, height_axisPoint]
  let w : ℕ → hypStructure.Metrized := u
  have hcauchy : CauchySeq w := by
    have hc := ((Real.continuousAt_log one_ne_zero).tendsto.comp hlim).cauchySeq
    rw [EMetric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun j hj k hk => lt_of_le_of_lt (hle j k) (hN j hj k hk)⟩
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hcauchy
  let q : carrier := p
  have hH : Tendsto (fun k => ((u k).1 : HalfSpaceModel 0)) atTop (𝓝 q.1) := by
    refine tendsto_iff_edist_tendsto_0.2 ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_iff_edist_tendsto_0.1 hp) (fun _ => zero_le)
      fun k => edist_le_pathEDist_ofLocalHomeomorph (d := 1)
        isOpen_carrier.isOpenEmbedding_subtypeVal.isLocalHomeomorph (u k) q
  have hheight : Tendsto (fun k : ℕ => (1 : ℝ) + 1 / (k + 2)) atTop
      (𝓝 (q.1 : HalfSpaceModel 0).height) :=
    ((continuous_height.tendsto _).comp hH).congr fun k => height_axisPoint (hpos k)
  exact q.2.1.ne' (tendsto_nhds_unique hheight hlim)

/-- One chart covers the interval, and the volume of its image is finite. -/
theorem exists_finite_cover :
    ∃ c : Set (OpenPartialHomeomorph carrier (Space 1) × Set carrier), c.Countable ∧
      (∀ p ∈ c, p.1 ∈ hypStructure.atlas ∧ p.2 ⊆ p.1.source) ∧ ⋃ p ∈ c, p.2 = univ ∧
      ∑' p : c, (volume.withDensity fun z : EuclideanSpace ℝ (Fin 1) =>
        ENNReal.ofReal ((z (Fin.last 0)) ^ (0 + 1))⁻¹)
        ((fun q : Space 1 => (q : HalfSpaceModel 0).1) '' (p.1.1 '' p.1.2)) < ⊤ := by
  have : Nonempty carrier := connectedSpace.toNonempty
  let φ := isOpen_carrier.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : carrier → Space 1)
  refine ⟨{(φ, univ)}, countable_singleton _, ?_, by simp, ?_⟩
  · rintro _ rfl
    exact ⟨GX.Structure.mem_atlas_ofLocalHomeomorph
      isOpen_carrier.isOpenEmbedding_subtypeVal.isLocalHomeomorph fun _ _ => rfl,
      fun _ _ => mem_univ _⟩
  · rw [tsum_singleton ((φ, univ) : OpenPartialHomeomorph carrier (Space 1) × Set carrier)
      fun p => (volume.withDensity fun z : EuclideanSpace ℝ (Fin 1) =>
        ENNReal.ofReal ((z (Fin.last 0)) ^ (0 + 1))⁻¹)
        ((fun q : Space 1 => (q : HalfSpaceModel 0).1) '' (p.1 '' p.2))]
    let K : Set (EuclideanSpace ℝ (Fin 1)) :=
      (fun t : ℝ => t • EuclideanSpace.single (Fin.last 0) (1 : ℝ)) '' Icc 1 2
    have hK : IsCompact K := isCompact_Icc.image (by fun_prop)
    refine (measure_mono (t := K) ?_).trans_lt ?_
    · rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
      refine ⟨(p.1 : HalfSpaceModel 0).height, ⟨p.2.1.le, p.2.2.le⟩, ?_⟩
      ext i
      obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
      simp
      rfl
    · rw [withDensity_apply _ hK.measurableSet]
      refine setLIntegral_lt_top_of_le_nnreal hK.measure_lt_top.ne ⟨1, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      refine ENNReal.ofReal_le_one.2 ?_ |>.trans (le_of_eq ENNReal.coe_one.symm)
      simpa using inv_le_one_of_one_le₀ ht.1

end Hyperbolic.LineInterval

end
