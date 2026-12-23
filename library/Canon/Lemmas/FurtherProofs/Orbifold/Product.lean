/-
The product of the line with an orbifold.
-/
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Space

/-!
# Cylinders over orbifolds

The product of the line with an orbifold is an orbifold: the manifold over it is the product of the
line with the manifold over the slice, and the moves do not change the time.
-/

open scoped Manifold ContDiff Topology
open Set Module MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- A null set in a vector space gives one in its product with the line. -/
private theorem addHaar_univ_prod_eq_zero [MeasurableSpace (ℝ × E)] [BorelSpace (ℝ × E)]
    [MeasurableSpace E] [BorelSpace E] {s : Set E} (hs : (finBasis ℝ E).addHaar s = 0) :
    (finBasis ℝ (ℝ × E)).addHaar (univ ×ˢ s) = 0 := by
  obtain rfl : ‹MeasurableSpace (ℝ × E)› = Prod.instMeasurableSpace :=
    (BorelSpace.measurable_eq (α := ℝ × E)).trans
      (@BorelSpace.measurable_eq (ℝ × E) _ Prod.instMeasurableSpace Prod.borelSpace).symm
  rw [Measure.isAddLeftInvariant_eq_smul (finBasis ℝ (ℝ × E)).addHaar
    ((volume : Measure ℝ).prod (finBasis ℝ E).addHaar), Measure.smul_apply, Measure.prod_prod, hs,
    mul_zero, smul_zero]

/-- **The product of the line with an orbifold.** -/
instance prod : OrbifoldSpace (𝓘(ℝ, ℝ).prod I) (ℝ × X) where
  Cover := ℝ × Cover I X
  proj := Prod.map id proj
  continuous_proj := continuous_id.prodMap continuous_proj
  isOpenMap_proj := IsOpenMap.id.prodMap isOpenMap_proj
  Move := Move I X
  move m := (OpenPartialHomeomorph.refl ℝ).prod (move m)
  contMDiffOn_move m := contMDiffOn_id.prodMap (contMDiffOn_move m)
  contMDiffOn_move_symm m := contMDiffOn_id.prodMap (contMDiffOn_move_symm m)
  proj_move m y hy := Prod.ext rfl (proj_move m hy.2)
  regular := univ ×ˢ regular
  isOpen_regular := isOpen_univ.prod isOpen_regular
  move_mem_regular_iff m y hy := by
    simp only [mem_prod, mem_univ, true_and]
    exact move_mem_regular_iff m hy.2
  null_compl_regular c := by
    borelize E
    refine measure_mono_null ?_ (addHaar_univ_prod_eq_zero
      (s := {z ∈ (extChartAt I c.2).target | (extChartAt I c.2).symm z ∉ regular})
      (null_compl_regular c.2))
    rintro ⟨s, z⟩ ⟨hz, hz'⟩
    rw [extChartAt_prod] at hz hz'
    exact ⟨mem_univ _, hz.2, fun h => hz' ⟨mem_univ _, h⟩⟩
  exists_orbit y := by
    obtain ⟨W, hW, hy, s, h1, h2, h3⟩ := exists_orbit y.2
    refine ⟨univ ×ˢ W, isOpen_univ.prod hW, ⟨mem_univ _, hy⟩, s, fun m hm => ⟨?_, ?_⟩, ?_, ?_⟩
    · exact fun z hz => ⟨mem_univ _, (h1 m hm).1 hz.2⟩
    · exact fun z hz => ⟨mem_univ _, (h1 m hm).2 hz.2⟩
    · rintro u hu z ⟨hz, hz'⟩
      obtain ⟨m, hm, h⟩ := h2 u.2 hu.2 ⟨hz.2, congrArg Prod.snd hz'⟩
      exact ⟨m, hm, Prod.ext (congrArg Prod.fst hz').symm h⟩
    · exact fun u hu m hm m' hm' h => h3 u.2 ⟨hu.1.2, hu.2.2⟩ hm hm' (congrArg Prod.snd h)
  lift := Prod.map id lift
  proj_lift x := Prod.ext rfl (proj_lift x.2)
  measurable_lift := by
    intro _ _
    borelize X
    have h : Measurable (lift : X → Cover I X) := measurable_lift
    exact (continuous_fst : Continuous (Prod.fst : ℝ × X → ℝ)).measurable.prodMk
      (h.comp (continuous_snd : Continuous (Prod.snd : ℝ × X → X)).measurable)
  base y := base y.2
  measurableSet_base m := (measurableSet_base m).preimage measurable_snd
  lift_mem_source y := ⟨mem_univ _, lift_mem_source y.2⟩
  move_base y := Prod.ext rfl (move_base y.2)
  base_lift x := by
    filter_upwards [continuous_snd.continuousAt.eventually (base_lift x.2)] with z hz
    exact Prod.ext rfl hz

end FurtherProofs.Orbifold.OrbifoldSpace
