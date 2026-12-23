/-
The bifolds of space along a line and of four-space along a plane.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.TopologicalTheories.Excision.PlaneModel

/-!
# Space along a line and four-space along a plane

Space with a singular line, in the chart `(x, z) ↦ (x, z²)`, and four-space with a singular plane,
with charts for the whole and for the times before `-1` and after `1`.  These are the bifolds of a
cylindrical end whose slices have a singular line.

## Main definitions

* `GaugeAnalysis.Excision.singularLineAtlas`, `singularLineMetric`: space along the line.
* `GaugeAnalysis.Excision.planeEndsAtlas`, `planeEndsMetric`: four-space along the plane.
-/

noncomputable section

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff Matrix Topology
open Set InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision FarTopology.Excision.PlaneModel

/-- The singular line of space. -/
abbrev axisLine : Set (Coord 3) := {x | x 1 = 0 ∧ x 2 = 0}

/-- The chart of space along the line. -/
def lineSquare (x : Coord 3) : Coord 3 := spacePart (square (timeCons 0 x))

/-- Time and space make up a point of four-space. -/
theorem timeCons_spacePart_eq (z : Coord 4) : timeCons (z 0) (spacePart z) = z :=
  coord_ext fun k => by cases k using Fin.cases <;> simp [timeCons, spacePart]

/-- The time of a point of a slice. -/
theorem timeCons_zero (t : ℝ) (x : Coord 3) : timeCons t x 0 = t := rfl

/-- The second coordinate of a point of a slice. -/
theorem timeCons_one (t : ℝ) (x : Coord 3) : timeCons t x 1 = x 0 := rfl

/-- The third coordinate of a point of a slice. -/
theorem timeCons_two (t : ℝ) (x : Coord 3) : timeCons t x 2 = x 1 := rfl

/-- The fourth coordinate of a point of a slice. -/
theorem timeCons_three (t : ℝ) (x : Coord 3) : timeCons t x 3 = x 2 := rfl

/-- The first coordinate of the spatial part. -/
theorem spacePart_zero (z : Coord 4) : spacePart z 0 = z 1 := rfl

/-- The second coordinate of the spatial part. -/
theorem spacePart_one (z : Coord 4) : spacePart z 1 = z 2 := rfl

/-- The third coordinate of the spatial part. -/
theorem spacePart_two (z : Coord 4) : spacePart z 2 = z 3 := rfl

/-- The spatial part of a point of a slice. -/
theorem spacePart_timeCons_eq (t : ℝ) (x : Coord 3) : spacePart (timeCons t x) = x :=
  coord_ext fun k => by simp [timeCons, spacePart]

/-- Squaring along the plane is squaring along the line in each slice. -/
theorem square_timeCons (t : ℝ) (x : Coord 3) :
    square (timeCons t x) = timeCons t (lineSquare x) :=
  coord_ext fun k => by
    fin_cases k <;>
      simp [lineSquare, square, timeCons_zero, timeCons_one, timeCons_two, timeCons_three,
        spacePart_zero, spacePart_one, spacePart_two]

/-- The half turn about the line. -/
def lineTurn : Fin 3 → ℤˣ := ![1, -1, -1]

/-- The local group of the line. -/
theorem mem_signGroup_line {s : Fin 3 → ℤˣ} :
    s ∈ signGroup ({1, 2} : Finset (Fin 3)) ↔ s = 1 ∨ s = lineTurn := by
  simp only [signGroup, mem_ofPred_eq, lineTurn]
  revert s
  decide

/-- The half turn in a slice is that about the plane. -/
theorem signAct_turn_timeCons (t : ℝ) (x : Coord 3) :
    signAct turn (timeCons t x) = timeCons t (signAct lineTurn x) :=
  coord_ext fun k => by
    fin_cases k <;>
      simp [turn, lineTurn, timeCons_zero, timeCons_one, timeCons_two, timeCons_three]

/-- The fibres of the chart along the line. -/
theorem lineSquare_eq_iff (x y : Coord 3) :
    lineSquare x = lineSquare y ↔ y = x ∨ y = signAct lineTurn x := by
  have hinj : Function.Injective (timeCons (0 : ℝ)) := fun a b h => by
    simpa [spacePart_timeCons_eq] using congrArg spacePart h
  rw [← hinj.eq_iff, ← square_timeCons, ← square_timeCons, square_eq_iff, signAct_turn_timeCons,
    hinj.eq_iff, hinj.eq_iff]

/-- The free points are those off the line. -/
theorem isFree_line_iff (x : Coord 3) :
    IsFree ({1, 2} : Finset (Fin 3)) x ↔ ¬ (x 1 = 0 ∧ x 2 = 0) := by
  constructor
  · rintro h ⟨h1, h2⟩
    have e := h lineTurn (mem_signGroup_line.2 (Or.inr rfl)) (coord_ext fun k => by
      fin_cases k <;> simp [lineTurn, h1, h2])
    exact absurd (congrFun e 1) (by decide)
  · intro h s hs he
    rcases mem_signGroup_line.1 hs with rfl | rfl
    · rfl
    · have a := congrArg (fun y : Coord 3 => y 1) he
      have b := congrArg (fun y : Coord 3 => y 2) he
      simp [lineTurn] at a b
      exact absurd ⟨by linarith, by linarith⟩ h

/-- Time put in front of space, linearly. -/
def sliceMap : Coord 3 →L[ℝ] Coord 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := timeCons 0
      map_add' := fun x y => coord_ext fun k => by cases k using Fin.cases <;> simp [timeCons]
      map_smul' := fun c x => coord_ext fun k => by cases k using Fin.cases <;> simp [timeCons] }

/-- The spatial part, linearly. -/
def spaceMap : Coord 4 →L[ℝ] Coord 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := spacePart
      map_add' := fun x y => coord_ext fun k => by simp [spacePart]
      map_smul' := fun c x => coord_ext fun k => by simp [spacePart] }

/-- The chart along the line through the linear maps. -/
theorem lineSquare_eq_comp : lineSquare = spaceMap ∘ square ∘ sliceMap := rfl

/-- The chart along the line is smooth. -/
theorem contDiff_lineSquare : ContDiff ℝ ∞ lineSquare := by
  rw [lineSquare_eq_comp]
  exact spaceMap.contDiff.comp (contDiff_square.comp sliceMap.contDiff)

/-- Space with a singular line. -/
def singularLineAtlas : BifoldAtlas 3 (𝓡 3) (Coord 3) axisLine where
  Index := Unit
  axes _ := {1, 2}
  card_axes _ := by decide
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart _ := lineSquare
  continuousOn_chart _ := contDiff_lineSquare.continuous.continuousOn
  isOpen_image _ U hU _ := by
    have e : lineSquare '' U = spacePart '' (square '' (spacePart ⁻¹' U)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, ⟨timeCons 0 x, by simpa [spacePart_timeCons_eq] using hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨spacePart z, hz, ?_⟩
        conv_rhs => rw [← timeCons_spacePart_eq z, square_timeCons, spacePart_timeCons_eq]
    rw [e]
    exact spaceMap.isOpenMap (fun x => ⟨timeCons 0 x, spacePart_timeCons_eq 0 x⟩) _
      (planeAtlas.isOpen_image () _ (spaceMap.continuous.isOpen_preimage U hU) (subset_univ _))
  chart_eq_iff _ x _ y _ := by
    rw [lineSquare_eq_iff]
    constructor
    · rintro (h | h)
      · exact ⟨1, one_mem_signGroup _, by simp [h]⟩
      · exact ⟨lineTurn, mem_signGroup_line.2 (Or.inr rfl), h⟩
    · rintro ⟨s, hs, rfl⟩
      rcases mem_signGroup_line.1 hs with rfl | rfl
      · simp
      · exact Or.inr rfl
  chart_mem_iff _ x _ := by
    have h : square (timeCons 0 x) ∈ plane ↔ _ := planeAtlas.chart_mem_iff () (timeCons 0 x) trivial
    rw [show ¬ IsFree (planeAtlas.axes ()) (timeCons 0 x) ↔ _ from
      (not_congr (isFree_iff _)).trans not_not] at h
    rw [isFree_line_iff, not_not]
    simpa [lineSquare, spacePart_one, spacePart_two,
      timeCons_two, timeCons_three] using h
  exists_chart p := by
    obtain ⟨i, z, -, hz⟩ := planeAtlas.exists_chart (timeCons 0 p)
    refine ⟨(), spacePart z, mem_univ _, ?_⟩
    have h : square z = timeCons 0 p := hz
    rw [← timeCons_spacePart_eq z, square_timeCons] at h
    simpa [spacePart_timeCons_eq] using congrArg spacePart h
  contMDiffAt_chart _ x _ _ := contMDiffAt_iff_contDiffAt.2 contDiff_lineSquare.contDiffAt
  bijective_mfderiv _ x _ hx := by
    rw [mfderiv_eq_fderiv]
    change Function.Bijective (fderiv ℝ lineSquare x)
    have hf : planeAtlas.IsRegularPoint () (sliceMap x) := by
      refine ⟨trivial, (isFree_iff _).2 fun h => (isFree_line_iff x).1 hx ?_⟩
      simpa [sliceMap, timeCons_two, timeCons_three] using h
    have hd : fderiv ℝ lineSquare x =
        spaceMap.comp ((fderiv ℝ square (sliceMap x)).comp sliceMap) := by
      rw [lineSquare_eq_comp]
      exact (spaceMap.hasFDerivAt.comp x ((contDiff_square.differentiable (by simp)
        (sliceMap x)).hasFDerivAt.comp x sliceMap.hasFDerivAt)).fderiv
    have inj : Function.Injective (fderiv ℝ lineSquare x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hb := planeAtlas.bijective_mfderiv () (sliceMap x) hf.1 hf.2
      rw [mfderiv_eq_fderiv] at hb
      change Function.Bijective (fderiv ℝ square (sliceMap x)) at hb
      rw [hd] at hv
      change spacePart (fderiv ℝ square (sliceMap x) (sliceMap v)) = 0 at hv
      have h0 : fderiv ℝ square (sliceMap x) (sliceMap v) 0 = 0 := by
        rw [fderiv_square]
        rfl
      have hz : fderiv ℝ square (sliceMap x) (sliceMap v) = 0 := by
        rw [← timeCons_spacePart_eq (fderiv ℝ square (sliceMap x) (sliceMap v)), hv, h0]
        exact map_zero sliceMap
      have hv0 : sliceMap v = 0 := hb.1 (hz.trans (map_zero _).symm)
      have := congrArg spacePart hv0
      exact (spacePart_timeCons_eq 0 v).symm.trans (this.trans (map_zero spaceMap))
    exact ⟨inj, (fderiv ℝ lineSquare x).toLinearMap.injective_iff_surjective.1 inj⟩
  exists_lift _ _ x _ y _ h := by
    rcases (lineSquare_eq_iff x y).1 h with e | e
    · exact ⟨univ, id, isOpen_univ, mem_univ _, subset_rfl, e.symm, fun _ _ => mem_univ _,
        contDiffOn_id, fun _ _ => rfl⟩
    · refine ⟨univ, signAct lineTurn, isOpen_univ, mem_univ _, subset_rfl, e.symm,
        fun _ _ => mem_univ _, ?_, fun r _ => ((lineSquare_eq_iff r _).2 (Or.inr rfl)).symm⟩
      exact contDiffOn_euclidean.2 fun k => contDiffOn_const.mul
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)).contDiffOn)

/-- A change of charts along the line, carried to the slices, is one along the plane. -/
theorem isLift_slices {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (h : singularLineAtlas.IsLift () () U ψ) :
    planeAtlas.IsLift () () (spacePart ⁻¹' U) (fun z => timeCons (z 0) (ψ (spacePart z))) := by
  obtain ⟨hU, -, -, hψ, hc⟩ := h
  refine ⟨spaceMap.continuous.isOpen_preimage U hU, subset_univ _, fun _ _ => mem_univ _, ?_,
    fun z hz => ?_⟩
  · refine contDiffOn_euclidean.2 fun k => ?_
    cases k using Fin.cases
    · simpa [timeCons] using
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.contDiffOn (s := spacePart ⁻¹' U)
    · rename_i i
      have h := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
        (hψ.comp (f := spaceMap) spaceMap.contDiff.contDiffOn (mapsTo_preimage _ U))
      exact h.congr fun z _ => rfl
  · show square _ = square z
    conv_rhs => rw [← timeCons_spacePart_eq z]
    rw [square_timeCons, square_timeCons]
    exact congrArg _ (hc _ hz)

/-- The flat metric of space with a singular line. -/
def singularLineMetric : BifoldMetric singularLineAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    have hl' := isLift_slices hl
    have hr' : sliceMap r ∈ spacePart ⁻¹' U := by
      show spacePart (timeCons 0 r) ∈ U
      rwa [spacePart_timeCons_eq]
    have h4 := planeMetric.gram_lift () () _ _ hl' _ hr'
    have hd : ∀ a b : Fin 3, jacobian (fun z : Coord 4 => timeCons (z 0) (ψ (spacePart z)))
        (sliceMap r) a.succ b.succ = jacobian ψ r a b ∧
        jacobian (fun z : Coord 4 => timeCons (z 0) (ψ (spacePart z))) (sliceMap r) 0 b.succ = 0 := by
      intro a b
      have hψd : DifferentiableAt ℝ ψ r :=
        (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp)
      have hsl : spaceMap (sliceMap r) = r := spacePart_timeCons_eq 0 r
      have hψ' : HasFDerivAt ψ (fderiv ℝ ψ r) (spaceMap (sliceMap r)) := by
        rw [hsl]; exact hψd.hasFDerivAt
      have hg : HasFDerivAt (fun z : Coord 4 => timeCons (z 0) (ψ (spacePart z)))
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (timeCons 1 0) +
            sliceMap.comp ((fderiv ℝ ψ r).comp spaceMap)) (sliceMap r) := by
        refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight
          (timeCons 1 0)).hasFDerivAt.add (sliceMap.hasFDerivAt.comp (sliceMap r)
            (hψ'.comp (sliceMap r) spaceMap.hasFDerivAt))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun z => coord_ext fun k => ?_)
        cases k using Fin.cases <;> simp [sliceMap, spaceMap, timeCons]
      have hb : (EuclideanSpace.single b.succ (1 : ℝ) : Coord 4) =
          sliceMap (EuclideanSpace.single b (1 : ℝ)) := coord_ext fun k => by
        cases k using Fin.cases <;> simp [sliceMap, timeCons, (Fin.succ_ne_zero b).symm]
      simp only [jacobian, Matrix.of_apply, hg.fderiv, hb]
      have hs : spaceMap (sliceMap (EuclideanSpace.single b (1 : ℝ))) =
          EuclideanSpace.single b (1 : ℝ) := spacePart_timeCons_eq 0 _
      constructor <;>
        simp only [add_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.comp_apply, hs] <;>
        simp [sliceMap, timeCons]
    refine Matrix.ext fun b c => ?_
    have h := congrFun (congrFun h4 b.succ) c.succ
    simpa [Matrix.mul_apply, planeMetric, Fin.sum_univ_succ (n := 3), (hd _ _).1,
      (hd 0 _).2, Matrix.one_apply, Fin.succ_inj] using h

/-- Four-space with a singular plane, with a chart for the whole and charts for the two ends. -/
def planeEndsAtlas : BifoldAtlas 4 (𝓡 4) (Coord 4) plane where
  Index := Fin 3
  axes _ := {2, 3}
  card_axes _ := by decide
  domain := ![univ, {z | z 0 < -1}, {z | 1 < z 0}]
  isOpen_domain i := by
    have h : Continuous fun z : Coord 4 => z 0 := PiLp.continuous_apply 2 _ 0
    fin_cases i
    · exact isOpen_univ
    · exact isOpen_lt h continuous_const
    · exact isOpen_lt continuous_const h
  stable_domain i s hs x hx := by
    rcases mem_signGroup_iff.1 hs with rfl | rfl <;> fin_cases i <;>
      simp_all [turn]
  chart _ := square
  continuousOn_chart _ := contDiff_square.continuous.continuousOn
  isOpen_image _ U hU _ := planeAtlas.isOpen_image () U hU (subset_univ _)
  chart_eq_iff _ x _ y _ := planeAtlas.chart_eq_iff () x trivial y trivial
  chart_mem_iff _ x _ := planeAtlas.chart_mem_iff () x trivial
  exists_chart p := by
    obtain ⟨i, x, -, hx⟩ := planeAtlas.exists_chart p
    exact ⟨0, x, mem_univ _, hx⟩
  contMDiffAt_chart _ x _ hx := planeAtlas.contMDiffAt_chart () x trivial hx
  bijective_mfderiv _ x _ hx := planeAtlas.bijective_mfderiv () x trivial hx
  exists_lift i j x hx y hy h := by
    let D : Fin 3 → Set (Coord 4) := ![univ, {z | z 0 < -1}, {z | 1 < z 0}]
    have hc : Continuous fun z : Coord 4 => z 0 := PiLp.continuous_apply 2 _ 0
    have ho : ∀ k, IsOpen (D k) := fun k => by
      fin_cases k
      · exact isOpen_univ
      · exact isOpen_lt hc continuous_const
      · exact isOpen_lt continuous_const hc
    have hst : ∀ k (z : Coord 4), signAct turn z ∈ D k ↔ z ∈ D k := fun k z => by
      fin_cases k <;> simp [D, turn]
    rcases (square_eq_iff x y).1 h with e | e
    · exact ⟨D i ∩ D j, id, (ho i).inter (ho j), ⟨hx, e ▸ hy⟩, inter_subset_left, e.symm,
        fun _ hr => hr.2, contDiffOn_id, fun _ _ => rfl⟩
    · refine ⟨D i ∩ D j, signAct turn, (ho i).inter (ho j), ⟨hx, (hst j x).1 (e ▸ hy)⟩,
        inter_subset_left, e.symm, fun r hr => (hst j r).2 hr.2, ?_,
        fun r _ => ((square_eq_iff r _).2 (Or.inr rfl)).symm⟩
      exact contDiffOn_euclidean.2 fun k => contDiffOn_const.mul
        ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 4 => ℝ) (i := k)).contDiffOn)

/-- The flat metric. -/
def planeEndsMetric : BifoldMetric planeEndsAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift _ _ U ψ hl r hr :=
    planeMetric.gram_lift () () U ψ
      ⟨hl.1, subset_univ _, fun _ _ => mem_univ _, hl.2.2.2.1, hl.2.2.2.2⟩ r hr

/-- The line times space, as four-space. -/
def timeCollar (q : ℝ × Coord 3) : Coord 4 := timeCons q.1 q.2

end GaugeAnalysis.Excision

end
