/-
Product charts of cylindrical ends: distinctness, domains and embeddedness.
-/
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic
import Canon.Lemmas.TopologicalTheories.Excision.LineModel
import Canon.Lemmas.TopologicalTheories.Excision.SpaceModel
import Canon.Lemmas.GaugeAnalysis.ExcisionAsymptoticFrames

/-!
# What the product charts of a cylindrical end must satisfy

Space in two copies of one chart has no end in flat 4-space with a single early chart; two copies
of space glued to one half of flat 4-space are no end, though their charts are products; a smaller
chart of the slice gives a smaller product chart; the half line of an end is as long as its charts;
and the collar matters only on the half line.

## Main results

* `GaugeAnalysis.Excision.isEmpty_end_doubled`: the product charts are distinct.
* `GaugeAnalysis.Excision.isEmpty_end_twoSheets`: the piece is embedded.
* `GaugeAnalysis.Excision.nonempty_end_subcharts`: a product domain is cut by that of the slice.
* `GaugeAnalysis.Excision.isEmpty_end_longer`: and by the half line exactly.
* `GaugeAnalysis.Excision.nonempty_end_clamped`: beyond the half line the collar is free.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

namespace GaugeAnalysis.Excision

/-- **Two charts of the slices need two product charts.** -/
theorem isEmpty_end_doubled :
    IsEmpty (CylindricalEnd LineModel.lineMetric SpaceModel.twoChartMetric LineModel.lineCollar
      (Iio (-1))) :=
  ⟨fun e => by
    have h : ∀ b : Bool, e.index b = (1 : Fin 3) := by
      intro b
      have hd := e.domain_index b
      generalize e.index b = k at hd
      have h2 : timeCons (-2) 0 ∈ LineModel.lineAtlas.domain k := by
        rw [hd]
        exact ⟨show (-2 : ℝ) < -1 by norm_num, trivial⟩
      have h0 : timeCons 0 0 ∉ LineModel.lineAtlas.domain k := by
        rw [hd]
        exact fun h => absurd (show (0 : ℝ) < -1 from h.1) (by norm_num)
      change Fin 3 at k
      fin_cases k
      · exact absurd trivial h0
      · rfl
      · exact absurd (show (1 : ℝ) < -2 from h2) (by norm_num)
    exact Bool.false_ne_true (e.index_injective ((h false).trans (h true).symm))⟩

/-- **A longer half line has no product chart.** -/
theorem isEmpty_end_longer :
    IsEmpty (CylindricalEnd LineModel.lineMetric flatMetric LineModel.lineCollar (Iio 0)) :=
  ⟨fun e => by
    have hd := e.domain_index ()
    generalize e.index () = k at hd
    have h1 : timeCons (-(1 / 2)) 0 ∈ LineModel.lineAtlas.domain k := by
      rw [hd]
      exact ⟨show -(1 / 2 : ℝ) < 0 by norm_num, trivial⟩
    have h0 : timeCons 0 0 ∉ LineModel.lineAtlas.domain k := by
      rw [hd]
      exact fun h => lt_irrefl (0 : ℝ) (show (0 : ℝ) < 0 from h.1)
    change Fin 3 at k
    fin_cases k
    · exact h0 trivial
    · exact absurd (show -(1 / 2 : ℝ) < -1 from h1) (by norm_num)
    · exact absurd (show (1 : ℝ) < -(1 / 2) from h1) (by norm_num)⟩

/-- The collar that stands still from the time `-1` on. -/
def clampedCollar (q : ℝ × Coord 3) : Coord 4 := timeCons (min q.1 (-1)) q.2

/-- **Off the half line the collar need not embed.** -/
theorem nonempty_end_clamped :
    ¬ InjOn clampedCollar univ ∧
      Nonempty (CylindricalEnd LineModel.lineMetric flatMetric clampedCollar (Iio (-1))) := by
  refine ⟨fun h => ?_, ⟨{
    LineModel.earlyEnd with
    injOn := (LineModel.injOn_lineCollar _).congr fun q hq => ?_
    chart_index := fun i t ht x hx => (LineModel.earlyEnd.chart_index i t ht x hx).trans ?_ }⟩⟩
  · have := h (mem_univ ((0 : ℝ), (0 : Coord 3))) (mem_univ ((1 : ℝ), (0 : Coord 3))) (by
      simp [clampedCollar])
    simp at this
  · simp [clampedCollar, LineModel.lineCollar, min_eq_left (le_of_lt (show q.1 < -1 from hq.1))]
  · simp [clampedCollar, LineModel.lineCollar, min_eq_left (le_of_lt (show t < -1 from ht))]

/-! ### Two sheets over one half space -/

/-- Two copies of space, one chart for each. -/
def twoSheetAtlas : BifoldAtlas 3 (𝓡 3) (Coord 3 ⊕ Coord 3) ∅ where
  Index := Bool
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart b := if b then Sum.inr else Sum.inl
  continuousOn_chart b := by
    cases b
    · exact continuous_inl.continuousOn
    · exact continuous_inr.continuousOn
  isOpen_image b U hU _ := by
    cases b
    · exact isOpenMap_inl U hU
    · exact isOpenMap_inr U hU
  chart_eq_iff b x _ y _ := by
    constructor
    · intro h
      refine ⟨1, one_mem_signGroup _, ?_⟩
      cases b <;> simp at h <;> simp [h]
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := by
    cases p with
    | inl x => exact ⟨false, x, mem_univ _, rfl⟩
    | inr x => exact ⟨true, x, mem_univ _, rfl⟩
  contMDiffAt_chart b x _ _ := by
    cases b
    · exact ContMDiff.inl.contMDiffAt
    · exact ContMDiff.inr.contMDiffAt
  bijective_mfderiv b x _ _ := by
    cases b
    · change Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (@Sum.inl (Coord 3) (Coord 3)) x)
      rw [mfderiv_sumInl (q := x) (p := Sum.inl x)]
      exact Function.bijective_id
    · change Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (@Sum.inr (Coord 3) (Coord 3)) x)
      rw [mfderiv_sumInr (q' := x)]
      exact Function.bijective_id
  exists_lift i j x _ y _ h := by
    have hij : i = j := by cases i <;> cases j <;> simp at h ⊢
    subst hij
    exact ⟨univ, id, isOpen_univ, mem_univ _, subset_rfl, by cases i <;> simpa using h,
      fun _ _ => mem_univ _, contDiffOn_id, fun _ _ => rfl⟩

/-- Their flat metric. -/
def twoSheetMetric : BifoldMetric twoSheetAtlas where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    have e : ψ =ᶠ[𝓝 r] id := by
      filter_upwards [hl.1.mem_nhds hr] with q hq
      have h := hl.2.2.2.2 q hq
      simp only [twoSheetAtlas] at h
      cases i <;> cases j <;> simp at h
      all_goals exact h
    have e' : jacobian ψ r = 1 := by
      ext a b
      simp [jacobian, e.fderiv_eq, fderiv_id, Matrix.one_apply]
    simp [e']

/-- Both sheets sent to the same half of flat 4-space. -/
def foldedCollar (q : ℝ × (Coord 3 ⊕ Coord 3)) : Coord 4 :=
  timeCons q.1 (q.2.elim id id)

/-- **Two sheets over one half space are no end**, though each chart is a product: the piece is
not embedded. -/
theorem isEmpty_end_twoSheets :
    (∀ b : Bool, ∀ t ∈ Iio (-1 : ℝ), ∀ x,
      pairAtlas.chart (some b) (timeCons t x) = foldedCollar (t, twoSheetAtlas.chart b x)) ∧
    IsEmpty (CylindricalEnd pairMetric twoSheetMetric foldedCollar (Iio (-1))) := by
  refine ⟨fun b t _ x => ?_, ⟨fun e => ?_⟩⟩
  · cases b <;> rfl
  · have := e.injOn (x₁ := ((-2 : ℝ), Sum.inl (0 : Coord 3))) ⟨by norm_num, trivial⟩
      (x₂ := ((-2 : ℝ), Sum.inr (0 : Coord 3))) ⟨by norm_num, trivial⟩ rfl
    simp at this

/-! ### A smaller chart of the slice -/

/-- Flat space in a chart for all of it and further charts on the open sets `D`. -/
def subchartAtlas {n : ℕ} {ι : Type} (D : ι → TopologicalSpace.Opens (Coord n)) :
    BifoldAtlas n (𝓡 n) (Coord n) ∅ where
  Index := Option ι
  axes _ := ∅
  card_axes _ := by simp
  domain i := i.elim univ fun k => (D k : Set (Coord n))
  isOpen_domain
    | none => isOpen_univ
    | some k => (D k).isOpen
  stable_domain _ s hs x hx := by
    rw [mem_signGroup_empty.1 hs]
    simpa using hx
  chart _ := id
  continuousOn_chart _ := continuousOn_id
  isOpen_image _ U hU _ := by simpa using hU
  chart_eq_iff _ x _ y _ := by
    constructor
    · exact fun h => ⟨1, one_mem_signGroup _, by simpa using h.symm⟩
    · rintro ⟨s, hs, rfl⟩
      simp [mem_signGroup_empty.1 hs]
  chart_mem_iff _ x _ := by simp [isFree_empty]
  exists_chart p := ⟨none, p, mem_univ _, rfl⟩
  contMDiffAt_chart _ _ _ _ := contMDiffAt_id
  bijective_mfderiv _ x _ _ := by
    rw [mfderiv_id]
    exact Function.bijective_id
  exists_lift i j x hx y hy h := by
    have ho : ∀ i : Option ι, IsOpen (i.elim univ fun k => (D k : Set (Coord n))) := by
      rintro (_ | k)
      exacts [isOpen_univ, (D k).isOpen]
    exact ⟨(i.elim univ fun k => (D k : Set (Coord n))) ∩
        j.elim univ fun k => (D k : Set (Coord n)), id, (ho i).inter (ho j),
      ⟨hx, (show x = y from h) ▸ hy⟩, inter_subset_left, h, fun _ hr => hr.2, contDiffOn_id,
      fun _ _ => rfl⟩

/-- Its flat metric. -/
def subchartMetric {n : ℕ} {ι : Type} (D : ι → TopologicalSpace.Opens (Coord n)) :
    BifoldMetric (subchartAtlas D) where
  gram _ _ := 1
  contDiffOn_gram _ _ _ := contDiffOn_const
  posDef_gram _ _ _ := Matrix.PosDef.one
  gram_lift i j U ψ hl r hr := by
    have e : ψ =ᶠ[𝓝 r] id := by
      filter_upwards [hl.1.mem_nhds hr] with q hq
      exact hl.2.2.2.2 q hq
    have e' : jacobian ψ r = 1 := by
      ext a b
      simp [jacobian, e.fderiv_eq, fderiv_id, Matrix.one_apply]
    simp [e']

/-- The half space `x₀ < 1`. -/
def lowerHalfSpace : TopologicalSpace.Opens (Coord 3) :=
  ⟨{x | x 0 < 1}, isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const⟩

/-- The times before `-1` times all of space, or times the half space. -/
def earlyPiece : Bool → TopologicalSpace.Opens (Coord 4)
  | false => ⟨{z | z 0 < -1}, isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const⟩
  | true => ⟨{z | z 0 < -1 ∧ z 1 < 1}, (isOpen_lt (PiLp.continuous_apply 2 _ 0)
      continuous_const).inter (isOpen_lt (PiLp.continuous_apply 2 _ 1) continuous_const)⟩

/-- **An end over slices with a smaller chart**: its product chart is the half line times the
smaller domain. -/
theorem nonempty_end_subcharts :
    Nonempty (CylindricalEnd (subchartMetric earlyPiece)
      (subchartMetric fun _ : Unit => lowerHalfSpace) LineModel.lineCollar (Iio (-1))) :=
  ⟨{ index := fun i => some (i.elim false fun _ => true)
     index_injective := fun i j h => by
       rcases i with _ | ⟨⟩ <;> rcases j with _ | ⟨⟩ <;>
         first | rfl | exact Bool.noConfusion (Option.some.inj h)
     injOn := LineModel.injOn_lineCollar _
     axes_index := fun _ => rfl
     domain_index := fun i => Set.ext fun z => by
       rcases i with _ | ⟨⟩
       · exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
       · exact Iff.rfl
     chart_index := fun _ _ _ _ _ => rfl
     gram_index := fun _ _ _ _ _ => LineModel.productGram_one.symm
     isHalfLine := ⟨_, .inl rfl⟩ }⟩

end GaugeAnalysis.Excision
