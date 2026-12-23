/-
The line times space as a bifold with a chart that leaves out a point.
-/
import Canon.Lemmas.InstantonFloer.Webs.FlatCylinder

/-!
# The flat cylinder with a holed chart

To the charts of the flat cylinder belongs the same map on the complement of the origin.  It fits
the others, with the flat metric, but its domain is a neighbourhood of a 3-sphere and not convex.
-/

noncomputable section

namespace InstantonWeb.FlatCylinder

open scoped Manifold ContDiff
open Set
open FlatModel CylinderModel

/-- The domains: the windows of time, and four-space without the origin. -/
def holedDomain : Option (Option Bool) → Set (Coord 4)
  | some o => {z | z 0 ∈ window o ∧ spaceProj z ∈ univ}
  | none => {0}ᶜ

/-- They are open. -/
theorem isOpen_holedDomain : ∀ i, IsOpen (holedDomain i)
  | some o => ((isOpen_window o).preimage (PiLp.continuous_apply 2 _ 0)).inter isOpen_univ
  | none => isOpen_compl_singleton

/-- The atlas of the line times space with the chart that leaves out the origin. -/
def holedCharts : BifoldAtlas 4 flatModel (ℝ × Coord 3) ∅ where
  Index := Option (Option Bool)
  axes _ := ∅
  card_axes _ := by simp
  domain := holedDomain
  isOpen_domain := isOpen_holedDomain
  stable_domain _ s hs z hz := by rwa [mem_signGroup_empty.1 hs, signAct_one]
  chart _ := flatChart 1
  continuousOn_chart _ := (contMDiff_flatChart 1).continuous.continuousOn
  isOpen_image _ U hU _ := lineCharts.isOpen_image none U hU fun _ _ => ⟨trivial, trivial⟩
  chart_eq_iff _ x _ y _ := lineCharts.chart_eq_iff none x ⟨trivial, trivial⟩ y ⟨trivial, trivial⟩
  chart_mem_iff _ x _ := lineCharts.chart_mem_iff none x ⟨trivial, trivial⟩
  exists_chart p := ⟨some none, splitTime.symm p, ⟨trivial, trivial⟩, by
    rw [flatChart, signAct_one]
    exact splitTime.right_inv p⟩
  contMDiffAt_chart _ z _ _ := contMDiff_flatChart 1 z
  bijective_mfderiv _ z _ _ := bijective_mfderiv_flatChart 1 z
  exists_lift i j x hx y hy h :=
    have h1 : x = y := flatChart_injective 1 h
    ⟨holedDomain i ∩ holedDomain j, id, (isOpen_holedDomain i).inter (isOpen_holedDomain j),
      ⟨hx, h1 ▸ hy⟩, inter_subset_left, h1, fun _ hr => hr.2, contDiffOn_id, fun _ _ => rfl⟩

/-- The changes of these charts do nothing. -/
theorem jacobian_holedCharts {i j : Option (Option Bool)} {U : Set (Coord 4)}
    {ψ : Coord 4 → Coord 4} (hl : holedCharts.IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    jacobian ψ r = 1 :=
  (lineCharts_lift (i := none) (j := none) ⟨hl.1, fun _ _ => ⟨trivial, trivial⟩,
    fun _ _ => ⟨trivial, trivial⟩, hl.2.2.2⟩ hr).2

end InstantonWeb.FlatCylinder

end
