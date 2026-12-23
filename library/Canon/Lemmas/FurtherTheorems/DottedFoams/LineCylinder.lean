/-
The cylinder over space with a singular line.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionSingularPlane
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Lifts
import Canon.Lemmas.GaugeAnalysis.WebProductCylinder.Instanton
import Canon.Lemmas.FurtherTheorems.DottedFoams.BallCover

/-!
# The cylinder over a singular line

If the curve of the marking data is all of space there is no marked connection.  So the cylinder
over space with a singular line, marked in this way, has no instanton.

## Main definitions

* `FurtherTheorems.DottedFoams.lineCylinder`: the cylinder.
* `FurtherTheorems.DottedFoams.lineBall`, `FurtherTheorems.DottedFoams.lineShell`: balls around the points
  of the line, and shells in them around the singular plane.
-/

open scoped Manifold ContDiff Topology
open Set InstantonWeb InstantonWeb.FlatModel GaugeAnalysis.Excision FarTopology.Excision

noncomputable section

namespace FurtherTheorems.DottedFoams

/-- The atlas along the line is oriented. -/
theorem isOriented_singularLineAtlas : singularLineAtlas.IsOriented := fun i _ U ψ h r hr => by
  have := (GaugeAnalysis.WebAtlas.jacobian_compare h (GaugeAnalysis.WebAtlas.isLift_mono
    (GaugeAnalysis.WebAtlas.isLift_refl i) h.1 h.2.1) hr).2
  rw [← this, GaugeAnalysis.WebAtlas.jacobian_fun_id, Matrix.det_one]
  exact one_pos

/-- There is no marked connection along the line whose curve is all of space. -/
theorem isEmpty_marked_line :
    IsEmpty (MarkedConnection singularLineAtlas (univ : Set (Coord 3)) univ) := by
  refine ⟨fun c => ?_⟩
  let B : Set (Coord 3) := {x | 0 < x 1}
  have hB : IsOpen B := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)
  have hreg : ∀ x ∈ B, singularLineAtlas.IsRegularPoint () x := fun x hx =>
    ⟨mem_univ _, (isFree_line_iff x).2 fun h => (show 0 < x 1 from hx).ne' h.1⟩
  have hoff : ∀ x ∈ B, lineSquare x ∉ axisLine := fun x hx h =>
    (singularLineAtlas.chart_mem_iff () x (mem_univ _)).1 h (hreg x hx).2
  have h0 : EuclideanSpace.single 1 1 ∈ B := by simp [B]
  refine (c.isMarking.2 _ ⟨⟨mem_univ _, mem_univ _⟩, hoff _ h0⟩).2 (lineSquare '' B)
    (singularLineAtlas.isOpen_image () B hB (subset_univ _)) (mem_image_of_mem _ h0)
    (fun _ ⟨x, hx, e⟩ => ⟨mem_univ _, e ▸ hoff x hx⟩)
    { pieces := {((), B)}
      isOpen_piece := by
        rintro p rfl
        exact ⟨hB, fun x hx => ⟨hreg x hx, mem_image_of_mem _ hx⟩⟩
      exists_piece := fun _ ⟨x, hx, e⟩ => ⟨_, rfl, x, hx, e⟩
      lift := fun _ _ _ _ => 1
      liftsRotation := by
        rintro p rfl q rfl x hx y hy e
        rcases (lineSquare_eq_iff x y).1 e with rfl | rfl
        · rw [c.bundle.transition_self () y (hreg y hy)]
          exact liftsRotation_one
        · have h1 : 0 < x 1 := hx
          have h2 : 0 < signAct lineTurn x 1 := hy
          simp [lineTurn] at h2
          linarith
      lift_comp := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => one_mul 1
      continuousOn_lift := fun _ _ _ _ _ _ _ => continuousOn_const } ?_
  exact ⟨fun _ _ _ _ => 1, fun _ _ _ _ _ _ _ _ _ hT => absurd (mem_univ _) hT.2,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hT => absurd (mem_univ _) hT.2,
    fun _ _ _ _ _ _ _ => continuousOn_const⟩

/-- The cylinder over space with a singular line, with all of space as the curve. -/
def lineCylinder : CylinderCobordism
    singularLineMetric ([] : Perturbation singularLineAtlas univ univ)
    singularLineMetric ([] : Perturbation singularLineAtlas univ univ)
    (univ ×ˢ axisLine) (univ ×ˢ univ) (univ ×ˢ univ) :=
  GaugeAnalysis.WebProductCylinder.cobordism isOriented_singularLineAtlas (fun _ => convex_univ) _ _

/-- It has no instanton. -/
theorem not_isInstanton_lineCylinder (T : lineCylinder.Triple) : ¬ lineCylinder.IsInstanton T :=
  (isEmpty_marked_line.false T.2.1).elim

/-- Four-space as the cylinder, with the origin at the time `t`. -/
def toCylinder (t : ℝ) : Coord 4 ≃ₜ ℝ × Coord 3 where
  toFun z := (z 0 + t, spacePart z)
  invFun p := timeCons (p.1 - t) p.2
  left_inv z := by
    show timeCons (z 0 + t - t) (spacePart z) = z
    rw [add_sub_cancel_right, timeCons_spacePart_eq]
  right_inv p := Prod.ext (by simp [timeCons]) (spacePart_timeCons_eq _ _)
  continuous_toFun :=
    ((PiLp.continuous_apply 2 _ 0).add continuous_const).prodMk spaceMap.continuous
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    cases k using Fin.cases with
    | zero => exact continuous_fst.sub continuous_const
    | succ k => exact (PiLp.continuous_apply 2 _ k).comp continuous_snd

/-- The unit ball around the point of the line at the time `t`. -/
def lineBall (t : ℝ) : Set (ℝ × Coord 3) := (toCylinder t).symm ⁻¹' Metric.ball 0 1

/-- It is a ball. -/
def lineBallHomeomorph (t : ℝ) : ↥(Metric.ball (0 : Coord 4) 1) ≃ₜ ↥(lineBall t) :=
  (toCylinder t).subtype fun z => by simp [lineBall]

/-- The singular plane cuts it in a flat disc. -/
theorem lineBallHomeomorph_mem_iff (t : ℝ) (z : ↥(Metric.ball (0 : Coord 4) 1)) :
    (lineBallHomeomorph t z : ℝ × Coord 3) ∈ (univ ×ˢ axisLine : Set (ℝ × Coord 3)) ↔
      z.1 2 = 0 ∧ z.1 3 = 0 :=
  and_iff_right (mem_univ _)

/-- Its centre. -/
theorem lineBallHomeomorph_zero (t : ℝ) :
    (lineBallHomeomorph t ⟨0, Metric.mem_ball_self one_pos⟩ : ℝ × Coord 3) = (t, 0) :=
  Prod.ext (zero_add t) (map_zero spaceMap)

/-- It is open. -/
theorem isOpen_lineBall (t : ℝ) : IsOpen (lineBall t) :=
  Metric.isOpen_ball.preimage (toCylinder t).symm.continuous

/-- The shell around the singular plane in the ball. -/
def lineShell (t : ℝ) : Set (ℝ × Coord 3) :=
  ballShell (isOpen_lineBall t) (lineBallHomeomorph t) (lineBallHomeomorph_mem_iff t)

/-- Its closure is compact and avoids the singular plane. -/
theorem isCompact_closure_lineShell (t : ℝ) :
    IsCompact (closure (lineShell t)) ∧ Disjoint (closure (lineShell t)) (univ ×ˢ axisLine) :=
  (isCompact_closure_ballShell _ _ _).imp_right fun h => disjoint_left.2 fun _ hp => (h hp).2

/-- The shell keeps to times close to `t`. -/
theorem abs_sub_le_of_mem_closure_lineShell {t : ℝ} {p : ℝ × Coord 3}
    (hp : p ∈ closure (lineShell t)) : |p.1 - t| ≤ 1 / 3 := by
  refine closure_minimal ?_ (isClosed_le (continuous_fst.sub continuous_const).abs
    (continuous_const (y := (1 / 3 : ℝ)))) hp
  rintro _ ⟨m, hm, rfl⟩
  have h : m.1.1 - t ∈ Ioo (-1 / 3 : ℝ) (1 / 3) := hm.1.1
  exact abs_le.2 ⟨by linarith [h.1], h.2.le⟩

/-- A point of the shell. -/
theorem mem_lineShell (t : ℝ) : (t, EuclideanSpace.single 1 (1 / 2)) ∈ lineShell t := by
  have e : (toCylinder t).symm (t, EuclideanSpace.single 1 (1 / 2)) =
      PlaneModel.pt 0 0 (1 / 2) 0 := coord_ext fun k => by
    show timeCons (t - t) (EuclideanSpace.single 1 (1 / 2)) k = _
    fin_cases k
    exacts [sub_self t, show (EuclideanSpace.single 1 (1 / 2) : Coord 3) 0 = 0 by simp,
      show (EuclideanSpace.single 1 (1 / 2) : Coord 3) 1 = 1 / 2 by simp,
      show (EuclideanSpace.single 1 (1 / 2) : Coord 3) 2 = 0 by simp]
  have hb : (t, EuclideanSpace.single 1 (1 / 2)) ∈ lineBall t := by
    rw [lineBall, mem_preimage, e, mem_ball_zero_iff, EuclideanSpace.norm_eq]
    norm_num [Fin.sum_univ_four]
  refine ⟨⟨_, hb, fun h => ?_⟩, ?_, rfl⟩
  · simpa using h.2.1
  · show PlaneModel.toPlane ((toCylinder t).symm (t, EuclideanSpace.single 1 (1 / 2))) ∈ shell
    rw [e]
    norm_num [shell, PlaneModel.toPlane, Complex.equivRealProdCLM_symm_apply]

end FurtherTheorems.DottedFoams

end
