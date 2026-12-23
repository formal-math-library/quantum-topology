/-
The diagram with a finger represents the solid torus.
-/
import Canon.Lemmas.BorderedFloer.SolidTorusRepresents.Represents
import Canon.Lemmas.FurtherNotions.SolidTorusFinger.Diagram

/-!
# The diagram with a finger represents the solid torus

The diagram with a finger differs from the standard one by the meridian alone.  In the solid torus
inside the wall the circle `y = -cos x` bounds the disc of the points `(w / 2, exp (-i re w))`.

## Main results

* `BorderedFloer.FingerTorus.fingerTorus_represents`.
-/

open scoped Manifold Real
open Set Complex BorderedFloer.PointedMatchedCircle BorderedFloer.SolidModel
open HeegaardFloer (AngleTorus)
open BorderedFloer.AnalyticDiagramTest (solidTorus torusCircle)

noncomputable section

namespace BorderedFloer.FingerTorus

/-- The circle on the wall. -/
theorem coe_wallMap_finger (u : Circle) :
    coe (wallMap (finger u)) = (((1 / 2 : ℝ) : ℂ) * u, exp ((-(u : ℂ).re : ℝ) * I)) := by
  have hu := Circle.norm_coe u
  have hπ := Real.pi_gt_three
  have hre := abs_le.1 ((abs_re_le_norm (u : ℂ)).trans_eq hu)
  have h2 : SolidModel.lift (finger u) = ⟨(u : ℂ).arg, -(u : ℂ).re⟩ :=
    Complex.ext rfl (Circle.arg_exp (by linarith) (by linarith))
  refine (coe_wallMap_of_one_le ?_).trans (Prod.ext rfl (Circle.coe_exp _))
  have hc : Real.cos (u : ℂ).arg = (u : ℂ).re := by
    rw [cos_arg (norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)), hu, div_one]
  rw [h2, norm_def, normSq_mk, Real.one_le_sqrt, ← hc]
  nlinarith [Real.sin_sq_add_cos_sq (u : ℂ).arg, Real.sin_sq_le_sq (x := (u : ℂ).arg)]

/-- The disc of the circle inside the wall. -/
theorem exists_finger_disc : ∃ F : Metric.closedBall (0 : ℂ) 1 → SolidModel,
    Topology.IsEmbedding F ∧ range F ⊆ innerPiece ∧
      (∀ z, ‖(coe (F z)).1‖ = wall (F z) ↔ ‖(z : ℂ)‖ = 1) ∧
      F '' {z | ‖(z : ℂ)‖ = 1} = wallMap '' range finger := by
  let F : Metric.closedBall (0 : ℂ) 1 → SolidModel := fun z =>
    point (((1 / 2 : ℝ) : ℂ) * z, exp ((-(z : ℂ).re : ℝ) * I))
  have hF : ∀ z : Metric.closedBall (0 : ℂ) 1,
      coe (F z) = (((1 / 2 : ℝ) : ℂ) * z, exp ((-(z : ℂ).re : ℝ) * I)) ∧
        ‖(coe (F z)).1‖ = ‖(z : ℂ)‖ / 2 := fun z => by
    have hz := mem_closedBall_zero_iff.1 z.2
    have hn : ‖((1 / 2 : ℝ) : ℂ) * (z : ℂ)‖ = ‖(z : ℂ)‖ / 2 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      ring
    have he : coe (F z) = (((1 / 2 : ℝ) : ℂ) * z, exp ((-(z : ℂ).re : ℝ) * I)) :=
      coe_point ⟨by rw [hn]; linarith, norm_exp_ofReal_mul_I _⟩
    exact ⟨he, by rw [he]; exact hn⟩
  have hcont : Continuous F := by
    rw [isEmbedding_coe.continuous_iff, show coe ∘ F = _ from funext fun z => (hF z).1]
    fun_prop
  have hinj : Function.Injective F := fun z z' h => Subtype.ext (by
    have h' := congrArg (fun y => (coe y).1) h
    simp only [(hF z).1, (hF z').1] at h'
    exact mul_left_cancel₀ (by norm_num) h')
  have hwall : ∀ u : Circle, ∀ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = u →
      F z = wallMap (finger u) := fun u z h =>
    isEmbedding_coe.injective (by rw [(hF z).1, coe_wallMap_finger, h])
  have hiff : ∀ z, ‖(coe (F z)).1‖ = wall (F z) ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := mem_closedBall_zero_iff.1 z.2
      linarith [(hF z).2, (wall_mem (F z)).1]
    · let u : Circle := ⟨z, mem_sphere_zero_iff_norm.2 h⟩
      obtain ⟨h1, h2, -⟩ := wallMap_spec (q := finger u)
        fun e => Set.disjoint_left.1 finger_disjoint ⟨u, rfl⟩ (e ▸ fingerTorus.endChart_spec.1)
      rw [hwall u z rfl, h1, wall, h2]
  refine ⟨F, (hcont.isClosedEmbedding hinj).isEmbedding, ?_, hiff, ?_⟩
  · rintro _ ⟨z, rfl⟩
    change ‖(coe (F z)).1‖ ≤ wall (F z)
    linarith [(hF z).2, (wall_mem (F z)).1, mem_closedBall_zero_iff.1 z.2]
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩, (hwall _ z rfl).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, Circle.norm_coe u,
        hwall u _ rfl⟩

/-- **The diagram with a finger represents the solid torus.** -/
theorem fingerTorus_represents : fingerTorus.Represents orientation boundaryMap := by
  obtain ⟨hcover, hinter, hout, hin⟩ := pieces_spec
  obtain ⟨fβ, hfβ⟩ := exists_homeomorph_innerPiece
  obtain ⟨fα, hfα⟩ := exists_homeomorph_outerPiece
  obtain ⟨D, hD1, hD2, hD3, hD4⟩ := exists_finger_disc
  refine ⟨isBorderedManifold, wallMap, outerPiece, innerPiece, turn, ?_⟩
  intro S disc outside
  have hS : S = {y | radius ≤ angleDist y ∧ ‖(coe y).1‖ = wall y} := wall_closure
  have hβ : ∀ y, y ∈ S ∪ disc ↔ ‖(coe y).1‖ = wall y := fun y => by
    rw [hS]
    exact Set.ext_iff.1 border_innerPiece y
  have hα : ∀ y, y ∈ S ∪ outside ↔
      radius ≤ angleDist y ∧ (‖(coe y).1‖ = wall y ∨ ‖(coe y).1‖ = 1) := fun y => by
    rw [hS]
    exact Set.ext_iff.1 border_outerPiece y
  refine ⟨fun x hx => ?_, isEmbedding_wallMap, isTurn_turn, continuousOn_collar, hcover,
    hinter.trans hS.symm, ⟨hout, hin⟩, ⟨fβ, fun y => (hβ y).trans (hfβ y)⟩,
    ⟨fα, fun y => (hα y).trans (hfα y)⟩,
    fun j => ⟨D, hD1, hD2, fun z => (hβ _).trans (hD3 z), hD4⟩, fun i => i.elim0, fun i => ?_,
    isCooriented_wallMap⟩
  · obtain ⟨h1, h2, -, h4⟩ := wallMap_regular hx
    exact ⟨h1, h2, h4⟩
  · obtain ⟨F, hF1, hF2, hF3, hF4⟩ := exists_arc_disc i
    exact ⟨F, hF1, hF2, fun z => (hα _).trans (hF3 z), hF4⟩

end BorderedFloer.FingerTorus
