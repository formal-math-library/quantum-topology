/-
A planar surface turned about its centre.
-/
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Diagram.Plane

/-!
# Turning a planar surface

A planar surface is turned about its centre by an angle, which moves its base point along the
outer circle.  The rotation is a homeomorphism of the two surfaces that keeps the boundary classes.

## Main definitions and results

* `FurtherTheory.GoldmanTuraev.turn`: the rotation of the plane.
* `FurtherTheory.GoldmanTuraev.turned`: the turned surface.
* `FurtherTheory.GoldmanTuraev.toTurned`: the homeomorphism.
* `FurtherTheory.GoldmanTuraev.turnClass_holeClass`: the boundary circles of the holes.
-/

open Real Set
open scoped unitInterval

noncomputable section

namespace FurtherTheory.GoldmanTuraev

open _root_.GoldmanTuraev
open _root_.GoldmanTuraev.PlanarSurface

/-- The rotation of the plane by an angle. -/
def turn (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[cos θ * v 0 - sin θ * v 1, sin θ * v 0 + cos θ * v 1]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r v := by ext i; fin_cases i <;> simp <;> ring
  invFun v := !₂[cos θ * v 0 + sin θ * v 1, -(sin θ * v 0) + cos θ * v 1]
  left_inv v := by
    ext i
    fin_cases i
    · simp
      linear_combination v 0 * Real.sin_sq_add_cos_sq θ
    · simp
      linear_combination v 1 * Real.sin_sq_add_cos_sq θ
  right_inv v := by
    ext i
    fin_cases i
    · simp
      linear_combination v 0 * Real.sin_sq_add_cos_sq θ
    · simp
      linear_combination v 1 * Real.sin_sq_add_cos_sq θ
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_two]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq θ

theorem turn_apply_zero (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    turn θ v 0 = cos θ * v 0 - sin θ * v 1 := rfl

theorem turn_apply_one (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    turn θ v 1 = sin θ * v 0 + cos θ * v 1 := rfl

/-- A rotation keeps the determinant of two vectors. -/
theorem planeDet_turn (θ : ℝ) (v w : EuclideanSpace ℝ (Fin 2)) :
    Diagram.planeDet (turn θ v) (turn θ w) = Diagram.planeDet v w := by
  simp only [Diagram.planeDet, turn_apply_zero, turn_apply_one]
  linear_combination (v 0 * w 1 - v 1 * w 0) * Real.sin_sq_add_cos_sq θ

/-- A rotation moves an angle. -/
theorem turn_cos_sin (θ a : ℝ) :
    turn θ !₂[cos a, sin a] = !₂[cos (a + θ), sin (a + θ)] := by
  ext i
  fin_cases i
  · simp [turn_apply_zero, cos_add]
    ring
  · simp [turn_apply_one, sin_add]
    ring

variable {n : ℕ} (P : PlanarSurface n) (θ : ℝ)

/-- The rotation of the plane about the centre of the surface. -/
def place : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  (IsometryEquiv.subRight P.centre).trans
    ((turn θ).toIsometryEquiv.trans (IsometryEquiv.addLeft P.centre))

theorem place_apply (p : EuclideanSpace ℝ (Fin 2)) :
    place P θ p = P.centre + turn θ (p - P.centre) := rfl

theorem place_centre : place P θ P.centre = P.centre := by
  rw [place_apply, sub_self, map_zero, add_zero]

theorem place_circlePoint (r a : ℝ) :
    place P θ (circlePoint P.centre r a) = circlePoint P.centre r (a + θ) := by
  rw [place_apply, circlePoint, add_sub_cancel_left, map_smul, turn_cos_sin]
  rfl

/-- The surface turned about its centre. -/
def turned : PlanarSurface n where
  centre := P.centre
  radius := P.radius
  holeCentre i := place P θ (P.holeCentre i)
  holeRadius := P.holeRadius
  baseAngle := P.baseAngle + θ
  radius_pos := P.radius_pos
  holeRadius_pos := P.holeRadius_pos
  subset_ball i := by
    have h := image_mono (f := place P θ) (P.subset_ball i)
    rwa [IsometryEquiv.image_closedBall, IsometryEquiv.image_ball, place_centre] at h
  disjoint i j hij := by
    have h := (disjoint_image_iff (place P θ).injective).2 (P.disjoint hij)
    rwa [IsometryEquiv.image_closedBall, IsometryEquiv.image_closedBall] at h

theorem place_mem_turned {p : EuclideanSpace ℝ (Fin 2)} :
    place P θ p ∈ (turned P θ).carrier ↔ p ∈ P.carrier := by
  have h := (place P θ).dist_eq p P.centre
  rw [place_centre] at h
  simp only [carrier, turned, mem_sdiff, mem_iUnion, Metric.mem_closedBall, Metric.mem_ball,
    IsometryEquiv.dist_eq, h]

/-- The homeomorphism of a surface with the turned one. -/
def toTurned : P.carrier ≃ₜ (turned P θ).carrier where
  toFun p := ⟨place P θ p, (place_mem_turned P θ).2 p.2⟩
  invFun p := ⟨(place P θ).symm p, (place_mem_turned P θ).1 (by simp)⟩
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)
  continuous_toFun := by
    have := (place P θ).continuous
    fun_prop
  continuous_invFun := by
    have := (place P θ).symm.continuous
    fun_prop

/-- The free classes of a surface as those of the turned one. -/
def turnClass : Goldman.FreeLoopClass P.carrier ≃ Goldman.FreeLoopClass (turned P θ).carrier where
  toFun := Quotient.map (fun f => (toTurned P θ : C(P.carrier, (turned P θ).carrier)).comp f)
    fun _ _ h => (ContinuousMap.Homotopic.refl _).comp h
  invFun := Quotient.map
    (fun f => ((toTurned P θ).symm : C((turned P θ).carrier, P.carrier)).comp f)
    fun _ _ h => (ContinuousMap.Homotopic.refl _).comp h
  left_inv x := by
    induction x using Quotient.inductionOn with | _ f =>
    exact congrArg (Quotient.mk _) (by ext1 z; simp)
  right_inv x := by
    induction x using Quotient.inductionOn with | _ f =>
    exact congrArg (Quotient.mk _) (by ext1 z; simp)

/-- The free class of a turned loop. -/
theorem turnClass_freeClassOf {p : P.carrier} (c : Path p p) :
    turnClass P θ (Goldman.freeClassOf (.mk c)) =
      Goldman.freeClassOf (.mk (c.map (toTurned P θ).continuous)) :=
  Goldman.mk_eq_freeClassOf _ _ fun t =>
    congrArg (toTurned P θ) (Goldman.circleMapOfLoop_exp c t)

/-- Turning keeps the classes of the boundary circles of the holes. -/
theorem turnClass_holeClass (i : Fin n) :
    turnClass P θ (P.holeClass i) = (turned P θ).holeClass i := by
  have hmem : ∀ z : Circle, (turned P θ).holeCentre i + (turned P θ).holeRadius i •
      (!₂[(z : ℂ).re, -(z : ℂ).im] : EuclideanSpace ℝ (Fin 2)) ∈ (turned P θ).carrier := fun z => by
    obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨(z : ℂ).arg, Circle.exp_arg z⟩
    have h := (turned P θ).holePoint_mem_carrier i (-a)
    simpa [circlePoint, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] using h
  let g : C(Circle, (turned P θ).carrier) := ⟨fun z => ⟨_, hmem z⟩, by fun_prop⟩
  refine Quotient.sound ⟨(
    { toFun := fun q => g (q.2 * Circle.exp (-(1 - (q.1 : ℝ)) * θ))
      continuous_toFun := by fun_prop
      map_zero_left := fun z => Subtype.ext ?_
      map_one_left := fun z => by simp [g] } : ContinuousMap.Homotopy _ g)⟩
  obtain ⟨a, rfl⟩ : ∃ a, Circle.exp a = z := ⟨(z : ℂ).arg, Circle.exp_arg z⟩
  have h : ∀ b : ℝ, (!₂[(Circle.exp b : ℂ).re, -(Circle.exp b : ℂ).im] :
      EuclideanSpace ℝ (Fin 2)) = !₂[cos (-b), sin (-b)] := fun b => by
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  show place P θ (P.holeCentre i) + P.holeRadius i • _ =
    place P θ (P.holeCentre i + P.holeRadius i • _)
  rw [h, ← Circle.exp_add, h, place_apply, place_apply, add_sub_right_comm, map_add, map_smul,
    turn_cos_sin, ← add_assoc]
  simp [add_comm θ]

end FurtherTheory.GoldmanTuraev

end
