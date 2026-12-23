/-
The images in `S² × S¹` of three loops around the round circle.
-/
import Canon.Lemmas.CGP.Keychain.GraphImage
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedSphere.Circles

/-!
# Three loops around the round circle

The surgery map onto `S² × S¹` carries the three loops `CGP.Keychain.loops` around the round circle
onto the circles over three marked points of the sphere with the signs `+`, `+`, `-`.

## Main definitions and results

* `FurtherTheory.GraphTheory.MarkedSphere.mark`: the three marked points, with any colours.
* `FurtherTheory.GraphTheory.MarkedSphere.figure_drawing`
* `FurtherTheory.GraphTheory.MarkedSphere.image_loop`
-/

open scoped Manifold ContDiff Topology
open BordismB CGP CGP.Keychain DGGPR Manifold RibbonGraphB Set Filter
open Manifold3.UnknotSurgery Knot.SphereTube

noncomputable section

universe v u

namespace FurtherTheory.GraphTheory.MarkedSphere

variable {C : Type u}

/-- The places of the three marked points: the top, the left and the right pole. -/
def place : Fin 3 → (ClosedOrientedManifold.sphere 2).carrier :=
  ![topPole, leftPole, rightPole]

/-- The three places are different. -/
theorem injective_place : Function.Injective place := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (topPole_ne_leftPole h).elim
    | exact (topPole_ne_leftPole h.symm).elim
    | exact (topPole_ne_rightPole h).elim
    | exact (topPole_ne_rightPole h.symm).elim
    | exact (rightPole_ne_leftPole h).elim
    | exact (rightPole_ne_leftPole h.symm).elim

/-- The three places are on the great circle `y = 0`. -/
theorem place_one (j : Fin 3) : (place j).1 1 = 0 := by
  fin_cases j
  exacts [topPole_one, leftPole_one, rightPole_one]

/-- The three marked points of the sphere with the colours `A` and the signs `+`, `+`, `-`, framed
by the vector `(0, -1, 0)`. -/
def mark (A : Fin 3 → C) (j : Fin 3) :
    DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  pt := place j
  positive := (![true, true, false] : Fin 3 → Bool) j
  vec := -sphereTangent (place j) (EuclideanSpace.single 1 1) (inner_single_one (place_one j))
  vec_ne_zero := neg_ne_zero.2 (sphereTangent_ne_zero _ (inner_single_one (place_one j)) (by simp))
  colour := A j

/-- The arcs cross the great circle at the three places. -/
theorem slopeArc_place (j : Fin 3) : slopeArc (loopAngle j) 2 = place j := by
  refine (slopeArc_loopAngle (r := 1) 0 j).trans ?_
  fin_cases j <;> rfl

/-- The velocity of an arc at its place is a negative multiple of the framing. -/
theorem mfderiv_slopeArc_place (A : Fin 3 → C) (j : Fin 3) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (slopeArc (loopAngle j)) 2 1 =
      ((-(1 / 2) : ℝ) • (mark A j).vec : EuclideanSpace ℝ (Fin 2)) :=
  mfderiv_slopeArc (loopAngle j) (slopeArc_place j)
    (spaceVector_sphereTangent (place j) _ (inner_single_one (place_one j)))

/-- The circle over a marked point, in the parameter of the angle and with any velocity of the
sign of the point, consists of its decorated points. -/
theorem setOf_angleCircle_eq (p : DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2)) {ε : ℝ}
    (hε : 0 < ε * if p.positive then 1 else -1) :
    {z : Σ y : Space, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C |
      ∃ t, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ, z = ⟨ofProd (p.pt, Circle.exp t),
        (a * ε) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => ofProd (p.pt, Circle.exp u)) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => ofProd (x, Circle.exp t)) p.pt p.vec +
          e • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => ofProd (p.pt, Circle.exp u)) t 1,
        p.colour⟩} =
      {z | ∃ s, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = circlePoint p s a b c} := by
  set sg : ℝ := if p.positive then 1 else -1 with hsg
  have hsg2 : sg * sg = 1 := by rw [hsg]; split_ifs <;> norm_num
  have hsl : ∀ (u : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier),
      ofProd (x, Circle.exp u) = slice (u / Real.pi, x) := fun u x =>
    congrArg (fun w => ofProd (x, Circle.exp w)) (mul_div_cancel₀ u Real.pi_ne_zero).symm
  have key : ∀ t a b e : ℝ, (⟨ofProd (p.pt, Circle.exp t),
      (a * ε) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => ofProd (p.pt, Circle.exp u)) t 1,
      b • mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun x => ofProd (x, Circle.exp t)) p.pt p.vec +
        e • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => ofProd (p.pt, Circle.exp u)) t 1,
      p.colour⟩ : Σ y : Space, TangentSpace (𝓡∂ (2 + 1)) y × TangentSpace (𝓡∂ (2 + 1)) y × C) =
      circlePoint p (t / Real.pi) (a * (ε * sg) / Real.pi) b (e / Real.pi) := by
    intro t a b e
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u / Real.pi) t
        (ContinuousLinearMap.toSpanSingleton ℝ (1 / Real.pi)) :=
      ((hasDerivAt_id t).div_const Real.pi).hasFDerivAt.hasMFDerivAt
    have e1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => ofProd (p.pt, Circle.exp u)) t 1 =
        ((1 / Real.pi) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt))
          (t / Real.pi) 1 : EuclideanSpace ℝ (Fin (2 + 1))) := by
      have h3 := DFunLike.congr_fun
        ((mdifferentiableAt_slice_left p.pt _).hasMFDerivAt.comp t h2).mfderiv (1 : ℝ)
      rw [show (fun u : ℝ => slice (u, p.pt)) ∘ (fun u : ℝ => u / Real.pi) =
        fun u => ofProd (p.pt, Circle.exp u) from funext fun u => (hsl u p.pt).symm] at h3
      refine Eq.trans h3 ?_
      show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) (t / Real.pi)
        ((1 : ℝ) • (1 / Real.pi)) = _
      exact (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u : ℝ => slice (u, p.pt)) (t / Real.pi))
        (show (1 : ℝ) • (1 / Real.pi) = (1 / Real.pi) • (1 : ℝ) by simp)).trans (map_smul _ _ _)
    rw [show (fun x => ofProd (x, Circle.exp t)) = fun x => slice (t / Real.pi, x) from
      funext (hsl t), circlePoint, Sigma.mk.injEq]
    refine ⟨hsl t p.pt, heq_of_eq (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
    · refine (congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => (a * ε) • v) e1).trans
        ((smul_smul _ _ _).trans (congrArg (· • _) ?_))
      rw [← hsg]
      linear_combination -(a * ε / Real.pi) * hsg2
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => _ + v)
        ((congrArg (fun v : EuclideanSpace ℝ (Fin (2 + 1)) => e • v) e1).trans
          ((smul_smul _ _ _).trans (congrArg (· • _) (mul_one_div e Real.pi))))
  ext z
  constructor
  · rintro ⟨t, a, ha, b, hb, e, rfl⟩
    exact ⟨_, _, div_pos (mul_pos ha hε) Real.pi_pos, b, hb, _, key t a b e⟩
  · rintro ⟨s, a, ha, b, hb, c, rfl⟩
    refine ⟨Real.pi * s, a * Real.pi / (ε * sg), div_pos (mul_pos ha Real.pi_pos) hε, b, hb,
      c * Real.pi, Eq.symm ((key _ _ _ _).trans ?_)⟩
    rw [mul_div_cancel_left₀ s Real.pi_ne_zero, div_mul_cancel₀ _ hε.ne',
      mul_div_cancel_right₀ a Real.pi_ne_zero, mul_div_cancel_right₀ c Real.pi_ne_zero]

/-- The same for a point and a vector that are those of the marked point. -/
theorem setOf_angleCircle_eq' (p : DGGPR.MarkedPoint C (ClosedOrientedManifold.sphere 2))
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : x = p.pt) {ε : ℝ}
    (hε : 0 < ε * if p.positive then 1 else -1) (v : TangentSpace (𝓡 2) x)
    (hv : (v : EuclideanSpace ℝ (Fin 2)) = (p.vec : EuclideanSpace ℝ (Fin 2))) :
    {z : Σ y : Space, TangentSpace (𝓡∂ 3) y × TangentSpace (𝓡∂ 3) y × C |
      ∃ t, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ, z = ⟨ofProd (x, Circle.exp t),
        (a * ε) • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => ofProd (x, Circle.exp t)) t 1,
        b • mfderiv (𝓡 2) (𝓡∂ 3) (fun y => ofProd (y, Circle.exp t)) x v +
          e • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun t => ofProd (x, Circle.exp t)) t 1, p.colour⟩} =
      {z | ∃ s, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = circlePoint p s a b c} := by
  subst hx
  obtain rfl : v = p.vec := hv
  exact setOf_angleCircle_eq p hε

/-- The circles over the three marked points are the union of the three circles. -/
theorem circlesFigure_range_mark (A : Fin 3 → C) :
    circlesFigure (range (mark A)) univ = ⋃ j,
      {z | ∃ s, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = circlePoint (mark A j) s a b c} := by
  ext z
  simp only [circlesFigure, mem_iUnion, mem_ofPred_eq, mem_univ, true_and]
  exact exists_range_iff

variable [CategoryTheory.Category.{v} C]

/-- A loop goes onto the circle over its marked point. -/
theorem image_loop (A : Fin 3 → C) (j : Fin 3) :
    (Figure.image (𝓡∂ 3) (surgeryMap ∘ sphereChart)
        (curveFigure (loops.curve j.succ) (loops.normal j.succ) 1 (A j))).1 =
      {z | ∃ s, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = circlePoint (mark A j) s a b c} := by
  have hε : 0 < (loopSense j * 1) * if (mark A j).positive then 1 else -1 := by
    fin_cases j <;> simp [loopSense, mark]
  refine (image_slopeLoop (ρ := fun _ => (2 : ℝ)) (A := slopeArc (loopAngle j)) (η := 1)
    (c' := 0) (l := -(1 / 2)) (v := ((mark A j).vec : EuclideanSpace ℝ (Fin 2)))
    (surgeryMap ∘ sphereChart) j _ one_ne_zero (mdifferentiableAt_slopeArc _ _)
    (mfderiv_slopeArc_place A j) (fun _ => by norm_num) (fun u => ?_) (fun u => ?_)).trans
      (setOf_angleCircle_eq' (mark A j) (slopeArc_place j) hε _ rfl)
  · exact (contMDiffAt_comp_sphereChart isSurgeryMap_surgeryMap
      (sphereChart_slopePoint_mem_complement two_pos (by norm_num) _ u)).1.mdifferentiableAt
        (by simp)
  · filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) < 4 by norm_num)]
      with ρ hρ
    rw [one_mul, add_zero]
    exact surgeryMap_sphereChart_slope hρ.1 hρ.2.le (loopAngle j) u

variable [CategoryTheory.MonoidalCategory C] [CategoryTheory.RightRigidCategory C]

/-- The round circle coloured `U` with the three loops coloured `A`. -/
def diagram (U : C) (A : Fin 3 → C) :
    Diagram (Boundary.empty : Boundary C) Boundary.empty :=
  Diagram.ofLoops loops.isLoopSystem (Fin.cons (α := fun _ : Fin 4 => C) U A)

/-- The tube of the round link is the annulus of the round circle. -/
theorem isAnnulusOf_diagram (U : C) (A : Fin 3 → C) :
    IsAnnulusOf (fun x => CGP.Keychain.tube 0 x) (diagram U A) (0 : Fin 4) :=
  isAnnulusOf_tube (fun _ => rfl) fun _ => rfl

/-- The drawing in `S² × S¹` of the three loops coloured `A`. -/
def drawing (A : Fin 3 → C) : InManifold.Drawing C CGP.Keychain.orientation :=
  surgeryDrawing isSurgeryMap_surgeryMap (Diagram.ofLoops loops.isLoopSystem.tail A)
    (support_ofLoops_tail_subset loops.isLoopSystem
      (Fin.cons (α := fun _ : Fin 4 => C) (A 0) A) (isAnnulusOf_diagram _ A))

/-- **The figure of the drawing**: the circles over the three marked points. -/
theorem figure_drawing (A : Fin 3 → C) :
    (drawing A).graph.figure = (circlesFigure (range (mark A)) univ, ∅) := by
  rw [InManifold.Drawing.figure_graph]
  show Figure.image (𝓡∂ 3) (surgeryMap ∘ sphereChart)
    (Diagram.ofLoops loops.isLoopSystem.tail A).figure = _
  rw [Diagram.figure_ofLoops, circlesFigure_range_mark]
  refine Prod.ext ?_ ?_
  · show _ '' (⋃ j, _) = _
    rw [image_iUnion]
    exact iUnion_congr fun j => image_loop A j
  · refine eq_empty_of_forall_notMem ?_
    rintro w ⟨w₀, hw₀, -⟩
    exact hw₀

end FurtherTheory.GraphTheory.MarkedSphere

end
