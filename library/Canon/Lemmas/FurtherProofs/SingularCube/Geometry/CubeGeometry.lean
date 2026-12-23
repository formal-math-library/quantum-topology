/-
A cube of resolutions of a diagram with tubes around the curves that the smoothings and the saddles
between them run on.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.PlaneModel
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.TubeExistence
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.DirectedCube

/-!
# The geometry of a cube of resolutions

Every diagram has a cube of resolutions with charts at the crossings in which the smoothings and the
saddles between them lie over moving curves in the plane.  These curves and the two circles of a
Hopf link far away have disjoint tubes.

## Main definitions and results

* `CubeGeometry P o`: the links and charts of the cube, the curves and the tubes.
* `nonempty_cubeGeometry`: every diagram has them.
-/

open Set Metric Diagram
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- A cube of resolutions of the diagram `(P, o)`: the directed smoothings of a link in charts at
its crossings, with moving curves over the plane and tubes around them and around the circles of a
Hopf link far away. -/
structure CubeGeometry (P : PD) (o : P.Orientation) where
  /-- The number of components of the link of the diagram. -/
  width : ℕ
  /-- The link of the diagram. -/
  top : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) width
  /-- The projection of the link. -/
  diagram : PlaneDiagram width
  /-- A checkerboard colouring. -/
  colour : EuclideanSpace ℝ (Fin 2) → Bool
  /-- The balls of the crossings. -/
  chart : P.Crossing → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- The colours in the balls. -/
  sign : P.Crossing → ℝ
  isColouredSystem : IsColouredSystem diagram top colour chart sign
  /-- The numbers of components. -/
  n : (P.Crossing → ZMod 3) → ℕ
  /-- The links. -/
  link : ∀ v, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n v)
  carrier_eq : ∀ v, (link v).carrier = smoothing top chart v
  isDirectedAt : ∀ v, (∀ i, v i ≠ 2) → ∀ k s, IsDirectedAt colour chart sign (link v k) 1 s
  isDirectedCube : IsCheckerboardOriented P o link chart
  /-- The moving curves. -/
  curve : PlaneCurve P.Crossing
  /-- The vector field on their side. -/
  side : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  /-- The parts of the plane where the curves change. -/
  stage : P.Crossing → Set (EuclideanSpace ℝ (Fin 2))
  isPlaneModel : IsPlaneModel top colour chart sign curve side stage
  /-- The centre of the ball with the Hopf link. -/
  centre : EuclideanSpace ℝ (Fin 3)
  exists_far : ∃ R e : ℝ, e ≠ 0 ∧
    (∀ x, R ≤ ‖x‖ → (∀ τ, curve.equation τ x = e) ∧ curve.height x = 0) ∧
      R + 2 ≤ ‖vertProj centre‖
  norm_chart_le : ∀ i q, ‖q‖ ≤ 1 → ‖vertProj (chart i q)‖ + 2 ≤ ‖vertProj centre‖
  /-- The tubes. -/
  tubes : TubeSystem P.Crossing (Option Bool)
  curve_eq : ∀ j, tubes.curve j = j.elim curve (hopfCurve centre)
  mem_ball : ∀ i τ p, vertProj p ∈ stage i → ‖curve.zeta τ p‖ ^ 2 < tubes.size →
    p ∈ chart i '' ball 0 1
  exists_extension : ∀ j τ, ∃ (F : EuclideanSpace ℝ (Fin 3) → ℂ) (e : ℂ), ContDiff ℝ ∞ F ∧
    (∀ p, tubes.radius ≤ ‖p‖ → F p = e) ∧ (∀ p, F p = 0 → (tubes.curve j).zeta τ p = 0) ∧
      ∀ p, ‖(tubes.curve j).zeta τ p‖ ^ 2 < tubes.size → F p = (tubes.curve j).zeta τ p

/-- **Every diagram has a cube of resolutions with tubes.** -/
theorem nonempty_cubeGeometry {P : PD} {o : P.Orientation} {k : ℕ}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : P.IsDiagramOfSphere o K) : Nonempty (CubeGeometry P o) := by
  obtain ⟨-, -, D, ⟨comp, par, hM⟩, -⟩ := h
  obtain ⟨T, c, φ, σ, n, link, hc, -, -, hlink, hdir, hcube⟩ :=
    exists_directedCube hM (ι := Empty) (a := fun e => e.elim) fun e => e.elim
  obtain ⟨C, side, S, hC⟩ := hc.exists_isPlaneModel
  have hφ (i : P.Crossing) : IsOpen (φ i '' ball 0 1) :=
    (hc.isChartSystem.isCrossingChart i).isOpenMap _ isOpen_ball
  obtain ⟨R₁, h1⟩ := hC.exists_tubeSystem hφ
  obtain ⟨R₂, e, he, h2, -⟩ := hC.exists_far
  obtain ⟨R₃, h3⟩ : ∃ R₃ : ℝ, ∀ i q, ‖q‖ ≤ 1 → ‖vertProj (φ i q)‖ ≤ R₃ := by
    choose b hb using fun i => (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
      |>.exists_bound_of_continuousOn (vertProjL.continuous.comp
        (hc.isChartSystem.isCrossingChart i).isOrientedBall.1.continuous).continuousOn
    exact ⟨∑ i, |b i|, fun i q hq => (hb i q (mem_closedBall_zero_iff.2 hq)).trans
      ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)))⟩
  have ha : ‖vertProj (EuclideanSpace.single 0 (|R₁| + |R₂| + |R₃| + 2))‖ =
      |R₁| + |R₂| + |R₃| + 2 := by
    have e (r : ℝ) : vertProj (EuclideanSpace.single 0 r) = EuclideanSpace.single 0 r := by
      ext k
      fin_cases k <;> simp [vertProj]
    rw [e, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  obtain ⟨T', h4, h5, h6⟩ := h1 (EuclideanSpace.single 0 (|R₁| + |R₂| + |R₃| + 2)) (by
    rw [ha]
    linarith [le_abs_self R₁, abs_nonneg R₂, abs_nonneg R₃])
  refine ⟨⟨_, T, D, c, φ, σ, hc, n, link, hlink, hdir, hcube, C, side, S, hC, _,
    ⟨R₂, e, he, h2, ?_⟩, fun i q hq => ?_, T', h4, h5, h6⟩⟩
  · rw [ha]
    linarith [abs_nonneg R₁, le_abs_self R₂, abs_nonneg R₃]
  · rw [ha]
    linarith [abs_nonneg R₁, abs_nonneg R₂, le_abs_self R₃, h3 i q hq]

end FurtherProofs.SingularCube
