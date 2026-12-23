/-
A drawn ribbon graph in a triangulated bordism, seen in the coordinates of a tetrahedron.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.Drawing.Graph
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Velocity

/-!
# Drawn ribbons in the coordinates of a tetrahedron

Ribbons and coupons in a bordism are drawn in a cube that is mapped into the bordism.  That map
takes the drawing back to the ribbons and coupons, with their velocities and framings.

## Main results

* `FurtherNotions.DualGraph.chart_strand`, `FurtherNotions.DualGraph.chart_plaque`: the points of the
  drawing.
* `FurtherNotions.DualGraph.fderiv_coordinates_chart`: the derivatives of the coordinates of a
  tetrahedron.
-/

open Set RibbonGraphB DefectTQFT CategoryTheory MonoidalCategory DGGPR FieldTheoryResults.Orbifold
  FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DecoratedSurface C} {W : BordismB R.surface R'.surface}

/-- The derivative in the cube of the coordinates of a tetrahedron, at a point inside it. -/
theorem fderiv_coordinates_chart (G : CobordismGraph (S := R) (S' := R') W)
    {T : TriangulationB W.carrier} (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (h : G.nhd.Nonempty)
    (s : T.Simplex 3) {p : ℝ × ℝ × ℝ} (hp : p ∈ G.nhd) (hs : G.chart h p ∈ cellInterior s)
    (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun (p : ℝ × ℝ × ℝ) (j : Fin 4) =>
        DefectTQFT.coordinates T (G.chart h p) (s.vertex j)) p v =
      rate (cellVelocity T s ⟨G.chart h p, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) p v :
        EuclideanSpace ℝ (Fin (2 + 1)))⟩) := by
  have hx := cellInterior_subset s hs
  have h1 := hasMFDerivAt_coordinates hT s.2.1 (by rw [s.2.2]; simp) hx fun a ha => by
    obtain ⟨j, rfl⟩ : ∃ j, s.vertex j = a := by
      simpa [← Set.mem_range, TriangulationB.Simplex.vertex] using ha
    exact hs j
  have h2 := hasMFDerivAt_iff_hasFDerivAt.1
    (h1.comp p (G.mdifferentiableAt_chart h hp).hasMFDerivAt)
  have h3 := (ContinuousLinearMap.pi fun j : Fin 4 => ContinuousLinearMap.proj
    (R := ℝ) (φ := fun _ => ℝ) (s.vertex j)).hasFDerivAt.comp p h2
  rw [rate_cellVelocity hT s hx]
  exact DFunLike.congr_fun h3.fderiv v

variable {X : BordismRibbons R R' W} (F : X.Reading)

/-- The points of a drawn ribbon are those of the ribbon, with its velocity and its framing. -/
theorem chart_strand (h : F.cobordismGraph.nhd.Nonempty) (ρ : Fin X.graph.ribbons) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hc : F.cobordismGraph.diagram.strand ρ u ∈ openCube) :
    F.cobordismGraph.chart h (F.cobordismGraph.diagram.strand ρ u) = X.strand ρ u ∧
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.cobordismGraph.chart h)
      (F.cobordismGraph.diagram.strand ρ u) (deriv (F.cobordismGraph.diagram.strand ρ) u) =
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (X.strand ρ) (Icc 0 1) u (1 : ℝ) :
          EuclideanSpace ℝ (Fin (2 + 1))) ∧
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (F.cobordismGraph.chart h)
      (F.cobordismGraph.diagram.strand ρ u) (F.cobordismGraph.diagram.framing ρ u) =
        (X.framing ρ u : EuclideanSpace ℝ (Fin (2 + 1))) := by
  have hstrand : F.cobordismGraph.diagram.strand ρ u = F.map (X.strand ρ u) := F.curve_eq ρ hu
  have hy : X.strand ρ u ∈ F.innerDom := F.strand_mem_innerDom hu (hstrand ▸ hc)
  have hpush := F.mfderiv_inverse h hy
  rw [hstrand]
  refine ⟨F.inverse_map h hy, ?_, ?_⟩
  · exact (congrArg _ (F.deriv_curve ρ hu)).trans (hpush _)
  · exact (congrArg _ (F.normal_eq ρ hu)).trans (hpush _)

/-- The points of a drawn coupon are those of the coupon. -/
theorem chart_plaque (h : F.cobordismGraph.nhd.Nonempty) (c : Fin X.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    F.cobordismGraph.chart h (F.cobordismGraph.diagram.plaque c q) = X.plaque c q := by
  show F.inverse h (F.square c q) = _
  rw [F.square_eq c hq]
  exact F.inverse_map h (F.plaque_mem_innerDom c hq)

/-- The derivatives of the coordinates of a tetrahedron along a drawn ribbon and in the direction of
its framing. -/
theorem fderiv_coordinates_strand {T : TriangulationB W.carrier} (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    (h : F.cobordismGraph.nhd.Nonempty) (s : T.Simplex 3) (ρ : Fin X.graph.ribbons) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hc : F.cobordismGraph.diagram.strand ρ u ∈ openCube)
    (hs : X.strand ρ u ∈ cellInterior s) :
    let κ (p : ℝ × ℝ × ℝ) (j : Fin 4) : ℝ :=
      DefectTQFT.coordinates T (F.cobordismGraph.chart h p) (s.vertex j)
    fderiv ℝ κ (F.cobordismGraph.diagram.strand ρ u)
      (deriv (F.cobordismGraph.diagram.strand ρ) u) =
        rate (cellVelocity T s ⟨X.strand ρ u, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (X.strand ρ)
          (Icc 0 1) u (1 : ℝ)⟩) ∧
    fderiv ℝ κ (F.cobordismGraph.diagram.strand ρ u) (F.cobordismGraph.diagram.framing ρ u) =
      rate (cellVelocity T s ⟨X.strand ρ u, X.framing ρ u⟩) := by
  obtain ⟨h1, h2, h3⟩ := chart_strand F h ρ hu hc
  have hp := F.cobordismGraph.support_subset_nhd
    ⟨F.cobordismGraph.diagram.strand_mem_support ρ hu, hc⟩
  have key := fderiv_coordinates_chart _ hT h s hp (mem_of_eq_of_mem h1 hs)
  exact ⟨(key _).trans (congrArg (fun p => rate (cellVelocity T s p))
    (Bundle.TotalSpace.ext h1 (heq_of_eq h2))), (key _).trans
      (congrArg (fun p => rate (cellVelocity T s p)) (Bundle.TotalSpace.ext h1 (heq_of_eq h3)))⟩

end FurtherNotions.DualGraph

end
