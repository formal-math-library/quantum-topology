import Canon.Bridge.Proofs.Slope.MirrorBranches
import Canon.Bridge.Proofs.Slope.Realized.AdequateSphere
import Canon.Bridge.Proofs.Slope.RealizedConjectures
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# The strong slope conjecture on the adequate side of a diagram

If a knot of the 3-sphere has an `A`-adequate diagram with a crossing, the lowest degrees of its
coloured Jones polynomials are a quadratic polynomial, whose slope and linear term are those of the
all-`A` state surface.  So half of the strong slope conjecture holds for every such knot, and the
other half holds for a `B`-adequate diagram.

## Main results

* `FurtherProofs.hasMinDegreeSurfaces_of_isAAdequate`
* `FurtherProofs.hasMaxDegreeSurfaces_of_isBAdequate`
-/

noncomputable section

open scoped Manifold
open Filter Diagram

namespace FurtherProofs

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Every knot of the 3-sphere is the core of an orientation preserving tube whose parallels have
linking number zero with it. -/
theorem exists_seifertFramed_tube {D : PD} {o : D.Orientation} (hD : D.IsDiagramOfSphere o K) :
    ∃ τ : Canon.SolidTorus → Canon.SphereThree, Canon.IsTube τ ∧
      Canon.IsOrientationPreservingTube τ ∧ Canon.IsSeifertFramed τ ∧
        Canon.tubeCore τ = K.carrier := by
  obtain ⟨L, hL, -⟩ := PD.isDiagramOfSphere_iff_represents.1 hD
  obtain ⟨ψ, hψ, hn, hc⟩ := L.toPeriodOneKnot.exists_seifertTubeLift
  obtain ⟨g, hg, hgK⟩ := hL.areAmbientIsotopic_carrier.symm
  refine ⟨_, hψ.isTube.homeomorph_comp g,
    hψ.isOrientationPreservingTube.homeomorph_comp hg.isOrientationPreservingEmbedding,
    hn.homeomorph_comp g, ?_⟩
  rw [Canon.tubeCore_homeomorph_comp, hc]
  exact (congrArg (g '' ·) (Knot.Link.sphereImage_toPeriodOne L)).trans hgK

/-- **The lowest degrees of an `A`-adequate diagram.**  If the knot `K` has an `A`-adequate diagram
with a crossing, then the lowest degrees of its coloured Jones polynomials are realised by an
essential surface, that of the all-`A` state. -/
theorem hasMinDegreeSurfaces_of_isAAdequate {P : PD} {o : P.Orientation}
    (h : P.IsDiagramOfSphere o K) (hA : P.IsAAdequate) (hc : 0 < P.numCrossings) :
    Knot.HasMinDegreeSurfaces K := by
  intro D o' hD
  obtain ⟨τ, hτ, ho, hn, hcore⟩ := exists_seifertFramed_tube h
  obtain ⟨L, hL, hrep⟩ := PD.isDiagramOfSphere_iff_represents.1 h
  have hA' : (P.toLinkDiagram o).IsAAdequate := (PD.isAAdequate_toLinkDiagram_iff P o).2 hA
  have hsurf := Canon.LinkDiagram.IsAAdequate.hasInjectiveSurface (K := L.toPeriodOneKnot) hrep hA'
    hc hτ ho hn (by
      rw [hcore]
      exact (Knot.Link.sphereImage_toPeriodOne L) ▸ hL.areAmbientIsotopic_carrier.symm)
  set E := P.toLinkDiagram o
  refine ⟨⟨fun _ => -(E.numNegative : ℚ) / 2, fun _ => ((E.numCrossings : ℚ) - E.stateCircles ∅) / 2,
    fun _ => ((E.stateCircles ∅ : ℚ) - E.numPositive) / 2, 1, one_pos, fun _ => rfl, fun _ => rfl,
    fun _ => rfl⟩, eventually_atTop.2 ⟨1, fun n hn' => ?_⟩, fun n => ?_⟩
  · beta_reduce
    rw [hD.coloredJones_eq hL hrep, LinkPoly.minQDegree_toRatFunc_eq,
      Canon.LinkDiagram.minQDegree_coloredJones_of_isAAdequate hA' hn']
    rfl
  · convert hsurf.hasJonesSurface ho hn hcore using 1 <;> ring

/-- **The highest degrees of a `B`-adequate diagram.**  If the knot `K` has a `B`-adequate diagram
with a crossing, then the highest degrees of its coloured Jones polynomials are realised by an
essential surface, that of the all-`B` state. -/
theorem hasMaxDegreeSurfaces_of_isBAdequate {P : PD} {o : P.Orientation}
    (h : P.IsDiagramOfSphere o K) (hB : P.IsBAdequate) (hc : 0 < P.numCrossings) :
    Knot.HasMaxDegreeSurfaces K := by
  have h' : P.IsDiagramOfSphere o K.sphereMirror.sphereMirror := by
    rwa [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq]
  have hmax := (hasMinDegreeSurfaces_of_isAAdequate
    (Knot.isDiagramOfSphere_mirror_of_sphereMirror h') ((PD.isAAdequate_mirror P).2 hB)
    hc).hasMaxDegreeSurfaces_sphereMirror
  rwa [LinkPoly.MortonCromwell.sphereMirror_sphereMirror_eq] at hmax

end FurtherProofs

end
