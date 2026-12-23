/-
Balls among irreducible 3-manifolds with boundary.
-/
import Canon.Bridge.Proofs.Export.Manifold.SmoothModelThree
import Canon.Bridge.Proofs.Manifold.FirstCohomology
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold.CircleValuedRealisation
import Canon.Lemmas.Manifold3.ClopenPiece
import Canon.Lemmas.FurtherProofs.KnotContact.Group.BallLift
import Canon.Manifold3.Fibration.Proofs.SideExclusions

/-!
# A criterion for balls

If every map from a compact irreducible 3-manifold with boundary to the circle has an argument, the
manifold has no first cohomology.  Then a component of its boundary is a sphere, so the manifold is
a ball.

## Main results

* `Manifold3.HasArguments.subsingleton_firstCohomology`
* `Manifold3.nonempty_homeomorph_closedBall_of_hasArguments`
-/

open Set Topology Metric TopManifold AlgebraicTopology
open scoped Manifold ContDiff

namespace Manifold3

/-- A manifold on which every map to the circle has an argument has no first cohomology. -/
theorem HasArguments.subsingleton_firstCohomology {E H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] [LocallyPathConnectedSpace X] [PathConnectedSpace X] (h : HasArguments X) :
    Subsingleton (Canon.FirstCohomology X) := by
  refine subsingleton_of_forall_eq 0 fun φ => ?_
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  set α : AlgebraicTopology.singularHomology ℤ 1 X →+ ℤ :=
    (φ.comp (Canon.hurewiczHom x)).comp (Canon.abelianizedHomologyEquiv x).symm.toAddMonoidHom
  obtain ⟨F, -, hF⟩ := Manifold.exists_contMDiff_isWindingHom I α
  obtain ⟨g, hg⟩ := h ⟨fun y => ⟨F y, mem_sphere_zero_iff_norm.2 (hF.2.1 y)⟩, hF.1.subtype_mk _⟩
  -- the homomorphism vanishes on loops
  have hα (γ : Path x x) : α (Canon.abelianizedHomologyEquiv x
      (Canon.abelianizedClass (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) = 0 := by
    let σ : C(stdSimplex ℝ (Fin 2), X) := (γ : C(unitInterval, X)).comp
      (stdSimplexHomeomorphUnitInterval : C(_, _))
    have h0 : σ (stdSimplex.vertex 0) = x := by
      refine (congrArg γ ?_).trans γ.source
      rw [← Hurewicz.homeo_symm_zero]
      exact stdSimplexHomeomorphUnitInterval.apply_symm_apply _
    have h1 : σ (stdSimplex.vertex 1) = x := by
      refine (congrArg γ ?_).trans γ.target
      rw [← Hurewicz.homeo_symm_one]
      exact stdSimplexHomeomorphUnitInterval.apply_symm_apply _
    have h2 := hF.2.2 σ ⟨fun s => (2 * Real.pi)⁻¹ * g (σ s), by fun_prop⟩ (h0.trans h1.symm)
      fun s => by
      refine (congrArg Subtype.val (hg (σ s))).symm.trans ((Circle.coe_exp _).trans ?_)
      congr 2
      simp
      field_simp
    rw [cycleClass_ofSimplex_one ℤ σ (h1.trans h0.symm)] at h2
    have h3 : simplexLoop σ (h1.trans h0.symm) = γ.cast h0 h0 := by
      ext t
      exact congrArg γ (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)
    have h4 {y : X} (hy : y = x) : Hurewicz.loopClass (coeffEquiv.{0} ℤ) y (Additive.ofMul
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.cast hy hy)))) =
        Canon.abelianizedHomologyEquiv x (Canon.abelianizedClass
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))) := by
      subst hy
      exact (Hurewicz.hurewiczAddEquiv_apply _ _ _).symm
    rw [h3, h4] at h2
    simp [h0, h1] at h2
    exact h2
  ext a
  obtain ⟨b, rfl⟩ := (Canon.hurewiczHom_bijective x).2 a
  obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective b.toMul
  obtain rfl : Canon.abelianizedClass p = b := congrArg Additive.ofMul hp
  induction p using Quotient.inductionOn with
  | h γ => simpa [α] using hα γ

/-- A compact connected orientable irreducible 3-manifold with boundary on which every map to the
circle has an argument is a ball. -/
theorem nonempty_homeomorph_closedBall_of_hasArguments {P : Type} [TopologicalSpace P]
    [CompactSpace P] [ConnectedSpace P] (hor : Canon.IsOrientableManifold 3 P)
    (hirr : IsIrreducible P) (hbd : (boundary 3 P).Nonempty) (h : HasArguments P) :
    Nonempty (P ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have hP : IsTopologicalManifold 3 P := .ofOther hor.1
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := Export.exists_halfSpaceModel_of_isTopologicalManifold hP
  have hX := hor.of_homeomorph e
  have := hX.1.t2Space
  have := e.compactSpace
  have : ConnectedSpace X := e.surjective.connectedSpace e.continuous
  have : LocallyPathConnectedSpace X := hX.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hargs : HasArguments X := fun u => by
    obtain ⟨g, hg⟩ := h (u.comp (e : C(P, X)))
    exact ⟨g.comp (e.symm : C(X, P)), fun x => by simpa using hg (e.symm x)⟩
  have := hargs.subsingleton_firstCohomology (𝓡∂ 3)
  have hbX : (Canon.manifoldBoundary 3 X).Nonempty := by
    rw [← Canon.image_manifoldBoundary e, image_nonempty, ← hP.boundary_eq_other]
    exact hbd
  have hirrX : IsIrreducible X := hirr.of_isOpenEmbedding_of_isClosed_range e.symm.isOpenEmbedding
    e.symm.isClosedEmbedding.isClosed_range
  by_contra hball
  exact not_nontrivial _ (Canon.nontrivial_firstCohomology_of_boundary hX hbX
    ((hirrX.toOther (.ofOther hX.1)).isEmpty_boundaryComponent_homeomorph_sphere
      ⟨fun f => hball ⟨e.trans f⟩⟩))

end Manifold3
