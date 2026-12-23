/-
Lifts of the tetrahedra of an ideal triangulation with shapes.
-/
import Canon.Lemmas.FurtherNotions.UnorderedGluing.LiftSign
import Canon.FurtherNotions.ShapedTriangulation

/-!
# Lifts of ideal triangulations with shapes

The tetrahedra of an ideal triangulation with shapes of a hyperbolic manifold lift to hyperbolic
space, with four different points at infinity whose cross-ratio is the shape, and the lifts reverse
orientation.

## Main results

* `FurtherNotions.ShapedTriangulation.exists_isLifted`
-/

noncomputable section

open Hyperbolic TopManifold TuraevViro TuraevViro.GluedTetrahedra TuraevViro.IdealDeveloping
  FiniteTypeFoundations FiniteTypeFoundations.LocalDegree
open scoped Manifold OnePoint

namespace FurtherNotions

namespace UnorderedGluing

/-- The structure carried to a homeomorphic space has the holonomy read there. -/
theorem isHolonomy_transport {X Y W : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace W] {S : CompleteStructure X} {e : Y ≃ₜ X} {i : C(Y, W)}
    {x : X} {ρ : FundamentalGroup W (i (e.symm x)) →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (h : S.IsHolonomy (ρ.comp (FundamentalGroup.map (i.comp ⟨e.symm, e.symm.continuous⟩) x))) :
    (S.transport e).IsHolonomy (ρ.comp (FundamentalGroup.map i (e.symm x))) := by
  obtain ⟨q₀, hq₀, H⟩ := h
  refine ⟨q₀, congrArg e.symm hq₀, fun γ => ?_⟩
  let δ : Path x x := (γ.map e.continuous).cast (e.apply_symm_apply x).symm
    (e.apply_symm_apply x).symm
  have hδ : FundamentalGroup.map (i.comp ⟨e.symm, e.symm.continuous⟩) x
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) =
      FundamentalGroup.map i (e.symm x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :=
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
      congrArg i (e.symm_apply_apply (γ t))))
  obtain ⟨h1, h2⟩ := H δ
  rw [MonoidHom.comp_apply, hδ] at h1 h2
  refine ⟨h1, fun L hL hLγ => h2 L hL fun t => ?_⟩
  exact (e.symm_apply_eq.1 (hLγ t) :)

/-- The cross-ratio of the vertices of a developed tetrahedron, the last two exchanged. -/
theorem crossRatio_idealVertices (z : ℂ) :
    PreBloch.crossRatio (idealVertices z 0) (idealVertices z 1) (idealVertices z 3)
      (idealVertices z 2) = z := by
  show PreBloch.crossRatio ∞ ((0 : ℂ) : OnePoint ℂ) (z : OnePoint ℂ) ((1 : ℂ) : OnePoint ℂ) = z
  simp [PreBloch.crossRatio, PreBloch.det, PreBloch.coord]

end UnorderedGluing

open UnorderedGluing

namespace ShapedTriangulation

universe u v

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : CompleteStructure M} {x : M}
  {ρ : FundamentalGroup M x →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}

/-- **The lifts of the tetrahedra**, which reverse orientation. -/
theorem exists_isLifted (K : ShapedTriangulation.{u, v} o ρ) (hρ : S.IsHolonomy ρ)
    (hS : S.IsPositive o) :
    ∃ (str : K.tri.Tet → OpenTruncated → Hyperbolic.UpperHalfSpace)
      (q : K.tri.Tet → Fin 4 → OnePoint ℂ),
      IsLifted K.isOrientedIdeal.1 (S.transport K.homeo) str q ∧
      (∀ t, Function.Injective (q t)) ∧
      (∀ t, K.shape t = PreBloch.crossRatio (q t 0) (q t 1) (q t 3) (q t 2)) ∧
      ∀ t, ∀ u ∈ openSimplex, Carries stdClass (-stdClass) (liftCoord (str t)) u := by
  obtain ⟨σ, hz, hσ⟩ := K.holonomy
  rw [← hσ] at hρ
  obtain ⟨str, g, hL⟩ := FurtherNotions.UnorderedGluing.exists_isLifted (hI := K.isOrientedIdeal.1)
    (S := S.transport K.homeo) (z := K.shape) (x₀ := K.homeo.symm x) (ρ := σ)
    (isHolonomy_transport (i := inclusion K.tri) hρ) hz
  refine ⟨str, _, hL, fun t => (moebiusAtInfinity_injective (g t)).comp
    (idealVertices_injective (hz.1 t).1 (hz.1 t).2), fun t => ?_, fun t u hu =>
      carries_liftCoord hS (hL.continuous t) (fun x => K.homeo.symm_apply_eq.1 (hL.proj t x))
        (K.oriented t) hu⟩
  rw [crossRatio_moebiusAtInfinity, crossRatio_idealVertices]

end ShapedTriangulation

end FurtherNotions

end
