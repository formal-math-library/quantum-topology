/-
Unions of diffeomorphisms of decorated surfaces: the proofs' notion and the official one.
-/
import Canon.Bordism.MarkedSurfaceUnion
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.EmptyParts

/-!
# Unions of diffeomorphisms of decorated surfaces

A decorated surface of the proofs, with a Lagrangian subgroup of its integral cohomology, is a
marked surface: its marked points carry tangent vectors.  A diffeomorphism of decorated surfaces
(`Canon.DecoratedSurface.Relabelling`) is one of marked surfaces, and the union of two of them is
the union of the morphisms of marked surfaces.

## Main definitions

* `markedSurface`: the marked surface under a decorated one.
* `markedDiffeo`: the diffeomorphism of marked surfaces under one of decorated surfaces.

## Main results

* `sum_agreement`
-/

noncomputable section

open Set AlgebraicTopology BordismB
open scoped Manifold ContDiff
open Canon.DecoratedSurface (Relabelling)

namespace Published3.Links.RelabellingSum

variable {r : ℕ} [r.AtLeastTwo]

section Marked

variable (S : Canon.DecoratedSurface r)

/-- The marked surface under a decorated surface of the proofs, for a Lagrangian subgroup. -/
@[reducible]
def markedSurface {Λ : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hΛ : (ClosedOrientedManifold.ofOther S.surface).IsCupLagrangian Λ) : MarkedSurface where
  surface := .ofOther S.surface
  points := (finite_range fun i => (S.point i).proj).toFinset
  ray p := rayOfNeZero ℝ _ (S.vector_ne_zero ((Finite.mem_toFinset _).1 p.2).choose)
  lagrangian := Λ
  isIntegralLagrangian := hΛ

variable {S}

/-- The ray at a marked point is that of its vector. -/
theorem markedSurface_ray {Λ : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    (hΛ : (ClosedOrientedManifold.ofOther S.surface).IsCupLagrangian Λ) {i : Fin S.numPoints}
    {q : TangentBundle (𝓡 2) S.surface.carrier} (hq : S.point i = q) (h0 : q.2 ≠ 0)
    (h : q.proj ∈ (markedSurface S hΛ).points) :
    (markedSurface S hΛ).ray ⟨_, h⟩ = rayOfNeZero ℝ q.2 h0 := by
  subst hq
  have key : ∀ j, j = i → (rayOfNeZero ℝ (S.point j).2 (S.vector_ne_zero j) :
      Module.Ray ℝ (EuclideanSpace ℝ (Fin 2))) = rayOfNeZero ℝ (S.point i).2 h0 := by
    rintro _ rfl
    rfl
  exact key _ (S.injective_point ((Finite.mem_toFinset _).1 h).choose_spec)

variable {T : Canon.DecoratedSurface r}

/-- The diffeomorphism of marked surfaces under a diffeomorphism of decorated surfaces. -/
def markedDiffeo {Λ : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
    {Λ' : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1)} (L : Relabelling S T)
    (hΛ : (ClosedOrientedManifold.ofOther S.surface).IsCupLagrangian Λ)
    (hΛ' : (ClosedOrientedManifold.ofOther T.surface).IsCupLagrangian Λ') :
    MarkedSurface.Morphism.MarkedDiffeo (markedSurface S hΛ) (markedSurface T hΛ') := by
  refine ⟨L.toDiffeomorph, (Manifold.Orientation.preserves_toOther_iff _ _ _).1 L.preserves, ?_, ?_⟩
  · exact (congrArg _ (Finite.coe_toFinset _)).trans
      (L.image_points.trans (Finite.coe_toFinset _).symm)
  · rintro ⟨x, hx⟩ hp
    obtain ⟨i, rfl⟩ := (Finite.mem_toFinset _).1 hx
    have hi := L.point_eq i
    refine (markedSurface_ray hΛ' hi (fun h => T.vector_ne_zero _ (hi ▸ h)) hp).trans ?_
    refine Eq.trans ?_ (congrArg (Module.Ray.map (L.toDiffeomorph.mfderivToContinuousLinearEquiv
      (by simp) _).toLinearEquiv) (markedSurface_ray hΛ rfl (S.vector_ne_zero i) hx)).symm
    rfl

end Marked

variable {S S' T T' : Canon.DecoratedSurface r}
  {Λ : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
  {Λ' : Submodule ℤ (singularCohomologyB ℤ S'.surface.carrier ℤ 1)}
  {Θ : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1)}
  {Θ' : Submodule ℤ (singularCohomologyB ℤ T'.surface.carrier ℤ 1)}

/-- The union of the morphisms of marked surfaces given by two diffeomorphisms of decorated
surfaces is the morphism given by the union of the two diffeomorphisms. -/
theorem sum_agreement (hΛ : (ClosedOrientedManifold.ofOther S.surface).IsCupLagrangian Λ)
    (hΛ' : (ClosedOrientedManifold.ofOther S'.surface).IsCupLagrangian Λ')
    (hΘ : (ClosedOrientedManifold.ofOther T.surface).IsCupLagrangian Θ)
    (hΘ' : (ClosedOrientedManifold.ofOther T'.surface).IsCupLagrangian Θ')
    (L : Relabelling S T) (L' : Relabelling S' T') (n n' : ℤ) :
    ∃ F : MarkedSurface.Morphism.MarkedDiffeo ((markedSurface S hΛ).union (markedSurface S' hΛ'))
        ((markedSurface T hΘ).union (markedSurface T' hΘ')),
      (∀ x, F.1 x = (L.sum L').toDiffeomorph x) ∧
        MarkedSurface.Morphism.sum ⟨Quot.mk _ (markedDiffeo L hΛ hΘ), n⟩
          ⟨Quot.mk _ (markedDiffeo L' hΛ' hΘ'), n'⟩ = ⟨Quot.mk _ F, n + n'⟩ :=
  ⟨(markedDiffeo L hΛ hΘ).sum (markedDiffeo L' hΛ' hΘ'), fun _ => rfl, rfl⟩

end Published3.Links.RelabellingSum
