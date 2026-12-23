/-
A surface cut along circles as a quotient, with its Lagrangian subspace in homology.
-/
import Canon.Lemmas.Checks.BordismB.HomologyLagrangian
import Canon.Lemmas.FurtherTheory.FRSGluing.CutMarks
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherNotions.SurfaceGluing.Conversion

/-!
# Surfaces cut along circles as quotients

A surface cut along circles is the quotient of its pieces, the old surface without the circles and
the hemispheres, and the cobordism back to the old surface is the quotient of a cylinder.  In the
first homology the Lagrangian subspace of the cut surface consists of the classes which are
homologous in the cobordism to a class of the Lagrangian subspace of the old surface.

## Main results

* `FurtherNotions.SurfaceGluing.CutAlongCircles.isQuotientMap_cutPieces`: the two quotients.
* `FurtherNotions.SurfaceGluing.CutAlongCircles.exists_homologous_iff`: the Lagrangian subspace.
-/

open AlgebraicTopology BordismB CategoryTheory Checks DGGPR Filter Set Topology
open DefectTQFT.RoundSphere (S2)
open FurtherTheory.FRSGluing

noncomputable section

universe v u

namespace FurtherNotions.SurfaceGluing.CutAlongCircles

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E Γ : DecoratedSurface C} {ι : Type} {f : ι → S2 → E.surface.carrier} {ε : ℝ} {U : ι → C}

/-- **The surface cut along circles is the quotient of its pieces**, of the old surface without the
circles and of the hemispheres continued over the annuli, and the cobordism back to the old surface
is a quotient of the cylinder. -/
theorem isQuotientMap_cutPieces (K : CutAlongCircles E f ε U Γ) :
    IsQuotientMap (Sum.elim (fun x : ↥(equators f)ᶜ => K.rest x)
      fun p : Σ a : ι × Bool, ↥(polarCap ε a.2) => K.cap p.1.1 p.1.2 p.2) ∧
    IsQuotientMap K.proj := by
  have hr : ∀ x : ↥(equators f)ᶜ, map (fun x : ↥(equators f)ᶜ => K.rest x) (𝓝 x) = 𝓝 (K.rest x) :=
    fun x => by
      have h := ((equivSurfaceCut K).toPieces.isLocalDiffeomorphAt_rest x.2).map_nhds_eq'
      rw [← map_nhds_subtype_coe_eq_nhds x.2
        ((equivSurfaceCut K).toPieces.isClosed_equators.isOpen_compl.mem_nhds x.2), map_map] at h
      exact h
  have hc : ∀ (a : ι × Bool) (u : ↥(polarCap ε a.2)),
      map (fun u : ↥(polarCap ε a.2) => K.cap a.1 a.2 u) (𝓝 u) = 𝓝 (K.cap a.1 a.2 u) :=
    fun a u => by
      have h := ((equivSurfaceCut K).toPieces.isLocalDiffeomorphAt_cap (i := a.1) u.2).map_nhds_eq'
      rw [← map_nhds_subtype_coe_eq_nhds u.2 ((CutPieces.isOpen_polarCap ε a.2).mem_nhds u.2),
        map_map] at h
      exact h
  constructor
  · refine IsOpenMap.isQuotientMap ?_ ?_ fun y => ?_
    · exact (isOpenMap_iff_nhds_le.2 fun x => (hr x).ge).sumElim
        (isOpenMap_sigma.2 fun a => isOpenMap_iff_nhds_le.2 fun u => (hc a u).ge)
    · exact (continuous_iff_continuousAt.2 fun x => (hr x).le).sumElim
        (continuous_sigma fun a => continuous_iff_continuousAt.2 fun u => (hc a u).le)
    · obtain ⟨x, hx, rfl⟩ | ⟨i, b, u, hu, rfl⟩ := K.cover y
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨.inr ⟨(i, b), u, hu⟩, rfl⟩
  · exact K.proj_continuous.isClosedMap.isQuotientMap K.proj_continuous K.proj_surjective

/-- **The Lagrangian subspace of the surface cut along circles, in homology.**  Let `D` and `D'` be
Poincaré duality on the two surfaces, so that the value of `a` on `D b` is that of `a ∪ b` on the
fundamental class.  A class `x` of the first homology of the cut surface lies in its Lagrangian
subspace if and only if it is homologous in the cobordism to a class `x'` of the Lagrangian subspace
of the old surface. -/
theorem exists_homologous_iff (K : CutAlongCircles E f ε U Γ)
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ Γ.surface.carrier ℝ 1)}
    (hβ : @ClosedOrientedManifold.IsCupPairing 1 1 Γ.surface ℝ _ β)
    {β' : LinearMap.BilinForm ℝ (singularCohomologyB ℝ E.surface.carrier ℝ 1)}
    (hβ' : @ClosedOrientedManifold.IsCupPairing 1 1 E.surface ℝ _ β')
    {D : singularCohomologyB ℝ Γ.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne Γ.surface.carrier}
    (hD : ∀ a b, singularCohomologyB.kronecker ℝ Γ.surface.carrier ℝ 1 a (D b) = β a b)
    {D' : singularCohomologyB ℝ E.surface.carrier ℝ 1 ≃ₗ[ℝ] HomologyOne E.surface.carrier}
    (hD' : ∀ a b, singularCohomologyB.kronecker ℝ E.surface.carrier ℝ 1 a (D' b) = β' a b)
    (x : HomologyOne Γ.surface.carrier) :
    (∃ x' ∈ E.lagrangian.map D'.toLinearMap, HomologyOne.map K.cobordism.toBordismB.inEnd x =
      HomologyOne.map K.cobordism.toBordismB.outEnd x') ↔ x ∈ Γ.lagrangian.map D.toLinearMap := by
  rw [K.lagrangian, map_pullLagrangian _ ⟨β, hβ, hD⟩ ⟨β', hβ', hD'⟩, Submodule.mem_comap,
    Submodule.mem_map]
  exact exists_congr fun x' => and_congr_right fun _ => eq_comm

end FurtherNotions.SurfaceGluing.CutAlongCircles

end
