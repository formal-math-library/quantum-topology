/-
The parity of weight, components and first Betti number of a closed cobordism cut along a surface.
-/
import Canon.DGGPR.CobordismOperations
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.FurtherProofs.LaszloTransport.GluingBetti

/-!
# A parity of closed cobordisms

The sum of the weight, the number of components and the first Betti number of a closed decorated
cobordism is, modulo two, a sum of numbers of the two halves when the cobordism is cut along a
connected surface.

## Main definitions and results

* `LaszloTransport.closedParity`: the sum.
* `LaszloTransport.fillingParity`, `LaszloTransport.cofillingParity`: the numbers of the halves.
* `LaszloTransport.even_closedParity_add`: the sum of a glued cobordism.
-/

open AlgebraicTopology BordismB CategoryTheory DGGPR Module
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace LaszloTransport

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C}

/-- The weight, the number of components and the first Betti number of a closed cobordism. -/
def closedParity (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty) : ℤ :=
  X.weight + finrank ℝ (LocallyConstant X.toBordismB.carrier ℝ) +
    finrank ℝ (singularCohomologyB ℝ X.toBordismB.carrier ℝ 1)

/-- The number of a filling of a surface. -/
def fillingParity (M : DecoratedCobordism DecoratedSurface.empty S) : ℤ :=
  M.weight + finrank ℝ (LocallyConstant M.toBordismB.carrier ℝ) +
    finrank ℝ (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.outEnd)) +
    finrank ℝ ↥(LinearMap.range (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.outEnd) ⊓ S.lagrangian)

/-- The number of a cobordism from a surface to the empty one. -/
def cofillingParity (M : DecoratedCobordism S DecoratedSurface.empty) : ℤ :=
  M.weight + finrank ℝ (LocallyConstant M.toBordismB.carrier ℝ) +
    finrank ℝ (LinearMap.ker (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.inEnd)) +
    finrank ℝ ↥(S.lagrangian ⊓ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.inEnd))

/-- **The parity of a glued cobordism.** -/
theorem even_closedParity_add [PreconnectedSpace S.surface.carrier]
    {M : DecoratedCobordism DecoratedSurface.empty S}
    {N : DecoratedCobordism S DecoratedSurface.empty}
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (h : M.IsGluing N X) :
    Even (closedParity X + (fillingParity M + cofillingParity N) +
      (finrank ℝ S.lagrangian + finrank ℝ (LocallyConstant S.surface.carrier ℝ))) := by
  obtain ⟨j₁, j₂, hg, -, -, -, β, hβ, hw⟩ := h
  have : Subsingleton (singularCohomologyB ℝ
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) :=
    singularCohomologyB.subsingleton_of_isEmpty _ _ _
  obtain ⟨β₀, hβ₀, hL₀⟩ := (DecoratedSurface.empty : DecoratedSurface C).isLagrangian
  have hcomap : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] singularCohomologyB ℝ
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1),
      (DecoratedSurface.empty : DecoratedSurface C).lagrangian.comap f = ⊤ := fun f =>
    eq_top_iff.2 fun x _ => by
      rw [Submodule.mem_comap, Subsingleton.elim (f x) 0]
      exact Submodule.zero_mem _
  have hpush :
      M.toBordismB.pushLagrangian (DecoratedSurface.empty : DecoratedSurface C).lagrangian =
        LinearMap.range (singularCohomologyB.map ℝ ℝ 1 M.toBordismB.outEnd) := by
    rw [BordismB.pushLagrangian, LinearMap.range_eq_map, hcomap]
  have hpull :
      N.toBordismB.pullLagrangian (DecoratedSurface.empty : DecoratedSurface C).lagrangian =
        LinearMap.range (singularCohomologyB.map ℝ ℝ 1 N.toBordismB.inEnd) := by
    rw [BordismB.pullLagrangian, LinearMap.range_eq_map, hcomap]
  have hA := hpush ▸ M.toBordismB.isLagrangianB_pushLagrangian hβ₀ hβ hL₀
  have hC := hpull ▸ N.toBordismB.isLagrangianB_pullLagrangian hβ hβ₀ hL₀
  rw [hpush, hpull] at hw
  have : FiniteDimensional ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have h1 := even_maslovIndexB_add hβ.isAlt hA (S.isLagrangian.of_isCupPairing hβ) hC
  have h2 := finrank_one_gluing hg
  have h3 := finrank_locallyConstant_gluing hg
  rw [closedParity, fillingParity, cofillingParity, hw]
  rw [Int.even_iff] at h1 ⊢
  omega

/-- **The parity of a disjoint union** of closed cobordisms. -/
theorem even_closedParity_add_of_isGluing
    {P Q Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty} (h : P.IsGluing Q Y) :
    Even (closedParity Y + (closedParity P + closedParity Q)) := by
  have : Subsingleton (singularCohomologyB ℝ
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1) :=
    singularCohomologyB.subsingleton_of_isEmpty _ _ _
  have : Subsingleton (LocallyConstant
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ) :=
    ⟨fun f g => LocallyConstant.ext isEmptyElim⟩
  have h1 := even_closedParity_add h
  have hker : ∀ {V : Type} [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] singularCohomologyB ℝ
      (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ℝ 1),
      finrank ℝ (LinearMap.ker f) = finrank ℝ V := fun f => by
    rw [LinearMap.ker_eq_top.2 (Subsingleton.elim f 0), finrank_top]
  rw [fillingParity, cofillingParity, hker, hker] at h1
  simpa [closedParity, finrank_zero_of_subsingleton] using h1

/-- Diffeomorphic closed cobordisms have the same parity. -/
theorem closedParity_eq_of_isDiffeomorphic
    {X Y : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (h : X.IsDiffeomorphic Y) : closedParity X = closedParity Y := by
  obtain ⟨ψ, -, -, hw⟩ := h
  rw [closedParity, closedParity, hw,
    (LocallyConstant.congrLeftₗ ℝ ψ.toHomeomorph : LocallyConstant X.toBordismB.carrier ℝ ≃ₗ[ℝ] _)
      |>.finrank_eq,
    (singularCohomologyB.equivOfHomotopyEquiv ℝ ℝ 1 ψ.toHomeomorph.toHomotopyEquiv).finrank_eq]

end LaszloTransport

end
