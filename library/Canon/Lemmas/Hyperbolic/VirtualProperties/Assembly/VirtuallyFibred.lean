/-
Virtual fibring: the assembly.
-/
import Canon.Lemmas.Hyperbolic.IrreducibleQuotient
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.SmoothAtlas
import Canon.Lemmas.Hyperbolic.VirtualProperties.Covers.Smooth
import Canon.Lemmas.Hyperbolic.VirtualProperties.PingPong.FreeSubgroup
import Canon.Lemmas.TopManifold.Boundary
import Canon.GroupTheory.RightAngledArtinGroup
import Canon.Manifold.Orientation
import Canon.Manifold3.FibredOverCircle
import Canon.Manifold3.Irreducible
import Canon.Manifold3.ToroidalBoundary
import Canon.Topology.SpecialCubeComplex
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Virtual fibring from virtual specialness

A closed hyperbolic 3-manifold whose group virtually is that of a compact special cube complex
has an orientable smooth finite cover whose group embeds in a right-angled Artin group.  This
cover is irreducible, has empty boundary and infinite group, so the fibring criterion applies to
it, and a fibred finite cover of it covers the manifold with finitely many sheets.

## Main results

* `CubeComplex.compactSpace_of_finite_cells`
* `Hyperbolic.exists_finite_covering_isFibredOverCircle_of_isSpecial`
-/

open scoped Manifold ContDiff
open Set Topology

/-- A cube complex with finitely many cubes is compact. -/
theorem CubeComplex.compactSpace_of_finite_cells {X : Type*} [TopologicalSpace X]
    (K : CubeComplex X) [Finite (Σ n, K.cell n)] : CompactSpace X := by
  refine ⟨?_⟩
  convert isCompact_iUnion fun q : Σ n, K.cell n => isCompact_range (K.map q.2).continuous
  refine (eq_univ_of_forall fun x => ?_).symm
  obtain ⟨⟨n, e, y⟩, ⟨-, hy⟩, -⟩ := K.existsUnique_interior x
  exact mem_iUnion.2 ⟨⟨n, e⟩, y, hy⟩

namespace Hyperbolic

/-- The fundamental group of a closed hyperbolic 3-manifold is infinite. -/
theorem CompleteStructure.infinite_fundamentalGroup {M : Type*} [TopologicalSpace M]
    [CompactSpace M] (S : CompleteStructure M) (x : M) : Infinite (FundamentalGroup M x) := by
  obtain ⟨e⟩ := S.nonempty_mulEquiv_fundamentalGroup x
  obtain ⟨H, ⟨i⟩, -⟩ := S.exists_free_quasiconvex_subgroup e
  exact .of_injective _ (Subtype.val_injective.comp i.injective)

/-- A space with empty boundary as a 3-manifold is not a solid torus. -/
theorem not_homeomorph_solidTorus_of_boundary_eq_empty {M : Type*} [TopologicalSpace M]
    (h : TopManifold.boundary 3 M = ∅) :
    ¬ Nonempty (M ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) := by
  rintro ⟨f⟩
  have hb := TopManifold.preimage_boundary (n := 3) (f.trans (Homeomorph.prodComm _ _))
  rw [h, TopManifold.boundary_solidTorus] at hb
  have hmem : f.symm (1, ⟨1, by simp⟩) ∈
      (f.trans (Homeomorph.prodComm _ _)) ⁻¹' {p | ‖(p.1 : ℂ)‖ = 1} := by
    simp
  rw [hb] at hmem
  exact hmem.elim

/-- Virtual fibring of a closed hyperbolic 3-manifold, given that its group virtually is that of
a compact special cube complex, that such groups embed in right-angled Artin groups, and the
fibring criterion. -/
theorem exists_finite_covering_isFibredOverCircle_of_isSpecial {M : Type} [TopologicalSpace M]
    [CompactSpace M] [ConnectedSpace M] (hM : Nonempty (CompleteStructure M))
    (hspecial : ∀ m : M, ∃ (X : Type) (_ : TopologicalSpace X) (K : CubeComplex X) (x : X),
      ConnectedSpace X ∧ Finite (Σ n, K.cell n) ∧ K.IsSpecial ∧
        ∃ H : Subgroup (FundamentalGroup M m),
          H.FiniteIndex ∧ Nonempty (H ≃* FundamentalGroup X x))
    (hembed : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
      {K : CubeComplex X}, K.IsSpecial → ∀ x : X,
      ∃ (n : ℕ) (Γ : SimpleGraph (Fin n))
        (f : FundamentalGroup X x →* Γ.RightAngledArtinGroup), Function.Injective f)
    (hcriterion : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
      [CompactSpace N] [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
      [IsManifold (𝓡∂ 3) ∞ N], Manifold.Orientation (𝓡∂ 3) N → Manifold3.IsIrreducible N →
      ¬ Nonempty (N ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) →
      Manifold3.HasToroidalBoundary N → ∀ x₀ : N, Infinite (FundamentalGroup N x₀) →
      (∃ H : Subgroup (FundamentalGroup N x₀), H.FiniteIndex ∧
        ∃ (n : ℕ) (Γ : SimpleGraph (Fin n)) (f : H →* Γ.RightAngledArtinGroup),
          Function.Injective f) →
      ∃ (N' : Type) (_ : TopologicalSpace N') (_ : ChartedSpace (EuclideanHalfSpace 3) N')
        (_ : IsManifold (𝓡∂ 3) ∞ N') (p : C(N', N)),
        ConnectedSpace N' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
          (∀ x, (p ⁻¹' {x}).Finite) ∧ IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ p ∧
          Manifold3.IsFibredOverCircle N') :
    ∃ (M' : Type) (_ : TopologicalSpace M') (p : M' → M),
      ConnectedSpace M' ∧ IsCoveringMap p ∧ Function.Surjective p ∧
        (∀ x, (p ⁻¹' {x}).Finite) ∧ Manifold3.IsFibredOverCircle M' := by
  obtain ⟨S⟩ := hM
  let _ : ChartedSpace (EuclideanHalfSpace 3) M :=
    inferInstanceAs (ChartedSpace (EuclideanHalfSpace 3) S.Boundaryless)
  have : IsManifold (𝓡∂ 3) ∞ M := S.isManifold_boundaryless
  obtain ⟨m⟩ : Nonempty M := inferInstance
  obtain ⟨X, _, K, x, hXc, hXfin, hK, H, hH, ⟨eX⟩⟩ := hspecial m
  have := K.compactSpace_of_finite_cells
  obtain ⟨n, Γ, f, hf⟩ := hembed hK x
  obtain ⟨M₁, _, _, _, p₁, S₁, x₁, L, hconn, hcomp, -, hp₁, hs₁, hf₁, -, ⟨o⟩, hLH, -, ⟨eL⟩⟩ :=
    S.exists_orientable_covering m H
  obtain ⟨hT2, hSC⟩ := S₁.t2Space_and_secondCountableTopology
  have hM₂ := S.t2Space_and_secondCountableTopology.1
  have hbd : TopManifold.boundary 3 M₁ = ∅ :=
    S₁.manifoldStructure.isClosedManifold.boundary_eq_empty
  have : IsEmpty ↥(TopManifold.boundary 3 M₁) := ⟨fun y => (hbd ▸ y.2 : (y : M₁) ∈ (∅ : Set M₁))⟩
  obtain ⟨M₂, _, _, _, p₂, hconn₂, hp₂, hs₂, hf₂, -, hfib⟩ := hcriterion o S₁.isIrreducible
    (not_homeomorph_solidTorus_of_boundary_eq_empty hbd) ⟨0, ⟨Homeomorph.empty⟩⟩ x₁
    (S₁.infinite_fundamentalGroup x₁)
    ⟨⊤, inferInstance, n, Γ,
      f.comp (eX.toMonoidHom.comp ((Subgroup.inclusion hLH).comp
        (eL.symm.toMonoidHom.comp (⊤ : Subgroup (FundamentalGroup M₁ x₁)).subtype))),
      hf.comp (eX.injective.comp ((Subgroup.inclusion_injective hLH).comp
        (eL.symm.injective.comp Subtype.val_injective)))⟩
  obtain ⟨S₂, hle₂, -, hind₂⟩ := S₁.exists_completeStructure_of_isCoveringMap hp₂
  have := S₁.compactSpace_restrict hle₂ (hind₂ hf₂)
  have : CompactSpace M₂ := S₂.homeomorph.symm.compactSpace
  have := S₂.t2Space_and_secondCountableTopology.1
  refine ⟨M₂, inferInstance, p₁ ∘ p₂, hconn₂,
    isLocalHomeomorph_iff_isCoveringMap.1 (hp₁.isLocalHomeomorph.comp hp₂.isLocalHomeomorph),
    hs₁.comp hs₂, fun y => ?_, hfib⟩
  rw [preimage_comp, ← biUnion_preimage_singleton]
  exact (hf₁ y).biUnion fun w _ => hf₂ w

end Hyperbolic
