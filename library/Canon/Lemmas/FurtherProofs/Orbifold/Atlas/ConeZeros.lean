/-
Diffeomorphisms which carry the points of one submanifold to those of another one.
-/
import Canon.Lemmas.Manifold.EquationSystem.TwoSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeComap

/-!
# Diffeomorphisms and the cone angle `π`

The manifolds `M` and `M'` have the cone angle `π` along submanifolds.  An open embedding of `M`
into `M'` which carries one submanifold to the other need not respect the local equations.  After an
isotopy which keeps the points of the submanifold it does.

## Main result

* `FurtherProofs.Orbifold.ConeManifold.exists_isLocalDiffeomorphAt`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold

namespace FurtherProofs.Orbifold

/-- The submanifold is closed. -/
theorem ConeStructure.isClosed_zeros {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M]
    [ChartedSpace K M] (C : ConeStructure J M) : IsClosed C.zeros :=
  isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => by
    obtain ⟨k, hk⟩ := C.exists_mem_source x
    have h := C.isEquationSystem.eq_zero_iff hk
    filter_upwards [(C.isEquationSystem.isOpen k).mem_nhds hk,
      (C.eventually_contMDiffAt hk).self_of_nhds.continuousAt.eventually_ne (mt h.1 hx)] with
      y hy hy0 using mt (C.isEquationSystem.eq_zero_iff hy).2 hy0)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F' : Type} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {K' : Type*}
  [TopologicalSpace K'] {J' : ModelWithCorners ℝ F' K'} [J'.Boundaryless] {M' : Type}
  [TopologicalSpace M'] [ChartedSpace K' M'] [IsManifold J' ∞ M'] [T2Space M']
  [SigmaCompactSpace M'] {C : ConeStructure J M} {C' : ConeStructure J' M'} {φ : M → M'}

/-- **Open embeddings which carry one submanifold to another** are isotopic to diffeomorphisms of
orbifolds.  They are not changed off the open set `W`, which contains the points where the equations
do not agree. -/
theorem ConeManifold.exists_isLocalDiffeomorphAt [Nonempty M] (hφ : IsLocalDiffeomorph J J' ∞ φ)
    (hi : Injective φ) (h0 : ∀ x, x ∈ C.zeros ↔ φ x ∈ C'.zeros) {W : Set M} (hW : IsOpen W)
    {A : Set M} (hA : IsOpen A) (hAc : IsCompact Aᶜ) (hAW : Aᶜ ⊆ W)
    (hc : ∀ x ∈ A, ∀ k l, x ∈ C.source k → φ x ∈ C'.source l →
      IsConformalAt J (C'.equation l ∘ φ) (C.equation k) x) :
    ∃ j : OpenPartialHomeomorph (ConeManifold C) (ConeManifold C'), j.source = univ ∧
      (∀ x, OrbifoldSpace.IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F') j x) ∧
        (∀ x ∉ W, ∀ᶠ y in 𝓝 x, j y = φ y) ∧ ∀ V, W ⊆ V → j '' V = φ '' V := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) J
  obtain ⟨L, hL, hAL, hLW⟩ := exists_compact_between hAc hW hAW
  have h1 : C.zeros = φ ⁻¹' C'.zeros := ext h0
  obtain ⟨ψ, hψ, hψL, h2⟩ := C.isEquationSystem.exists_isotopy_of_isOpen
    (h1 ▸ C'.isEquationSystem.comp_isLocalDiffeomorph hφ) C.isClosed_zeros
    (fun x _ => mem_iUnion.2 (C.exists_mem_source x))
    (fun x _ => mem_iUnion.2 (C'.exists_mem_source (φ x))) hA hL
    (fun x hx => by_contra fun hxA => hx.2 (hAL hxA)) fun k l x hx hk hl => hc x hx k l hk hl
  have h3 : Topology.IsOpenEmbedding (φ ∘ ψ 1) := .of_continuous_injective_isOpenMap
    (hφ.contMDiff.continuous.comp (ψ 1).contMDiff.continuous) (hi.comp (ψ 1).injective)
    (hφ.isOpenMap.comp (ψ 1).toHomeomorph.isOpenMap)
  let f : ConeManifold C → ConeManifold C' := φ ∘ ψ 1
  have hf : Topology.IsOpenEmbedding f := h3
  have : Nonempty (ConeManifold C) := ‹Nonempty M›
  refine ⟨hf.toOpenPartialHomeomorph f, rfl, fun x => ?_, fun x hx => ?_, fun V hV => ?_⟩
  · obtain ⟨k, hk⟩ := C.exists_mem_source x
    obtain ⟨l, hl⟩ := C'.exists_mem_source (φ (ψ 1 x))
    exact isLocalDiffeomorphAt (M := M) (M' := M') (x := x) (IsLocalDiffeomorphAt.comp J' M'
      ((ψ 1).isLocalDiffeomorph x) (hφ _)) hk hl (h2 k l x hk hl)
  · filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hx (hLW h)] with y hy
      using congrArg φ (hψL 1 y (.inl hy))
  · have h4 {y : M} (hy : y ∉ V) : ψ 1 y = y := hψL 1 y (.inl fun h => hy (hV (hLW h)))
    refine (image_comp φ (ψ 1) V).trans (congrArg (φ '' ·) (Subset.antisymm ?_ fun y hy => ?_))
    · rintro _ ⟨y, hy, rfl⟩
      by_contra h5
      have h6 : ψ 1 y = y := (ψ 1).injective (h4 h5)
      exact h5 (h6.symm ▸ hy)
    · obtain ⟨z, rfl⟩ := (ψ 1).surjective y
      exact ⟨z, by_contra fun hz => hz (h4 hz ▸ hy), rfl⟩

end FurtherProofs.Orbifold
