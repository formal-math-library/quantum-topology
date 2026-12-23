/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.Lemmas.Hyperbolic.HyperbolicSpace
import Canon.Lemmas.Hyperbolic.ManifoldStructure
import Canon.Lemmas.Geometry.GX.Atlas
import Canon.Lemmas.Geometry.GX.Continuation
import Canon.Lemmas.Geometry.GX.Developing
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Hyperbolic space as a hyperbolic manifold, and maps which are locally isometries

This file has the facts about hyperbolic space and its isometries which the tests of the
Teichmüller space of marked hyperbolic surfaces use.

## Main definitions

* `Hyperbolic.Space.manifoldStructure d`: the hyperbolic structure of hyperbolic space, for
  which the isometries are charts.
* `Hyperbolic.HalfSpaceModel.raise`: the map `x ↦ x + eₙ` of the upper half-space, which raises
  the heights by `1`.

## Main results

* `Hyperbolic.Space.exists_isometry_of_forall_eventually_eq`: a map of hyperbolic space to
  itself which agrees near each point with an isometry is an isometry.
* `Hyperbolic.ManifoldStructure.exists_isLocalHomeomorph`: a simply connected hyperbolic manifold
  has a local homeomorphism to hyperbolic space.
* `Hyperbolic.ManifoldStructure.not_compactSpace_of_simplyConnectedSpace`: a simply connected
  hyperbolic manifold of positive dimension is not compact.
* `ContinuousMap.homotopic_of_contractibleSpace`: two maps to a contractible space are
  homotopic.
* `ContinuousMap.Homotopic.pathConnectedSpace`: a space dominated by a path connected space is
  path connected.
* `IsLocalHomeomorph.sumElim`: a map of a disjoint union which is a local homeomorphism on each
  of the two spaces is a local homeomorphism.
-/

open Set Filter Topology

/-- Two continuous maps to a contractible space are homotopic. -/
theorem ContinuousMap.homotopic_of_contractibleSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [ContractibleSpace Y] (f f' : C(X, Y)) : f.Homotopic f' := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have h1 : f.Homotopic (ContinuousMap.const X y) := by
    simpa using hy.comp (ContinuousMap.Homotopic.refl f)
  have h2 : f'.Homotopic (ContinuousMap.const X y) := by
    simpa using hy.comp (ContinuousMap.Homotopic.refl f')
  exact h1.trans h2.symm

/-- A space `Y` is path connected when a path connected space `X` has maps `f : X → Y` and
`g : Y → X` with `f ∘ g` homotopic to the identity of `Y`. -/
theorem ContinuousMap.Homotopic.pathConnectedSpace {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace X] {f : C(X, Y)} {g : C(Y, X)}
    (h : (f.comp g).Homotopic (ContinuousMap.id Y)) : PathConnectedSpace Y := by
  obtain ⟨H⟩ := h
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  have key : ∀ y : Y, Joined (f (g y)) y := fun y => ⟨H.evalAt y⟩
  refine ⟨⟨f x₀⟩, fun y y' => ?_⟩
  exact ((key y).symm.trans
    ⟨(PathConnectedSpace.somePath (g y) (g y')).map f.continuous⟩).trans (key y')

/-- The map of a disjoint union which is a local homeomorphism on each of the two spaces is a
local homeomorphism. -/
theorem IsLocalHomeomorph.sumElim {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f : X → Z} {g : Y → Z} (hf : IsLocalHomeomorph f)
    (hg : IsLocalHomeomorph g) : IsLocalHomeomorph (Sum.elim f g) := by
  refine IsLocalHomeomorph.mk _ ?_
  rintro (x | y)
  · obtain ⟨e, hx, rfl⟩ := hf x
    have : Nonempty X := ⟨x⟩
    refine ⟨(IsOpenEmbedding.inl.toOpenPartialHomeomorph (Sum.inl : X → X ⊕ Y)).symm.trans e,
      ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨by simp, ?_⟩
      rw [mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact hx
    · intro p hp
      rw [OpenPartialHomeomorph.trans_source] at hp
      obtain ⟨x', rfl⟩ : p ∈ range (Sum.inl : X → X ⊕ Y) := by simpa using hp.1
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      rfl
  · obtain ⟨e, hy, rfl⟩ := hg y
    have : Nonempty Y := ⟨y⟩
    refine ⟨(IsOpenEmbedding.inr.toOpenPartialHomeomorph (Sum.inr : Y → X ⊕ Y)).symm.trans e,
      ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨by simp, ?_⟩
      rw [mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact hy
    · intro p hp
      rw [OpenPartialHomeomorph.trans_source] at hp
      obtain ⟨y', rfl⟩ : p ∈ range (Sum.inr : Y → X ⊕ Y) := by simpa using hp.1
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
        IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      rfl

noncomputable section

namespace Hyperbolic

namespace Space

variable {d : ℕ}

/-- The hyperbolic structure of hyperbolic space: its charts are the charts which are, near each
point of their domain, an isometry of hyperbolic space. -/
def manifoldStructure (d : ℕ) : ManifoldStructure d (Space d) :=
  .ofStructure (GX.Structure.ofLocalHomeomorph _ (Homeomorph.refl (Space d)).isLocalHomeomorph)

/-- The charts of the hyperbolic structure of hyperbolic space are the charts which are, near
each point of their domain, an isometry. -/
theorem mem_atlas_manifoldStructure_iff {φ : OpenPartialHomeomorph (Space d) (Space d)} :
    φ ∈ (manifoldStructure d).atlas ↔
      ∀ x ∈ φ.source, ∃ g : Space d ≃ᵢ Space d, ∀ᶠ y in 𝓝 x, φ y = g y :=
  GX.Structure.mem_atlas_ofLocalHomeomorph_iff (Homeomorph.refl (Space d)).isLocalHomeomorph

/-- An isometry of hyperbolic space is a chart of its hyperbolic structure. -/
theorem isometry_mem_atlas_manifoldStructure (g : Space d ≃ᵢ Space d) :
    g.toHomeomorph.toOpenPartialHomeomorph ∈ (manifoldStructure d).atlas :=
  mem_atlas_manifoldStructure_iff.2 fun _ _ => ⟨g, Eventually.of_forall fun _ => rfl⟩

/-- The identity is a chart of the hyperbolic structure of hyperbolic space. -/
theorem refl_mem_atlas_manifoldStructure :
    OpenPartialHomeomorph.refl (Space d) ∈ (manifoldStructure d).atlas :=
  mem_atlas_manifoldStructure_iff.2 fun _ _ =>
    ⟨IsometryEquiv.refl _, Eventually.of_forall fun _ => rfl⟩

/-- **A map which is locally an isometry is an isometry.**  A map of hyperbolic space to itself
which agrees near each point with an isometry of hyperbolic space agrees everywhere with one
isometry. -/
theorem exists_isometry_of_forall_eventually_eq {F : Space d → Space d}
    (hF : ∀ x, ∃ g : Space d ≃ᵢ Space d, ∀ᶠ y in 𝓝 x, F y = g y) :
    ∃ g : Space d ≃ᵢ Space d, ∀ x, F x = g x := by
  obtain ⟨x₀⟩ : Nonempty (Space d) := inferInstance
  obtain ⟨g₀, h₀⟩ := hF x₀
  have hopen : IsOpen {x | ∀ᶠ y in 𝓝 x, F y = g₀ y} := isOpen_setOfPred_eventually_nhds
  have hclosed : IsClosed {x | ∀ᶠ y in 𝓝 x, F y = g₀ y} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨g, hg⟩ := hF x
    obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hg
    obtain ⟨z, hzW, hz⟩ := mem_closure_iff.1 hx W hWo hxW
    obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 hz
    have hgg : g = g₀ := eq_of_eqOn_of_isOpen g g₀ (hWo.inter hVo) ⟨z, hzW, hzV⟩
      fun y hy => (hW y hy.1).symm.trans (hV y hy.2)
    rw [← hgg]
    exact hg
  have huniv : {x | ∀ᶠ y in 𝓝 x, F y = g₀ y} = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x₀, h₀⟩
  refine ⟨g₀, fun x => ?_⟩
  have hx : x ∈ {x | ∀ᶠ y in 𝓝 x, F y = g₀ y} := huniv ▸ mem_univ x
  exact hx.self_of_nhds

end Space

namespace HalfSpaceModel

variable {n : ℕ}

/-- The upper half-space is locally path connected. -/
instance instLocallyPathConnectedSpace : LocallyPathConnectedSpace (HalfSpaceModel n) :=
  isOpenEmbedding_val.locallyPathConnectedSpace

/-- The upper half-space is not compact: the heights of its points are not bounded. -/
theorem not_compactSpace : ¬ CompactSpace (HalfSpaceModel n) := by
  intro hc
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := HalfSpaceModel n))
    continuous_height.continuousOn
  have h1 : (dilation 2 (by norm_num) x).height ≤ x.height := hx (mem_univ _)
  have h2 : (dilation 2 (by norm_num) x).height = 2 * x.height := by
    change ((2 : ℝ) • x.1) (Fin.last n) = 2 * x.1 (Fin.last n)
    rw [PiLp.smul_apply, smul_eq_mul]
  have h3 : 0 < x.height := x.2
  linarith

/-- The map `x ↦ x + eₙ` of the upper half-space, which raises the heights by `1`. -/
def raise (x : HalfSpaceModel n) : HalfSpaceModel n :=
  ⟨x.1 + EuclideanSpace.single (Fin.last n) (1 : ℝ), by
    have h := x.2
    rw [PiLp.add_apply, PiLp.single_apply, if_pos rfl]
    linarith⟩

/-- The map `x ↦ x + eₙ` raises the heights by `1`. -/
theorem height_raise (x : HalfSpaceModel n) : (raise x).height = x.height + 1 := by
  change (x.1 + EuclideanSpace.single (Fin.last n) (1 : ℝ)) (Fin.last n) = x.1 (Fin.last n) + 1
  rw [PiLp.add_apply, PiLp.single_apply, if_pos rfl]

/-- The map `x ↦ x + eₙ` is an open embedding of the upper half-space into itself. -/
theorem isOpenEmbedding_raise : IsOpenEmbedding (raise : HalfSpaceModel n → HalfSpaceModel n) := by
  refine (IsOpenEmbedding.of_comp_iff raise isOpenEmbedding_val).1 ?_
  exact (Homeomorph.addRight (EuclideanSpace.single (Fin.last n) (1 : ℝ))).isOpenEmbedding.comp
    isOpenEmbedding_val

/-- The map `x ↦ x + eₙ` is not onto: it misses the points of height at most `1`. -/
theorem not_surjective_raise :
    ¬ Function.Surjective (raise : HalfSpaceModel n → HalfSpaceModel n) := by
  intro h
  obtain ⟨y⟩ : Nonempty (HalfSpaceModel n) := inferInstance
  obtain ⟨x, hx⟩ := h (dilation (y.height)⁻¹ (inv_pos.2 y.2) y)
  have h1 : (dilation (y.height)⁻¹ (inv_pos.2 y.2) y).height = 1 := by
    change ((y.height)⁻¹ • y.1) (Fin.last n) = 1
    rw [PiLp.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ (ne_of_gt y.2)
  have h2 := height_raise x
  rw [hx, h1] at h2
  have h3 : 0 < x.height := x.2
  linarith

end HalfSpaceModel

namespace ManifoldStructure

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-- A hyperbolic manifold of positive dimension is locally path connected. -/
theorem locallyPathConnectedSpace (s : ManifoldStructure (n + 1) M) :
    LocallyPathConnectedSpace M := by
  choose φ hφ using s.exists_mem_atlas
  let _ : ChartedSpace (HalfSpaceModel n) M :=
    { atlas := s.atlas
      chartAt := φ
      mem_chart_source := fun x => (hφ x).2
      chart_mem_atlas := fun x => (hφ x).1 }
  exact ChartedSpace.locallyPathConnectedSpace (HalfSpaceModel n) M

/-- **The developing map of a simply connected hyperbolic manifold.**  A simply connected
hyperbolic manifold of positive dimension has a local homeomorphism to hyperbolic space. -/
theorem exists_isLocalHomeomorph [SimplyConnectedSpace M] (s : ManifoldStructure (n + 1) M) :
    ∃ D : M → HalfSpaceModel n, IsLocalHomeomorph D := by
  have := s.locallyPathConnectedSpace
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  obtain ⟨φ₁, hφ₁, hx₀⟩ := s.exists_mem_atlas x₀
  have hG : ∀ g h : Space (n + 1) ≃ᵢ Space (n + 1), ∀ U : Set (Space (n + 1)),
      IsOpen U → U.Nonempty → (∀ x ∈ U, g • x = h • x) → g = h :=
    fun g h U hU hne hgh => Space.eq_of_eqOn_of_isOpen g h hU hne hgh
  obtain ⟨D, ⟨hD, -⟩, -⟩ := GX.Structure.existsUnique_continuation s.toStructure hG
    (GX.isQuotientCoveringMap_id_bot (E := M)).isCoveringMap hφ₁ (e₀ := x₀) hx₀
  refine ⟨D, IsLocalHomeomorph.mk D fun x => ?_⟩
  obtain ⟨φ, hφ, hx⟩ := s.exists_mem_atlas x
  obtain ⟨g, hg⟩ := hD x φ hφ hx
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hg
  refine ⟨(φ.restrOpen W hWo).trans g.toHomeomorph.toOpenPartialHomeomorph, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨⟨hx, hxW⟩, mem_univ _⟩
  · intro y hy
    rw [OpenPartialHomeomorph.trans_source] at hy
    exact hW y hy.1.2

/-- **No hyperbolic structure on a compact simply connected space.**  A simply connected
hyperbolic manifold of positive dimension is not compact: it has a local homeomorphism to
hyperbolic space, whose image would be open and compact. -/
theorem not_compactSpace_of_simplyConnectedSpace [SimplyConnectedSpace M]
    (s : ManifoldStructure (n + 1) M) : ¬ CompactSpace M := by
  intro hc
  obtain ⟨D, hD⟩ := s.exists_isLocalHomeomorph
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  have hcomp : IsCompact (range D) := isCompact_range hD.continuous
  have hclopen : IsClopen (range D) := ⟨hcomp.isClosed, hD.isOpenMap.isOpen_range⟩
  have huniv : range D = univ := hclopen.eq_univ ⟨D x₀, mem_range_self x₀⟩
  rw [huniv] at hcomp
  exact HalfSpaceModel.not_compactSpace (isCompact_univ_iff.1 hcomp)

end ManifoldStructure

end Hyperbolic
