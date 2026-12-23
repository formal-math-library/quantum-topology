/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.CollarHomotopy
import Canon.Lemmas.HQFT.AsphericalCylinder
import Canon.Lemmas.HQFT.CollarEmbedding

/-!
# Homotopies relative to the boundary

Two maps from a compact manifold to an aspherical space that agree on the boundary and are homotopic
relative to its base points are homotopic relative to the boundary.  The same holds for maps from
the complement of a closed set in the interior.

## Main results

* `FurtherTheory.GraphHQFT.homotopicRel_boundary`: maps from a cobordism.
* `FurtherTheory.GraphHQFT.homotopicRel_outgoing`: maps from the complement of a closed set,
  relative to the outgoing end.
-/

open Set Topology Manifold HQFT
open scoped unitInterval Manifold

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] {n : ℕ}

/-- A collar of a compact space contains a compact one off a given closed set. -/
theorem exists_collar_compl {M Z : Type*} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace Z]
    [T2Space Z] {c : EuclideanHalfSpace 1 × M → Z} (hc : IsOpenEmbedding c) {K : Set Z}
    (hK : IsClosed K) (h₀ : ∀ m, c (halfLineMk 0, m) ∉ K) :
    ∃ d : M × I → Z, IsClosedEmbedding d ∧ IsOpen (d '' {p | p.2 < 1}) ∧ (∀ p, d p ∉ K) ∧
      ∀ m, d (m, 0) = c (halfLineMk 0, m) := by
  -- the collar misses the set below some height
  obtain ⟨U, V, hU, -, hU₀, hV, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := halfLineMk 0)) (isCompact_univ (X := M))
    (hK.isOpen_compl.preimage hc.continuous) (by
      rintro ⟨s, m⟩ ⟨hs, -⟩
      obtain rfl : s = halfLineMk 0 := hs
      exact h₀ m)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 (hU.preimage continuous_halfLineMk) 0 (hU₀ rfl)
  have hε' : 0 < ε / 2 := half_pos hε
  have hpos : ∀ r : I, 0 ≤ ε / 2 * (r : ℝ) := fun r => mul_nonneg hε'.le r.2.1
  have hcont := continuous_halfLineMk
  have hcc := hc.continuous
  refine ⟨fun p => c (halfLineMk (ε / 2 * p.2), p.1), ?_, ?_, fun p => hUV
    ⟨hεU ?_, hV (mem_univ _)⟩,
    fun m => by simp⟩
  · have : CompactSpace (M × I) := inferInstance
    refine Continuous.isClosedEmbedding (by fun_prop) fun p q e => ?_
    obtain ⟨h, h'⟩ := Prod.ext_iff.1 (hc.injective e)
    have h := congrArg halfLineCoord h
    rw [halfLineCoord_mk_of_nonneg (hpos _), halfLineCoord_mk_of_nonneg (hpos _)] at h
    exact Prod.ext h' (Subtype.ext (mul_left_cancel₀ hε'.ne' h))
  · convert hc.isOpenMap {p | halfLineCoord p.1 < ε / 2}
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const) using 1
    ext w
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨_, ?_, rfl⟩
      show halfLineCoord (halfLineMk (ε / 2 * p.2)) < ε / 2
      rw [halfLineCoord_mk_of_nonneg (hpos _)]
      exact mul_lt_of_lt_one_right hε' hp
    · rintro ⟨⟨s, m⟩, hs, rfl⟩
      have hs : halfLineCoord s < ε / 2 := hs
      have hs₀ := halfLineCoord_nonneg s
      refine ⟨(m, ⟨halfLineCoord s / (ε / 2), by positivity, (div_le_one hε').2 hs.le⟩),
        (div_lt_one hε').2 hs, ?_⟩
      show c (halfLineMk (ε / 2 * (halfLineCoord s / (ε / 2))), m) = c (s, m)
      rw [mul_div_cancel₀ _ hε'.ne', halfLineMk_coord]
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (hpos p.2)]
    nlinarith [p.2.2.2]

/-- **Homotopies relative to a collared surface.**  Let two maps to a space of type `K(G, 1)` agree
on a collared closed manifold.  If they are homotopic relative to its base points and to a set off
the collar, they are homotopic relative to the manifold and to this set. -/
theorem homotopicRel_of_collar (hX : IsEilenbergMacLaneOneB G X) (M : PointedClosedManifold n)
    {Z : Type*} [TopologicalSpace Z] {c : M.M × I → Z} (hc : IsClosedEmbedding c)
    (ho : IsOpen (c '' {p | p.2 < 1})) {i : M.M → Z} (hi : ∀ m, c (m, 0) = i m) {A : Set Z}
    (hA : Disjoint A (c '' {p | p.2 < 1})) {f f' : C(Z, X)} (hf : ∀ m, f (i m) = f' (i m))
    (H : f.HomotopicRel f' (i '' M.basepoints ∪ A)) : f.HomotopicRel f' (range i ∪ A) := by
  obtain rfl : (fun m => c (m, 0)) = i := funext hi
  obtain ⟨H⟩ := H
  let i : C(M.M, Z) := ⟨fun m => c (m, 0), by have := hc.continuous; fun_prop⟩
  let L : (f.comp i).Homotopy (f.comp i) :=
    { toFun := fun p => H (p.1, i p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun m => H.apply_zero _
      map_one_left := fun m => (H.apply_one _).trans (hf m).symm }
  obtain ⟨S, hS₀, hS₁, hS⟩ := exists_square_refl hX M L fun p hp t =>
    H.eq_fst t (.inl ⟨p, hp, rfl⟩)
  exact homotopicRel_of_square hc ho hA
    { toHomotopy := H.toHomotopy, prop' := fun t z hz => H.eq_fst t (.inr hz) } S hS₀ hS₁
    (fun m s => (hS m s).1) fun m s => (hS m s).2.trans (hf m)

variable {Y : Type*} [TopologicalSpace Y] {y : Y} (W : XCobordism Y y n)

/-- Two maps from a cobordism to a space of type `K(G, 1)` that agree on the boundary and are
homotopic relative to its base points are **homotopic relative to the boundary**. -/
theorem homotopicRel_boundary (hX : IsEilenbergMacLaneOneB G X) {f f' : C(W.W, X)}
    (h₀ : ∀ m, f (W.incl₀ m) = f' (W.incl₀ m)) (h₁ : ∀ m, f (W.incl₁ m) = f' (W.incl₁ m))
    (H : f.HomotopicRel f' (W.incl₀ '' W.base₀.basepoints ∪ W.incl₁ '' W.base₁.basepoints)) :
    f.HomotopicRel f' (range W.incl₀ ∪ range W.incl₁) := by
  have hd := disjoint_left.1 W.disjoint_range
  obtain ⟨c₀, hc₀, hi₀, e₀⟩ := W.exists_baseCollar₀
  obtain ⟨c₁, hc₁, hi₁, e₁⟩ := W.exists_baseCollar₁
  obtain ⟨d₀, hd₀, ho₀, hk₀, z₀⟩ := exists_collar_compl
    (.of_continuous_injective_isOpenMap hc₀.contMDiff.continuous hi₀
      hc₀.isLocalHomeomorph.isOpenMap) W.isClosedEmbedding₁.isClosed_range
    fun m => e₀ m ▸ hd ⟨m, rfl⟩
  obtain ⟨d₁, hd₁, ho₁, hk₁, z₁⟩ := exists_collar_compl
    (.of_continuous_injective_isOpenMap hc₁.contMDiff.continuous hi₁
      hc₁.isLocalHomeomorph.isOpenMap) W.isClosedEmbedding₀.isClosed_range
    fun m => e₁ m ▸ fun h => hd h ⟨m, rfl⟩
  have H₁ := homotopicRel_of_collar hX W.base₁ hd₁ ho₁ (fun m => (z₁ m).trans (e₁ m))
    (A := W.incl₀ '' W.base₀.basepoints) (disjoint_left.2 ?_) h₁ (by rwa [union_comm])
  · refine homotopicRel_of_collar hX W.base₀ hd₀ ho₀ (fun m => (z₀ m).trans (e₀ m))
      (disjoint_left.2 ?_) h₀ (by rwa [union_comm])
    rintro _ h ⟨p, -, rfl⟩
    exact hk₀ p h
  · rintro _ ⟨m, -, h⟩ ⟨p, -, rfl⟩
    exact hk₁ p ⟨m, h⟩

/-- **Homotopies relative to the outgoing end.**  Let two maps to a space of type `K(G, 1)`, defined
off a closed set in the interior of a cobordism, agree on the outgoing end.  If they are homotopic
relative to its base points and to a set of points in other components, they are homotopic relative
to the end and to this set. -/
theorem homotopicRel_outgoing (hX : IsEilenbergMacLaneOneB G X) {K : Set W.W} (hK : IsClosed K)
    (h₁ : ∀ m, W.incl₁ m ∉ K) {A : Set W.W}
    (hA : ∀ p ∈ A, Disjoint (connectedComponent p) (range W.incl₁)) {f f' : C(↥Kᶜ, X)}
    (hf : ∀ m, f ⟨W.incl₁ m, h₁ m⟩ = f' ⟨W.incl₁ m, h₁ m⟩)
    (H : f.HomotopicRel f' (Subtype.val ⁻¹' (W.incl₁ '' W.base₁.basepoints ∪ A))) :
    f.HomotopicRel f' (Subtype.val ⁻¹' (range W.incl₁ ∪ A)) := by
  obtain ⟨c, hc, hi, e⟩ := W.exists_baseCollar₁
  obtain ⟨d, hd, ho, hk, z⟩ := exists_collar_compl
    (.of_continuous_injective_isOpenMap hc.contMDiff.continuous hi
      hc.isLocalHomeomorph.isOpenMap) hK fun m => e m ▸ h₁ m
  have hA' : Disjoint A (range d) := by
    refine disjoint_left.2 ?_
    rintro _ hp ⟨⟨m, r⟩, rfl⟩
    refine disjoint_left.1 (hA _ hp) (IsPreconnected.subset_connectedComponent
      (isPreconnected_range (f := fun s : I => d (m, s)) ?_) ⟨r, rfl⟩ ⟨0, rfl⟩)
      ⟨m, ((z m).trans (e m)).symm⟩
    have := hd.continuous
    fun_prop
  have H₁ := homotopicRel_of_collar hX W.base₁ (c := fun p => (⟨d p, hk p⟩ : ↥Kᶜ))
    ((hd.continuous.subtype_mk _).isClosedEmbedding fun p q h =>
      hd.injective (congrArg Subtype.val h)) ?_ (i := fun m => ⟨W.incl₁ m, h₁ m⟩)
    (fun m => Subtype.ext ((z m).trans (e m))) (A := Subtype.val ⁻¹' A) (disjoint_left.2 ?_) hf ?_
  · convert H₁ using 1
    ext ⟨w, hw⟩
    simp [Subtype.ext_iff]
  · convert ho.preimage continuous_subtype_val (X := ↥Kᶜ) using 1
    ext ⟨w, hw⟩
    simp [Subtype.ext_iff]
  · rintro _ h ⟨p, -, rfl⟩
    exact disjoint_left.1 hA' h ⟨p, rfl⟩
  · convert H using 1
    ext ⟨w, hw⟩
    simp [Subtype.ext_iff]

end FurtherTheory.GraphHQFT

end
