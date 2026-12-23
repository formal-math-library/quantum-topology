/-
The covering space of a map to a three-manifold, without its boundary.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.CoverIrreducible
import Canon.Lemmas.Manifold3.IrreducibleSubset
import Canon.Lemmas.FurtherProofs.KnotContact.Group.ArgumentCover
import Canon.Lemmas.FurtherProofs.KnotContact.Group.Arguments
import Canon.Lemmas.TopManifold.CoverPush
import Mathlib.Topology.Algebra.Support

/-!
# The cover of a map to a three-manifold

A map `f` from a space without first cohomology to the interior of an irreducible three-manifold
`N` with boundary lifts to an irreducible three-manifold over the interior of `N`.

## Main results

* `Manifold3.isIrreducible_preimage_compl_boundary`: the part of a covering over the interior.
* `Manifold3.exists_cover_of_map`
-/

open Set Topology Metric TopManifold

namespace Manifold3

/-- The open part of a ball in a space over `N` lies over the interior of `N`. -/
theorem notMem_boundary_of_ball {N Y : Type*} [TopologicalSpace N] [TopologicalSpace Y] {p : Y → N}
    (hp : IsLocalHomeomorph p) {g : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y}
    (hg : IsEmbedding g) (ho : IsOpen (g '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}))
    {b : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} (hb : ‖(b : EuclideanSpace ℝ (Fin 3))‖ < 1) :
    p (g b) ∉ boundary 3 N := by
  let b' : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨b, mem_ball_zero_iff.2 hb⟩
  have : Nonempty (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨b'⟩
  have hg' : IsOpenEmbedding fun y : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      g ⟨y, ball_subset_closedBall y.2⟩ := by
    refine ⟨hg.comp (IsEmbedding.inclusion ball_subset_closedBall), ?_⟩
    convert! ho using 1
    ext m
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨⟨y, ball_subset_closedBall y.2⟩, mem_ball_zero_iff.1 y.2, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, mem_ball_zero_iff.2 hy⟩, rfl⟩
  obtain ⟨φ, hφ, hpφ⟩ := hp.comp hg'.isLocalHomeomorph b'
  have h : p (g b) = φ b' := congrFun hpφ b'
  rw [h]
  exact notMem_boundary_of_mem_source (φ.symm.trans
    (isOpen_ball.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val))
    (by simpa using φ.map_source hφ)

/-- The part over the interior of an irreducible covering space is irreducible. -/
theorem isIrreducible_preimage_compl_boundary {N Y : Type*} [TopologicalSpace N]
    [TopologicalSpace Y] {p : Y → N} (hp : IsLocalHomeomorph p)
    (hN : IsClosed (boundary 3 N)) (hY : IsIrreducible Y) :
    IsIrreducible ↥(p ⁻¹' (boundary 3 N)ᶜ) := by
  intro c hc
  have hM : IsOpen (p ⁻¹' (boundary 3 N)ᶜ) := hN.isOpen_compl.preimage hp.continuous
  obtain ⟨g, hg, hgo, hgS⟩ := hY _ (hM.isOpenEmbedding_subtypeVal.comp hc)
  refine exists_ball_subtype_of_range_subset hg hgo (by rw [hgS, ← range_comp]; rfl) ?_
  rintro _ ⟨b, rfl⟩
  obtain hb | hb := (mem_closedBall_zero_iff.1 b.2).lt_or_eq
  · exact notMem_boundary_of_ball hp hg hgo hb
  · obtain ⟨x, hx⟩ : g b ∈ range fun x => (c (x, 0) : Y) := hgS ▸ ⟨b, hb, rfl⟩
    exact hx ▸ (c (x, 0)).2

/-- **The cover of a map.**  Let `K` be a space whose maps to the circle have arguments, and `f` a
map from `K` to the interior of a compact orientable irreducible 3-manifold `N` with boundary.  Over
the interior of `N` lies an irreducible 3-manifold `M`, the interior of the covering space that
belongs to the image of the fundamental group of `K`, to which `f` lifts, and where maps to the
circle have arguments if they have compact support or come from `N`; maps from balls lift to `M`. -/
theorem exists_cover_of_map {K : Type} [TopologicalSpace K] [PathConnectedSpace K]
    [LocallyPathConnectedSpace K] (hK : HasArguments K) {N : Type} [TopologicalSpace N]
    [CompactSpace N] [ConnectedSpace N] (hor : Canon.IsOrientableManifold 3 N)
    (hirr : IsIrreducible N) (hbd : (boundary 3 N).Nonempty) (f : C(K, N))
    (hf : ∀ k, f k ∉ boundary 3 N) :
    ∃ (M : Type) (_ : TopologicalSpace M) (π : C(M, N)) (f' : C(K, M)),
      T2Space M ∧ ConnectedSpace M ∧ IsLocalHomeomorph π ∧ (∀ x, π x ∉ boundary 3 N) ∧
      (∀ k, π (f' k) = f k) ∧ IsIrreducible M ∧
      (∀ u : C(M, Circle), HasCompactMulSupport u →
        ∃ g : C(M, ℝ), ∀ x, Circle.exp (g x) = u x) ∧
      (∀ u : C(N, Circle), ∃ g : C(M, ℝ), ∀ x, Circle.exp (g x) = u (π x)) ∧
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (σ : EuclideanSpace ℝ (Fin 3) → N), 0 ≤ r →
        ContinuousOn σ (closedBall v r) → (∀ y ∈ closedBall v r, σ y ∉ boundary 3 N) →
          ∀ m : M, π m = σ v → ∃ τ : EuclideanSpace ℝ (Fin 3) → M,
            ContinuousOn τ (closedBall v r) ∧ τ v = m ∧ ∀ y ∈ closedBall v r, π (τ y) = σ y := by
  have hN : IsTopologicalManifold 3 N := .ofOther hor.1
  have := hN.t2Space
  have := hN.locallyPathConnectedSpace
  have := hN.pathConnectedSpace
  obtain ⟨-, -, ⟨_⟩⟩ := isTopologicalManifold_iff_nonempty_chartedSpace.1 hN
  obtain ⟨Y, _, p, F, _, hp, hF, hY⟩ :=
    exists_cover_hasArguments hK hN.semilocallySimplyConnected f
  have := IsCoveringMap.t2Space hp
  have hb : IsClosed (boundary 3 N) := isClosed_boundary_of_forall_exists_chart
    fun x => hN.exists_halfSpace_chart x
  have hM : IsOpen (p ⁻¹' (boundary 3 N)ᶜ) := hb.isOpen_compl.preimage hp.continuous
  have hF' : ∀ k, F k ∈ p ⁻¹' (boundary 3 N)ᶜ := fun k => by
    rw [mem_preimage, hF]
    exact hf k
  refine ⟨↥(p ⁻¹' (boundary 3 N)ᶜ), inferInstance,
    ⟨fun m => p m, hp.continuous.comp continuous_subtype_val⟩, ⟨fun k => ⟨F k, hF' k⟩, by fun_prop⟩,
    inferInstance, ?_, hp.isLocalHomeomorph.comp hM.isOpenEmbedding_subtypeVal.isLocalHomeomorph,
    fun m => m.2, hF, isIrreducible_preimage_compl_boundary hp.isLocalHomeomorph hb
      (isIrreducible_cover_of_boundary_nonempty hN hor hirr hbd hp), fun u hu => ?_, fun u => ?_,
    fun v r σ hr hσ hσb m hm => ?_⟩
  · -- the covering space is pushed off its boundary
    obtain ⟨H, hH0, hH1, hH, -⟩ := exists_push_covering hN hp isCompact_empty (empty_disjoint _)
    obtain ⟨k₀⟩ : Nonempty K := inferInstance
    let h : C(Y, ↥(p ⁻¹' (boundary 3 N)ᶜ)) := ⟨fun e => ⟨H (e, 1), hH1 e⟩, by fun_prop⟩
    have hj : ∀ m : ↥(p ⁻¹' (boundary 3 N)ᶜ), Joined m (h m) := fun m =>
      ⟨⟨⟨fun t => ⟨H (m, t), hH m m.2 t⟩, by fun_prop⟩, Subtype.ext (hH0 m), rfl⟩⟩
    have hh : ∀ y y' : Y, Joined (h y) (h y') := fun y y' =>
      ⟨(PathConnectedSpace.somePath y y').map h.continuous⟩
    have : PathConnectedSpace ↥(p ⁻¹' (boundary 3 N)ᶜ) :=
      ⟨⟨⟨F k₀, hF' k₀⟩⟩, fun m m' => (hj m).trans ((hh m m').trans (hj m').symm)⟩
    infer_instance
  · obtain ⟨g, hg⟩ := hY ⟨_, hu.continuous_extend_one hM u.continuous⟩
    refine ⟨g.comp ⟨_, continuous_subtype_val⟩, fun x => (hg x).trans ?_⟩
    exact Subtype.val_injective.extend_apply _ _ _
  · obtain ⟨g, hg⟩ := hY (u.comp ⟨p, hp.continuous⟩)
    exact ⟨g.comp ⟨_, continuous_subtype_val⟩, fun x => hg x⟩
  · obtain ⟨G, hG, hGv, hGσ⟩ := exists_lift_of_convex hp (convex_closedBall v r) hσ
      (mem_closedBall_self hr) hm
    have hGb : ∀ y ∈ closedBall v r, G y ∈ p ⁻¹' (boundary 3 N)ᶜ := fun y hy => by
      rw [mem_preimage, hGσ y hy]
      exact hσb y hy
    classical
    obtain ⟨τ, hτ⟩ : ∃ τ : EuclideanSpace ℝ (Fin 3) → ↥(p ⁻¹' (boundary 3 N)ᶜ),
        ∀ y ∈ closedBall v r, (τ y : Y) = G y :=
      ⟨fun y => if hy : y ∈ closedBall v r then ⟨G y, hGb y hy⟩ else m, fun y hy =>
        congrArg Subtype.val (dif_pos hy)⟩
    refine ⟨τ, ?_, Subtype.ext ((hτ v (mem_closedBall_self hr)).trans hGv), fun y hy =>
      (congrArg p (hτ y hy)).trans (hGσ y hy)⟩
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact hG.congr hτ

end Manifold3
