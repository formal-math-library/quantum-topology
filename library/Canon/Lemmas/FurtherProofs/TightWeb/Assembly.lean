/-
Webs without embedded bridges are built from links.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SphereFrames
import Canon.Lemmas.FurtherProofs.TightWeb.Bridge
import Canon.Lemmas.FurtherProofs.TightWeb.Cone
import Canon.Lemmas.FurtherProofs.TightWeb.Glued
import Canon.Lemmas.FurtherProofs.TightWeb.GluedWeb
import Canon.Lemmas.FurtherProofs.TightWeb.GluingExists
import Canon.Lemmas.FurtherProofs.TightWeb.Parity
import Canon.Lemmas.FurtherProofs.TightWeb.Part
import Canon.Lemmas.FurtherProofs.TightWeb.Shrink
import Canon.Lemmas.FurtherProofs.TightWeb.SphereSides
import Canon.Manifold.Orientation.Sphere

/-!
# Webs without embedded bridges

A web without an embedded bridge is cut along spheres off it until every piece is tight.  In a tight
web with vertices the spheres round pairs of vertices are glued, which gives a tight link with an
even number of circles in another manifold.

## Main definitions

* `FurtherProofs.TightWeb.IsHereditary`: properties that pass through these steps.

## Main results

* `FurtherProofs.TightWeb.IsHereditary.of_not_isEmbeddedBridge`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open InstantonWeb

/-- A property of webs in oriented 3-manifolds. -/
abbrev WebProperty : Type 1 := ∀ (N : Type) [TopologicalSpace N] [ChartedSpace Space N]
  [IsManifold (𝓡 3) ∞ N], Manifold.Orientation (𝓡 3) N → Set N → Set N → Prop

/-- The property `P` holds for links in the 3-sphere, and in any manifold for tight links with an
even number of circles.  It passes from the pieces of a split web to the web, and from a glued web
to the web before the gluing, for any charts. -/
structure IsHereditary (P : WebProperty) : Prop where
  link : ∀ {L : Set ThreeSphere}, IsWeb L ∅ → P ThreeSphere (Manifold.sphereOrientation 3) L ∅
  split : ∀ {K V : Set ThreeSphere}, IsWeb K V → ∀ {Φ : OpenPartialHomeomorph ThreeSphere Space},
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source → ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target →
    Φ.target = univ → Disjoint (Φ.symm '' sphere 0 1) K →
    P ThreeSphere (Manifold.sphereOrientation 3) (K ∩ Φ.symm '' ball 0 1)
      (V ∩ Φ.symm '' ball 0 1) →
    P ThreeSphere (Manifold.sphereOrientation 3) (K ∩ (Φ.symm '' closedBall 0 1)ᶜ)
      (V ∩ (Φ.symm '' closedBall 0 1)ᶜ) → P ThreeSphere (Manifold.sphereOrientation 3) K V
  glue : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {K V : Set N},
    IsWeb K V → ∀ {v w : N}, v ∈ V → w ∈ V → v ≠ w → (∀ b : Bool → Space → N,
      (∀ s, IsConeChart K V (b s)) → b false 0 = v → b true 0 = w →
      Disjoint (range (b false)) (range (b true)) →
      (∀ s, ∀ x ≠ 0, (Manifold.Orientation.euclidean 3).PreservesAt o (b s) x) →
      ∃ (N' : Type) (_ : TopologicalSpace N') (_ : ChartedSpace Space N')
        (_ : IsManifold (𝓡 3) ∞ N') (K' V' : Set N') (A : Space ≃ₗᵢ[ℝ] Space) (q : N → N')
        (o' : Manifold.Orientation (𝓡 3) N'), T2Space N' ∧ CompactSpace N' ∧ ConnectedSpace N' ∧
        IsGluing K V K' V' b A q ∧ (∀ x ∈ outside b, o.PreservesAt o' q x) ∧ P N' o' K' V') →
    P N o K V
  tight : ∀ {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N) {L : Set N},
    IsWeb L ∅ → IsTight L ∅ → L.Nonempty → Even (Nat.card (ConnectedComponents L)) → P N o L ∅

variable {P : WebProperty}

/-- The vertices of a web lie on it. -/
theorem IsWeb.vertices_subset {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] {K V : Set N}
    (h : IsWeb K V) : V ⊆ K := fun v hv => by
  obtain ⟨b, hb, rfl⟩ := h.exists_coneChart v hv
  have h0 : (0 : Space) ∈ tripod := ⟨rfl, 0, 0, le_rfl, by simp, by simp⟩
  exact hb.preimage_web.ge h0

/-- Some isometry keeps the tripod and reverses the orientation of space. -/
theorem exists_isometry : ∃ A : Space ≃ₗᵢ[ℝ] Space, A '' tripod = tripod ∧
    LinearMap.det (A.toLinearEquiv : Space →ₗ[ℝ] Space) = -1 := by
  let e : Space := EuclideanSpace.single 2 1
  have he : e ≠ 0 := by simp [e]
  refine ⟨(ℝ ∙ e)ᗮ.reflection, ?_, ?_⟩
  · have h (x : Space) (hx : x ∈ tripod) : (ℝ ∙ e)ᗮ.reflection x = x := by
      refine Submodule.reflection_mem_subspace_eq_self
        (Submodule.mem_orthogonal_singleton_iff_inner_right.2 ?_)
      simp [e, EuclideanSpace.inner_single_left, hx.1]
    exact (image_congr h).trans (image_id' _)
  · refine (Submodule.det_reflection _).trans ?_
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton he, pow_one]

/-- The glued web is not empty. -/
theorem IsGluing.nonempty_web {N N' : Type*} [TopologicalSpace N] [ChartedSpace Space N]
    [TopologicalSpace N'] [ChartedSpace Space N'] {K V : Set N} {K' V' : Set N'}
    {b : Bool → Space → N} {A : Space ≃ₗᵢ[ℝ] Space} {q : N → N'}
    (h : IsGluing K V K' V' b A q) : K'.Nonempty := by
  let p : Space := EuclideanSpace.single 0 1
  have hp : ‖p‖ = 1 := by simp [p]
  have hK : b false p ∈ K := by
    refine (h.isConeChart false).preimage_web.ge ⟨by simp [p], 0, 1, zero_le_one, ?_, ?_⟩ <;>
      simp [p]
  refine ⟨q (b false p), (h.mem_web _ ?_).2 hK⟩
  rintro ⟨_, ⟨s, rfl⟩, x, hx, hxp⟩
  cases s
  · rw [(h.isConeChart false).isOpenEmbedding.injective hxp, mem_closedBall_zero_iff, hp] at hx
    norm_num at hx
  · exact disjoint_left.1 h.disjoint ⟨p, rfl⟩ ⟨x, hxp⟩

/-- Tight webs with vertices have the property. -/
theorem IsHereditary.of_isTight (h : IsHereditary P) {n : ℕ} {N : Type} [TopologicalSpace N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N]
    (o : Manifold.Orientation (𝓡 3) N) {K V : Set N} (hw : IsWeb K V) (ht : IsTight K V)
    (hn : V.ncard = 2 * (n + 1)) : P N o K V := by
  induction n generalizing N with
  | zero =>
    obtain ⟨v, w, hvw, rfl⟩ := ncard_eq_two.1 hn
    refine h.glue hw (mem_insert v _) (mem_insert_of_mem v rfl) hvw fun b hb hv hw' hd ho => ?_
    subst hv hw'
    obtain ⟨A, hA, hdet, heven⟩ := exists_even_circles hw hb hd rfl
    obtain ⟨N', _, _, _, K', V', q, o', _, _, _, hg, hq⟩ := exists_isGluing hb hd o ho hA hdet
    have hw' := hg.isWeb hw
    obtain rfl : V' = ∅ := (ncard_eq_zero hw'.finite_vertices).1 (by
      have := hg.ncard_vertices hw
      omega)
    exact ⟨N', _, _, _, K', ∅, A, q, o', ‹_›, ‹_›, ‹_›, hg, hq, h.tight o' hw'
      (hg.isTight hw.isClosed hw'.isClosed ht) hg.nonempty_web (heven N' K' ∅ q hg)⟩
  | succ n ih =>
    obtain ⟨v, hv, w, hw₁, hvw⟩ := (one_lt_ncard hw.finite_vertices).1 (by omega)
    refine h.glue hw hv hw₁ hvw fun b hb _ _ hd ho => ?_
    obtain ⟨A, hA, hdet⟩ := exists_isometry
    obtain ⟨N', _, _, _, K', V', q, o', _, _, _, hg, hq⟩ := exists_isGluing hb hd o ho hA hdet
    have hw' := hg.isWeb hw
    refine ⟨N', _, _, _, K', V', A, q, o', ‹_›, ‹_›, ‹_›, hg, hq,
      ih o' hw' (hg.isTight hw.isClosed hw'.isClosed ht) ?_⟩
    have := hg.ncard_vertices hw
    omega

/-- The 3-sphere is connected. -/
theorem connectedSpace_threeSphere : ConnectedSpace ThreeSphere :=
  isConnected_iff_connectedSpace.1 (isConnected_sphere (by
    rw [← Module.finrank_eq_rank ℝ (EuclideanSpace ℝ (Fin 4)), finrank_euclideanSpace_fin]
    norm_num) 0 zero_le_one)

attribute [local instance] connectedSpace_threeSphere

/-- **Webs without embedded bridges** have the property. -/
theorem IsHereditary.of_not_isEmbeddedBridge (h : IsHereditary P) (K : Web)
    (hK : ¬ ∃ e : K.Edge, K.IsEmbeddedBridge e) : P ThreeSphere (Manifold.sphereOrientation 3)
      (toSphere '' K.carrier) (toSphere '' K.vertices) := by
  have hu : IsUncrossed (toSphere '' K.carrier) (toSphere '' K.vertices) :=
    fun Z hZ x hx hxK hc => hK (exists_isEmbeddedBridge K hZ hx hxK hc)
  clear hK
  induction hn : Nat.card K.Edge using Nat.strong_induction_on generalizing K with
  | _ n ih =>
  have hw := isWeb_image_toSphere K
  obtain hV | hV := (toSphere '' K.vertices).eq_empty_or_nonempty
  · rw [hV] at hw ⊢
    exact h.link hw
  by_cases ht : ∀ Z, Port.IsLevelSphere Z → Disjoint Z (toSphere '' K.carrier) →
      Port.BoundsSmoothBallIn (toSphere '' K.carrier)ᶜ Z
  · obtain ⟨m, hm⟩ := GaugeAnalysis.WebGraph.even_ncard_vertices K
    rw [← ncard_image_of_injective K.vertices (GaugeAnalysis.WebAtlas.signedPoint_true ▸
      GaugeAnalysis.WebAtlas.signedPoint_injective _ : Function.Injective toSphere), ← two_mul] at hm
    cases m with
    | zero => exact absurd ((ncard_eq_zero hw.finite_vertices).1 hm) hV.ne_empty
    | succ m => exact h.of_isTight _ hw ⟨ht, hu⟩ hm
  push Not at ht
  obtain ⟨Z, hZ, hZK, hb⟩ := ht
  obtain ⟨Φ, hΦ, hside⟩ := exists_sphereCharts hZ
  have hd (s : Bool) : Disjoint ((Φ s).symm '' sphere 0 1) (toSphere '' K.carrier) :=
    (hΦ s).2.2.2 ▸ hZK
  have hcl (s : Bool) : toSphere '' K.carrier ∩ (Φ s).symm '' closedBall 0 1 =
      toSphere '' K.carrier ∩ (Φ s).symm '' ball 0 1 := by
    rw [← ball_union_sphere, image_union, inter_union_distrib_left,
      (hd s).symm.inter_eq, union_empty]
  have hne (s : Bool) : (toSphere '' K.carrier ∩ (Φ s).symm '' ball 0 1).Nonempty := by
    rw [← hcl]
    by_contra h1
    refine hb ⟨Φ s, (hΦ s).1, (hΦ s).2.1, (hΦ s).2.2.1, (hΦ s).2.2.2.symm, ?_⟩
    exact (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h1)).symm.subset_compl_right
  have hsrc (s : Bool) (A : Set Space) : A ⊆ (Φ s).symm.source :=
    (subset_univ A).trans (hΦ s).2.2.1.ge
  have hopen (s : Bool) : IsOpen ((Φ s).symm '' ball 0 1) :=
    (Φ s).symm.isOpen_image_of_subset_source isOpen_ball (hsrc s _)
  have hclosed (s : Bool) : IsClosed ((Φ s).symm '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn
      ((Φ s).symm.continuousOn.mono (hsrc s _))).isClosed
  have hdis (s : Bool) : Disjoint ((Φ s).symm '' ball 0 1) ((Φ !s).symm '' ball 0 1) :=
    hside s ▸ disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)
  have key (s : Bool) : P ThreeSphere (Manifold.sphereOrientation 3)
      (toSphere '' K.carrier ∩ (Φ s).symm '' ball 0 1)
      (toSphere '' K.vertices ∩ (Φ s).symm '' ball 0 1) := by
    obtain ⟨K₁, h1, h2, h3⟩ := exists_part K (hopen s)
      (hcl s ▸ hw.isClosed.inter (hclosed s)) ((hne !s).mono fun x hx =>
        ⟨hx.1, disjoint_right.1 (hdis s) hx.2⟩)
    rw [← h1, ← h2]
    refine ih _ (hn ▸ h3) K₁ ?_ rfl
    have h4 := hu.sdiff_ball hw.isClosed (hΦ !s).1 (hΦ !s).2.1 (hΦ !s).2.2.1 (hd !s)
    rwa [Set.sdiff_eq, Set.sdiff_eq, ← hside, Bool.not_not, ← h1, ← h2] at h4
  refine h.split hw (hΦ false).1 (hΦ false).2.1 (hΦ false).2.2.1 (hd false) (key false) ?_
  rw [← hside]
  exact key true

end FurtherProofs.TightWeb
