/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingUnique.Collars
import Canon.Lemmas.HQFT.GCobordism.Proofs.Maps
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Maps

/-!
# Gluings of X-cobordisms of dimension three are unique

Let `X` be aspherical.  Maps to `X` on a glued cobordism that are homotopic on both pieces are
homotopic, because the gluing surface has dimension two and maps of its products with a square
extend. With the uniqueness of collars this shows that diffeomorphisms of the pieces give one of the
glued cobordisms, which respects the maps up to homotopy.

## Main results

* `HQFT.XCobordism.homotopicRel_of_gluing`.
* `HQFT.XCobordism.Gluing.exists_diffeomorph`.
-/

open scoped Manifold ContDiff unitInterval
open Set Topology FurtherTheory.GraphHQFT Supplements.GraphHQFT ContinuousMap

universe u v w

noncomputable section

namespace HQFT.XCobordism

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]

/-- An X-cobordism without its map. -/
abbrev bare {n : ℕ} (W : XCobordism.{u} X x n) : XCobordism.{u} PUnit.{1} PUnit.unit n :=
  W.map (ContinuousMap.const X PUnit.unit) rfl

/-- Maps on both pieces of a gluing that are homotopic relative to the base points. -/
theorem homotopicRel_of_gluing (hX : IsEilenbergMacLaneOneB G X) {W₀ W₁ W : XCobordism.{0} X x 2}
    {f : W₀.xBase₁.XHomeomorph W₁.xBase₀} (D : Gluing W₀ W₁ W f) {g g' : C(W.W, X)}
    (h₀ : (g.comp ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩).HomotopicRel
      (g'.comp ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩) W₀.basepoints)
    (h₁ : (g.comp ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩).HomotopicRel
      (g'.comp ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩) W₁.basepoints) :
    g.HomotopicRel g' W.basepoints := by
  obtain ⟨c, hc, hi, e⟩ := W₁.exists_baseCollar₀
  obtain ⟨d, hd, ho, hk, z⟩ := exists_collar_compl
    (.of_continuous_injective_isOpenMap hc.contMDiff.continuous hi
      hc.isLocalHomeomorph.isOpenMap) W₁.isClosedEmbedding₁.isClosed_range
    fun m => e m ▸ disjoint_left.1 W₁.disjoint_range ⟨m, rfl⟩
  have z (m) : d (m, 0) = W₁.incl₀ m := (z m).trans (e m)
  let s : C(W₁.base₀.M, W₀.W) := ⟨fun m => W₀.incl₁ (f.toDiffeomorph.symm m),
    W₀.isClosedEmbedding₁.continuous.comp f.toDiffeomorph.symm.continuous⟩
  have hs (m) : D.j₀ (s m) = D.j₁ (W₁.incl₀ m) := (D.glue _).trans
    (congrArg (fun m => D.j₁ (W₁.incl₀ m)) (f.toDiffeomorph.apply_symm_apply m))
  obtain ⟨F⟩ := homotopicRel_of_pieces (i := ⟨D.j₀, D.isClosedEmbedding₀.continuous⟩)
    (j := ⟨D.j₁, D.isClosedEmbedding₁.continuous⟩) D.isClosedEmbedding₀ D.isClosedEmbedding₁
    D.range_union hd ho (s := s) (fun m => (hs m).trans (congrArg D.j₁ (z m).symm))
    (fun a b h => by
      obtain ⟨m, hm⟩ := D.range_inter.subset ⟨⟨a, rfl⟩, ⟨b, h.symm⟩⟩
      have hm : W₀.incl₁ m = a := D.isClosedEmbedding₀.injective hm
      refine ⟨f.toDiffeomorph m, (congrArg W₀.incl₁ (f.toDiffeomorph.symm_apply_apply m)).trans hm,
        (z _).trans (D.isClosedEmbedding₁.injective ?_)⟩
      exact (D.glue m).symm.trans ((congrArg D.j₀ hm).trans h)) (U := W₁.base₀.basepoints)
    (fun m hm => .inr ⟨_, f.symm.image_basepoints.subset ⟨m, hm, rfl⟩, rfl⟩)
    (fun m hm => .inl ⟨m, hm, (z m).symm⟩) (by
      rintro _ (⟨m, hm, rfl⟩ | ⟨m, -, rfl⟩)
      exacts [.inl ⟨m, hm, z m⟩, .inr fun ⟨p, _, h⟩ => hk p ⟨m, h.symm⟩])
    (fun _ => exists_square_refl hX W₁.base₀) h₀ h₁
  refine ⟨⟨F.toHomotopy, fun t y hy => F.eq_fst t ?_⟩⟩
  rcases hy with ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩
  · obtain ⟨m, hm', rfl⟩ := D.base₀.image_basepoints.symm.subset hm
    exact .inl ⟨_, .inl ⟨m, hm', rfl⟩, D.incl₀_comp m⟩
  · obtain ⟨m, hm', rfl⟩ := D.base₁.image_basepoints.symm.subset hm
    exact .inr ⟨_, .inr ⟨m, hm', rfl⟩, D.incl₁_comp m⟩

/-- A map that is homotopic to another one stays so when the other one is moved by a homotopy that
keeps a set. -/
theorem homotopicRel_of_moved {A : Type*} [TopologicalSpace A] {S : Set A} {g g' u u' : C(A, X)}
    (h : g.HomotopicRel g' S) {F : C(I × A, A)} (z : ∀ a, F (0, a) = a)
    (r : ∀ t, ∀ a ∈ S, F (t, a) = a) (hu : ∀ a, u a = g a) (hu' : ∀ a, u' a = g' (F (1, a))) :
    u.HomotopicRel u' S := by
  obtain rfl : u = g := ContinuousMap.ext hu
  exact h.trans ⟨⟨⟨g'.comp F, fun a => congrArg g' (z a), fun a => (hu' a).symm⟩,
    fun t a ha => congrArg g' (r t a ha)⟩⟩

/-- An X-homeomorphism of homotopy X-manifolds without their maps. -/
def bareXHomeomorph {n : ℕ} {M N : XManifold.{u} X x n}
    (e : M.toHomotopy.XHomeomorph N.toHomotopy) :
    (M.map (ContinuousMap.const X PUnit.unit.{1}) rfl).XHomeomorph
      (N.map (.const X .unit) rfl) where
  toDiffeomorph := e.toDiffeomorph
  isPreserving := e.isPreserving
  image_basepoints := e.image_basepoints
  charMap_comp _ := rfl

/-- **Gluings are unique**: equivalences of the pieces give one of the glued cobordisms. -/
theorem Gluing.exists_diffeomorph (hX : IsEilenbergMacLaneOneB G X)
    {W₀ W₁ W W₀' W₁' W' : XCobordism.{0} X x 2} {f : W₀.xBase₁.XHomeomorph W₁.xBase₀}
    {f' : W₀'.xBase₁.XHomeomorph W₁'.xBase₀} (D : Gluing W₀ W₁ W f) (D' : Gluing W₀' W₁' W' f')
    {φ₀ : W₀.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W₀'.W} {φ₁ : W₁.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W₁'.W}
    (o₀ : W₀.orientation.IsPreserving W₀'.orientation φ₀)
    (o₁ : W₁.orientation.IsPreserving W₁'.orientation φ₁)
    (e₀ : W₀.xBase₀.toHomotopy.XHomeomorph W₀'.xBase₀.toHomotopy)
    (e : W₀.xBase₁.toHomotopy.XHomeomorph W₀'.xBase₁.toHomotopy)
    (e₁ : W₁.xBase₁.toHomotopy.XHomeomorph W₁'.xBase₁.toHomotopy)
    (h₀ : ∀ m, φ₀ (W₀.incl₀ m) = W₀'.incl₀ (e₀.toDiffeomorph m))
    (h : ∀ m, φ₀ (W₀.incl₁ m) = W₀'.incl₁ (e.toDiffeomorph m))
    (h' : ∀ m, φ₁ (W₁.incl₀ (f.toDiffeomorph m)) =
      W₁'.incl₀ (f'.toDiffeomorph (e.toDiffeomorph m)))
    (h₁ : ∀ m, φ₁ (W₁.incl₁ m) = W₁'.incl₁ (e₁.toDiffeomorph m))
    (g₀ : W₀.charMap.HomotopicRel (W₀'.charMap.comp ⟨φ₀, φ₀.continuous⟩) W₀.basepoints)
    (g₁ : W₁.charMap.HomotopicRel (W₁'.charMap.comp ⟨φ₁, φ₁.continuous⟩) W₁.basepoints) :
    ∃ Ψ : W.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.W, W.orientation.IsPreserving W'.orientation Ψ ∧
      W.charMap.HomotopicRel (W'.charMap.comp ⟨Ψ, Ψ.continuous⟩) W.basepoints ∧
      (∀ m, Ψ (W.incl₀ (D.base₀.toDiffeomorph m)) =
        W'.incl₀ (D'.base₀.toDiffeomorph (e₀.toDiffeomorph m))) ∧
      ∀ m, Ψ (W.incl₁ (D.base₁.toDiffeomorph m)) =
        W'.incl₁ (D'.base₁.toDiffeomorph (e₁.toDiffeomorph m)) := by
  have hr₀ : range (D'.j₀ ∘ φ₀) = range D'.j₀ := φ₀.surjective.range_comp _
  have hr₁ : range (D'.j₁ ∘ φ₁) = range D'.j₁ := φ₁.surjective.range_comp _
  have hr : range (D'.j₀ ∘ W₀'.incl₁) = range ((D'.j₀ ∘ φ₀) ∘ W₀.incl₁) :=
    (e.toDiffeomorph.surjective.range_comp (D'.j₀ ∘ W₀'.incl₁)).symm.trans
      (congrArg range (funext fun m => congrArg D'.j₀ (h m).symm))
  -- both are gluings of the same pieces, without their maps
  let K : Gluing W₀.bare W₁.bare W'.bare (f.map (ContinuousMap.const X PUnit.unit) rfl) :=
    { j₀ := D'.j₀ ∘ φ₀
      j₁ := D'.j₁ ∘ φ₁
      isClosedEmbedding₀ := D'.isClosedEmbedding₀.comp φ₀.toHomeomorph.isClosedEmbedding
      isClosedEmbedding₁ := D'.isClosedEmbedding₁.comp φ₁.toHomeomorph.isClosedEmbedding
      contMDiff₀ := D'.contMDiff₀.comp φ₀.contMDiff
      contMDiff₁ := D'.contMDiff₁.comp φ₁.contMDiff
      isPreserving₀ := D'.isPreserving₀.comp o₀
        (fun w => (D'.contMDiff₀ w).mdifferentiableAt (by simp)) (φ₀.mdifferentiable (by simp))
      isPreserving₁ := D'.isPreserving₁.comp o₁
        (fun w => (D'.contMDiff₁ w).mdifferentiableAt (by simp)) (φ₁.mdifferentiable (by simp))
      glue := fun m => (congrArg D'.j₀ (h m)).trans ((D'.glue _).trans (congrArg D'.j₁ (h' m)).symm)
      range_inter := (congrArg₂ (· ∩ ·) hr₀ hr₁).trans (D'.range_inter.trans hr)
      range_union := (congrArg₂ (· ∪ ·) hr₀ hr₁).trans D'.range_union
      base₀ := bareXHomeomorph (e₀.trans D'.base₀.toHomotopy)
      base₁ := bareXHomeomorph (e₁.trans D'.base₁.toHomotopy)
      incl₀_comp := fun m => (congrArg D'.j₀ (h₀ m)).trans (D'.incl₀_comp _)
      incl₁_comp := fun m => (congrArg D'.j₁ (h₁ m)).trans (D'.incl₁_comp _)
      charMap₀ := fun _ => rfl
      charMap₁ := fun _ => rfl }
  obtain ⟨Ψ, F₀, F₁, ho, z₀, z₁, k₀, k₁, r₀, r₁, -⟩ :=
    ShortProofs.SurgeryHQFT.exists_diffeomorph_gluings (D.map (.const X PUnit.unit) rfl) K
      (K := ∅) isClosed_empty (empty_subset _)
  have b₀ (m) : F₀ (1, W₀.incl₀ m) = W₀.incl₀ m :=
    r₀ 1 _ (.inr (W₀.range_union.subset (.inl ⟨m, rfl⟩)))
  have b₁ (m) : F₁ (1, W₁.incl₁ m) = W₁.incl₁ m :=
    r₁ 1 _ (W₁.range_union.subset (.inr ⟨m, rfl⟩))
  have s₀ := W₀.basepoints_subset_boundary
  have s₁ := W₁.basepoints_subset_boundary
  refine ⟨Ψ, ho, homotopicRel_of_gluing hX D
    (homotopicRel_of_moved g₀ z₀ (fun t a ha => r₀ t a (.inr (s₀ ha))) D.charMap₀ fun a =>
      (congrArg W'.charMap (k₀ a)).trans (D'.charMap₀ _))
    (homotopicRel_of_moved g₁ z₁ (fun t a ha => r₁ t a (s₁ ha)) D.charMap₁ fun a =>
      (congrArg W'.charMap (k₁ a)).trans (D'.charMap₁ _)), fun m => ?_, fun m => ?_⟩
  · exact (congrArg Ψ (D.incl₀_comp m).symm).trans ((k₀ _).trans
      ((congrArg (D'.j₀ ∘ φ₀) (b₀ m)).trans (K.incl₀_comp m)))
  · exact (congrArg Ψ (D.incl₁_comp m).symm).trans ((k₁ _).trans
      ((congrArg (D'.j₁ ∘ φ₁) (b₁ m)).trans (K.incl₁_comp m)))

end HQFT.XCobordism

end
