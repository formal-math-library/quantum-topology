/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Homeomorphs

/-!
# Cobordisms between `G`-surfaces

Let `X` be a space with a base point `x`, for example a `K(G, 1)`.  A `G`-surface is a closed
oriented surface with one base point on every component and a homotopy class of maps of pairs to
`(X, x)`; it is a `HQFT.HomotopyXManifold` of dimension two.  A `G`-cobordism from `S` to `T` has
three parts: a compact oriented manifold with a base point on each component of its boundary, a
class of maps of pairs to `(X, x)`, and an isomorphism from `(-S) ⊔ T` to the boundary with the
restricted class.  Two of them represent the same morphism when some orientation-preserving
diffeomorphism is compatible with all three.

## Main definitions and results

* `HQFT.GCobordism S T`: the `G`-cobordisms from `S` to `T`.
* `HQFT.GCobordism.IsEquivalent`: they represent the same morphism.  This is an equivalence
  relation.
* `HQFT.GCobordism.exists_ofX`, `HQFT.GCobordism.isEquivalent_ofX_iff`: the same in terms of maps
  instead of homotopy classes.

## See more

* V. Turaev, A. Virelizier, *On 3-dimensional homotopy quantum field theory III*, §4.1.
-/

open scoped Manifold ContDiff
open Set

universe u v

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}

/-- A homotopy relative to a set, precomposed with a map into it. -/
theorem _root_.ContinuousMap.HomotopicRel.comp_mapsTo {M N Y : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace Y] {S : Set M} {T : Set N} {g g' : C(N, Y)}
    (h : g.HomotopicRel g' T) {f : C(M, N)} (hf : MapsTo f S T) :
    (g.comp f).HomotopicRel (g'.comp f) S :=
  h.map fun F => ⟨F.toHomotopy.compContinuousMap f, fun t _ hp => F.eq_fst t (hf hp)⟩

/-- Precomposition of classes with a composite. -/
theorem BasedMap.HomotopyClass.comap_comap {M N L : Type*} [TopologicalSpace M]
    [TopologicalSpace N] [TopologicalSpace L] {S : Set M} {T : Set N} {U : Set L} {f : C(M, N)}
    {g : C(N, L)} (hf : MapsTo f S T) (hg : MapsTo g T U) (G : HomotopyClass X x L U) :
    (G.comap g hg).comap f hf = G.comap (g.comp f) (hg.comp hf) := by
  obtain ⟨G⟩ := G
  rfl

/-- Precomposition of classes with the identity. -/
theorem BasedMap.HomotopyClass.comap_of_eq_id {M : Type*} [TopologicalSpace M] {S : Set M}
    {f : C(M, M)} (hf : MapsTo f S S) (h : ∀ m, f m = m) (G : HomotopyClass X x M S) :
    G.comap f hf = G := by
  obtain rfl : f = ContinuousMap.id M := ContinuousMap.ext h
  obtain ⟨G⟩ := G
  rfl

namespace HomotopyXManifold.XHomeomorph

variable {M N L : HomotopyXManifold.{u} X x n}

/-- X-homeomorphisms with the same underlying map are equal. -/
theorem ext_apply {f g : M.XHomeomorph N} (h : ∀ m, f.toDiffeomorph m = g.toDiffeomorph m) :
    f = g := by
  obtain ⟨f, _, _, _⟩ := f
  obtain ⟨g, _, _, _⟩ := g
  obtain rfl : f = g := Diffeomorph.ext h
  rfl

/-- The identity of a homotopy X-manifold. -/
def refl (M : HomotopyXManifold.{u} X x n) : M.XHomeomorph M where
  toDiffeomorph := Diffeomorph.refl (𝓡 n) M.M ∞
  isPreserving := ManifoldOrientation.isPreserving_id M.orientation
  image_basepoints := image_id _
  charClass_comp := BasedMap.HomotopyClass.comap_of_eq_id _ (fun _ => rfl) _

/-- The inverse of an X-homeomorphism. -/
def symm (f : M.XHomeomorph N) : N.XHomeomorph M where
  toDiffeomorph := f.toDiffeomorph.symm
  isPreserving := f.isPreserving.symm (by simp) f.toDiffeomorph
  image_basepoints := by
    rw [← f.image_basepoints, image_image]
    simp
  charClass_comp := by
    conv_lhs => rw [← f.charClass_comp]
    rw [BasedMap.HomotopyClass.comap_comap]
    exact BasedMap.HomotopyClass.comap_of_eq_id _ f.toDiffeomorph.apply_symm_apply _

/-- The composite of X-homeomorphisms. -/
def trans (f : M.XHomeomorph N) (g : N.XHomeomorph L) : M.XHomeomorph L where
  toDiffeomorph := f.toDiffeomorph.trans g.toDiffeomorph
  isPreserving := g.isPreserving.comp f.isPreserving
    (fun _ => g.toDiffeomorph.mdifferentiable (by simp) _)
    fun _ => f.toDiffeomorph.mdifferentiable (by simp) _
  image_basepoints := by
    rw [Diffeomorph.coe_trans, image_comp, f.image_basepoints, g.image_basepoints]
  charClass_comp := by
    rw [← f.charClass_comp, ← g.charClass_comp, BasedMap.HomotopyClass.comap_comap]
    rfl

end HomotopyXManifold.XHomeomorph

/-- An X-homeomorphism of X-manifolds as one of homotopy X-manifolds. -/
def XManifold.XHomeomorph.toHomotopy {M N : XManifold.{u} X x n} (f : M.XHomeomorph N) :
    M.toHomotopy.XHomeomorph N.toHomotopy where
  toDiffeomorph := f.toDiffeomorph
  isPreserving := f.isPreserving
  image_basepoints := f.image_basepoints
  charClass_comp := congrArg BasedMap.HomotopyClass.mk
    (Subtype.ext (ContinuousMap.ext f.charMap_comp))

/-- The homotopy X-cobordism `(W, [g])` of an X-cobordism `(W, g)`. -/
def XCobordism.toHomotopy (W : XCobordism.{u} X x n) : HomotopyXCobordism.{u} X x n :=
  { W with
    charClass := BasedMap.HomotopyClass.mk ⟨W.charMap, by
      rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      exacts [W.charMap_basepoint₀ p hp, W.charMap_basepoint₁ p hp]⟩ }

/-- The base points `(∂W)_•` of a homotopy X-cobordism. -/
def HomotopyXCobordism.basepoints (W : HomotopyXCobordism.{u} X x n) : Set W.W :=
  W.incl₀ '' W.base₀.basepoints ∪ W.incl₁ '' W.base₁.basepoints

/-- A `G`-cobordism `(M, g, h)` from `S` to `T`. -/
structure GCobordism (S T : HomotopyXManifold.{u} X x n) where
  /-- The manifold `M` with its homotopy class `g` of maps. -/
  space : HomotopyXCobordism.{u} X x n
  /-- The identification `h` on `S`. -/
  source : S.XHomeomorph space.hBase₀
  /-- The identification `h` on `T`. -/
  target : T.XHomeomorph space.hBase₁

namespace GCobordism

variable {S T U : HomotopyXManifold.{u} X x n}

/-- Two `G`-cobordisms represent the same morphism. -/
def IsEquivalent (M M' : GCobordism S T) : Prop :=
  ∃ (f : M.space.W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ M'.space.W)
    (hf : f '' M.space.basepoints = M'.space.basepoints),
    M.space.orientation.IsPreserving M'.space.orientation f ∧
    M'.space.charClass.comap ⟨f, f.continuous⟩ (mapsTo_iff_image_subset.2 hf.subset) =
      M.space.charClass ∧
    (∀ s, f (M.space.incl₀ (M.source.toDiffeomorph s)) =
      M'.space.incl₀ (M'.source.toDiffeomorph s)) ∧
    ∀ t, f (M.space.incl₁ (M.target.toDiffeomorph t)) =
      M'.space.incl₁ (M'.target.toDiffeomorph t)

/-- The `G`-cobordism of an X-cobordism with identifications of its ends. -/
def ofX (W : XCobordism.{u} X x n) (a : S.XHomeomorph W.xBase₀.toHomotopy)
    (b : T.XHomeomorph W.xBase₁.toHomotopy) : GCobordism S T :=
  ⟨W.toHomotopy, a, b⟩

/-- The identification of `S` with the end of a representative. -/
def sourceAt (M : GCobordism S T) (g : M.space.charClass.Rep) :
    S.XHomeomorph (M.space.rep g).xBase₀.toHomotopy where
  toDiffeomorph := M.source.toDiffeomorph
  isPreserving := M.source.isPreserving
  image_basepoints := M.source.image_basepoints
  charClass_comp := (congrArg (fun A => BasedMap.HomotopyClass.comap _ _
    (BasedMap.HomotopyClass.comap _ _ A)) g.2).trans M.source.charClass_comp

/-- The identification of `T` with the end of a representative. -/
def targetAt (M : GCobordism S T) (g : M.space.charClass.Rep) :
    T.XHomeomorph (M.space.rep g).xBase₁.toHomotopy where
  toDiffeomorph := M.target.toDiffeomorph
  isPreserving := M.target.isPreserving
  image_basepoints := M.target.image_basepoints
  charClass_comp := (congrArg (fun A => BasedMap.HomotopyClass.comap _ _
    (BasedMap.HomotopyClass.comap _ _ A)) g.2).trans M.target.charClass_comp

/-- A `G`-cobordism is that of each of its representatives. -/
theorem ofX_rep (M : GCobordism S T) (g : M.space.charClass.Rep) :
    ofX (M.space.rep g) (M.sourceAt g) (M.targetAt g) = M := by
  have h (W : Cobordism.{u} n)
      (g : BasedMap X x W.W (W.incl₀ '' W.base₀.basepoints ∪ W.incl₁ '' W.base₁.basepoints))
      {A} (h : BasedMap.HomotopyClass.mk g = A)
      (a : S.XHomeomorph (HomotopyXCobordism.mk W A).hBase₀)
      (b : T.XHomeomorph (HomotopyXCobordism.mk W A).hBase₁) :
      ofX ((HomotopyXCobordism.mk W A).rep ⟨g, h⟩) (sourceAt ⟨_, a, b⟩ ⟨g, h⟩)
        (targetAt ⟨_, a, b⟩ ⟨g, h⟩) = ⟨_, a, b⟩ := by
    subst h
    rfl
  exact h M.space.toCobordism g.1 g.2 M.source M.target

/-- Every `G`-cobordism is that of an X-cobordism. -/
theorem exists_ofX (M : GCobordism S T) : ∃ W a b, ofX W a b = M := by
  obtain ⟨g, hg⟩ := Quotient.exists_rep M.space.charClass
  exact ⟨_, _, _, M.ofX_rep ⟨g, hg⟩⟩

variable {W W' : XCobordism.{u} X x n} {a : S.XHomeomorph W.xBase₀.toHomotopy}
  {b : T.XHomeomorph W.xBase₁.toHomotopy} {a' : S.XHomeomorph W'.xBase₀.toHomotopy}
  {b' : T.XHomeomorph W'.xBase₁.toHomotopy}

/-- The image of the base points of an end. -/
theorem image_end {R A A' B B' : Type*} {r : R → A} {r' : R → A'} {i : A → B} {i' : A' → B'}
    {f : B → B'} {P : Set R} {Q : Set A} {Q' : Set A'} (hQ : r '' P = Q) (hQ' : r' '' P = Q')
    (h : ∀ s, f (i (r s)) = i' (r' s)) : f '' (i '' Q) = i' '' Q' := by
  rw [← hQ, ← hQ', image_image, image_image, image_image]
  exact image_congr fun s _ => h s

/-- Two X-cobordisms represent the same morphism exactly when a diffeomorphism keeps the
identifications of the ends and the maps up to homotopy. -/
theorem isEquivalent_ofX_iff : (ofX W a b).IsEquivalent (ofX W' a' b') ↔
    ∃ f : W.W ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ W'.W, W.orientation.IsPreserving W'.orientation f ∧
      W.charMap.HomotopicRel (W'.charMap.comp ⟨f, f.continuous⟩) W.basepoints ∧
      (∀ s, f (W.incl₀ (a.toDiffeomorph s)) = W'.incl₀ (a'.toDiffeomorph s)) ∧
      ∀ t, f (W.incl₁ (b.toDiffeomorph t)) = W'.incl₁ (b'.toDiffeomorph t) := by
  constructor
  · rintro ⟨f, hf, ho, hg, ha, hb⟩
    exact ⟨f, ho, (Quotient.exact hg).symm, ha, hb⟩
  · rintro ⟨f, ho, hg, ha, hb⟩
    exact ⟨f, (image_union _ _ _).trans (congrArg₂ (· ∪ ·)
      (image_end a.image_basepoints a'.image_basepoints ha)
      (image_end b.image_basepoints b'.image_basepoints hb)), ho, Quotient.sound hg.symm, ha, hb⟩

/-- A `G`-cobordism is equivalent to itself. -/
theorem IsEquivalent.refl (M : GCobordism S T) : M.IsEquivalent M := by
  obtain ⟨W, a, b, rfl⟩ := M.exists_ofX
  exact isEquivalent_ofX_iff.2 ⟨Diffeomorph.refl _ _ _, ManifoldOrientation.isPreserving_id _,
    .refl _, fun _ => rfl, fun _ => rfl⟩

/-- The equivalence of `G`-cobordisms is symmetric. -/
theorem IsEquivalent.symm {M M' : GCobordism S T} (h : M.IsEquivalent M') : M'.IsEquivalent M := by
  obtain ⟨W, a, b, rfl⟩ := M.exists_ofX
  obtain ⟨W', a', b', rfl⟩ := M'.exists_ofX
  obtain ⟨f, ho, hg, ha, hb⟩ := isEquivalent_ofX_iff.1 h
  have hs (s : S.M) : f.symm (W'.incl₀ (a'.toDiffeomorph s)) = W.incl₀ (a.toDiffeomorph s) :=
    f.toEquiv.symm_apply_eq.2 (ha s).symm
  have ht (t : T.M) : f.symm (W'.incl₁ (b'.toDiffeomorph t)) = W.incl₁ (b.toDiffeomorph t) :=
    f.toEquiv.symm_apply_eq.2 (hb t).symm
  refine isEquivalent_ofX_iff.2 ⟨f.symm, ho.symm (by simp) f, ?_, hs, ht⟩
  have hB : f.symm '' W'.basepoints = W.basepoints := (image_union _ _ _).trans
    (congrArg₂ (· ∪ ·) (image_end a'.image_basepoints a.image_basepoints hs)
      (image_end b'.image_basepoints b.image_basepoints ht))
  convert hg.symm.comp_mapsTo (f := ⟨f.symm, f.symm.continuous⟩)
    (mapsTo_iff_image_subset.2 hB.subset)
  exact ContinuousMap.ext fun w => congrArg W'.charMap (f.apply_symm_apply w).symm

/-- The equivalence of `G`-cobordisms is transitive. -/
theorem IsEquivalent.trans {M M' M'' : GCobordism S T} (h : M.IsEquivalent M')
    (h' : M'.IsEquivalent M'') : M.IsEquivalent M'' := by
  obtain ⟨W, a, b, rfl⟩ := M.exists_ofX
  obtain ⟨W', a', b', rfl⟩ := M'.exists_ofX
  obtain ⟨W'', a'', b'', rfl⟩ := M''.exists_ofX
  obtain ⟨f, ho, hg, ha, hb⟩ := isEquivalent_ofX_iff.1 h
  obtain ⟨f', ho', hg', ha', hb'⟩ := isEquivalent_ofX_iff.1 h'
  have hB : f '' W.basepoints = W'.basepoints := (image_union _ _ _).trans
    (congrArg₂ (· ∪ ·) (image_end a.image_basepoints a'.image_basepoints ha)
      (image_end b.image_basepoints b'.image_basepoints hb))
  exact isEquivalent_ofX_iff.2 ⟨f.trans f', ho'.comp ho
    (fun _ => f'.mdifferentiable (by simp) _) fun _ => f.mdifferentiable (by simp) _,
    hg.trans (hg'.comp_mapsTo (f := ⟨f, f.continuous⟩) (mapsTo_iff_image_subset.2 hB.subset)),
    fun s => (congrArg f' (ha s)).trans (ha' s), fun t => (congrArg f' (hb t)).trans (hb' t)⟩

end GCobordism

end HQFT

end
