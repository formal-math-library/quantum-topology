/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.Pushforward
import Canon.Lemmas.KTheory.PushForward.Morita
import Canon.Lemmas.KTheory.PushForward.StablePushforward
import Canon.Lemmas.KTheory.PushForward.TrivialBundle
import Canon.Lemmas.KTheory.PushForward.ProductsAlong
import Canon.Lemmas.KTheory.FHT.PointRestrict
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Basic

/-!
# Pull-backs of Thom images

The relation between a class and the product of its push-forward with a Thom class is preserved by
pull-backs along homeomorphisms.

## Main results

* `KTheory.CompactOperatorBundle.IsBundleMap.lift`: maps of twistings to pull-backs.
* `KTheory.CompactOperatorBundle.IsThomImage.pullClass`: pull-backs of Thom images.
-/

open Topology

noncomputable section

namespace KTheory

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- The isomorphism of a Morita equivalence takes a class to the one with the same multiple. -/
theorem CompactOperatorBundle.MoritaEquivalence.exists_isProduct {G : Type} {X H₁ H₂ P₁ P₂ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
    [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
    {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G X H₂ P₂}
    (e : MoritaEquivalence σ τ) (u : σ.twistedK) :
    ∃ s, e.left.pairing.IsProduct u.1 e.left.unit.1 s ∧
      e.pairing.IsProduct (e.equiv u).1 e.left.unit.1 s :=
  ⟨(e.left.equiv u).1, (e.left.equiv_eq_iff u _).1 rfl, (e.right.equiv_eq_iff _ _).1
    (e.right.equiv.apply_symm_apply (e.left.equiv u))⟩

/-- A map of twistings to a pull-back. -/
theorem CompactOperatorBundle.IsBundleMap.lift {G X Y Z H P Q : Type*} [Group G]
    [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
    {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H Q} {f : Y → X} {F : Q → P}
    (hF : IsBundleMap σ τ f F) (b : EquivariantMap G Z X) (t : EquivariantMap G Y Z)
    (h : ∀ y, b.1 (t.1 y) = f y) :
    IsBundleMap σ (τ.pullback b) t.1
      (fun q => ⟨(t.1 (σ.proj q), F q), (h _).trans (hF.proj_map q).symm⟩) where
  continuous_map := ((t.1.continuous.comp σ.continuous_proj).prodMk hF.continuous_map).subtype_mk _
  proj_map _ := rfl
  map_act q u := Subtype.ext (Prod.ext (congrArg t.1 (σ.proj_act q u)) (hF.map_act q u))
  map_smul g q := Subtype.ext (Prod.ext ((congrArg t.1 (σ.proj_smul g q)).trans (t.2 g _))
    (hF.map_smul g q))

/-- The pull-back along the identity. -/
theorem CompactOperatorBundle.pullClass_self {G X H P : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
    (hi : IsBundleMapAlong (MonoidHom.id G) τ τ id id) (z : equivariantK0 τ.action) :
    hi.pullClass isProperMap_id continuous_id z = z := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := hi.pullClass isProperMap_id continuous_id) (ψ := AddMonoidHom.id _) fun e => ?_) z
  simp only [IsBundleMapAlong.pullClass, restrictMap_of, AddMonoidHom.id_apply]
  refine congrArg equivariantK0.of ?_
  cases e
  simp only [mapIdempotent]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply]
  ext
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
  · simp [sectionUnitMap, Unitization.algebraMap_eq_inl]
    rfl

section thom

variable {G X Z T X₀ T₀ W H P P₀ : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T]
  [TopologicalSpace X₀] [T2Space X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace T₀] [MulAction G T₀] [ContinuousSMul G T₀]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [MulAction G W]
  [ContinuousSMul G W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P₀] [MulAction G P₀]
  {τ : CompactOperatorBundle G X H P} {τ₀ : CompactOperatorBundle G X₀ H P₀}
  {q : W → ℝ} {S : SpinorModule G W q}

/-- **Thom images of push-forwards** pull back along homeomorphisms. -/
theorem CompactOperatorBundle.IsThomImage.pullClass {b : EquivariantMap G Z X}
    {a : EquivariantMap G T X} {J : EquivariantMap G T (Z × W)} (hJ : IsOpenEmbedding J.1)
    (hab : ∀ v, (compFst (V := W) b).1 (J.1 v) = a.1 v)
    {y : equivariantK0 (τ.pullback b).action} {w : equivariantK0 (τ.pullback a).action}
    (h : τ.IsThomImage b S y (τ.pushOpen a (compFst (V := W) b) J hab hJ w))
    {e : EquivariantMap G X₀ Z} (he : IsHomeomorph e.1) {F : P₀ → τ.PullbackFrames b}
    (hF : IsBundleMap τ₀ (τ.pullback b) e.1 F) {t : EquivariantMap G T₀ T} (ht : IsHomeomorph t.1)
    {i : EquivariantMap G X₀ X₀} (hi : ∀ y, i.1 y = y) (hi' : IsProperMap i.1)
    {a₀ : EquivariantMap G T₀ X₀} {j : EquivariantMap G T₀ (X₀ × W)} (hj : IsOpenEmbedding j.1)
    (hj₀ : ∀ y, (compFst (V := W) i).1 (j.1 y) = a₀.1 y)
    (htj : ∀ y, J.1 (t.1 y) = (e.1 (j.1 y).1, (j.1 y).2))
    {F₁ : τ₀.PullbackFrames a₀ → τ.PullbackFrames a}
    (hF₁ : IsBundleMap (τ₀.pullback a₀) (τ.pullback a) t.1 F₁)
    (hF' : ∀ p, (F₁ p).1.2 = (F p.1.2).1.2) :
    τ₀.IsThomImage i S (τ₀.pullbackK0 i hi' (hF.isBundleMapAlong_id.pullClass
      he.homeomorph.isProperMap continuous_id y)) (τ₀.pushOpen a₀ (compFst (V := W) i) j hj₀ hj
        (hF₁.isBundleMapAlong_id.pullClass ht.homeomorph.isProperMap continuous_id w)) := by
  let e' : EquivariantMap G (X₀ × W) (Z × W) := ⟨⟨fun y => (e.1 y.1, y.2), by fun_prop⟩,
    fun g y => Prod.ext (e.2 g y.1) rfl⟩
  have he' : IsHomeomorph e'.1 := he.prodMap IsHomeomorph.id
  have h₁ := hF.comp (τ₀.isBundleMap_pullback i)
  have h₀ := (((τ.isBundleMap_pullback b).comp hF).comp (τ₀.isBundleMap_pullback
    (compFst (V := W) i))).lift (compFst (V := W) b) e' fun y => congrArg (fun y => b.1 (e.1 y))
      (hi y.1).symm
  have h' := Pairing.IsProduct.pullClass (μ' := τ₀.scalarPairing i) h continuous_id
    h₁.isBundleMapAlong_id (he.homeomorph.isProperMap.comp hi')
    (trivialTwisting G W ℂ).isBundleMap_id.isBundleMapAlong_id isProperMap_id
    h₀.isBundleMapAlong_id he'.homeomorph.isProperMap IsHomeomorph.id rfl rfl fun p q =>
      Subtype.ext (Prod.ext
      (Prod.ext ?_ rfl) rfl)
  · rw [pullClass_self, pushOpen_eq_push, h₀.isBundleMapAlong_id.pullClass_push
      he'.homeomorph.isProperMap continuous_id hF₁.isBundleMapAlong_id ht.homeomorph.isProperMap
      (τ.isBundleMap_frameMap a (compFst (V := W) b) J hab) hJ
      (τ₀.isBundleMap_frameMap a₀ (compFst (V := W) i) j hj₀) hj ?_ ?_,
      ← hF.isBundleMapAlong_id.pullClass_pullClass he.homeomorph.isProperMap continuous_id
        (τ₀.isBundleMapAlong_pullback_id i) hi' continuous_id h₁.isBundleMapAlong_id
        (he.homeomorph.isProperMap.comp hi') continuous_id (fun _ => rfl) (fun _ => rfl),
      pullClass_pullback] at h'
    · exact h'
    · exact fun x => Subtype.ext (Prod.ext ((htj x.1.1).symm.trans
        (congrArg J.1 (hF₁.proj_map x).symm)) (hF' x).symm)
    · rintro x ⟨v, hv⟩
      obtain ⟨y, rfl⟩ := ht.surjective v
      exact ⟨y, he'.injective ((htj y).symm.trans hv)⟩
  · exact (congrArg e.1 ((hi _).symm.trans p.2)).trans (hF.proj_map p.1.2).symm

end thom

end KTheory
