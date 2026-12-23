/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.SameClass.Boundary
import Canon.Lemmas.HQFT.GCobordism.Proofs.Monoidal
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Uniqueness

/-!
# The value of a homotopy quantum field theory on a `G`-cobordism

A homotopy quantum field theory in the sense of Turaev's axioms gives a linear map to every morphism
of the category `Cob^G` between surfaces with given maps to `X`.

## Main definitions and results

* `HQFT.value H P`: the linear map of a morphism.
* `HQFT.value_comp`, `HQFT.value_cyl`, `HQFT.tensorIso_comp_value`: composites, mapping cylinders
  and disjoint unions.
-/

open scoped Manifold ContDiff
open Set CategoryTheory ComplementaryLemmas FieldTheoryResults.HQFTUnique

universe v w w'

noncomputable section

namespace HQFT

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {k : Type w'} [CommRing k] (H : HQFT.{0} X x 2 k) {M N L : XManifold.{0} X x 2}

/-- The map that a theory gives to an X-cobordism with identifications of its ends. -/
def endMap (W : XCobordism.{0} X x 2) (a : M.XHomeomorph W.xBase₀) (b : N.XHomeomorph W.xBase₁) :
    H.space M →ₗ[k] H.space N :=
  (H.act b).symm.toLinearMap ∘ₗ H.τ W ∘ₗ (H.act a).toLinearMap

/-- Equivalent X-cobordisms are X-homeomorphic after a homotopy relative to the boundary. -/
theorem GCobordism.IsEquivalent.exists_xHomeomorph (hX : IsEilenbergMacLaneOneB G X)
    {W W' : XCobordism.{0} X x 2} {a : M.XHomeomorph W.xBase₀} {b : N.XHomeomorph W.xBase₁}
    {a' : M.XHomeomorph W'.xBase₀} {b' : N.XHomeomorph W'.xBase₁}
    (h : (GCobordism.ofX W a.toHomotopy b.toHomotopy).IsEquivalent
      (.ofX W' a'.toHomotopy b'.toHomotopy)) :
    ∃ (g : C(W.W, X)) (h₀ : ∀ p ∈ W.base₀.basepoints, g (W.incl₀ p) = x)
      (h₁ : ∀ p ∈ W.base₁.basepoints, g (W.incl₁ p) = x)
      (e₀ : W.xBase₀.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₀)
      (e₁ : W.xBase₁.XHomeomorph (XCobordism.mk W.toCobordism g h₀ h₁).xBase₁)
      (F : (XCobordism.mk W.toCobordism g h₀ h₁).XHomeomorph W'),
      W.charMap.HomotopicRel g ((𝓡∂ (2 + 1)).boundary W.W) ∧
        (∀ m, e₀.toDiffeomorph m = m) ∧ (∀ m, e₁.toDiffeomorph m = m) ∧
        (∀ m, a'.toDiffeomorph m = (e₀.trans F.base₀).toDiffeomorph (a.toDiffeomorph m)) ∧
        ∀ m, b'.toDiffeomorph m = (e₁.trans F.base₁).toDiffeomorph (b.toDiffeomorph m) := by
  obtain ⟨f, ho, hg, ha, hb⟩ := GCobordism.isEquivalent_ofX_iff.1 h
  have ha : ∀ s, f (W.incl₀ (a.toDiffeomorph s)) = W'.incl₀ (a'.toDiffeomorph s) := ha
  have hb : ∀ s, f (W.incl₁ (b.toDiffeomorph s)) = W'.incl₁ (b'.toDiffeomorph s) := hb
  have hm (s) : W'.charMap (W'.incl₀ (a'.toDiffeomorph s)) =
      W.charMap (W.incl₀ (a.toDiffeomorph s)) :=
    (a'.charMap_comp s).trans (a.charMap_comp s).symm
  have hn (s) : W'.charMap (W'.incl₁ (b'.toDiffeomorph s)) =
      W.charMap (W.incl₁ (b.toDiffeomorph s)) :=
    (b'.charMap_comp s).trans (b.charMap_comp s).symm
  have h₀ (m) : W'.charMap (f (W.incl₀ m)) = W.charMap (W.incl₀ m) := by
    obtain ⟨s, rfl⟩ := a.toDiffeomorph.surjective m
    exact (congrArg W'.charMap (ha s)).trans (hm s)
  have h₁ (m) : W'.charMap (f (W.incl₁ m)) = W.charMap (W.incl₁ m) := by
    obtain ⟨s, rfl⟩ := b.toDiffeomorph.surjective m
    exact (congrArg W'.charMap (hb s)).trans (hn s)
  have hg' := FurtherTheory.GraphHQFT.homotopicRel_boundary W hX (fun m => (h₀ m).symm)
    (fun m => (h₁ m).symm) hg
  rw [W.range_union] at hg'
  let W₂ := XCobordism.mk W.toCobordism (W'.charMap.comp ⟨f, f.continuous⟩)
    (fun p hp => (h₀ p).trans (W.charMap_basepoint₀ p hp))
    fun p hp => (h₁ p).trans (W.charMap_basepoint₁ p hp)
  let e₀ : W.xBase₀.XHomeomorph W₂.xBase₀ :=
    ⟨Diffeomorph.refl _ _ _, ManifoldOrientation.isPreserving_id _, image_id _, h₀⟩
  let e₁ : W.xBase₁.XHomeomorph W₂.xBase₁ :=
    ⟨Diffeomorph.refl _ _ _, ManifoldOrientation.isPreserving_id _, image_id _, h₁⟩
  let F : W₂.XHomeomorph W' :=
    ⟨f, ho, e₀.symm.trans (a.symm.trans a'), e₁.symm.trans (b.symm.trans b'), fun m => by
      obtain ⟨s, rfl⟩ := a.toDiffeomorph.surjective m
      exact (ha s).trans (congrArg (fun s => W'.incl₀ (a'.toDiffeomorph s))
        (a.toDiffeomorph.symm_apply_apply s).symm), fun m => by
      obtain ⟨s, rfl⟩ := b.toDiffeomorph.surjective m
      exact (hb s).trans (congrArg (fun s => W'.incl₁ (b'.toDiffeomorph s))
        (b.toDiffeomorph.symm_apply_apply s).symm), fun _ => rfl⟩
  exact ⟨_, _, _, e₀, e₁, F, hg', fun _ => rfl, fun _ => rfl, fun s => congrArg a'.toDiffeomorph
    (a.toDiffeomorph.symm_apply_apply s).symm, fun s => congrArg b'.toDiffeomorph
      (b.toDiffeomorph.symm_apply_apply s).symm⟩

/-- Equivalent X-cobordisms have the same map. -/
theorem endMap_eq (hX : IsEilenbergMacLaneOneB G X) {W W' : XCobordism.{0} X x 2}
    {a : M.XHomeomorph W.xBase₀} {b : N.XHomeomorph W.xBase₁} {a' : M.XHomeomorph W'.xBase₀}
    {b' : N.XHomeomorph W'.xBase₁} (h : (GCobordism.ofX W a.toHomotopy b.toHomotopy).IsEquivalent
      (.ofX W' a'.toHomotopy b'.toHomotopy)) : H.endMap W a b = H.endMap W' a' b' := by
  obtain ⟨_, _, _, e₀, e₁, F, hg, he₀, he₁, ha, hb⟩ := h.exists_xHomeomorph hX
  have ka := (H.act_comp a (e₀.trans F.base₀) a' ha).trans
    (congrArg _ (H.act_comp e₀ F.base₀ _ fun _ => rfl))
  have kb := (H.act_comp b (e₁.trans F.base₁) b' hb).trans
    (congrArg _ (H.act_comp e₁ F.base₁ _ fun _ => rfl))
  refine LinearMap.ext fun y => (H.act b').injective ?_
  refine (LinearEquiv.congr_fun kb _).trans (Eq.trans ?_ ((H.act b').apply_symm_apply _).symm)
  refine (congrArg (fun z => H.act F.base₁ (H.act e₁ z)) ((H.act b).apply_symm_apply _)).trans ?_
  refine (congrArg (H.act F.base₁) (LinearMap.congr_fun
    (H.τ_homotopy W _ _ _ hg e₀ e₁ he₀ he₁) (H.act a y)).symm).trans ?_
  exact (LinearMap.congr_fun (H.τ_natural F) _).symm.trans
    (congrArg (H.τ W') (LinearEquiv.congr_fun ka y).symm)

open GCob

variable {E : PointedEilenbergMacLaneOne G X x}

/-- Every morphism between X-surfaces is represented by an X-cobordism with X-homeomorphisms onto
its ends. -/
theorem exists_hom_ofX (P : (of M.toHomotopy : GCob E) ⟶ of N.toHomotopy) :
    ∃ (W : XCobordism.{0} X x 2) (a : M.XHomeomorph W.xBase₀) (b : N.XHomeomorph W.xBase₁),
      hom (.ofX W a.toHomotopy b.toHomotopy) = P := by
  obtain ⟨Q, rfl⟩ := exists_hom P
  obtain ⟨h, h₀, h₁⟩ := Q.exists_rep (S := M.toHomotopy) (T := N.toHomotopy) ⟨_, rfl⟩ ⟨_, rfl⟩
  exact ⟨Q.space.rep h, ⟨Q.source.toDiffeomorph, Q.source.isPreserving,
    Q.source.image_basepoints, h₀⟩, ⟨Q.target.toDiffeomorph, Q.target.isPreserving,
    Q.target.image_basepoints, h₁⟩, congrArg hom (Q.ofX_rep h)⟩

/-- The map that a theory gives to a morphism between X-surfaces. -/
def value (P : (of M.toHomotopy : GCob E) ⟶ of N.toHomotopy) : H.space M →ₗ[k] H.space N :=
  H.endMap (exists_hom_ofX P).choose (exists_hom_ofX P).choose_spec.choose
    (exists_hom_ofX P).choose_spec.choose_spec.choose

/-- The map of the morphism of an X-cobordism. -/
theorem value_hom {W : XCobordism.{0} X x 2} (a : M.XHomeomorph W.xBase₀)
    (b : N.XHomeomorph W.xBase₁) :
    H.value (hom (.ofX W a.toHomotopy b.toHomotopy) : (of M.toHomotopy : GCob E) ⟶ _) =
      H.endMap W a b :=
  H.endMap_eq E.isEilenbergMacLaneOne
    (hom_eq_hom_iff.1 (exists_hom_ofX _).choose_spec.choose_spec.choose_spec)

/-- The map of a composite. -/
theorem value_comp (P : (of M.toHomotopy : GCob E) ⟶ of N.toHomotopy)
    (Q : (of N.toHomotopy : GCob E) ⟶ of L.toHomotopy) :
    H.value (P ≫ Q) = H.value Q ∘ₗ H.value P := by
  obtain ⟨W₀, a, b, rfl⟩ := exists_hom_ofX P
  obtain ⟨W₁, b', c, rfl⟩ := exists_hom_ofX Q
  obtain ⟨W, ⟨D⟩⟩ := FieldTheoryResults.HQFTUnique.exists_gluing _ _ (b.symm.trans b')
  have hD : (GCobordism.ofX W₀ a.toHomotopy b.toHomotopy).IsGluing
      (.ofX W₁ b'.toHomotopy c.toHomotopy)
      (.ofX W (a.trans D.base₀).toHomotopy (c.trans D.base₁).toHomotopy) :=
    GCobordism.isGluing_ofX D (fun t => congrArg b'.toDiffeomorph
      (b.toDiffeomorph.symm_apply_apply t)) (fun _ => rfl) fun _ => rfl
  rw [hom_comp_hom hD, value_hom, value_hom, value_hom]
  refine LinearMap.ext fun y => (H.act (c.trans D.base₁)).symm_apply_eq.2 ?_
  refine (congrArg (H.τ W) (LinearEquiv.congr_fun (H.act_comp a D.base₀ _ fun _ => rfl) y)).trans
    ((LinearMap.congr_fun (H.τ_gluing _ D) (H.act a y)).trans
      (Eq.trans ?_ (LinearEquiv.congr_fun (H.act_comp c D.base₁ _ fun _ => rfl) _).symm))
  refine congrArg (H.act D.base₁) (Eq.trans ?_ ((H.act c).apply_symm_apply _).symm)
  exact congrArg (H.τ W₁) ((LinearEquiv.congr_fun (H.act_comp b.symm b' _ fun _ => rfl) _).trans
    (congrArg (H.act b') (act_symm_apply H b _)))

/-- The map of a mapping cylinder. -/
theorem value_cyl (f : M.XHomeomorph N) :
    H.value (cyl f.toHomotopy : (of M.toHomotopy : GCob E) ⟶ _) = (H.act f).toLinearMap := by
  have h : (cyl f.toHomotopy : (of M.toHomotopy : GCob E) ⟶ _) =
      hom (.ofX N.cylinderCobordism f.toHomotopy (XManifold.XHomeomorph.refl N).toHomotopy) :=
    (hom_cylinder (M := N) fun _ => rfl).symm
  rw [h]
  refine (H.value_hom (W := N.cylinderCobordism) f (.refl N)).trans (LinearMap.ext fun y => ?_)
  refine (H.act (.refl N)).symm_apply_eq.2 ((τ_cylinderCobordism H N _).trans ?_)
  exact (act_eq_refl H (.refl N) (fun _ => rfl) _).symm

variable {M' N' : XManifold.{0} X x 2}

/-- The map of a disjoint union. -/
theorem tensorIso_comp_value (P : (of M.toHomotopy : GCob E) ⟶ of N.toHomotopy)
    (Q : (of M'.toHomotopy : GCob E) ⟶ of N'.toHomotopy) :
    (H.tensorIso (DisjointSum.union N N')).toLinearMap ∘ₗ
        H.value (M := DisjointSum.sum M M') (N := DisjointSum.sum N N') (GCob.union P Q) =
      TensorProduct.map (H.value P) (H.value Q) ∘ₗ
        (H.tensorIso (DisjointSum.union M M')).toLinearMap := by
  obtain ⟨W, a, b, rfl⟩ := exists_hom_ofX P
  obtain ⟨W', a', b', rfl⟩ := exists_hom_ofX Q
  let D := sumCobordismUnion W W'
  let c : (DisjointSum.sum M M').XHomeomorph (sumCobordism W W').xBase₀ :=
    ⟨_, (DisjointSum.map a a').isPreserving, (DisjointSum.map a a').image_basepoints, by
      rintro (m | m)
      exacts [a.charMap_comp m, a'.charMap_comp m]⟩
  let d : (DisjointSum.sum N N').XHomeomorph (sumCobordism W W').xBase₁ :=
    ⟨_, (DisjointSum.map b b').isPreserving, (DisjointSum.map b b').image_basepoints, by
      rintro (m | m)
      exacts [b.charMap_comp m, b'.charMap_comp m]⟩
  have h : GCob.union (hom (.ofX W a.toHomotopy b.toHomotopy))
      (hom (.ofX W' a'.toHomotopy b'.toHomotopy)) =
        (hom (.ofX (sumCobordism W W') c.toHomotopy d.toHomotopy) :
          (of (DisjointSum.sum M M').toHomotopy : GCob E) ⟶ of (DisjointSum.sum N N').toHomotopy) :=
    rfl
  rw [h, value_hom, value_hom, value_hom]
  have hc := H.tensorIso_natural (DisjointSum.union M M') D.base₀ a a' c (fun _ => rfl) fun _ => rfl
  have hd := H.tensorIso_natural (DisjointSum.union N N') D.base₁ b b' d (fun _ => rfl) fun _ => rfl
  refine LinearMap.ext fun y => (TensorProduct.congr (H.act b) (H.act b')).injective ?_
  refine (LinearMap.congr_fun hd _).symm.trans ?_
  refine (congrArg (H.tensorIso D.base₁) ((H.act d).apply_symm_apply _)).trans
    ((LinearMap.congr_fun (H.τ_disjointUnion D) _).trans ((congrArg (TensorProduct.map (H.τ W)
      (H.τ W')) (LinearMap.congr_fun hc y)).trans ?_))
  have e : TensorProduct.map (H.act b).toLinearMap (H.act b').toLinearMap ∘ₗ
      TensorProduct.map (H.endMap W a b) (H.endMap W' a' b') =
        TensorProduct.map (H.τ W) (H.τ W') ∘ₗ
          TensorProduct.map (H.act a).toLinearMap (H.act a').toLinearMap := by
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp]
    exact congrArg₂ TensorProduct.map (LinearMap.ext fun _ => (H.act b).apply_symm_apply _)
      (LinearMap.ext fun _ => (H.act b').apply_symm_apply _)
  exact (LinearMap.congr_fun e _).symm

end HQFT

end
