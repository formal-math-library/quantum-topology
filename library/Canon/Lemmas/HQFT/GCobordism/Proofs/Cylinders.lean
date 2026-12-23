/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.AbsorbCylinder
import Canon.Lemmas.HQFT.GCobordism.Proofs.Composition
import Canon.Lemmas.HQFT.GCobordism.Proofs.Regroup
import Canon.Lemmas.HQFT.StateSum.Cylinder.Stack

/-!
# Cylinders as `G`-cobordisms

## Main definitions and results

* `HQFT.GCobordism.cylinder a b`: a cylinder with identifications of its ends.
* `HQFT.GCobordism.exists_isGluing_cylinder_left`, `HQFT.GCobordism.exists_isGluing_cylinder_right`:
  a cobordism absorbs cylinders.
* `HQFT.GCobordism.exists_isGluing_assoc`: gluing is associative up to equivalence.
-/

open scoped Manifold ContDiff
open Set

universe v w

noncomputable section

namespace HQFT.GCobordism

variable {X : Type v} [TopologicalSpace X] {x : X} {G : Type w} [Group G]
  {R S T U : HomotopyXManifold.{0} X x 2} {M N : XManifold.{0} X x 2}

/-- The cylinder over an X-surface with identifications of its ends. -/
def cylinder (a : S.XHomeomorph M.toHomotopy) (b : T.XHomeomorph M.toHomotopy) : GCobordism S T :=
  ofX M.cylinderCobordism a b

/-- **Cylinders with the same change of ends** represent the same morphism. -/
theorem isEquivalent_cylinder {a : S.XHomeomorph M.toHomotopy} {b : T.XHomeomorph M.toHomotopy}
    {a' : S.XHomeomorph N.toHomotopy} {b' : T.XHomeomorph N.toHomotopy}
    (h : ∀ s, b.toDiffeomorph.symm (a.toDiffeomorph s) =
      b'.toDiffeomorph.symm (a'.toDiffeomorph s)) :
    (cylinder a b).IsEquivalent (cylinder a' b') := by
  let e := a.symm.trans a'
  let f := XManifold.cylinderMap (XCobordism.bareXHomeomorph e)
  have hg : M.charMap.HomotopicRel (N.charMap.comp ⟨e.toDiffeomorph, e.toDiffeomorph.continuous⟩)
    M.basepoints := (Quotient.exact e.charClass_comp).symm
  let q : C(InstantonFloer.OrientedCylinder.Space 2 M.M, M.M) :=
    ⟨fun p => (Manifold.ProdOverHalfSpace.toProd p).2,
      continuous_snd.comp (Manifold.ModelChange.homeomorph _ _ _).symm.continuous⟩
  have hq : MapsTo q M.cylinderCobordism.basepoints M.basepoints := by
    rintro _ (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
    exacts [hm, hm]
  refine isEquivalent_ofX_iff.2 ⟨f.toDiffeomorph, f.isPreserving, hg.comp_mapsTo hq,
    fun s => ?_, fun t => ?_⟩
  · exact (f.incl₀_comp _).trans (congrArg (fun s => N.cylinderCobordism.incl₀ (a'.toDiffeomorph s))
      (a.toDiffeomorph.symm_apply_apply s))
  · refine (f.incl₁_comp _).trans (congrArg N.cylinderCobordism.incl₁ ?_)
    have h := h (a.toDiffeomorph.symm (b.toDiffeomorph t))
    rw [a.toDiffeomorph.apply_symm_apply, b.toDiffeomorph.symm_apply_apply] at h
    exact ((congrArg b'.toDiffeomorph h).trans (b'.toDiffeomorph.apply_symm_apply _)).symm

/-- A change of the map by a homotopy relative to the boundary gives an equivalent cobordism. -/
theorem isEquivalent_of_homotopicRel {W : XCobordism.{0} X x 2} {u : C(W.W, X)}
    {h₀ : ∀ p ∈ W.base₀.basepoints, u (W.incl₀ p) = x}
    {h₁ : ∀ p ∈ W.base₁.basepoints, u (W.incl₁ p) = x}
    (hu : u.HomotopicRel W.charMap ((𝓡∂ (2 + 1)).boundary W.W))
    {a : S.XHomeomorph (XCobordism.mk W.toCobordism u h₀ h₁).xBase₀.toHomotopy}
    {b : T.XHomeomorph (XCobordism.mk W.toCobordism u h₀ h₁).xBase₁.toHomotopy}
    {a' : S.XHomeomorph W.xBase₀.toHomotopy} {b' : T.XHomeomorph W.xBase₁.toHomotopy}
    (ha : ∀ s, a.toDiffeomorph s = a'.toDiffeomorph s)
    (hb : ∀ t, b.toDiffeomorph t = b'.toDiffeomorph t) :
    (ofX _ a b).IsEquivalent (ofX W a' b') :=
  isEquivalent_ofX_iff.2 ⟨Diffeomorph.refl _ _ _, ManifoldOrientation.isPreserving_id _,
    hu.map fun F => ⟨F.toHomotopy, fun t _ hy => F.eq_fst t (W.basepoints_subset_boundary hy)⟩,
    fun s => congrArg W.incl₀ (ha s), fun t => congrArg W.incl₁ (hb t)⟩

/-- **Absorbing a cylinder at the source.** -/
theorem exists_isGluing_cylinder_left (W : XCobordism.{0} X x 2)
    (r : R.XHomeomorph W.xBase₀.toHomotopy) (s : S.XHomeomorph W.xBase₀.toHomotopy)
    (t : T.XHomeomorph W.xBase₁.toHomotopy) :
    ∃ P, (cylinder r s).IsGluing (ofX W s t) P ∧ P.IsEquivalent (ofX W r t) := by
  obtain ⟨u, h₀, h₁, D, k₀, k₁, hu⟩ := W.exists_absorbed₀
  have b₀ (m) : D.base₀.toDiffeomorph m = m :=
    W.isClosedEmbedding₀.injective ((D.incl₀_comp m).symm.trans (k₀ m))
  have b₁ (m) : D.base₁.toDiffeomorph m = m :=
    W.isClosedEmbedding₁.injective ((D.incl₁_comp m).symm.trans (k₁ m))
  exact ⟨_, isGluing_ofX (a' := r.trans D.base₀.toHomotopy) (c' := t.trans D.base₁.toHomotopy) D
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    isEquivalent_of_homotopicRel hu (fun _ => b₀ _) fun _ => b₁ _⟩

/-- **Absorbing a cylinder at the target.** -/
theorem exists_isGluing_cylinder_right (W : XCobordism.{0} X x 2)
    (r : R.XHomeomorph W.xBase₁.toHomotopy) (s : S.XHomeomorph W.xBase₀.toHomotopy)
    (t : T.XHomeomorph W.xBase₁.toHomotopy) :
    ∃ P, (ofX W s t).IsGluing (cylinder t r) P ∧ P.IsEquivalent (ofX W s r) := by
  obtain ⟨u, h₀, h₁, D, k₀, k₁, hu⟩ := W.exists_absorbed₁
  have b₀ (m) : D.base₀.toDiffeomorph m = m :=
    W.isClosedEmbedding₀.injective ((D.incl₀_comp m).symm.trans (k₀ m))
  have b₁ (m) : D.base₁.toDiffeomorph m = m :=
    W.isClosedEmbedding₁.injective ((D.incl₁_comp m).symm.trans (k₁ m))
  exact ⟨_, isGluing_ofX (a' := s.trans D.base₀.toHomotopy) (c' := r.trans D.base₁.toHomotopy) D
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    isEquivalent_of_homotopicRel hu (fun _ => b₀ _) fun _ => b₁ _⟩

/-- **Gluing is associative** on suitable representatives. -/
theorem exists_isGluing_assoc (M : GCobordism R S) (N : GCobordism S T) (P : GCobordism T U) :
    ∃ A B Q Q', M.IsGluing N A ∧ A.IsGluing P Q ∧ N.IsGluing P B ∧ M.IsGluing B Q' ∧
      Q'.IsEquivalent Q := by
  obtain ⟨g₀, hg₀⟩ := Quotient.exists_rep R.charClass
  obtain ⟨g₁, hg₁⟩ := Quotient.exists_rep S.charClass
  obtain ⟨g₂, hg₂⟩ := Quotient.exists_rep T.charClass
  obtain ⟨g₃, hg₃⟩ := Quotient.exists_rep U.charClass
  obtain ⟨h, -, hh⟩ := M.exists_rep ⟨g₀, hg₀⟩ ⟨g₁, hg₁⟩
  obtain ⟨k, hk, hk'⟩ := N.exists_rep ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
  obtain ⟨l, hl, -⟩ := P.exists_rep ⟨g₂, hg₂⟩ ⟨g₃, hg₃⟩
  obtain ⟨f₀, hf₀⟩ := M.exists_seam N hh hk
  obtain ⟨f, hf⟩ := N.exists_seam P hk' hl
  obtain ⟨A, ⟨D₀⟩⟩ := FieldTheoryResults.HQFTUnique.exists_gluing _ _ f₀
  obtain ⟨B, ⟨D⟩⟩ := FieldTheoryResults.HQFTUnique.exists_gluing _ _ f
  have hf₁ (m) : (D₀.base₁.symm.trans f).toDiffeomorph (D₀.base₁.toDiffeomorph m) =
      f.toDiffeomorph m :=
    congrArg f.toDiffeomorph (D₀.base₁.toDiffeomorph.symm_apply_apply m)
  obtain ⟨Q, ⟨D₁⟩⟩ := FieldTheoryResults.HQFTUnique.exists_gluing A _ (D₀.base₁.symm.trans f)
  obtain ⟨u, h₀, h₁, K, k₀, k₁, hu⟩ := D₀.exists_regroup D₁ D hf₁
  refine ⟨ofX A ((M.sourceAt h).trans D₀.base₀.toHomotopy)
      ((N.targetAt k).trans D₀.base₁.toHomotopy),
    ofX B ((N.sourceAt k).trans D.base₀.toHomotopy) ((P.targetAt l).trans D.base₁.toHomotopy),
    ofX Q (((M.sourceAt h).trans D₀.base₀.toHomotopy).trans D₁.base₀.toHomotopy)
      ((P.targetAt l).trans D₁.base₁.toHomotopy),
    ofX _ ((M.sourceAt h).trans K.base₀.toHomotopy)
      (((P.targetAt l).trans D.base₁.toHomotopy).trans K.base₁.toHomotopy),
    ⟨h, k, ⟨_, rfl⟩, f₀, D₀, hf₀, fun _ => rfl, fun _ => rfl⟩,
    ⟨⟨_, rfl⟩, l, ⟨_, rfl⟩, _, D₁, fun t => (hf₁ _).trans (hf t), fun _ => rfl, fun _ => rfl⟩,
    ⟨k, l, ⟨_, rfl⟩, f, D, hf, fun _ => rfl, fun _ => rfl⟩,
    ⟨h, ⟨_, rfl⟩, ⟨_, rfl⟩, _, K, fun t => congrArg D.base₀.toDiffeomorph (hf₀ t),
      fun _ => rfl, fun _ => rfl⟩,
    isEquivalent_of_homotopicRel hu (fun _ => k₀ _) fun _ => k₁ _⟩

end HQFT.GCobordism

end
