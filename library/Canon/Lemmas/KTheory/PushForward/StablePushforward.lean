/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.CommonMultiples
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Universal

/-!
# Push-forwards through a stable isomorphism

If two twistings of a tube become isomorphic after a multiplication with a twisting of the point,
push-forwards through this isomorphism are push-forwards for the multiplied twistings.

## Main results

* `KTheory.CompactOperatorBundle.exists_pushforward_of_stable`: push-forwards for the multiples.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G X Y T V V' H H₀ K₁ K₂ P A Q R : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace T] [MulAction G T] [ContinuousSMul G T]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V]
  [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V'] [T2Space V'] [MulAction G V']
  [ContinuousSMul G V']
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [Nontrivial H₀]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [Nontrivial K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [Nontrivial K₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace A] [MulAction G A]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace R] [MulAction G R]
  {τ : CompactOperatorBundle G X H P} {α : CompactOperatorBundle G Y H₀ A}
  {E : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K₁ Q}
  {ρ : CompactOperatorBundle G T K₂ R}
  {q : V → ℝ} {q' : V' → ℝ} {S : SpinorModule G V q} {S' : SpinorModule G V' q'}

/-- **Push-forwards through a stable isomorphism** of the twistings on a tube are push-forwards
through an isomorphism of multiples of the twistings. -/
theorem exists_pushforward_of_stable {i : EquivariantMap G X X} (hi : IsProperMap i.1)
    {j : EquivariantMap G (Y × V) (X × V')} (hj : IsOpenEmbedding j.1)
    {a : EquivariantMap G (Y × V) X} (ha : ∀ y, (compFst (V := V') i).1 (j.1 y) = a.1 y)
    {t : EquivariantMap G (Y × V) T} (ht : IsHomeomorph t.1)
    (L : Pairing (α.prodSpace V) E ρ (t.compMap EquivariantMap.fst))
    (M : Pairing (τ.pullback a) E ρ (t.compMap EquivariantMap.fst))
    {e x u s w y} (hy : τ.augmentation y = 0)
    (hu : (α.prodPairing V).IsProduct x S.thomClass u) (hs : L.IsProduct u e s)
    (hw : M.IsProduct w e s)
    (hv : τ.IsThomImage i S' (τ.pullbackK0 i hi y) (τ.pushOpen a (compFst (V := V') i) j ha hj w)) :
    ∃ (P₂ : Type) (_ : TopologicalSpace P₂) (_ : MulAction G P₂)
      (τ₂ : CompactOperatorBundle G X K₂ P₂) (A₂ : Type) (_ : TopologicalSpace A₂)
      (_ : MulAction G A₂) (α₂ : CompactOperatorBundle G Y K₂ A₂)
      (ν₂ : Pairing τ E τ₂ EquivariantMap.fst) (μ₂ : Pairing α E α₂ EquivariantMap.fst)
      (x₂ : equivariantK0 α₂.action) (y₂ : equivariantK0 τ₂.action)
      (z : equivariantK0 (τ₂.pullback (compFst (V := V') i)).action),
      μ₂.IsProduct x e x₂ ∧ ν₂.IsProduct y e y₂ ∧
      (∃ κ, τ₂.IsTubularPushforward (compFst (V := V') i) j hj κ S x₂ z) ∧
      τ₂.IsThomImage i S' (τ₂.pullbackK0 i hi y₂) z := by
  have hfst : ∀ {Z : Type} [TopologicalSpace Z] [MulAction G Z], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (Z × WithTrivialAction G PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z _).isHomeomorph
  have hL : IsHomeomorph (t.compMap (EquivariantMap.fst :
    EquivariantMap G ((Y × V) × WithTrivialAction G PUnit.{1}) (Y × V))).1 := ht.comp hfst
  have hid : IsHomeomorph (ContinuousMap.id (Y × V)) := IsHomeomorph.id
  obtain ⟨P₂, _, _, τ₂, ⟨ν'⟩⟩ := exists_pairing_of_tensor τ E M.inner_tensor M.dense_tensor
    EquivariantMap.fst hfst
  obtain ⟨ν₂, hν₂⟩ := ν'.exists_tensor_eq M.inner_tensor M.dense_tensor
  obtain ⟨A₂, _, _, α₂, ⟨μ₂⟩⟩ := exists_pairing_of_tensor α E L.inner_tensor L.dense_tensor
    EquivariantMap.fst hfst
  obtain ⟨κ, hκ⟩ := Pairing.exists_exchange (α.prodPairing V) L μ₂ (g' := t) hid hL hfst ht
    fun _ _ _ => rfl
  obtain rfl : (⟨(compFst (V := V') i).1.comp j.1, fun g y =>
      (congrArg (compFst (V := V') i).1 (j.2 g y)).trans ((compFst (V := V') i).2 g (j.1 y))⟩ :
        EquivariantMap G (Y × V) X) = a := Subtype.ext (ContinuousMap.ext ha)
  let a : EquivariantMap G (Y × V) X := ⟨(compFst (V := V') i).1.comp j.1, fun g y =>
    (congrArg (compFst (V := V') i).1 (j.2 g y)).trans ((compFst (V := V') i).2 g (j.1 y))⟩
  have hh := (ht.homeomorph t.1).symm.isHomeomorph
  have hht : ∀ y, (ht.homeomorph t.1).symm (t.1 y) = y := (ht.homeomorph t.1).symm_apply_apply
  obtain ⟨F, hF, hFe⟩ := M.exists_isBundleMap (ν₂.comap a) hL hν₂
    (h := (ht.homeomorph t.1).symm) fun q => (hht q.1).symm
  obtain ⟨x₂, hx₂⟩ :=
    (μ₂.existsUnique_isProduct hfst hu.augmentation_left hs.augmentation_right).exists
  obtain ⟨y₂, hy₂⟩ := (ν₂.existsUnique_isProduct hfst hy hs.augmentation_right).exists
  have hw' := hw.push (μ' := ν₂.comap a) (τ.pullback a).isBundleMap_id E.isBundleMap_id hF
    IsOpenEmbedding.id IsOpenEmbedding.id hh.isOpenEmbedding (Pairing.left_eq_of_tensor_eq hν₂)
    (Pairing.right_eq_of_tensor_eq hν₂) (fun p q => (hFe p q).symm) hfst
    fun q => (hht q.1).symm
  rw [push_id, push_id] at hw'
  have key := hw'.push (μ' := ν₂.comap (compFst (V := V') i))
    (τ.isBundleMap_frameMap a (compFst (V := V') i) j fun _ => rfl) E.isBundleMap_id
    (τ₂.isBundleMap_frameMap a (compFst (V := V') i) j fun _ => rfl) hj IsOpenEmbedding.id hj rfl
    rfl (fun _ _ => rfl) hfst fun _ => rfl
  rw [push_id] at key
  exact ⟨P₂, _, _, τ₂, A₂, _, _, α₂, ν₂, μ₂, x₂, y₂, _, hx₂, hy₂, ⟨_, _, (hκ hu hs hx₂).mapTarget hF
      (f' := ⟨ContinuousMap.id _, fun _ _ => rfl⟩) (fun q => (hht q).symm) hh.isOpenEmbedding hid,
      rfl⟩, IsThomImage.mul ν₂ hv (hy₂.comap i hi) key⟩

end KTheory.CompactOperatorBundle
