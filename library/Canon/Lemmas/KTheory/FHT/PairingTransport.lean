/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.BundlePush
import Canon.Lemmas.KTheory.FHT.PushforwardUnique
import Canon.KTheory.ThomClass

/-!
# Transport of pairings along maps of twistings

A map of twistings over an equivariant map of the bases carries a pairing into its source to a
pairing into its target, and the push-forward of a product is the product for the new pairing.
The untwisted classes on two spaces multiply to untwisted classes on the product.

## Main definitions

* `KTheory.EquivariantMap.prodMap`, `KTheory.EquivariantMap.prodAssoc`,
  `KTheory.EquivariantMap.swapRight`: rearrangements of products of spaces.
* `KTheory.CompactOperatorBundle.Pairing.mapTarget`: the transported pairing.
* `KTheory.trivialPairing`: the pairing of two untwisted spaces.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.IsProduct.mapTarget`: transport of products.
* `KTheory.CompactOperatorBundle.pushOpen_eq_self`: the push-forward along an identity.
-/

open Topology

noncomputable section

namespace KTheory

namespace EquivariantMap

variable {G A B C A' B' : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace A'] [TopologicalSpace B'] [SMul G A] [SMul G B] [SMul G C] [SMul G A']
  [SMul G B']

/-- The product of two equivariant maps. -/
def prodMap (j : EquivariantMap G A A') (k : EquivariantMap G B B') :
    EquivariantMap G (A × B) (A' × B') :=
  ⟨j.1.prodMap k.1, fun g q => Prod.ext (j.2 g q.1) (k.2 g q.2)⟩

/-- The composite of two equivariant maps. -/
def compMap (k : EquivariantMap G B C) (j : EquivariantMap G A B) : EquivariantMap G A C :=
  ⟨k.1.comp j.1, fun g q => (congrArg k.1 (j.2 g q)).trans (k.2 g _)⟩

variable (G A B C) in
/-- The change of brackets of a product of three spaces. -/
def prodAssoc : EquivariantMap G ((A × B) × C) (A × (B × C)) :=
  ⟨⟨fun q => (q.1.1, (q.1.2, q.2)), by fun_prop⟩, fun _ _ => rfl⟩

variable (G A B C) in
/-- The exchange of the last two of three factors. -/
def swapRight : EquivariantMap G ((A × B) × C) ((A × C) × B) :=
  ⟨⟨fun q => ((q.1.1, q.2), q.1.2), by fun_prop⟩, fun _ _ => rfl⟩

/-- The change of brackets is a homeomorphism. -/
theorem isHomeomorph_prodAssoc : IsHomeomorph (prodAssoc G A B C).1 :=
  (Homeomorph.prodAssoc A B C).isHomeomorph

/-- The exchange of the last two factors is a homeomorphism. -/
theorem isHomeomorph_swapRight : IsHomeomorph (swapRight G A B C).1 :=
  (((Homeomorph.prodAssoc A B C).trans ((Homeomorph.refl A).prodCongr (Homeomorph.prodComm B C))
    ).trans (Homeomorph.prodAssoc A C B).symm).isHomeomorph

end EquivariantMap

namespace CompactOperatorBundle

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

section identity

variable {X H P : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] [T2Space X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}

/-- The push-forward along a map of twistings that is the identity is the identity. -/
theorem IsBundleMap.push_eq_self {f : X → X} {F : P → P} (hb : IsBundleMap τ τ f F)
    (hf : IsOpenEmbedding f) (hF : ∀ p, F p = p) (z : equivariantK0 τ.action) :
    hb.push hf z = z := by
  obtain rfl : F = id := funext hF
  have h : hb.extendSection hf = NonUnitalAlgHom.id ℂ τ.sectionAlgebra :=
    NonUnitalAlgHom.ext fun s => Subtype.ext (funext fun p =>
      Function.injective_id.extend_apply s.1 0 p)
  exact (k0_map_congr (congrArg sectionUnitMap h) _
    (sectionUnitMap_action _ fun _ _ => rfl) z).trans (map_sectionUnitMap_id _ z)

end identity

section pullback

variable {X Y H P : Type*} [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y] [T2Space Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (a : EquivariantMap G Y X)

/-- The push-forward along a map that is the identity is the identity. -/
theorem pushOpen_eq_self {j : EquivariantMap G Y Y} (hab : ∀ y, a.1 (j.1 y) = a.1 y)
    (hj : IsOpenEmbedding j.1) (hid : ∀ y, j.1 y = y) (z : equivariantK0 (τ.pullback a).action) :
    τ.pushOpen a a j hab hj z = z := by
  have hF : ∀ p : τ.PullbackFrames a, τ.frameMap a a j hab p = p := fun p =>
    Subtype.ext (Prod.ext (hid p.1.1) rfl)
  rw [τ.pushOpen_eq_push a a j hab hj z]
  exact (τ.isBundleMap_frameMap a a j hab).push_eq_self hj hF z

variable {Z W : Type*} [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W] [T2Space W]
  (b : EquivariantMap G Z X) (c : EquivariantMap G W X)

omit [T2Space Y] in
/-- A push-forward followed by the one along a map of frames is that of the composite. -/
theorem push_frameMap_pushOpen (j : EquivariantMap G Y Z) (k : EquivariantMap G Z W)
    (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hbc : ∀ z, c.1 (k.1 z) = b.1 z) (hj : IsOpenEmbedding j.1)
    (hk : IsOpenEmbedding k.1) (l : EquivariantMap G Y W) (hl : ∀ y, l.1 y = k.1 (j.1 y))
    (hac : ∀ y, c.1 (l.1 y) = a.1 y) (hlo : IsOpenEmbedding l.1)
    (x : equivariantK0 (τ.pullback a).action) :
    (τ.isBundleMap_frameMap b c k hbc).push hk (τ.pushOpen a b j hab hj x) =
      τ.pushOpen a c l hac hlo x :=
  (τ.pushOpen_eq_push b c k hbc hk _).symm.trans
    (pushOpen_pushOpen τ a b c j k hab hbc hj hk l hl hac hlo x)

end pullback

namespace Pairing

variable {X₁ X₂ X X' H₁ H₂ H P₁ P₂ P P' : Type*}
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {τ' : CompactOperatorBundle G X' H P'}
  {f : EquivariantMap G (X₁ × X₂) X} {f' : EquivariantMap G (X₁ × X₂) X'}
  {h : X → X'} {F : P → P'}

/-- A pairing followed by a map of twistings of its target. -/
def mapTarget (μ : Pairing τ₁ τ₂ τ f) (hb : IsBundleMap τ τ' h F)
    (hf : ∀ q, f'.1 q = h (f.1 q)) : Pairing τ₁ τ₂ τ' f' where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := F (μ.frame p q)
  continuous_frame := hb.continuous_map.comp μ.continuous_frame
  proj_frame p q := (hb.proj_map _).trans ((congrArg h (μ.proj_frame p q)).trans (hf _).symm)
  frame_smul g p q := (congrArg F (μ.frame_smul g p q)).trans (hb.map_smul g _)
  frame_act_left p q u := by
    obtain ⟨w, hw, e⟩ := μ.frame_act_left p q u
    exact ⟨w, hw, (congrArg F e).trans (hb.map_act _ w)⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, e⟩ := μ.frame_act_right p q v
    exact ⟨w, hw, (congrArg F e).trans (hb.map_act _ w)⟩

variable [T2Space X₁] [T2Space X₂] [T2Space X']

/-- **The push-forward of a product is the product for the transported pairing.** -/
theorem IsProduct.mapTarget {μ : Pairing τ₁ τ₂ τ f} (hb : IsBundleMap τ τ' h F)
    (hf : ∀ q, f'.1 q = h (f.1 q)) (hh : IsOpenEmbedding h) (hf' : IsHomeomorph f'.1)
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action}
    (hz : μ.IsProduct x y z) : (μ.mapTarget hb hf).IsProduct x y (hb.push hh z) := by
  have h₁ : IsBundleMap τ₁ τ₁ id id := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₂ : IsBundleMap τ₂ τ₂ id id := ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have e := hz.push (μ' := μ.mapTarget hb hf) h₁ h₂ hb IsOpenEmbedding.id IsOpenEmbedding.id hh
    rfl rfl (fun _ _ => rfl) hf' fun q => hf q
  rwa [h₁.push_eq_self _ (fun _ => rfl), h₂.push_eq_self _ (fun _ => rfl)] at e

end Pairing

end CompactOperatorBundle

section untwisted

variable (G V V' : Type*) [Group G] [TopologicalSpace G]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace V'] [MulAction G V'] [ContinuousSMul G V']

/-- The pairing of two untwisted spaces into the untwisted product. -/
def trivialPairing : CompactOperatorBundle.Pairing (trivialTwisting G V ℂ) (trivialTwisting G V' ℂ)
    (trivialTwisting G (V × V') ℂ)
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (V × V') (V × V')) :=
  let μ := (trivialTwisting G V ℂ).scalarPairing (V := V')
    (⟨ContinuousMap.id V, fun _ _ => rfl⟩ : EquivariantMap G V V)
  { tensor := μ.tensor
    inner_tensor := μ.inner_tensor
    dense_tensor := μ.dense_tensor
    left := μ.left
    left_tensor := μ.left_tensor
    right := μ.right
    right_tensor := μ.right_tensor
    frame := fun p q => ((p.1, q.1), p.2)
    continuous_frame := ((continuous_fst.comp continuous_fst).prodMk
      (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_fst)
    proj_frame := fun _ _ => rfl
    frame_smul := fun _ _ _ => rfl
    frame_act_left := fun _ _ u => ⟨u, rfl, rfl⟩
    frame_act_right := fun p q v => by
      obtain ⟨w, hw, -⟩ := μ.frame_act_right ⟨(p.1, p), rfl⟩ q v
      have := subsingleton_frame_complex
      exact ⟨w, hw, Prod.ext rfl (Subsingleton.elim _ _)⟩ }

end untwisted

end KTheory

end
