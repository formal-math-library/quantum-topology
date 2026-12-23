/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StableProduct

/-!
# Images of classes along tubes

Let `j` be an open embedding of `Y × V` in `X × W`.  A class on `X` is the image of one on `Y` if a
map of twistings over `j` takes the product of the one with a class on `V` to the product of the
other with a class on `W`, perhaps after multiplication with a twisting of a point.  Exterior
products of images are images.

## Main definitions

* `FurtherNotions.SurfaceComponents.IsTubeImage`: images along a map of twistings.
* `FurtherNotions.SurfaceComponents.IsStableTubeImage`: images after multiplication.

## Main results

* `FurtherNotions.SurfaceComponents.IsStableTubeImage.prod`: products of images.
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle Topology

namespace FurtherNotions.SurfaceComponents

section image

variable {G Y X V W H A P : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace A] [MulAction G A] [TopologicalSpace P] [MulAction G P]

/-- The class `y` is the **image of `x` along the tube `j`**: some map of twistings over `j` takes
the product of `x` with `a` to that of `y` with `b`. -/
def IsTubeImage (α : CompactOperatorBundle G Y H A) (τ : CompactOperatorBundle G X H P)
    {j : EquivariantMap G (Y × V) (X × W)} (hj : IsOpenEmbedding j.1) (a : ScalarK G V)
    (b : ScalarK G W) (x : equivariantK0 α.action) (y : equivariantK0 τ.action) : Prop :=
  ∃ (F : A × V → P × W) (hF : IsBundleMap (α.prodSpace V) (τ.prodSpace W) j.1 F)
    (u : equivariantK0 (α.prodSpace V).action), (α.prodPairing V).IsProduct x a u ∧
      (τ.prodPairing W).IsProduct y b (hF.push hj u)

/-- The class `y` is the **image of `x` along the tube `j`** after multiplication of both with the
class of the trivial representation in a twisting of a point. -/
def IsStableTubeImage (α : CompactOperatorBundle G Y H A) (τ : CompactOperatorBundle G X H P)
    {j : EquivariantMap G (Y × V) (X × W)} (hj : IsOpenEmbedding j.1) (a : ScalarK G V)
    (b : ScalarK G W) (x : equivariantK0 α.action) (y : equivariantK0 τ.action) : Prop :=
  ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : MulAction G Q)
    (σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H Q) (c : equivariantK0 σ.action)
    (A' : Type) (_ : TopologicalSpace A') (_ : MulAction G A') (α' : CompactOperatorBundle G Y H A')
    (μ : Pairing α σ α' EquivariantMap.fst) (x' : equivariantK0 α'.action)
    (P' : Type) (_ : TopologicalSpace P') (_ : MulAction G P') (τ' : CompactOperatorBundle G X H P')
    (ν : Pairing τ σ τ' EquivariantMap.fst) (y' : equivariantK0 τ'.action),
    σ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c ∧ μ.IsProduct x c x' ∧
      ν.IsProduct y c y' ∧ IsTubeImage α' τ' hj a b x' y'

end image

section prod

variable {G Y Y₁ Y₂ X X₁ X₂ V₁ V₂ W₁ W₂ H A A₁ A₂ P P₁ P₂ : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Y₁] [MulAction G Y₁] [ContinuousSMul G Y₁]
  [TopologicalSpace Y₂] [MulAction G Y₂] [ContinuousSMul G Y₂]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X₁] [T2Space X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [T2Space X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace V₁] [MulAction G V₁] [ContinuousSMul G V₁]
  [TopologicalSpace V₂] [MulAction G V₂] [ContinuousSMul G V₂]
  [TopologicalSpace W₁] [T2Space W₁] [MulAction G W₁] [ContinuousSMul G W₁]
  [TopologicalSpace W₂] [T2Space W₂] [MulAction G W₂] [ContinuousSMul G W₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace A] [MulAction G A] [TopologicalSpace A₁] [MulAction G A₁]
  [TopologicalSpace A₂] [MulAction G A₂] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  {α : CompactOperatorBundle G Y H A} {α₁ : CompactOperatorBundle G Y₁ H A₁}
  {α₂ : CompactOperatorBundle G Y₂ H A₂} {τ : CompactOperatorBundle G X H P}
  {τ₁ : CompactOperatorBundle G X₁ H P₁} {τ₂ : CompactOperatorBundle G X₂ H P₂}
  {f : EquivariantMap G (Y₁ × Y₂) Y} {g : EquivariantMap G (X₁ × X₂) X}
  {j₁ : EquivariantMap G (Y₁ × V₁) (X₁ × W₁)} {hj₁ : IsOpenEmbedding j₁.1}
  {j₂ : EquivariantMap G (Y₂ × V₂) (X₂ × W₂)} {hj₂ : IsOpenEmbedding j₂.1}
  {j : EquivariantMap G (Y × (V₁ × V₂)) (X × (W₁ × W₂))} {a₁ : ScalarK G V₁} {a₂ : ScalarK G V₂}
  {a : ScalarK G (V₁ × V₂)} {b₁ : ScalarK G W₁} {b₂ : ScalarK G W₂} {b : ScalarK G (W₁ × W₂)}
  {x₁ x₂ x y₁ y₂ y}

/-- **Exterior products of images** along maps of twistings. -/
theorem IsTubeImage.prod (hf : IsHomeomorph f.1) (hg : IsHomeomorph g.1) (μ : Pairing α₁ α₂ α f)
    (ν : Pairing τ₁ τ₂ τ g) (hT : ν.tensor = μ.tensor) (hj : IsOpenEmbedding j.1)
    (h : ∀ q₁ q₂, j.1 (f.1 (q₁.1, q₂.1), (q₁.2, q₂.2)) =
      (g.1 ((j₁.1 q₁).1, (j₂.1 q₂).1), ((j₁.1 q₁).2, (j₂.1 q₂).2)))
    (ha : (trivialPairing G V₁ V₂).IsProduct a₁ a₂ a)
    (hb : (trivialPairing G W₁ W₂).IsProduct b₁ b₂ b) (h₁ : IsTubeImage α₁ τ₁ hj₁ a₁ b₁ x₁ y₁)
    (h₂ : IsTubeImage α₂ τ₂ hj₂ a₂ b₂ x₂ y₂) (hx : μ.IsProduct x₁ x₂ x)
    (hy : ν.IsProduct y₁ y₂ y) : IsTubeImage α τ hj a b x y := by
  obtain ⟨F₁, hF₁, u₁, hu₁, hv₁⟩ := h₁
  obtain ⟨F₂, hF₂, u₂, hu₂, hv₂⟩ := h₂
  have hs := (hf.prodMap (IsHomeomorph.id (X := V₁ × V₂))).comp
    (Homeomorph.prodProdProdComm Y₁ V₁ Y₂ V₂).isHomeomorph
  have hs' := (hg.prodMap (IsHomeomorph.id (X := W₁ × W₂))).comp
    (Homeomorph.prodProdProdComm X₁ W₁ X₂ W₂).isHomeomorph
  let s : EquivariantMap G ((Y₁ × V₁) × (Y₂ × V₂)) (X × (W₁ × W₂)) :=
    ⟨⟨fun q => (g.1 ((j₁.1 q.1).1, (j₂.1 q.2).1), ((j₁.1 q.1).2, (j₂.1 q.2).2)), by fun_prop⟩,
      fun u q => by
        change (g.1 ((j₁.1 (u • q.1)).1, (j₂.1 (u • q.2)).1), (j₁.1 (u • q.1)).2,
          (j₂.1 (u • q.2)).2) = _
        rw [j₁.2, j₂.2]
        exact Prod.ext (g.2 u ((j₁.1 q.1).1, (j₂.1 q.2).1)) rfl⟩
  let κ := (ν.spaces W₁ W₂).mapSource (f' := s) hF₁ hF₂ fun _ => rfl
  obtain ⟨F, hF, hFe⟩ := (μ.spaces V₁ V₂).exists_isBundleMap κ hs hT (h := j.1)
    fun q => (h q.1 q.2).symm
  obtain ⟨u, hu⟩ := ((α.prodPairing (V₁ × V₂)).existsUnique_isProduct IsHomeomorph.id
    hx.augmentation_product ha.augmentation_product).exists
  obtain ⟨v, hv⟩ := ((τ.prodPairing (W₁ × W₂)).existsUnique_isProduct IsHomeomorph.id
    hy.augmentation_product hb.augmentation_product).exists
  have hp := (hx.spaces hu₁ hu₂ ha hu).push (μ' := ν.spaces W₁ W₂) hF₁ hF₂ hF hj₁ hj₂ hj
    (Pairing.left_eq_of_tensor_eq (μ := μ.spaces V₁ V₂) (μ' := κ) hT)
    (Pairing.right_eq_of_tensor_eq (μ := μ.spaces V₁ V₂) (μ' := κ) hT)
    (fun p q => (hFe p q).symm) hs' fun q => (h q.1 q.2).symm
  exact ⟨F, hF, u, hu, hp.unique (hy.spaces hv₁ hv₂ hb hv) ▸ hv⟩

/-- **Exterior products of images** after multiplication. -/
theorem IsStableTubeImage.prod (hf : IsHomeomorph f.1) (hg : IsHomeomorph g.1)
    (μ : Pairing α₁ α₂ α f) (ν : Pairing τ₁ τ₂ τ g) (hj : IsOpenEmbedding j.1)
    (h : ∀ q₁ q₂, j.1 (f.1 (q₁.1, q₂.1), (q₁.2, q₂.2)) =
      (g.1 ((j₁.1 q₁).1, (j₂.1 q₂).1), ((j₁.1 q₁).2, (j₂.1 q₂).2)))
    (ha : (trivialPairing G V₁ V₂).IsProduct a₁ a₂ a)
    (hb : (trivialPairing G W₁ W₂).IsProduct b₁ b₂ b)
    (h₁ : IsStableTubeImage α₁ τ₁ hj₁ a₁ b₁ x₁ y₁) (h₂ : IsStableTubeImage α₂ τ₂ hj₂ a₂ b₂ x₂ y₂)
    (hx : μ.IsProduct x₁ x₂ x) (hy : ν.IsProduct y₁ y₂ y) : IsStableTubeImage α τ hj a b x y := by
  obtain ⟨Q₁, _, _, σ₁, c₁, A₁', _, _, α₁', μ₁, x₁', P₁', _, _, τ₁', ν₁, y₁', hc₁, hx₁, hy₁, h₁⟩ :=
    h₁
  obtain ⟨Q₂, _, _, σ₂, c₂, A₂', _, _, α₂', μ₂, x₂', P₂', _, _, τ₂', ν₂, y₂', hc₂, hx₂, hy₂, h₂⟩ :=
    h₂
  have he : IsHomeomorph (EquivariantMap.fst : EquivariantMap G
      (WithTrivialAction G PUnit.{1} × WithTrivialAction G PUnit.{1}) _).1 :=
    (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨Q, _, _, σ, ⟨κ⟩⟩ := exists_pairing_of_tensor σ₁ σ₂ μ.inner_tensor μ.dense_tensor
    EquivariantMap.fst he
  obtain ⟨A', _, _, α', ⟨μ₀⟩⟩ := exists_pairing_of_tensor α₁' α₂' μ.inner_tensor μ.dense_tensor f hf
  obtain ⟨P', _, _, τ', ⟨ν₀⟩⟩ := exists_pairing_of_tensor τ₁' τ₂' μ.inner_tensor μ.dense_tensor g hg
  obtain ⟨μ', hμ'⟩ := μ₀.exists_tensor_eq μ.inner_tensor μ.dense_tensor
  obtain ⟨ν', hν'⟩ := ν₀.exists_tensor_eq μ.inner_tensor μ.dense_tensor
  obtain ⟨μ₃, hμ₃⟩ := Pairing.exists_multiple hf μ μ' μ₁ μ₂ κ
  obtain ⟨ν₃, hν₃⟩ := Pairing.exists_multiple hg ν ν' ν₁ ν₂ κ
  obtain ⟨c, hc, hc₀⟩ := κ.exists_isProduct_one he hc₁ hc₂
  obtain ⟨x', hx'⟩ := (μ'.existsUnique_isProduct hf hx₁.augmentation_product
    hx₂.augmentation_product).exists
  obtain ⟨y', hy'⟩ := (ν'.existsUnique_isProduct hg hy₁.augmentation_product
    hy₂.augmentation_product).exists
  exact ⟨Q, _, _, σ, c, A', _, _, α', μ₃, x', P', _, _, τ', ν₃, y', hc₀, hμ₃ hx hx₁ hx₂ hc hx',
    hν₃ hy hy₁ hy₂ hc hy', h₁.prod hf hg μ' ν' (hν'.trans hμ'.symm) hj h ha hb h₂ hx' hy'⟩

end prod

end FurtherNotions.SurfaceComponents
