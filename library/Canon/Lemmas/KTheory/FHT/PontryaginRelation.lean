/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.Product
import Canon.Lemmas.KTheory.FHT.TubeProduct

/-!
# The relation of the Pontryagin product

A class is the Pontryagin product of two classes for one admissible open embedding if and only if
it is for any other, so the relation is biadditive; it is functional once the two Thom
homomorphisms that occur in it are injective.

## Main results

* `KTheory.ConjugationTwisting.IsTubeProduct.add_left`: biadditivity.
* `KTheory.ConjugationTwisting.IsTubeProduct.unique`: uniqueness from injective Thom maps.
-/

open Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

namespace CompactOperatorBundle

/-- Products change sign with the second factor. -/
theorem Pairing.IsProduct.neg_right {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G]
    [TopologicalSpace G] [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
    [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [CompleteSpace H₁] [Nontrivial H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [CompleteSpace H₂] [Nontrivial H₂] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂]
    [MulAction G P₂] [TopologicalSpace P] [MulAction G P]
    {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
    {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
    {μ : Pairing τ₁ τ₂ τ f} {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {z : equivariantK0 τ.action} (h : μ.IsProduct x y z) : μ.IsProduct x (-y) (-z) :=
  ⟨h.isHomeomorph, h.augmentation_left, by rw [map_neg, h.augmentation_right, neg_zero],
    by rw [map_neg, h.augmentation_product, neg_zero], by rw [map_neg, map_neg, h.map_eq_cross]⟩

variable {G X Y H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace Y] [MulAction G Y]
  [ContinuousSMul G Y] {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} {τ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G Y X} {S : SpinorModule G V q}

/-- The image under a Thom homomorphism of a class of rank zero has rank zero. -/
theorem IsThomImage.augmentation_eq_zero {x : equivariantK0 (τ.pullback f).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action} (h : τ.IsThomImage f S x z) :
    (τ.pullback (compFst (V := V) f)).augmentation z = 0 :=
  Pairing.IsProduct.augmentation_product h

/-- A class has only one image under a Thom homomorphism. -/
theorem IsThomImage.unique {x : equivariantK0 (τ.pullback f).action}
    {z z' : equivariantK0 (τ.pullback (compFst (V := V) f)).action} (h : τ.IsThomImage f S x z)
    (h' : τ.IsThomImage f S x z') : z = z' :=
  Pairing.IsProduct.unique h h'

variable (f S) in
/-- The image of zero under a Thom homomorphism is zero. -/
theorem isThomImage_zero : τ.IsThomImage f S 0 0 :=
  (τ.scalarPairing f).isProduct_zero_left IsHomeomorph.id S.augmentation_thomClass_eq_zero

/-- Two classes with one image differ by a class with image zero. -/
theorem IsThomImage.add_neg_eq_zero {x x' : equivariantK0 (τ.pullback f).action}
    {z z' : equivariantK0 (τ.pullback (compFst (V := V) f)).action} (h : τ.IsThomImage f S x z)
    (h' : τ.IsThomImage f S x' z') (e : z' = z) : τ.IsThomImage f S (x + -x') 0 := by
  subst e
  have hz := Pairing.IsProduct.add_left h (Pairing.IsProduct.neg_left h')
  rwa [add_neg_cancel] at hz

/-- A class of rank zero has an image under a Thom homomorphism. -/
theorem exists_isThomImage (S : SpinorModule G V q) {x : equivariantK0 (τ.pullback f).action}
    (hx : (τ.pullback f).augmentation x = 0) : ∃ z, τ.IsThomImage f S x z :=
  ((τ.scalarPairing f).existsUnique_isProduct IsHomeomorph.id hx
    S.augmentation_thomClass_eq_zero).exists

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle (Pairing isThomImage_zero)

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {μ : MultiplicationIso τ}
  {S : SpinOrientation G d}

/-- A class of degree `-d` has rank zero. -/
theorem augmentation_val (a : τ.TwistedKDegree d) : (τ.suspension d).augmentation a.val = 0 :=
  Subtype.property a

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **The relation holds for every admissible embedding** once it holds for one. -/
theorem IsTubeProduct.exists_data {a b y : τ.TwistedKDegree d}
    (h : IsTubeProduct τ μ S a b y) {π : MatrixConj G →ₗ[ℝ] AdjointSpace G}
    (hπ₁ : ∀ A : AdjointSpace G, π A.out = A) (hπ₂ : ∀ (g : G) A, π (g • A) = g • π A)
    {j : EquivariantMap G (PairSpace G d × MatrixConj G)
      ((Suspended G (Conjugation G) d × MatrixConj G) × ThomSpace G d)}
    (hj : IsOpenEmbedding j.1) (hX : ∀ q, (targetMap d).1 (j.1 q) = (sourceMap d).1 q)
    (hf : ∃ f : MatrixConj G → ℝ, ∀ q,
      (j.1 q).1.1.2 = q.1.1.2 ∧ (j.1 q).2.2 = q.1.2.2 ∧
      (j.1 q).1.2.out =
        toMatrix G q.1.1.1.out * (1 + Real.exp (f q.2) • (q.2.out - (π q.2).out.out)) ∧
      (j.1 q).2.1 = Real.exp (f q.2) • π q.2) :
    ∃ (ab : equivariantK0 (τ.pullback (pairMul d)).action)
      (abB : equivariantK0 (τ.pullback (sourceMap (G := G) d)).action)
      (yB : equivariantK0 (τ.pullback (baseMap (G := G) d)).action),
      (suspendedSquare μ d).IsProduct a.val b.val ab ∧
      τ.IsThomImage (pairMul d) S.matrices ab abB ∧
      τ.IsThomImage (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d)
        (Conjugation G)) S.matrices y.val yB ∧
      τ.IsThomImage (baseMap (G := G) d) S.lie yB
        (τ.pushOpen (sourceMap d) (targetMap d) j hX hj abB) := by
  have h' := h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have h'' := h'.choose_spec.choose_spec.choose_spec
  let abB := h'.choose
  have hz : abB ∈ (τ.pullback (sourceMap (G := G) d)).twistedK :=
    CompactOperatorBundle.IsThomImage.augmentation_eq_zero h''.2.2.2.2.1
  have he := pushOpen_eq_of_witness (τ := τ) hπ₁ hπ₂ h''.1 h''.2.1 hj
    h.choose_spec.choose_spec.choose hX h.choose_spec.choose_spec.choose_spec.choose hf h''.2.2.1
    (z := abB) hz
  have h7 := h''.2.2.2.2.2.2.1
  have h8 := h''.2.2.2.2.2.2.2
  exact ⟨_, abB, _, h''.2.2.2.1, h''.2.2.2.2.1, h''.2.2.2.2.2.1,
    Eq.mpr (congrArg (τ.IsThomImage (baseMap (G := G) d) S.lie _) (he.trans h8)) h7⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- The relation is additive in the first class. -/
theorem IsTubeProduct.add_left {a a' b y y' : τ.TwistedKDegree d}
    (h : IsTubeProduct τ μ S a b y) (h' : IsTubeProduct τ μ S a' b y') :
    IsTubeProduct τ μ S (a + a') b (y + y') := by
  have hπ := exists_equivariantProjection (G := G)
  have hw := exists_tubeMap_isOpenEmbedding (d := d) hπ.choose_spec.1 hπ.choose_spec.2
  have hs := hw.choose_spec.choose_spec
  have k := h.exists_data hπ.choose_spec.1 hπ.choose_spec.2 hs.2.1 hs.2.2.1 hs.2.2.2.2
  have k' := h'.exists_data hπ.choose_spec.1 hπ.choose_spec.2 hs.2.1 hs.2.2.1 hs.2.2.2.2
  have e := k.choose_spec.choose_spec.choose_spec
  have e' := k'.choose_spec.choose_spec.choose_spec
  exact ⟨_, _, hs.2.1, hs.2.2.1, _, _, _, _, hπ.choose_spec.1, hπ.choose_spec.2, hs.2.2.2.2,
    Pairing.IsProduct.add_left e.1 e'.1, Pairing.IsProduct.add_left e.2.1 e'.2.1,
    Pairing.IsProduct.add_left e.2.2.1 e'.2.2.1, Pairing.IsProduct.add_left e.2.2.2 e'.2.2.2,
    map_add _ _ _⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- The relation is additive in the second class. -/
theorem IsTubeProduct.add_right {a b b' y y' : τ.TwistedKDegree d}
    (h : IsTubeProduct τ μ S a b y) (h' : IsTubeProduct τ μ S a b' y') :
    IsTubeProduct τ μ S a (b + b') (y + y') := by
  have hπ := exists_equivariantProjection (G := G)
  have hw := exists_tubeMap_isOpenEmbedding (d := d) hπ.choose_spec.1 hπ.choose_spec.2
  have hs := hw.choose_spec.choose_spec
  have k := h.exists_data hπ.choose_spec.1 hπ.choose_spec.2 hs.2.1 hs.2.2.1 hs.2.2.2.2
  have k' := h'.exists_data hπ.choose_spec.1 hπ.choose_spec.2 hs.2.1 hs.2.2.1 hs.2.2.2.2
  have e := k.choose_spec.choose_spec.choose_spec
  have e' := k'.choose_spec.choose_spec.choose_spec
  exact ⟨_, _, hs.2.1, hs.2.2.1, _, _, _, _, hπ.choose_spec.1, hπ.choose_spec.2, hs.2.2.2.2,
    Pairing.IsProduct.add_right e.1 e'.1, Pairing.IsProduct.add_left e.2.1 e'.2.1,
    Pairing.IsProduct.add_left e.2.2.1 e'.2.2.1, Pairing.IsProduct.add_left e.2.2.2 e'.2.2.2,
    map_add _ _ _⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- The relation is compatible with negation of the first class. -/
theorem IsTubeProduct.neg_left {a b y : τ.TwistedKDegree d}
    (h : IsTubeProduct τ μ S a b y) : IsTubeProduct τ μ S (-a) b (-y) := by
  have hπ := exists_equivariantProjection (G := G)
  have hw := exists_tubeMap_isOpenEmbedding (d := d) hπ.choose_spec.1 hπ.choose_spec.2
  have hs := hw.choose_spec.choose_spec
  have k := h.exists_data hπ.choose_spec.1 hπ.choose_spec.2 hs.2.1 hs.2.2.1 hs.2.2.2.2
  have e := k.choose_spec.choose_spec.choose_spec
  exact ⟨_, _, hs.2.1, hs.2.2.1, _, _, _, _, hπ.choose_spec.1, hπ.choose_spec.2, hs.2.2.2.2,
    Pairing.IsProduct.neg_left e.1, Pairing.IsProduct.neg_left e.2.1,
    Pairing.IsProduct.neg_left e.2.2.1, Pairing.IsProduct.neg_left e.2.2.2, map_neg _ _⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- The relation is compatible with negation of the second class. -/
theorem IsTubeProduct.neg_right {a b y : τ.TwistedKDegree d}
    (h : IsTubeProduct τ μ S a b y) : IsTubeProduct τ μ S a (-b) (-y) := by
  have hπ := exists_equivariantProjection (G := G)
  have hw := exists_tubeMap_isOpenEmbedding (d := d) hπ.choose_spec.1 hπ.choose_spec.2
  have hs := hw.choose_spec.choose_spec
  have k := h.exists_data hπ.choose_spec.1 hπ.choose_spec.2 hs.2.1 hs.2.2.1 hs.2.2.2.2
  have e := k.choose_spec.choose_spec.choose_spec
  exact ⟨_, _, hs.2.1, hs.2.2.1, _, _, _, _, hπ.choose_spec.1, hπ.choose_spec.2, hs.2.2.2.2,
    Pairing.IsProduct.neg_right e.1, Pairing.IsProduct.neg_left e.2.1,
    Pairing.IsProduct.neg_left e.2.2.1, Pairing.IsProduct.neg_left e.2.2.2, map_neg _ _⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- The product with zero is zero. -/
theorem isTubeProduct_zero_left (b : τ.TwistedKDegree d) :
    IsTubeProduct τ μ S 0 b 0 := by
  have hπ := exists_equivariantProjection (G := G)
  have hw := exists_tubeMap_isOpenEmbedding (d := d) hπ.choose_spec.1 hπ.choose_spec.2
  have hs := hw.choose_spec.choose_spec
  exact ⟨_, _, hs.2.1, hs.2.2.1, 0, 0, 0, 0, hπ.choose_spec.1, hπ.choose_spec.2, hs.2.2.2.2,
    Pairing.isProduct_zero_left _ IsHomeomorph.id (augmentation_val b),
    isThomImage_zero _ _, isThomImage_zero _ _, isThomImage_zero _ _, map_zero _⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- The product with zero is zero. -/
theorem isTubeProduct_zero_right (a : τ.TwistedKDegree d) :
    IsTubeProduct τ μ S a 0 0 := by
  have hπ := exists_equivariantProjection (G := G)
  have hw := exists_tubeMap_isOpenEmbedding (d := d) hπ.choose_spec.1 hπ.choose_spec.2
  have hs := hw.choose_spec.choose_spec
  exact ⟨_, _, hs.2.1, hs.2.2.1, 0, 0, 0, 0, hπ.choose_spec.1, hπ.choose_spec.2, hs.2.2.2.2,
    Pairing.isProduct_zero_right _ IsHomeomorph.id (augmentation_val a),
    isThomImage_zero _ _, isThomImage_zero _ _, isThomImage_zero _ _, map_zero _⟩

-- The twisted groups over the product spaces agree by unfolding long instance paths.
set_option maxHeartbeats 1000000 in
/-- **The product is unique** when the two Thom homomorphisms of the relation are injective. -/
theorem IsTubeProduct.unique
    (hinj : ∀ (u : τ.TwistedKDegree d) (uB : equivariantK0 (τ.pullback (baseMap (G := G) d)).action),
      τ.IsThomImage (EquivariantMap.fst : EquivariantMap G (Suspended G (Conjugation G) d)
        (Conjugation G)) S.matrices u.val uB →
      τ.IsThomImage (baseMap (G := G) d) S.lie uB 0 → u = 0)
    {a b y y' : τ.TwistedKDegree d} (h : IsTubeProduct τ μ S a b y)
    (h' : IsTubeProduct τ μ S a b y') : y = y' := by
  have hπ := exists_equivariantProjection (G := G)
  have hw := exists_tubeMap_isOpenEmbedding (d := d) hπ.choose_spec.1 hπ.choose_spec.2
  have hs := hw.choose_spec.choose_spec
  have k := h.exists_data hπ.choose_spec.1 hπ.choose_spec.2 hs.2.1 hs.2.2.1 hs.2.2.2.2
  have k' := h'.exists_data hπ.choose_spec.1 hπ.choose_spec.2 hs.2.1 hs.2.2.1 hs.2.2.2.2
  have e := k.choose_spec.choose_spec.choose_spec
  have e' := k'.choose_spec.choose_spec.choose_spec
  have hab : k'.choose = k.choose := Pairing.IsProduct.unique e'.1 e.1
  have habB : k'.choose_spec.choose = k.choose_spec.choose :=
    CompactOperatorBundle.IsThomImage.unique
      ((congrArg (fun u => τ.IsThomImage (pairMul d) S.matrices u k'.choose_spec.choose) hab).mp
        e'.2.1) e.2.1
  have hz := CompactOperatorBundle.IsThomImage.add_neg_eq_zero e.2.2.2 e'.2.2.2
    (congrArg (τ.pushOpen (sourceMap d) (targetMap d) hw.choose_spec.choose hs.2.2.1 hs.2.1) habB)
  have hy := Pairing.IsProduct.add_left e.2.2.1 (Pairing.IsProduct.neg_left e'.2.2.1)
  exact sub_eq_zero.1 ((sub_eq_add_neg y y').trans (hinj (y + -y') _ hy hz))

end ConjugationTwisting

end KTheory
