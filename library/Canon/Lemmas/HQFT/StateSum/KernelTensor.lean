/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.KernelSpace

/-!
# The space of a disjoint union in a state sum

The colours of a union of marks are the pairs of colours, so the space of a disjoint union is
the tensor product of the spaces of the pieces, naturally, symmetrically and associatively.
-/

open scoped Manifold ContDiff Kronecker TensorProduct
open Matrix

universe u v w s t

noncomputable section

namespace HQFT.StateSum.MatrixKernel

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [Field K]
  (Z : MatrixKernel.{u, v, w, s, t} X x n K)

/-- The coordinates of a tensor of two spaces, indexed by pairs of colours. -/
def pairCoord (M N : XManifold.{u} X x n) :
    Z.spaceRange M ⊗[K] Z.spaceRange N →ₗ[K] (Z.Col (Z.mark M) × Z.Col (Z.mark N) → K) :=
  coordProd (Z.coord M) (Z.coord N)

/-- The coordinates determine a tensor of two spaces. -/
theorem pairCoord_injective (M N : XManifold.{u} X x n) : Function.Injective (Z.pairCoord M N) :=
  coordProd_injective _ _ _ _ (fun _ => Z.proj_coord _) fun _ => Z.proj_coord _

/-- The Kronecker product of two matrices of X-homeomorphisms acts on a union of marks as the
matrix of the union of the maps. -/
theorem kronecker_mulVec_union {M N L M' N' L' : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (D' : M'.DisjointUnion N' L') (f : M.XHomeomorph M') (g : N.XHomeomorph N')
    (h : L.XHomeomorph L') (hi : ∀ a, h.toDiffeomorph (D.i a) = D'.i (f.toDiffeomorph a))
    (hj : ∀ b, h.toDiffeomorph (D.j b) = D'.j (g.toDiffeomorph b)) (a : Z.Mark M) (b : Z.Mark N)
    (a' : Z.Mark M') (b' : Z.Mark N') (v : Z.Col (Z.union D a b) → K) :
    (Z.act f a a' ⊗ₖ Z.act g b b') *ᵥ (v ∘ (Z.colUnion D a b).symm) =
      (Z.act h (Z.union D a b) (Z.union D' a' b') *ᵥ v) ∘ (Z.colUnion D' a' b').symm := by
  rw [← Z.act_union D D' f g h hi hj a b a' b', submatrix_mulVec_equiv]
  simp [Function.comp_def]

/-- The mark of a disjoint union made of the chosen marks of the pieces. -/
abbrev unionMark {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) : Z.Mark L :=
  Z.union D (Z.mark M) (Z.mark N)

/-- The tensor product of the idempotents fixes the coordinates of tensors. -/
theorem idem_kronecker_mulVec_pairCoord {M N : XManifold.{u} X x n}
    (y : Z.spaceRange M ⊗[K] Z.spaceRange N) :
    (Z.idem M ⊗ₖ Z.idem N) *ᵥ Z.pairCoord M N y = Z.pairCoord M N y := by
  have h := coordProd_map (Z.coord M) (Z.coord N) (Z.coord M) (Z.coord N) LinearMap.id
    LinearMap.id (Z.idem M) (Z.idem N) (fun a => (Z.idem_mulVec_coord a).symm)
    (fun b => (Z.idem_mulVec_coord b).symm) y
  rw [TensorProduct.map_id] at h
  exact h.symm

/-- The comparison of the space of a disjoint union with the tensor product of the spaces. -/
def splitLinear {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) :
    Z.spaceRange L →ₗ[K] Z.spaceRange M ⊗[K] Z.spaceRange N :=
  (coordProdBack (Z.proj M) (Z.proj N)).comp
    ((LinearMap.funLeft K K (Z.colUnion D (Z.mark M) (Z.mark N)).symm).comp
      ((Z.act (XManifold.XHomeomorph.refl L) (Z.mark L) (Z.unionMark D)).mulVecLin.comp
        (Z.coord L)))

/-- The coordinates of the comparison are those in the union of the chosen marks. -/
theorem pairCoord_splitLinear {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (y : Z.spaceRange L) :
    Z.pairCoord M N (Z.splitLinear D y) =
      (Z.act (XManifold.XHomeomorph.refl L) (Z.mark L) (Z.unionMark D) *ᵥ Z.coord L y) ∘
        (Z.colUnion D (Z.mark M) (Z.mark N)).symm := by
  refine (coordProd_coordProdBack _ _ _ _ (Z.idem M) (Z.idem N) (Z.coord_proj M)
    (Z.coord_proj N) _).trans ?_
  refine (Z.kronecker_mulVec_union D D (XManifold.XHomeomorph.refl M)
    (XManifold.XHomeomorph.refl N) (XManifold.XHomeomorph.refl L) (fun _ => rfl) (fun _ => rfl)
    _ _ _ _ (Z.act (XManifold.XHomeomorph.refl L) (Z.mark L) (Z.unionMark D) *ᵥ
      Z.coord L y)).trans ?_
  rw [Z.refl_mulVec_act]

/-- The comparison in the other direction. -/
def joinLinear {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) :
    Z.spaceRange M ⊗[K] Z.spaceRange N →ₗ[K] Z.spaceRange L :=
  (Z.proj L).comp
    ((Z.act (XManifold.XHomeomorph.refl L) (Z.unionMark D) (Z.mark L)).mulVecLin.comp
      ((LinearMap.funLeft K K (Z.colUnion D (Z.mark M) (Z.mark N))).comp (Z.pairCoord M N)))

/-- The coordinates of the comparison in the other direction. -/
theorem coord_joinLinear {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (y : Z.spaceRange M ⊗[K] Z.spaceRange N) :
    Z.coord L (Z.joinLinear D y) =
      Z.act (XManifold.XHomeomorph.refl L) (Z.unionMark D) (Z.mark L) *ᵥ
        (Z.pairCoord M N y ∘ Z.colUnion D (Z.mark M) (Z.mark N)) :=
  (Z.coord_proj L _).trans (Z.refl_mulVec_act _ _ _ _ _)

/-- The space of a disjoint union is the tensor product of the spaces of the pieces. -/
def splitEquiv {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L) :
    Z.spaceRange L ≃ₗ[K] Z.spaceRange M ⊗[K] Z.spaceRange N :=
  LinearEquiv.ofLinearMap (Z.splitLinear D) (Z.joinLinear D)
    (LinearMap.ext fun y => Z.pairCoord_injective M N <| by
      rw [LinearMap.comp_apply, pairCoord_splitLinear, coord_joinLinear, Z.refl_mulVec_act]
      refine (Z.kronecker_mulVec_union D D (XManifold.XHomeomorph.refl M)
        (XManifold.XHomeomorph.refl N) (XManifold.XHomeomorph.refl L) (fun _ => rfl)
        (fun _ => rfl) _ _ _ _ _).symm.trans ?_
      rw [show (Z.pairCoord M N y ∘ Z.colUnion D (Z.mark M) (Z.mark N)) ∘
          (Z.colUnion D (Z.mark M) (Z.mark N)).symm = Z.pairCoord M N y from
        funext fun p => congrArg _ (Equiv.apply_symm_apply _ p)]
      exact Z.idem_kronecker_mulVec_pairCoord y)
    (LinearMap.ext fun y => Z.coord_injective L <| by
      rw [LinearMap.comp_apply, coord_joinLinear, pairCoord_splitLinear]
      rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Z.refl_mulVec_act]
      exact Z.idem_mulVec_coord y)

/-- The coordinates of the isomorphism are those in the union of the chosen marks. -/
theorem pairCoord_splitEquiv {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (y : Z.spaceRange L) :
    Z.pairCoord M N (Z.splitEquiv D y) =
      (Z.act (XManifold.XHomeomorph.refl L) (Z.mark L) (Z.unionMark D) *ᵥ Z.coord L y) ∘
        (Z.colUnion D (Z.mark M) (Z.mark N)).symm :=
  Z.pairCoord_splitLinear D y

/-- The isomorphism is natural in X-homeomorphisms. -/
theorem splitEquiv_natural {M N L M' N' L' : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (D' : M'.DisjointUnion N' L') (f : M.XHomeomorph M') (g : N.XHomeomorph N')
    (h : L.XHomeomorph L') (hi : ∀ a, h.toDiffeomorph (D.i a) = D'.i (f.toDiffeomorph a))
    (hj : ∀ b, h.toDiffeomorph (D.j b) = D'.j (g.toDiffeomorph b)) (y : Z.spaceRange L) :
    Z.splitEquiv D' (Z.actEquiv h y) =
      TensorProduct.map (Z.actEquiv f).toLinearMap (Z.actEquiv g).toLinearMap
        (Z.splitEquiv D y) := by
  refine Z.pairCoord_injective M' N' ?_
  rw [pairCoord_splitEquiv, coord_actEquiv, Z.refl_mulVec_act]
  refine Eq.symm ((coordProd_map (Z.coord M) (Z.coord N) _ _ _ _ _ _ (Z.coord_actEquiv f)
    (Z.coord_actEquiv g) _).trans ?_)
  rw [show coordProd (Z.coord M) (Z.coord N) (Z.splitEquiv D y) = _ from
    Z.pairCoord_splitEquiv D y]
  refine (Z.kronecker_mulVec_union D D' f g h hi hj _ _ _ _ _).trans ?_
  rw [Z.act_mulVec_refl]

/-- The isomorphism of the exchanged pieces is the flipped isomorphism. -/
theorem splitEquiv_swap {M N L : XManifold.{u} X x n} (D : M.DisjointUnion N L)
    (D' : N.DisjointUnion M L) (hi : ∀ b, D'.i b = D.j b) (hj : ∀ a, D'.j a = D.i a)
    (y : Z.spaceRange L) :
    Z.splitEquiv D' y =
      TensorProduct.comm K (Z.spaceRange M) (Z.spaceRange N) (Z.splitEquiv D y) := by
  refine Z.pairCoord_injective N M (funext fun p => ?_)
  rw [show Z.pairCoord N M (TensorProduct.comm K _ _ (Z.splitEquiv D y)) p =
    Z.pairCoord M N (Z.splitEquiv D y) p.swap from coordProd_comm _ _ _ _]
  rw [pairCoord_splitEquiv, pairCoord_splitEquiv, Function.comp_apply, Function.comp_apply]
  rw [← Z.refl_mulVec_act (XManifold.XHomeomorph.refl L) (Z.mark L)
    (Z.union D (Z.mark M) (Z.mark N)) (Z.union D' (Z.mark N) (Z.mark M))]
  conv_rhs => rw [← Z.refl_mulVec_act (XManifold.XHomeomorph.refl L) (Z.mark L)
    (Z.union D (Z.mark M) (Z.mark N)) (Z.union D (Z.mark M) (Z.mark N))]
  rw [Z.act_swap D D' hi hj]
  change (Z.act _ _ _ *ᵥ _) ((Z.colUnion D _ _).symm
    (Z.colUnion D' _ _ ((Z.colUnion D' _ _).symm p)).swap) = _
  rw [Equiv.apply_symm_apply]

/-- The coordinates after splitting the first factor. -/
theorem coordProd_map_splitEquiv_left {M N MN P : XManifold.{u} X x n}
    (D : M.DisjointUnion N MN) (z : Z.spaceRange MN ⊗[K] Z.spaceRange P) :
    coordProd (Z.pairCoord M N) (Z.coord P)
        (TensorProduct.map (Z.splitEquiv D).toLinearMap LinearMap.id z) =
      ((Z.act (XManifold.XHomeomorph.refl MN) (Z.mark MN) (Z.unionMark D)).submatrix
          (Z.colUnion D (Z.mark M) (Z.mark N)).symm id ⊗ₖ Z.idem P) *ᵥ Z.pairCoord MN P z :=
  coordProd_map (Z.coord MN) (Z.coord P) (Z.pairCoord M N) (Z.coord P)
    (Z.splitEquiv D).toLinearMap LinearMap.id _ _
    (fun a => Z.pairCoord_splitEquiv D a) (fun b => (Z.idem_mulVec_coord b).symm) z

/-- The coordinates after splitting the second factor. -/
theorem coordProd_map_splitEquiv_right {M N P NP : XManifold.{u} X x n}
    (E : N.DisjointUnion P NP) (z : Z.spaceRange M ⊗[K] Z.spaceRange NP) :
    coordProd (Z.coord M) (Z.pairCoord N P)
        (TensorProduct.map LinearMap.id (Z.splitEquiv E).toLinearMap z) =
      (Z.idem M ⊗ₖ (Z.act (XManifold.XHomeomorph.refl NP) (Z.mark NP) (Z.unionMark E)).submatrix
          (Z.colUnion E (Z.mark N) (Z.mark P)).symm id) *ᵥ Z.pairCoord M NP z :=
  coordProd_map (Z.coord M) (Z.coord NP) (Z.coord M) (Z.pairCoord N P)
    LinearMap.id (Z.splitEquiv E).toLinearMap _ _
    (fun a => (Z.idem_mulVec_coord a).symm) (fun b => Z.pairCoord_splitEquiv E b) z

/-- The isomorphisms respect regrouping of the pieces. -/
theorem splitEquiv_assoc {M N P MN NP L : XManifold.{u} X x n} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion P L) (E₁ : N.DisjointUnion P NP) (E₂ : M.DisjointUnion NP L)
    (h₁ : ∀ a, D₂.i (D₁.i a) = E₂.i a) (h₂ : ∀ b, D₂.i (D₁.j b) = E₂.j (E₁.i b))
    (h₃ : ∀ c, D₂.j c = E₂.j (E₁.j c)) (y : Z.spaceRange L) :
    TensorProduct.assoc K _ _ _
        (TensorProduct.map (Z.splitEquiv D₁).toLinearMap LinearMap.id (Z.splitEquiv D₂ y)) =
      TensorProduct.map LinearMap.id (Z.splitEquiv E₁).toLinearMap (Z.splitEquiv E₂ y) := by
  refine coordProd_injective (Z.coord M) (Z.pairCoord N P) (Z.proj M)
    (coordProdBack (Z.proj N) (Z.proj P)) (fun _ => Z.proj_coord _)
    (coordProdBack_coordProd _ _ _ _ (fun _ => Z.proj_coord _) fun _ => Z.proj_coord _)
    (funext ?_)
  rintro ⟨i, j, l⟩
  rw [show coordProd (Z.coord M) (Z.pairCoord N P) (TensorProduct.assoc K _ _ _ _) (i, j, l) =
    coordProd (Z.pairCoord M N) (Z.coord P) _ ((i, j), l) from coordProd_assoc _ _ _ _ _ _ _]
  rw [Z.coordProd_map_splitEquiv_left D₁ (Z.splitEquiv D₂ y),
    Z.coordProd_map_splitEquiv_right E₁ (Z.splitEquiv E₂ y), pairCoord_splitEquiv,
    pairCoord_splitEquiv]
  have hl : ∀ v : Z.Col (Z.unionMark D₂) → K,
      ((((Z.act (XManifold.XHomeomorph.refl MN) (Z.mark MN) (Z.unionMark D₁)).submatrix
          (Z.colUnion D₁ (Z.mark M) (Z.mark N)).symm id) ⊗ₖ Z.idem P) *ᵥ
        (v ∘ (Z.colUnion D₂ (Z.mark MN) (Z.mark P)).symm)) ((i, j), l) =
      (Z.act (XManifold.XHomeomorph.refl L) (Z.unionMark D₂)
          (Z.union D₂ (Z.unionMark D₁) (Z.mark P)) *ᵥ v)
        ((Z.colUnion D₂ (Z.unionMark D₁) (Z.mark P)).symm
          ((Z.colUnion D₁ (Z.mark M) (Z.mark N)).symm (i, j), l)) := fun v =>
    congrFun (Z.kronecker_mulVec_union D₂ D₂ (XManifold.XHomeomorph.refl MN)
      (XManifold.XHomeomorph.refl P) (XManifold.XHomeomorph.refl L) (fun _ => rfl)
      (fun _ => rfl) (Z.mark MN) (Z.mark P) (Z.unionMark D₁) (Z.mark P) v)
      ((Z.colUnion D₁ (Z.mark M) (Z.mark N)).symm (i, j), l)
  have hr : ∀ v : Z.Col (Z.unionMark E₂) → K,
      ((Z.idem M ⊗ₖ ((Z.act (XManifold.XHomeomorph.refl NP) (Z.mark NP)
          (Z.unionMark E₁)).submatrix (Z.colUnion E₁ (Z.mark N) (Z.mark P)).symm id)) *ᵥ
        (v ∘ (Z.colUnion E₂ (Z.mark M) (Z.mark NP)).symm)) (i, (j, l)) =
      (Z.act (XManifold.XHomeomorph.refl L) (Z.unionMark E₂)
          (Z.union E₂ (Z.mark M) (Z.unionMark E₁)) *ᵥ v)
        ((Z.colUnion E₂ (Z.mark M) (Z.unionMark E₁)).symm
          (i, (Z.colUnion E₁ (Z.mark N) (Z.mark P)).symm (j, l))) := fun v =>
    congrFun (Z.kronecker_mulVec_union E₂ E₂ (XManifold.XHomeomorph.refl M)
      (XManifold.XHomeomorph.refl NP) (XManifold.XHomeomorph.refl L) (fun _ => rfl)
      (fun _ => rfl) (Z.mark M) (Z.mark NP) (Z.mark M) (Z.unionMark E₁) v)
      (i, (Z.colUnion E₁ (Z.mark N) (Z.mark P)).symm (j, l))
  rw [hl, hr, Z.refl_mulVec_act, Z.refl_mulVec_act]
  simp only [unionMark]
  conv_rhs => rw [← Z.refl_mulVec_act (XManifold.XHomeomorph.refl L) (Z.mark L)
    (Z.union D₂ (Z.union D₁ (Z.mark M) (Z.mark N)) (Z.mark P))
    (Z.union E₂ (Z.mark M) (Z.union E₁ (Z.mark N) (Z.mark P))),
    Z.act_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃]
  conv_lhs => rw [← Z.refl_mulVec_act (XManifold.XHomeomorph.refl L) (Z.mark L)
    (Z.union D₂ (Z.union D₁ (Z.mark M) (Z.mark N)) (Z.mark P))
    (Z.union D₂ (Z.union D₁ (Z.mark M) (Z.mark N)) (Z.mark P))]
  set q := (Z.colUnion E₂ (Z.mark M) (Z.union E₁ (Z.mark N) (Z.mark P))).symm
    (i, (Z.colUnion E₁ (Z.mark N) (Z.mark P)).symm (j, l)) with hq
  change _ = (Z.act _ _ _ *ᵥ _) ((Z.colUnion D₂ _ _).symm
    ((Z.colUnion D₁ _ _).symm ((Z.colUnion E₂ _ _ q).1,
      (Z.colUnion E₁ _ _ (Z.colUnion E₂ _ _ q).2).1),
      (Z.colUnion E₁ _ _ (Z.colUnion E₂ _ _ q).2).2))
  simp only [hq, Equiv.apply_symm_apply]

end HQFT.StateSum.MatrixKernel

end
