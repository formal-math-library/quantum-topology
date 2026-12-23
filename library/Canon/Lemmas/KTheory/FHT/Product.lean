/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Functorial
import Canon.Lemmas.KTheory.FHT.ProductAlgebra

/-!
# Exterior products of twisted classes exist and are unique

For a pairing over a homeomorphism of the base and classes of rank zero there is exactly one
class that is their exterior product; it has rank zero and is biadditive in the factors.

## Main results

* `KTheory.CommutingMaps.cross_eq_k0Product`: the two products of commuting maps agree.
* `KTheory.CompactOperatorBundle.Pairing.existsUnique_isProduct`: existence and uniqueness.
* `KTheory.CompactOperatorBundle.Pairing.IsProduct.add_left`: biadditivity.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace KTheory

section Cross

variable {G R S D : Type*} [Group G] [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S]
  [Semiring D] [Algebra ℂ D] {α : G →* (R →ₐ[ℂ] R)} {β : G →* (S →ₐ[ℂ] S)}
  {δ : G →* (D →ₐ[ℂ] D)}

/-- Commuting maps are a commuting pair. -/
theorem CommutingMaps.isCommutingPair (i : CommutingMaps α β δ) :
    IsCommutingPair α β δ i.left i.right :=
  ⟨i.commute, i.left_comm, i.right_comm⟩

variable [TopologicalSpace G]

/-- **The product by Kronecker matrices is the product of a commuting pair.** -/
theorem CommutingMaps.cross_eq_k0Product (i : CommutingMaps α β δ) (x : equivariantK0 α)
    (y : equivariantK0 β) :
    equivariantK0.cross i x y = k0Product i.isCommutingPair x y := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := equivariantK0.cross i x)
    (ψ := k0Product i.isCommutingPair x) fun Q => ?_) y
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.cross i).flip (equivariantK0.of Q))
    (ψ := (k0Product i.isCommutingPair).flip (equivariantK0.of Q)) fun P => ?_) x
  have hc : equivariantK0.cross i (equivariantK0.of P) (equivariantK0.of Q) =
      equivariantK0.of (i.prod P Q) := by
    exact (DFunLike.congr_fun (equivariantK0.lift_of _ _ _ P) _).trans
      (equivariantK0.lift_of _ _ _ Q)
  have hM : (tensorMatrix i.left i.right P.matrix Q.matrix).submatrix finProdFinEquiv.symm
      finProdFinEquiv.symm = (i.prod P Q).matrix := Matrix.ext fun _ _ => rfl
  have hR : (fun g => (tensorRep P.rep Q.rep g).submatrix finProdFinEquiv.symm
      finProdFinEquiv.symm) = ⇑(i.prod P Q).rep := funext fun _ => rfl
  rw [AddMonoidHom.flip_apply, AddMonoidHom.flip_apply, hc, k0Product_of,
    ← idemClass_matrix]
  have hE := idemEquiv_submatrix (σ := δ) finProdFinEquiv.symm
    (isIdempotentElem_tensorMatrix i.isCommutingPair P.isIdempotentElem Q.isIdempotentElem)
    (Intertwines.tensor i.isCommutingPair P.equivariant Q.equivariant)
  rw [hM, hR] at hE
  exact (idemClass_congr _ _ _ _ _ _ hE).symm

end Cross

/-- The sums of solutions of `φ z = ψ x y` are solutions. -/
theorem biadditive_solutions {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] (φ : D →+ C) (ψ : A →+ B →+ C) {x x' : A} {y y' : B} {z z' : D}
    (h : φ z = ψ x y) :
    (φ z' = ψ x' y → φ (z + z') = ψ (x + x') y) ∧ (φ z' = ψ x y' → φ (z + z') = ψ x (y + y')) ∧
      φ (-z) = ψ (-x) y := by
  refine ⟨fun h' => ?_, fun h' => ?_, ?_⟩ <;> simp [*]

namespace CompactOperatorBundle.Pairing

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  (μ : Pairing τ₁ τ₂ τ f)

/-- The first quotient is equivariant. -/
theorem toLeft_productAction (g : G) (r : μ.productAlgebra) :
    μ.toLeft (μ.productAction g r) = τ₁.action g (μ.toLeft r) := rfl

/-- The second quotient is equivariant. -/
theorem toRight_productAction (g : G) (r : μ.productAlgebra) :
    μ.toRight (μ.productAction g r) = τ₂.action g (μ.toRight r) := rfl

/-- The first quotient of a product vanishes when the second factor has rank zero. -/
theorem map_toLeft_cross (x : equivariantK0 τ₁.action) {y : equivariantK0 τ₂.action}
    (hy : τ₂.augmentation y = 0) :
    equivariantK0.map μ.toLeft
        μ.toLeft_productAction
        (equivariantK0.cross μ.commutingMaps x y) =
      0 := by
  have hl : μ.toLeft.comp μ.commutingMaps.left = AlgHom.id ℂ _ :=
    AlgHom.ext fun u => (μ.toLeft_commutingMaps u 0).1
  have hr : μ.toLeft.comp μ.commutingMaps.right =
      (Algebra.ofId ℂ _).comp (Unitization.fstHom ℂ τ₂.sectionAlgebra) :=
    AlgHom.ext fun u => (μ.toLeft_commutingMaps 0 u).2
  have h₁ : IsCommutingPair τ₁.action τ₂.action τ₁.action
      (μ.toLeft.comp μ.commutingMaps.left) (μ.toLeft.comp μ.commutingMaps.right) :=
    ⟨fun a b => (μ.commutingMaps.commute a b).map μ.toLeft,
      fun g a => by simp only [hl, AlgHom.id_apply],
      fun g b => by simp [hr, Algebra.ofId_apply, action, Unitization.algebraMap_eq_inl]⟩
  have h₂ : IsCommutingPair τ₁.action (1 : G →* (ℂ →ₐ[ℂ] ℂ)) τ₁.action (AlgHom.id ℂ _)
      (Algebra.ofId ℂ _) :=
    ⟨fun a c => (Algebra.commute_algebraMap_right c a), fun _ _ => rfl,
      fun g c => by simp [Algebra.ofId_apply]⟩
  have h₃ : IsCommutingPair τ₁.action τ₂.action τ₁.action
      ((AlgHom.id ℂ _).comp (AlgHom.id ℂ _))
      ((Algebra.ofId ℂ _).comp (Unitization.fstHom ℂ τ₂.sectionAlgebra)) :=
    ⟨fun a b => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.ofId_apply]
        exact Algebra.commute_algebraMap_right _ _,
      fun g a => by simp only [AlgHom.comp_apply, AlgHom.id_apply],
      fun g b => by simp [Algebra.ofId_apply, action, Unitization.algebraMap_eq_inl]⟩
  rw [CommutingMaps.cross_eq_k0Product, map_k0Product _ μ.toLeft _ h₁,
    k0Product_congr (hl.trans (AlgHom.id_comp _).symm) hr h₁ h₃,
    ← k0Product_map h₂ (AlgHom.id ℂ _) (fun _ _ => rfl) (Unitization.fstHom ℂ _) τ₂.fstHom_action,
    show equivariantK0.map (Unitization.fstHom ℂ _) τ₂.fstHom_action y = 0 from hy, map_zero]

/-- The second quotient of a product vanishes when the first factor has rank zero. -/
theorem map_toRight_cross {x : equivariantK0 τ₁.action} (hx : τ₁.augmentation x = 0)
    (y : equivariantK0 τ₂.action) :
    equivariantK0.map μ.toRight
        μ.toRight_productAction
        (equivariantK0.cross μ.commutingMaps x y) =
      0 := by
  have hl : μ.toRight.comp μ.commutingMaps.left =
      (Algebra.ofId ℂ _).comp (Unitization.fstHom ℂ τ₁.sectionAlgebra) :=
    AlgHom.ext fun u => (μ.toRight_commutingMaps u 0).1
  have hr : μ.toRight.comp μ.commutingMaps.right = AlgHom.id ℂ _ :=
    AlgHom.ext fun u => (μ.toRight_commutingMaps 0 u).2
  have h₁ : IsCommutingPair τ₁.action τ₂.action τ₂.action
      (μ.toRight.comp μ.commutingMaps.left) (μ.toRight.comp μ.commutingMaps.right) :=
    ⟨fun a b => (μ.commutingMaps.commute a b).map μ.toRight,
      fun g b => by simp [hl, Algebra.ofId_apply, action, Unitization.algebraMap_eq_inl],
      fun g a => by simp only [hr, AlgHom.id_apply]⟩
  have h₂ : IsCommutingPair (1 : G →* (ℂ →ₐ[ℂ] ℂ)) τ₂.action τ₂.action (Algebra.ofId ℂ _)
      (AlgHom.id ℂ _) :=
    ⟨fun c a => (Algebra.commute_algebraMap_left c a),
      fun g c => by simp [Algebra.ofId_apply], fun _ _ => rfl⟩
  have h₃ : IsCommutingPair τ₁.action τ₂.action τ₂.action
      ((Algebra.ofId ℂ _).comp (Unitization.fstHom ℂ τ₁.sectionAlgebra))
      ((AlgHom.id ℂ _).comp (AlgHom.id ℂ _)) :=
    ⟨fun a b => by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, Algebra.ofId_apply]
        exact Algebra.commute_algebraMap_left _ _,
      fun g b => by simp [Algebra.ofId_apply, action, Unitization.algebraMap_eq_inl],
      fun g a => by simp only [AlgHom.comp_apply, AlgHom.id_apply]⟩
  rw [CommutingMaps.cross_eq_k0Product, map_k0Product _ μ.toRight _ h₁,
    k0Product_congr hl (hr.trans (AlgHom.id_comp _).symm) h₁ h₃,
    ← k0Product_map h₂ (Unitization.fstHom ℂ _) τ₁.fstHom_action (AlgHom.id ℂ _) (fun _ _ => rfl),
    show equivariantK0.map (Unitization.fstHom ℂ _) τ₁.fstHom_action x = 0 from hx, map_zero,
    AddMonoidHom.zero_apply]

/-- A class that has the product equation with a factor of rank zero has rank zero. -/
theorem augmentation_eq_zero_of_map_eq {x : equivariantK0 τ₁.action}
    {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action}
    (h : equivariantK0.map μ.targetMap μ.targetMap_action z =
      equivariantK0.cross μ.commutingMaps x y)
    (hy : τ₂.augmentation y = 0) : τ.augmentation z = 0 := by
  have hi := μ.toLeft_productAction
  have hc : ∀ g u, μ.toLeft.comp μ.targetMap (τ.action g u) =
      τ₁.action g (μ.toLeft.comp μ.targetMap u) := fun g u => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, μ.targetMap_action, hi]
  have h₀ : equivariantK0.map μ.toLeft hi (equivariantK0.map μ.targetMap μ.targetMap_action z) =
      0 := by
    rw [h]
    exact μ.map_toLeft_cross x hy
  rw [k0_map_map _ _ _ _ hc] at h₀
  have h₁ := congrArg (equivariantK0.map (Unitization.fstHom ℂ _) τ₁.fstHom_action) h₀
  rw [map_zero, k0_map_map_eq _ hc _ _ (Unitization.fstHom ℂ _) τ.fstHom_action fun u => by
    simp [(μ.quotients_targetMap u).1]] at h₁
  exact h₁

/-- Over a homeomorphism, classes of rank zero with the product equation are a product. -/
theorem isProduct_of_map_eq (hf : IsHomeomorph f.1) {x : equivariantK0 τ₁.action}
    {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action} (hx : τ₁.augmentation x = 0)
    (hy : τ₂.augmentation y = 0)
    (h : equivariantK0.map μ.targetMap μ.targetMap_action z =
      equivariantK0.cross μ.commutingMaps x y) : μ.IsProduct x y z :=
  ⟨hf, hx, hy, μ.augmentation_eq_zero_of_map_eq h hy, h⟩

/-- **Exterior products of classes of rank zero exist and are unique.** -/
theorem existsUnique_isProduct (hf : IsHomeomorph f.1) {x : equivariantK0 τ₁.action}
    {y : equivariantK0 τ₂.action} (hx : τ₁.augmentation x = 0) (hy : τ₂.augmentation y = 0) :
    ∃! z, μ.IsProduct x y z := by
  obtain ⟨z, -, hz⟩ := (μ.isSplitPair hf).exists_map_eq
    (μ.map_toLeft_cross x hy) (μ.map_toRight_cross hx y)
  refine ⟨z, μ.isProduct_of_map_eq hf hx hy hz, fun z' hz' =>
    sub_eq_zero.1 ((μ.isSplitPair hf).eq_zero_of_map_eq_zero ?_ ?_)⟩
  · rw [map_sub]
    exact sub_eq_zero.2 (hz'.augmentation_product.trans
      (μ.augmentation_eq_zero_of_map_eq hz hy).symm)
  · rw [map_sub, sub_eq_zero]
    exact hz'.map_eq_cross.trans (Eq.symm hz)

variable {μ}

/-- Two products of the same classes are equal. -/
theorem IsProduct.unique {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {z z' : equivariantK0 τ.action} (h : μ.IsProduct x y z) (h' : μ.IsProduct x y z') : z = z' :=
  (μ.existsUnique_isProduct h.isHomeomorph h.augmentation_left h.augmentation_right).unique h h'

/-- Products add in the first factor. -/
theorem IsProduct.add_left {x x' : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {z z' : equivariantK0 τ.action} (h : μ.IsProduct x y z) (h' : μ.IsProduct x' y z') :
    μ.IsProduct (x + x') y (z + z') :=
  ⟨h.isHomeomorph, by rw [map_add, h.augmentation_left, h'.augmentation_left, add_zero],
    h.augmentation_right,
    by rw [map_add, h.augmentation_product, h'.augmentation_product, add_zero],
    (biadditive_solutions (y' := y) _ _ h.map_eq_cross).1 h'.map_eq_cross⟩

/-- Products add in the second factor. -/
theorem IsProduct.add_right {x : equivariantK0 τ₁.action} {y y' : equivariantK0 τ₂.action}
    {z z' : equivariantK0 τ.action} (h : μ.IsProduct x y z) (h' : μ.IsProduct x y' z') :
    μ.IsProduct x (y + y') (z + z') :=
  ⟨h.isHomeomorph, h.augmentation_left,
    by rw [map_add, h.augmentation_right, h'.augmentation_right, add_zero],
    by rw [map_add, h.augmentation_product, h'.augmentation_product, add_zero],
    (biadditive_solutions (x' := x) _ _ h.map_eq_cross).2.1 h'.map_eq_cross⟩

variable (μ) in
/-- The product with zero is zero. -/
theorem isProduct_zero_left (hf : IsHomeomorph f.1) {y : equivariantK0 τ₂.action}
    (hy : τ₂.augmentation y = 0) : μ.IsProduct 0 y 0 :=
  μ.isProduct_of_map_eq hf (map_zero _) hy (by simp)

variable (μ) in
/-- The product with zero is zero. -/
theorem isProduct_zero_right (hf : IsHomeomorph f.1) {x : equivariantK0 τ₁.action}
    (hx : τ₁.augmentation x = 0) : μ.IsProduct x 0 0 :=
  μ.isProduct_of_map_eq hf hx (map_zero _) (by simp)

/-- Products change sign with the first factor. -/
theorem IsProduct.neg_left {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {z : equivariantK0 τ.action} (h : μ.IsProduct x y z) : μ.IsProduct (-x) y (-z) :=
  ⟨h.isHomeomorph, by rw [map_neg, h.augmentation_left, neg_zero], h.augmentation_right,
    by rw [map_neg, h.augmentation_product, neg_zero],
    (biadditive_solutions (x' := x) (y' := y) (z' := z) _ _ h.map_eq_cross).2.2⟩

end CompactOperatorBundle.Pairing

end KTheory
