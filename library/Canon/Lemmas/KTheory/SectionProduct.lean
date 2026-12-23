/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.NonUnitalProduct
import Canon.Lemmas.FurtherNotions.TwistedPairing.ExteriorProduct

/-!
# The product of the algebras of sections of two twistings

For a pairing over a homeomorphism the sections `a(p) ⊗ b(q)` give an equivariant map of algebras
`Γ(τ₁) ⊗ Γ(τ₂) → Γ(τ)`.  The product of classes of the twisted groups along this map is their
exterior product, also in the algebra that the three algebras of sections generate.

## Main results

* `KTheory.CompactOperatorBundle.Pairing.exists_sectionProduct`: the map of algebras.
* `KTheory.CompactOperatorBundle.Pairing.translate_tensor`: it is equivariant.
* `KTheory.CompactOperatorBundle.Pairing.isProduct_of_isProductAlong`: the two products agree.
-/

open scoped TensorProduct

noncomputable section

namespace KTheory

/-- A bilinear map that is multiplicative in both factors gives a map of the tensor product. -/
theorem exists_tensorLift {A B C : Type*} [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A]
    [SMulCommClass ℂ A A] [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
    [NonUnitalRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C]
    (m : A →ₗ[ℂ] B →ₗ[ℂ] C) (h : ∀ a a' b b', m (a * a') (b * b') = m a b * m a' b') :
    ∃ t : A ⊗[ℂ] B →ₙₐ[ℂ] C, ∀ a b, t (a ⊗ₜ b) = m a b := by
  refine ⟨{ __ := TensorProduct.lift m, map_zero' := map_zero _, map_mul' := fun x y => ?_ },
    fun a b => TensorProduct.lift.tmul a b⟩
  change TensorProduct.lift m (x * y) = TensorProduct.lift m x * TensorProduct.lift m y
  induction x with
  | zero => simp
  | add x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
  | tmul a b =>
    induction y with
    | zero => simp
    | add y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
    | tmul a' b' => simp [h]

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

/-- The product of sections: `a ⊗ b` is the section with the value `a(p) ⊗ b(q)` at `(p, q)`. -/
theorem exists_sectionProduct (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1) :
    ∃ t : τ₁.sectionAlgebra ⊗[ℂ] τ₂.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra,
      ∀ a b p q, (t (a ⊗ₜ b)).1 (μ.frame p q) = μ.left (a.1 p) * μ.right (b.1 q) := by
  choose c hc using μ.exists_section_left_mul_right hf
  have ext : ∀ {s s' : τ.sectionAlgebra},
      (∀ p q, s.1 (μ.frame p q) = s'.1 (μ.frame p q)) → s = s' := μ.section_ext hf.surjective
  let m : τ₁.sectionAlgebra →ₗ[ℂ] τ₂.sectionAlgebra →ₗ[ℂ] τ.sectionAlgebra :=
    LinearMap.mk₂ ℂ c
      (fun a a' b => ext fun p q => (hc _ _ p q).trans <| by
        change μ.left (a.1 p + a'.1 p) * _ = (c a b).1 _ + (c a' b).1 _
        rw [hc, hc, map_add, add_mul])
      (fun z a b => ext fun p q => (hc _ _ p q).trans <| by
        change μ.left (z • a.1 p) * _ = z • (c a b).1 _
        rw [hc, map_smul, smul_mul_assoc])
      (fun a b b' => ext fun p q => (hc _ _ p q).trans <| by
        change _ * μ.right (b.1 q + b'.1 q) = (c a b).1 _ + (c a b').1 _
        rw [hc, hc, map_add, mul_add])
      (fun z a b => ext fun p q => (hc _ _ p q).trans <| by
        change _ * μ.right (z • b.1 q) = z • (c a b).1 _
        rw [hc, map_smul, mul_smul_comm])
  obtain ⟨t, ht⟩ := exists_tensorLift m fun a a' b b' => ext fun p q => (hc _ _ p q).trans <| by
    change μ.left (a.1 p * a'.1 p) * μ.right (b.1 q * b'.1 q) = (c a b).1 _ * (c a' b').1 _
    rw [hc, hc, map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (μ.left (a'.1 p)),
      (μ.commute_left_right _ _).eq, mul_assoc]
  exact ⟨t, fun a b p q => (congrArg (fun s : τ.sectionAlgebra => s.1 (μ.frame p q)) (ht a b)).trans
    (hc a b p q)⟩

/-- A product along the product of sections is an exterior product. -/
theorem isProduct_of_isProductAlong (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    {t : τ₁.sectionAlgebra ⊗[ℂ] τ₂.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra}
    (ht : ∀ a b p q, (t (a ⊗ₜ b)).1 (μ.frame p q) = μ.left (a.1 p) * μ.right (b.1 q))
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action}
    (hx : τ₁.augmentation x = 0) (hy : τ₂.augmentation y = 0)
    (h : IsProductAlong τ₁.action τ₂.action τ.action t x y z) : μ.IsProduct x y z := by
  refine μ.isProduct_of_map_eq hf hx hy (h.map_eq_cross μ.commutingMaps μ.targetMap
    μ.targetMap_action fun a b => Subtype.ext ?_)
  have hl : (μ.commutingMaps.left (a : Unitization ℂ τ₁.sectionAlgebra)).1 = μ.ofLeft a := by
    simp [commutingMaps, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]
  have hr : (μ.commutingMaps.right (b : Unitization ℂ τ₂.sectionAlgebra)).1 = μ.ofRight b := by
    simp [commutingMaps, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]
  have hc : (μ.targetMap (t (a ⊗ₜ b) : Unitization ℂ τ.sectionAlgebra)).1 =
      μ.ofTarget (t (a ⊗ₜ b)) := by
    simp [targetMap, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]
  have hm : μ.ofLeft a * μ.ofRight b = μ.ofTarget (t (a ⊗ₜ b)) :=
    Prod.ext (mul_zero _) (Prod.ext (zero_mul _)
      (funext fun p => funext fun q => (ht a b p q).symm))
  rw [hc, ← hm, ← hl, ← hr]
  rfl

/-- The product of two sections moved by an element of the group is their product moved by it. -/
theorem translate_tensor (μ : Pairing τ₁ τ₂ τ f) (hf : IsHomeomorph f.1)
    {t : τ₁.sectionAlgebra ⊗[ℂ] τ₂.sectionAlgebra →ₙₐ[ℂ] τ.sectionAlgebra}
    (ht : ∀ a b p q, (t (a ⊗ₜ b)).1 (μ.frame p q) = μ.left (a.1 p) * μ.right (b.1 q)) (g : G)
    (a : τ₁.sectionAlgebra) (b : τ₂.sectionAlgebra) :
    t (τ₁.translate g a ⊗ₜ τ₂.translate g b) = τ.translate g (t (a ⊗ₜ b)) :=
  μ.section_ext hf.surjective fun p q => by
    rw [ht]
    change _ = (t (a ⊗ₜ b)).1 (g⁻¹ • μ.frame p q)
    rw [← μ.frame_smul, ht]
    rfl

end CompactOperatorBundle.Pairing

end KTheory
