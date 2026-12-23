/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SplitAugmentation
import Canon.Lemmas.KTheory.TwistingClasses
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# The twisted `K`-group when the algebra of sections has a unit

For a twisting with a Hilbert space of finite dimension over a compact base, the constant
function with value the identity operator is a section, and the sections vanishing at infinity
form an algebra `A` with unit, on which the group acts by translation.  The algebra `Γ₀⁺` of
the sections with a new unit adjoined is then the product of `A` and `ℂ`, by the map
`z + f ↦ (z 1 + f, z)`, and the twisted equivariant `K`-group, the kernel of the augmentation on
the equivariant `K_0` of `Γ₀⁺`, is the equivariant `K_0` of `A`.
-/

namespace KTheory

namespace CompactOperatorBundle

variable {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)

/-- For a Hilbert space of finite dimension over a compact base, the constant function with
value the identity operator is a section vanishing at infinity. -/
theorem isSection_one [FiniteDimensional ℂ H] [CompactSpace X] :
    τ.IsSection (1 : P → H →L[ℂ] H) := by
  refine ⟨continuous_const, fun p => ?_, fun p u => ?_, fun ε _ =>
    ⟨Set.univ, isCompact_univ, fun p hp => absurd (Set.mem_univ _) hp⟩⟩
  · have := FiniteDimensional.proper ℂ H
    exact isCompactOperator_of_locallyCompactSpace_dom _
  · rw [Pi.one_apply, Pi.one_apply, mul_one, Unitary.star_mul_self_of_mem u.2]

/-- When the constant function with value the identity operator is a section, the sections
vanishing at infinity form a subalgebra with unit of the algebra of all functions on the
frames with operators as values. -/
def unitalSections (h1 : τ.IsSection (1 : P → H →L[ℂ] H)) :
    Subalgebra ℂ (P → H →L[ℂ] H) where
  carrier := {f | τ.IsSection f}
  mul_mem' h h' := h.mul h'
  one_mem' := h1
  add_mem' h h' := h.add h'
  zero_mem' := isSection_zero
  algebraMap_mem' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact h1.smul z

variable (h1 : τ.IsSection (1 : P → H →L[ℂ] H))

/-- The translation `f ↦ (p ↦ f (g⁻¹ p))` by an element of the group, as a map of the algebra
with unit of the sections. -/
def unitalTranslate (g : G) : τ.unitalSections h1 →ₐ[ℂ] τ.unitalSections h1 where
  toFun f := ⟨fun p => f.1 (g⁻¹ • p), IsSection.comp_inv_smul g f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The action of the group by translation on the algebra with unit of the sections. -/
def unitalAction : G →* (τ.unitalSections h1 →ₐ[ℂ] τ.unitalSections h1) where
  toFun := τ.unitalTranslate h1
  map_one' := AlgHom.ext fun f => Subtype.ext (funext fun p => by
    change f.1 ((1 : G)⁻¹ • p) = f.1 p
    rw [inv_one, one_smul])
  map_mul' g h := AlgHom.ext fun f => Subtype.ext (funext fun p => by
    change f.1 ((g * h)⁻¹ • p) = f.1 (h⁻¹ • g⁻¹ • p)
    rw [mul_inv_rev, mul_smul])

/-- The value at a frame of a translated section. -/
theorem unitalAction_apply (g : G) (a : τ.unitalSections h1) (p : P) :
    (τ.unitalAction h1 g a).1 p = a.1 (g⁻¹ • p) :=
  rfl

/-- A section, as an element of the algebra with unit of the sections. -/
def toUnital : τ.sectionAlgebra →ₙₐ[ℂ] τ.unitalSections h1 where
  toFun f := ⟨f.1, f.2⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- An element of the algebra with unit of the sections, as a section. -/
def ofUnital : τ.unitalSections h1 →ₙₐ[ℂ] τ.sectionAlgebra where
  toFun f := ⟨f.1, f.2⟩
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- The map `z + f ↦ z 1 + f` from the sections with a new unit adjoined to the algebra with
unit of the sections. -/
def unitizationToUnital : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] τ.unitalSections h1 :=
  Unitization.lift (τ.toUnital h1)

/-- The value at a frame of the image of `z + f` is `z 1 + f(p)`. -/
theorem unitizationToUnital_apply (r : Unitization ℂ τ.sectionAlgebra) (p : P) :
    (τ.unitizationToUnital h1 r).1 p = r.fst • (1 : H →L[ℂ] H) + r.snd.1 p := by
  rw [unitizationToUnital, Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply,
    Algebra.algebraMap_eq_smul_one]
  rfl

/-- The map `z + f ↦ z 1 + f` commutes with the actions of the group. -/
theorem unitizationToUnital_action (g : G) (r : Unitization ℂ τ.sectionAlgebra) :
    τ.unitizationToUnital h1 (τ.action g r) = τ.unitalAction h1 g (τ.unitizationToUnital h1 r) := by
  have h : (τ.unitizationToUnital h1).comp (τ.action g) =
      (τ.unitalAction h1 g).comp (τ.unitizationToUnital h1) :=
    Unitization.algHom_ext'' fun f => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, action_inr, unitizationToUnital,
        Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, NonUnitalAlgHom.toAlgHom_apply,
        Unitization.fst_inr, Unitization.fst_inr, Unitization.snd_inr, Unitization.snd_inr,
        map_zero, zero_add, zero_add]
      rfl
  exact DFunLike.congr_fun h r

/-- The inclusion of the algebra with unit of the sections in the sections with a new unit
adjoined; it does not preserve the unit. -/
def unitalToUnitization : τ.unitalSections h1 →ₙₐ[ℂ] Unitization ℂ τ.sectionAlgebra :=
  (Unitization.inrNonUnitalAlgHom ℂ τ.sectionAlgebra).comp (τ.ofUnital h1)

/-- The inclusion of the algebra with unit of the sections takes `a` to the section `a`. -/
theorem unitalToUnitization_apply (a : τ.unitalSections h1) :
    τ.unitalToUnitization h1 a = ((τ.ofUnital h1 a : τ.sectionAlgebra) :
      Unitization ℂ τ.sectionAlgebra) :=
  rfl

/-- For a Hilbert space of finite dimension over a compact base, the twisted equivariant
`K`-group is the equivariant `K_0` of the algebra with unit of the sections: the map induced by
`z + f ↦ z 1 + f` restricts to an isomorphism from the twisted `K`-group. -/
theorem exists_addEquiv_twistedK [IsTopologicalGroup G] [CompactSpace G] :
    ∃ φ : equivariantK0 (τ.unitalAction h1) ≃+ τ.twistedK,
      ∀ x : τ.twistedK, φ.symm x =
        equivariantK0.map (τ.unitizationToUnital h1) (τ.unitizationToUnital_action h1)
          (x : equivariantK0 τ.action) := by
  have hι : ∀ g a, τ.unitalToUnitization h1 (τ.unitalAction h1 g a) =
      τ.action g (τ.unitalToUnitization h1 a) := fun g a => by
    rw [unitalToUnitization_apply, unitalToUnitization_apply, action_inr]
    rfl
  have hπι : ∀ a, τ.unitizationToUnital h1 (τ.unitalToUnitization h1 a) = a := fun a => by
    rw [unitalToUnitization_apply, unitizationToUnital, Unitization.lift_apply,
      NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr, Unitization.snd_inr, map_zero,
      zero_add]
    rfl
  have hει : ∀ a, Unitization.fstHom ℂ τ.sectionAlgebra (τ.unitalToUnitization h1 a) = 0 :=
    fun a => Unitization.fst_inr (R := ℂ) (τ.ofUnital h1 a)
  have hdec : ∀ r : Unitization ℂ τ.sectionAlgebra,
      r = τ.unitalToUnitization h1 (τ.unitizationToUnital h1 r) +
        Unitization.fstHom ℂ τ.sectionAlgebra r • (1 - τ.unitalToUnitization h1 1) := fun r => by
    refine Unitization.ext ?_ ?_
    · change r.fst = (0 : ℂ) + r.fst * (1 - 0)
      rw [zero_add, sub_zero, mul_one]
    · refine Subtype.ext (funext fun p => ?_)
      change r.snd.1 p = (τ.unitizationToUnital h1 r).1 p + r.fst • ((0 : H →L[ℂ] H) - 1)
      rw [unitizationToUnital_apply, zero_sub, smul_neg]
      abel
  obtain ⟨φ, -, hφ⟩ := equivariantK0.exists_addEquiv_ker
    (R := Unitization ℂ τ.sectionAlgebra) (A := τ.unitalSections h1) (α := τ.action)
    (β := τ.unitalAction h1) (τ.unitizationToUnital h1) (τ.unitizationToUnital_action h1)
    (τ.unitalToUnitization h1) hι (Unitization.fstHom ℂ τ.sectionAlgebra) τ.fstHom_action hπι
    hει hdec
  exact ⟨φ, hφ⟩

/-- For a Hilbert space of finite dimension over a compact base, the sections form a subalgebra
`A` with unit of the algebra of all functions on the frames, on which the group acts by
translation; `z + f ↦ z 1 + f` is an equivariant map `π` of algebras from the sections with a
new unit adjoined to `A`; and the map that `π` induces on the equivariant `K_0` restricts to an
isomorphism from the twisted `K`-group onto the equivariant `K_0` of `A`. -/
theorem exists_subalgebra_addEquiv_twistedK [IsTopologicalGroup G] [CompactSpace G]
    [FiniteDimensional ℂ H] [CompactSpace X] :
    ∃ (A : Subalgebra ℂ (P → H →L[ℂ] H)) (β : G →* (A →ₐ[ℂ] A))
      (π : Unitization ℂ τ.sectionAlgebra →ₐ[ℂ] A) (hπ : ∀ g r, π (τ.action g r) = β g (π r))
      (φ : equivariantK0 β ≃+ τ.twistedK),
      (∀ f, f ∈ A ↔ f ∈ τ.sectionAlgebra) ∧ (∀ g (a : A) p, (β g a).1 p = a.1 (g⁻¹ • p)) ∧
      (∀ r p, (π r).1 p = r.fst • (1 : H →L[ℂ] H) + r.snd.1 p) ∧
      ∀ x : τ.twistedK, φ.symm x = equivariantK0.map π hπ (x : equivariantK0 τ.action) := by
  obtain ⟨φ, hφ⟩ := τ.exists_addEquiv_twistedK τ.isSection_one
  exact ⟨τ.unitalSections τ.isSection_one, τ.unitalAction _, τ.unitizationToUnital _,
    τ.unitizationToUnital_action _, φ, fun f => Iff.rfl, fun g a p => rfl,
    τ.unitizationToUnital_apply _, hφ⟩

end CompactOperatorBundle

end KTheory
