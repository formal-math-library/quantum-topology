/-
Algebras of internal endomorphisms: existence and uniqueness.
-/
import Canon.Lemmas.Ostrik.InternalHom
import Canon.Lemmas.Ostrik.Representable

/-!
# Existence and uniqueness of the algebra of internal endomorphisms

Let a monoidal category `C` act on a category `M`.

* `TensorCat.InternalHom.toInternalEnd`: an internal Hom from `X` to itself is an algebra of
  internal endomorphisms of `X`, with the multiplication and the unit of internal Homs.
* `TensorCat.InternalEnd.exists_mon_iso`: two algebras of internal endomorphisms of `X` are
  isomorphic as monoid objects, by the isomorphism that carries the evaluation to the
  evaluation.
* `TensorCat.nonempty_internalEnd`: over a fusion category acting bilinearly on a locally finite
  category, every object has an algebra of internal endomorphisms.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

universe w v₁ u₁ v₂ u₂

section Generic

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- An internal Hom from `X` to itself is an algebra of internal endomorphisms: its
multiplication is the multiplication of internal Homs and its unit their unit morphism. -/
def InternalHom.toInternalEnd {X : M} (h : InternalHom C X X) : InternalEnd C X :=
  { h with
    monObj :=
      { one := h.unit
        mul := InternalHom.comp h h h
        one_mul := InternalHom.unit_comp _ _
        mul_one := InternalHom.comp_unit _ _
        mul_assoc := InternalHom.comp_assoc _ _ _ _ _ _ }
    mul_one_eq := ⟨rfl, rfl⟩ }

/-- The evaluation of an algebra of internal endomorphisms carries its unit to the unit
constraint of the action. -/
@[reassoc]
theorem InternalEnd.one_ev {X : M} (A : InternalEnd C X) :
    η[A.obj] ⊵ₗ X ≫ A.ev = (λₗ X).hom := by
  change A.monObj.one ⊵ₗ X ≫ A.ev = _
  rw [A.one_eq_unit]
  exact InternalHom.unit_ev _

/-- The evaluation of an algebra of internal endomorphisms carries its multiplication to the
evaluation applied twice. -/
@[reassoc]
theorem InternalEnd.mul_ev {X : M} (A : InternalEnd C X) :
    μ[A.obj] ⊵ₗ X ≫ A.ev = (αₗ A.obj A.obj X).hom ≫ A.obj ⊴ₗ A.ev ≫ A.ev := by
  change A.monObj.mul ⊵ₗ X ≫ A.ev = _
  rw [A.mul_eq_comp]
  exact InternalHom.comp_ev _ _ _

/-- Two algebras of internal endomorphisms of `X` are isomorphic as monoid objects, by the
isomorphism that carries the evaluation to the evaluation. -/
theorem InternalEnd.exists_mon_iso {X : M} (A A' : InternalEnd C X) :
    ∃ i : ({ X := A.obj, mon := A.monObj } : Mon C) ≅ { X := A'.obj, mon := A'.monObj },
      i.hom.hom ⊵ₗ X ≫ A'.ev = A.ev := by
  obtain ⟨i, hi, -⟩ := InternalHom.existsUnique_iso_ev A.toInternalHom A'.toInternalHom
  have hi' : i.hom ⊵ₗ X ≫ A'.ev = A.ev := hi
  refine ⟨Mon.mkIso (M := { X := A.obj, mon := A.monObj })
    (N := { X := A'.obj, mon := A'.monObj }) i ?_ ?_, hi'⟩
  · apply A'.toInternalHom.hom_ext_ev
    change (η[A.obj] ≫ i.hom) ⊵ₗ X ≫ A'.ev = η[A'.obj] ⊵ₗ X ≫ A'.ev
    rw [comp_actionHomLeft, Category.assoc, hi', A.one_ev, A'.one_ev]
  · apply A'.toInternalHom.hom_ext_ev
    change (μ[A.obj] ≫ i.hom) ⊵ₗ X ≫ A'.ev = ((i.hom ⊗ₘ i.hom) ≫ μ[A'.obj]) ⊵ₗ X ≫ A'.ev
    rw [comp_actionHomLeft, Category.assoc, hi', A.mul_ev, comp_actionHomLeft, Category.assoc,
      A'.mul_ev, ← actionHom_id, actionAssocIso_hom_naturality_assoc, actionHom_id,
      actionHom_def, Category.assoc, ← actionHomRight_comp_assoc, hi', ← action_exchange_assoc,
      hi']

end Generic

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [IsLocallyFinite k M]

include k in
/-- Over a fusion category that acts bilinearly on a locally finite category, every object has
an algebra of internal endomorphisms. -/
theorem nonempty_internalEnd (X : M) : Nonempty (InternalEnd C X) := by
  obtain ⟨h⟩ := nonempty_internalHom k (C := C) X X
  exact ⟨h.toInternalEnd⟩

end Fusion

end TensorCat
