import Canon.KazhdanWenzl.BraidedCategorification
import Canon.Lemmas.Grothendieck.EquivOfStructureConstants
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Sign.Tensor
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Sign.TrivialAction
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Categorifications with a sign

A braided categorification of a ring `A` gives one of the group ring of the characters of `ℤˣ` with
coefficients in `A`: the objects with an action of `ℤˣ`.

## Main definitions

* `TubaWenzl.signBasis k B`: the basis of the group ring.
* `TubaWenzl.BraidedCategorification.withSign 𝒞`: the categorification.

## Main results

* `TubaWenzl.BraidedCategorification.withSign_iso_single`: the class of an object with a character.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module TensorCat TensorCat.RepParity

universe w' w v u

namespace TubaWenzl

section Ring

variable (k : Type w') [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The class of the unit object with a character. -/
def charClass : (ℤˣ →* k) →* GrothendieckRing (Action C ℤˣ) where
  toFun χ := .mk (scalarAction χ (𝟙_ C))
  map_one' := (GrothendieckRing.mk_eq_of_iso (scalarActionUnitIso k)).symm.trans
    GrothendieckRing.mk_unit
  map_mul' χ ψ := by
    rw [← GrothendieckRing.mk_tensor, GrothendieckRing.mk_eq_of_iso (scalarActionTensorIso χ ψ _ _)]
    exact GrothendieckRing.mk_eq_of_iso ((scalarActionFunctor (χ * ψ)).mapIso (λ_ (𝟙_ C)).symm)

variable (C) in
/-- The group ring of the characters maps to the Grothendieck ring of the objects with a sign. -/
def signRingHom :
    MonoidAlgebra (GrothendieckRing C) (ℤˣ →* k) →+* GrothendieckRing (Action C ℤˣ) :=
  MonoidAlgebra.liftNCRingHom (GrothendieckRing.map (Action.trivialFunctor C ℤˣ)) (charClass k)
    fun x χ => by
      refine GrothendieckRing.induction_on (p := fun x => Commute
        (GrothendieckRing.map (Action.trivialFunctor C ℤˣ) x) (charClass k χ)) x
        (fun X => ?_) (fun x y hx hy => ?_) fun x hx => ?_
      · rw [GrothendieckRing.map_mk]
        exact (GrothendieckRing.mk_tensor _ _).symm.trans
          ((GrothendieckRing.mk_eq_of_iso (β_ _ _)).trans (GrothendieckRing.mk_tensor _ _))
      · rw [map_add]
        exact hx.add_left hy
      · rw [map_neg]
        exact hx.neg_left

theorem signRingHom_single (χ : ℤˣ →* k) (X : C) :
    signRingHom k C (.single χ (.mk X)) = .mk (scalarAction χ X) := by
  rw [signRingHom, MonoidAlgebra.liftNCRingHom_single, GrothendieckRing.map_mk]
  exact (GrothendieckRing.mk_tensor _ _).symm.trans
    (GrothendieckRing.mk_eq_of_iso (trivialTensorIso χ X))

/-- **The Grothendieck ring of the objects with a sign** is the group ring of the characters. -/
theorem bijective_signRingHom [NeZero (2 : k)] [IsTensor k C] [IsSemisimple C] :
    Function.Bijective (signRingHom k C) := by
  have := isSemisimple_action k (C := C)
  have := isTensor_action k (C := C)
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  obtain ⟨c, hc⟩ := GrothendieckRing.exists_basis_of_labelling k
    (fun p : Σ _ : ℤˣ →* k, SimpleClass C => scalarAction p.1 p.2.out)
    (fun p => (simple_scalarAction_iff _ _).2 inferInstance)
    (fun p q h => by
      obtain ⟨h1, h2⟩ := nonempty_scalarAction_iso_iff.1 h
      exact Sigma.ext h1 (heq_of_eq (SimpleClass.eq_of_nonempty_out_iso h2)))
    (fun Z hZ => by
      obtain ⟨χ, X, hX, ⟨e⟩⟩ := exists_iso_scalarAction k Z
      obtain ⟨a, ⟨i⟩⟩ := SimpleClass.exists_nonempty_iso_out X hX
      exact ⟨⟨χ, a⟩, ⟨e ≪≫ (scalarActionFunctor χ).mapIso i⟩⟩)
  let d : Basis (Σ _ : ℤˣ →* k, SimpleClass C) ℤ (MonoidAlgebra (GrothendieckRing C) (ℤˣ →* k)) :=
    (Finsupp.basis fun _ => b).map (MonoidAlgebra.coeffLinearEquiv ℤ).symm
  have h : (signRingHom k C).toAddMonoidHom.toIntLinearMap =
      (d.equiv c (Equiv.refl _)).toLinearMap := d.ext fun p => by
    have hd : d p = .single p.1 (.mk p.2.out) := by
      rw [← hb, Basis.map_apply, Finsupp.coe_basis]
      rfl
    refine Eq.trans ?_ (Basis.equiv_apply ..).symm
    rw [Equiv.refl_apply, hc, hd]
    exact signRingHom_single k p.1 p.2.out
  exact (congrArg (fun f : _ →ₗ[ℤ] GrothendieckRing (Action C ℤˣ) => Function.Bijective f) h).mpr
    (d.equiv c (Equiv.refl _)).bijective

end Ring

variable {A : Type w} [Ring A]

/-- The basis of the group ring of the characters that belongs to a basis of the coefficients. -/
def signBasis (k : Type w') [Field k] (B : Set A) : Set (MonoidAlgebra A (ℤˣ →* k)) :=
  {x | ∃ χ, ∃ b ∈ B, x = .single χ b}

namespace BraidedCategorification

variable {k : Type w'} [Field k] [IsAlgClosed k] {B : Set A}
  (𝒞 : BraidedCategorification.{w', w, v, u} k B)

/-- The group ring of the characters is the Grothendieck ring of the objects with a sign. -/
def signRingEquiv [NeZero (2 : k)] :
    MonoidAlgebra A (ℤˣ →* k) ≃+* GrothendieckRing (Action 𝒞.C ℤˣ) :=
  have := 𝒞.isTensor
  have := 𝒞.isSemisimple
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := 𝒞.C)
  have := IsMultitensor.monoidalLinear (k := k) (C := 𝒞.C)
  (MonoidAlgebra.mapRingEquiv (ℤˣ →* k) 𝒞.iso.1).trans
    (RingEquiv.ofBijective _ (bijective_signRingHom k (C := 𝒞.C)))

theorem signRingEquiv_single [NeZero (2 : k)] {a : A} {X : 𝒞.C}
    (h : 𝒞.iso.1 a = .mk X) (χ : ℤˣ →* k) :
    𝒞.signRingEquiv (.single χ a) = .mk (scalarAction χ X) := by
  have := 𝒞.isTensor
  have := 𝒞.isSemisimple
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := 𝒞.C)
  have := IsMultitensor.monoidalLinear (k := k) (C := 𝒞.C)
  refine Eq.trans ?_ (signRingHom_single k χ X)
  rw [← h, ← MonoidAlgebra.mapRingEquiv_single]
  rfl

/-- **The categorification with a sign**: the objects with an action of `ℤˣ`. -/
abbrev withSign [NeZero (2 : k)] :
    BraidedCategorification.{w', max w w', v, max u v} k (signBasis k B) where
  C := Action 𝒞.C ℤˣ
  isSemisimple := have := 𝒞.isSemisimple; isSemisimple_action k
  linear := inferInstance
  isTensor := have := 𝒞.isTensor; have := 𝒞.isSemisimple; isTensor_action k
  iso := ⟨𝒞.signRingEquiv, by
    ext z
    constructor
    · rintro ⟨_, ⟨χ, b, hb, rfl⟩, rfl⟩
      obtain ⟨X, hX, h⟩ := 𝒞.iso.2.le (Set.mem_image_of_mem 𝒞.iso.1 hb)
      exact ⟨_, (simple_scalarAction_iff χ X).2 hX, 𝒞.signRingEquiv_single h χ⟩
    · rintro ⟨Z, hZ, rfl⟩
      obtain ⟨χ, X, hX, ⟨e⟩⟩ := exists_iso_scalarAction k Z
      obtain ⟨b, hb, h⟩ := 𝒞.iso.2.ge ⟨X, hX, rfl⟩
      exact ⟨_, ⟨χ, b, hb, rfl⟩, (𝒞.signRingEquiv_single h χ).trans
        (GrothendieckRing.mk_eq_of_iso e).symm⟩⟩

theorem withSign_iso_single [NeZero (2 : k)] {a : A} {X : 𝒞.C} (h : 𝒞.iso.1 a = .mk X)
    (χ : ℤˣ →* k) : 𝒞.withSign.iso.1 (.single χ a) = .mk (scalarAction χ X) :=
  𝒞.signRingEquiv_single h χ

end BraidedCategorification

end TubaWenzl
