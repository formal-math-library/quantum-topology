/-
The split Grothendieck group of the proofs and the official one.
-/
import Canon.Lemmas.KTheory.Shift
import Canon.Lemmas.Links2.Shift.Equivalence
import Canon.Other.Proofs.Category.SplitGrothendieckGroup

/-!
# The split Grothendieck group

The official split Grothendieck group `KTheory.SplitK0 C` of an additive category `C` and the group
`Canon.SplitK0 C` of the proofs are the same group: exactly one isomorphism keeps the classes of the
objects.

On both groups the Laurent polynomials with integer coefficients act.  In the official action
`KTheory.SplitK0.laurentAction` the variable acts by the shift by one of a shift of `C` by the
integers, in the action `Canon.SplitK0.laurentAction` by an additive self-equivalence of `C`.  The
two actions agree exactly if the self-equivalence and the shift by one take every object to the
same class, and every additive self-equivalence is the shift by one of some shift of `C`.

## Main statements

* `Published2.Links.SplitK0.existsUnique_addEquiv`: the groups and the classes of objects.
* `Published2.Links.SplitK0.forall_equiv_laurentAction_iff`: when the two actions agree.
* `Published2.Links.SplitK0.exists_hasShift_laurentAction`: every action of the proofs is an
  official one.
-/

open CategoryTheory CategoryTheory.Limits
open LaurentPolynomial (T)

universe v u

noncomputable section

namespace Published2.Links.SplitK0

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Action

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- Two actions of the Laurent polynomials on abelian groups commute with a homomorphism if the
actions of the variable do. -/
theorem apply_action (h : M →+ N) (α : LaurentPolynomial ℤ →+* AddMonoid.End M)
    (β : LaurentPolynomial ℤ →+* AddMonoid.End N) (hT : ∀ x, h (α (T 1) x) = β (T 1) (h x))
    (p : LaurentPolynomial ℤ) (x : M) : h (α p x) = β p (h x) := by
  have hmul {p q : LaurentPolynomial ℤ} (hp : ∀ x, h (α p x) = β p (h x))
      (hq : ∀ x, h (α q x) = β q (h x)) (x : M) : h (α (p * q) x) = β (p * q) (h x) := by
    rw [map_mul, map_mul]
    exact (hp _).trans (congrArg (β p) (hq x))
  have hα (x : M) : α (T 1) (α (T (-1)) x) = x := by
    change (α (T 1) * α (T (-1))) x = x
    rw [← map_mul, ← LaurentPolynomial.T_add]
    simp
  have hβ (y : N) : β (T (-1)) (β (T 1) y) = y := by
    change (β (T (-1)) * β (T 1)) y = y
    rw [← map_mul, ← LaurentPolynomial.T_add]
    simp
  have hneg (x : M) : h (α (T (-1)) x) = β (T (-1)) (h x) := by
    rw [← hβ (h (α (T (-1)) x)), ← hT, hα]
  induction p using LaurentPolynomial.induction_on generalizing x with
  | h_C a => simp
  | h_add hp hq =>
    rw [map_add, map_add]
    exact (map_add h _ _).trans (congrArg₂ _ (hp x) (hq x))
  | h_C_mul_T n a hp =>
    rw [LaurentPolynomial.T_add, ← mul_assoc]
    exact hmul hp hT x
  | h_C_mul_T_Z n a hp =>
    rw [sub_eq_add_neg, LaurentPolynomial.T_add, ← mul_assoc]
    exact hmul hp hneg x

end Action

variable (C : Type u) [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- The isomorphism from the official split Grothendieck group of an additive category to the group
of the proofs. -/
def equiv : KTheory.SplitK0 C ≃+ Canon.SplitK0 C :=
  AddMonoidHom.toAddEquiv
    (KTheory.SplitK0.lift Canon.SplitK0.of fun _ Y Z ⟨e⟩ =>
      (Canon.SplitK0.of_eq_of_iso e).trans (Canon.SplitK0.of_biprod Y Z))
    (Canon.SplitK0.lift KTheory.SplitK0.of (fun _ _ e => KTheory.SplitK0.of_iso e)
      fun _ _ b hb => KTheory.SplitK0.of_eq_add_of_isBilimit b hb)
    (KTheory.SplitK0.hom_ext fun X => by simp) (Canon.SplitK0.hom_ext fun X => by simp)

variable {C}

/-- The class of an object goes to its class. -/
@[simp]
theorem equiv_of (X : C) : equiv C (KTheory.SplitK0.of X) = Canon.SplitK0.of X := by
  simp [equiv]

/-- The official split Grothendieck group of an additive category and the group of the proofs are
isomorphic by exactly one isomorphism that takes the class of each object to its class. -/
theorem existsUnique_addEquiv :
    ∃! e : KTheory.SplitK0 C ≃+ Canon.SplitK0 C,
      ∀ X : C, e (KTheory.SplitK0.of X) = Canon.SplitK0.of X :=
  ⟨equiv C, equiv_of, fun _ he => AddEquiv.toAddMonoidHom_injective
    (KTheory.SplitK0.hom_ext fun X => (he X).trans (equiv_of X).symm)⟩

/-- The official action of the Laurent polynomials, for a shift of an additive category by the
integers, and the action of the proofs, for an additive self-equivalence `σ`, agree exactly if `σ`
and the shift by one take every object to the same class. -/
theorem forall_equiv_laurentAction_iff [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    (σ : C ≌ C) [σ.functor.Additive] :
    (∀ p x, equiv C (KTheory.SplitK0.laurentAction C p x) =
        Canon.SplitK0.laurentAction σ p (equiv C x)) ↔
      ∀ X : C, KTheory.SplitK0.of (σ.functor.obj X) = KTheory.SplitK0.of (X⟦(1 : ℤ)⟧) := by
  have hσ (X : C) : Canon.SplitK0.laurentAction σ (T 1) (equiv C (KTheory.SplitK0.of X)) =
      equiv C (KTheory.SplitK0.of (σ.functor.obj X)) := by
    rw [Canon.SplitK0.laurentAction_T, zpow_one, equiv_of, equiv_of]
    exact Canon.SplitK0.map_of _ X
  have hC (X : C) : KTheory.SplitK0.laurentAction C (T 1) (KTheory.SplitK0.of X) =
      KTheory.SplitK0.of (X⟦(1 : ℤ)⟧) :=
    KTheory.SplitK0.T_smul_of 1 X
  refine ⟨fun H X => (equiv C).injective (by rw [← hσ, ← H, hC]), fun H => ?_⟩
  refine apply_action (equiv C).toAddMonoidHom _ _ fun x => ?_
  refine DFunLike.congr_fun (f := (equiv C).toAddMonoidHom.comp (KTheory.SplitK0.laurentAction C
    (T 1))) (g := (Canon.SplitK0.laurentAction σ (T 1)).comp (equiv C).toAddMonoidHom)
    (KTheory.SplitK0.hom_ext fun X => ?_) x
  exact (congrArg (equiv C) ((hC X).trans (H X).symm)).trans (hσ X).symm

/-- The action of the proofs for an additive self-equivalence `σ` of an additive category is the
official action for a shift of the category by the integers in which the shift by one is `σ`. -/
theorem exists_hasShift_laurentAction (σ : C ≌ C) [σ.functor.Additive] :
    ∃ (_ : HasShift C ℤ) (_ : ∀ n : ℤ, (shiftFunctor C n).Additive),
      Nonempty (shiftFunctor C (1 : ℤ) ≅ σ.functor) ∧
        ∀ p x, equiv C (KTheory.SplitK0.laurentAction C p x) =
          Canon.SplitK0.laurentAction σ p (equiv C x) := by
  obtain ⟨_, ⟨e⟩⟩ := Shift.exists_hasShift σ
  have : (shiftFunctor C (1 : ℤ)).Additive := Functor.additive_of_iso e.symm
  have := Shift.additive_shiftFunctor (C := C)
  exact ⟨inferInstance, this, ⟨e⟩, (forall_equiv_laurentAction_iff σ).2 fun X =>
    KTheory.SplitK0.of_iso (e.symm.app X)⟩

end Published2.Links.SplitK0
