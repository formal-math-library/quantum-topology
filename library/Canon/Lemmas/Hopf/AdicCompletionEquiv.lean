/-
The adic completion of an algebra and Mathlib's adic completion of a module.
-/
import Canon.Lemmas.Hopf.AdicAlgebra
import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# The completion of an algebra is Mathlib's completion of its module

For an ideal `I` of a commutative ring `k` and a `k`-algebra `S`, the `I`-adic completion
`AdicAlgebra.completion I S` of the algebra is, as a `k`-module, Mathlib's `AdicCompletion I S`
of the module `S`, compatibly with the canonical maps. For `S = k` the identification is
multiplicative, for the product that Mathlib gives to the completion of a commutative ring at one
of its ideals.
-/

namespace AdicAlgebra

variable {k : Type*} [CommRing k] (I : Ideal k)

section Module

variable (S : Type*) [Ring S] [Algebra k S]

/-- The quotient of the algebra `S` by the ideal `Iⁿ S` is, as a `k`-module, the quotient of the
module `S` by the submodule `Iⁿ • ⊤`. -/
noncomputable def quotientEquiv (n : ℕ) :
    (S ⧸ powIdeal I S n) ≃ₗ[k] (S ⧸ (I ^ n • ⊤ : Submodule k S)) :=
  (Submodule.Quotient.restrictScalarsEquiv k (powIdeal I S n)).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (restrictScalars_powIdeal I S n)

/-- The identification of the two quotients sends the class of `s` to the class of `s`. -/
theorem quotientEquiv_mk (n : ℕ) (s : S) :
    quotientEquiv I S n (Ideal.Quotient.mk (powIdeal I S n) s) =
      Submodule.Quotient.mk (p := (I ^ n • ⊤ : Submodule k S)) s :=
  rfl

/-- The identification of the two quotients commutes with the transition maps. -/
theorem quotientEquiv_factor {m n : ℕ} (h : m ≤ n) (x : S ⧸ powIdeal I S n) :
    quotientEquiv I S m (Ideal.Quotient.factor (powIdeal_le I S h) x) =
      AdicCompletion.transitionMap I S h (quotientEquiv I S n x) := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

/-- The `I`-adic completion of the algebra `S` is, as a `k`-module, Mathlib's `I`-adic completion
of the module `S`: a compatible family of classes modulo the ideals `Iⁿ S` is a compatible family
of classes modulo the submodules `Iⁿ • ⊤`. -/
noncomputable def completionEquiv : completion I S ≃ₗ[k] AdicCompletion I S where
  toFun x := ⟨fun n => quotientEquiv I S n (x.1 n), fun {m n} h => by
    rw [← quotientEquiv_factor I S h, completion_factor I S x h]⟩
  invFun y := ⟨fun n => (quotientEquiv I S n).symm (y.1 n), fun m n h => by
    apply (quotientEquiv I S m).injective
    rw [quotientEquiv_factor I S h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact y.2 h⟩
  map_add' x y := AdicCompletion.ext fun n => map_add (quotientEquiv I S n) _ _
  map_smul' c x := AdicCompletion.ext fun n => map_smul (quotientEquiv I S n) _ _
  left_inv x := completion_ext I S fun n => (quotientEquiv I S n).symm_apply_apply _
  right_inv y := AdicCompletion.ext fun n => (quotientEquiv I S n).apply_symm_apply _

/-- The identification with Mathlib's completion acts on each component as the identification of
the quotients. -/
theorem completionEquiv_val (x : completion I S) (n : ℕ) :
    (completionEquiv I S x).val n = quotientEquiv I S n (x.1 n) :=
  rfl

/-- The identification with Mathlib's completion carries the canonical map of the one to the
canonical map of the other. -/
theorem completionEquiv_of (s : S) :
    completionEquiv I S (of I S s) = AdicCompletion.of I S s :=
  AdicCompletion.ext fun _ => rfl

end Module

/-- For the ground ring itself the identification with Mathlib's completion is multiplicative:
the completion of the algebra `k` is Mathlib's completed ring. -/
theorem completionEquiv_mul (x y : completion I k) :
    completionEquiv I k (x * y) = completionEquiv I k x * completionEquiv I k y := by
  refine AdicCompletion.ext fun n => ?_
  rw [AdicCompletion.val_mul, completionEquiv_val, completionEquiv_val, completionEquiv_val]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.1 n)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y.1 n)
  have hxy : (x * y).1 n = x.1 n * y.1 n := rfl
  rw [hxy, ← ha, ← hb, ← map_mul, quotientEquiv_mk, quotientEquiv_mk, quotientEquiv_mk]
  rfl

end AdicAlgebra
