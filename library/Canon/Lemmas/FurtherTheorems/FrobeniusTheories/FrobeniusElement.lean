/-
Morita contexts that are compatible with the forms of two symmetric Frobenius algebras carry the
one Frobenius element to the other.
-/
import Canon.Lemmas.Frobenius.Copairing
import Canon.Lemmas.FurtherTheorems.FrobeniusTheories.TransferElement
import Canon.Lemmas.Morita.Compatible
import Canon.FurtherTheorems.SeparableFrobenius

/-!
# Frobenius elements and compatible Morita contexts

* `FurtherTheorems.FrobeniusTheories.isFrobeniusCompatible_of_isCompatible`: a Morita context between
  two symmetric Frobenius algebras that is compatible with the Frobenius forms carries the one
  Frobenius element to the other, because the form determines the element.
-/

universe u

open CategoryTheory Morita MulOpposite FurtherTheorems.SeparableFrobenius

open scoped TensorProduct

namespace FurtherTheorems.FrobeniusTheories

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k} {f : Context A B}
  {eA : A.carrier ⊗[k] A.carrier} {lA : A.carrier →ₗ[k] k} {eB : B.carrier ⊗[k] B.carrier}
  {lB : B.carrier →ₗ[k] k}

/-- The contraction of an element carried along a Morita context that is compatible with the forms
is carried along from a contraction of the element. -/
theorem rightContraction_sandwich (hA : ∀ x y : A.carrier, lA (x * y) = lA (y * x))
    (h : f.IsCompatible lA lB) (m m' : f.M.carrier) (n n' : f.N.carrier)
    (t : A.carrier ⊗[k] A.carrier) (z : B.carrier) :
    Frobenius.rightContraction ((LinearMap.mul k B.carrier).compr₂ lB)
        (TensorProduct.map (sandwich f m n') (sandwich f m' n) t) z =
      sandwich f m n' (Frobenius.rightContraction ((LinearMap.mul k A.carrier).compr₂ lA) t
        (f.pairA (f.N.str.rsmul (op z) n) m')) := by
  induction t using TensorProduct.induction_on with
  | zero => simp [Frobenius.rightContraction_zero]
  | tmul x y =>
    have h₁ : lB (sandwich f m' n y * z) = lA (y * f.pairA (f.N.str.rsmul (op z) n) m') := by
      rw [hA, ← f.pairA_rsmul, ← h.pairing]
      exact congrArg lB (f.pairB_rsmul z (f.M.str.rsmul (op y) m') n).symm
    simp [h₁]
  | add u v hu hv =>
    simp only [map_add, Frobenius.rightContraction_add, LinearMap.add_apply, hu, hv]

/-- A Morita context between symmetric Frobenius algebras that is compatible with the forms is
compatible with the symmetric Frobenius algebras. -/
theorem isFrobeniusCompatible_of_isCompatible (hA : Frobenius.IsSymmetricFrobeniusTriple lA eA)
    (hB : Frobenius.IsSymmetricFrobeniusTriple lB eB) (h : f.IsCompatible lA lB) :
    IsFrobeniusCompatible f eA lA eB lB := by
  have sA := (Frobenius.snakeRelations_iff _ _).1 hA.frobenius.snakeRelations
  have sB := (Frobenius.snakeRelations_iff _ _).1 hB.frobenius.snakeRelations
  refine ⟨hA, hB, Subtype.ext ((coe_transferElement_eq_iff f _ _).2 fun m m' n n' =>
    Frobenius.eq_of_rightContraction_eq sB.2 (LinearMap.ext fun z => ?_)), h⟩
  have h₁ : (f.pairB m n ⊗ₜ[k] f.pairB m' n') * eB =
      (f.pairB m n ⊗ₜ[k] (1 : B.carrier)) * (((1 : B.carrier) ⊗ₜ[k] f.pairB m' n') * eB) := by
    rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [rightContraction_sandwich hA.symmetric h, sA.1, LinearMap.id_apply, h₁,
    Frobenius.rightContraction_tmul_one_mul,
    Frobenius.rightContraction_one_tmul_mul lB hB.symmetric, sB.1, LinearMap.id_apply]
  show _ = f.pairB (f.M.str.rsmul (op (f.pairA (f.N.str.rsmul (op z) n) m')) m) n'
  rw [f.rsmul_pairA, f.pairB_lsmul, f.pairB_rsmul, mul_assoc]

end FurtherTheorems.FrobeniusTheories
