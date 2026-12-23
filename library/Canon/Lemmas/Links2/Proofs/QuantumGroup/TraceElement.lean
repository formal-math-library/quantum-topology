/-
The central elements of quantum traces in the proofs and the Drinfeld–Reshetikhin map.
-/
import Canon.Bridge.Proofs.HenningsSmall.TraceElement
import Canon.Lemmas.Links2.Proofs.QuantumGroup.SmallRMatrix
import Canon.Lemmas.Links2.Proofs.QuantumGroup.SmallSlTwoTraces
import Canon.Published2.Quasitriangular.DrinfeldMap

/-!
# Central elements of quantum traces

For a module `V` of the quotient `UqSl2.SmallU ζ ℓ` of `U_ζ(sl₂)` the proofs apply the trace on `V`,
weighted by `K⁻¹`, to the first factor of the double braiding (`HenningsSmall.traceElt`). This is
the value of the official Drinfeld–Reshetikhin map at the official quantum character of `V`.

## Main statements

* `traceElt_eq_drinfeldMap`: the comparison in the quotient.
* `ofQuotient_traceElt`: the comparison in the official small quantum group. The R-matrix of the
  proofs being the companion of the official one, it is the map of the inverse R-matrix that occurs.
-/

noncomputable section

open TensorProduct

namespace Published2.Links.TraceElement

open HenningsSmall UqSl2 Quasitriangular

universe u

section Algebra

variable {k A B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- For the flip of `R` the linear form stands on the first factor of the double braiding. -/
theorem drinfeldMap_comm (R : A ⊗[k] A) (f : Module.Dual k A) :
    drinfeldMap k (TensorProduct.comm k A A R) f =
      TensorProduct.lid k A (f.rTensor A (TensorProduct.comm k A A R * R)) := by
  have h₁ : ∀ X : A ⊗[k] A, TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A X)) =
      TensorProduct.lid k A (f.rTensor A X) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul a b => simp
  rw [← h₁]
  exact congrArg (fun X => TensorProduct.rid k A (f.lTensor A X))
    (map_mul (Algebra.TensorProduct.comm k A A) (TensorProduct.comm k A A R) R).symm

/-- An isomorphism of algebras carries the map of an R-matrix to the map of its image. -/
theorem map_drinfeldMap (φ : A ≃ₐ[k] B) (R : A ⊗[k] A) (f : Module.Dual k B) :
    φ (drinfeldMap k R (f ∘ₗ φ.toLinearMap)) =
      drinfeldMap k (Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom R) f := by
  set Φ := Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom
  have h₁ : ∀ X : A ⊗[k] A, φ (TensorProduct.rid k A ((f ∘ₗ φ.toLinearMap).lTensor A X)) =
      TensorProduct.rid k B (f.lTensor B (Φ X)) := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul a b => simp [Φ]
  have h₂ : ∀ X : A ⊗[k] A, Φ (TensorProduct.comm k A A X) = TensorProduct.comm k B B (Φ X) :=
    fun X => by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add X Y hX hY => simp only [map_add, hX, hY]
      | tmul a b => simp [Φ]
  refine (h₁ _).trans ?_
  rw [map_mul, h₂]
  rfl

end Algebra

section Quotient

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
  (ρ : SmallU q ℓ →ₐ[k] Module.End k V)

/-- **The element of a quantum trace** is the value of the official map at the official quantum
character, for all `q` and `ℓ` and every module of finite dimension. -/
theorem traceElt_eq_drinfeldMap [Module.Finite k V] :
    traceElt ρ = drinfeldMap k (TensorProduct.comm k _ _ (rMatrix q ℓ))
      (Hopf.quantumCharacter ρ (toSmall q ℓ (gen Gen.Kinv))) := by
  rw [← SmallSlTwo.traceForm_eq, drinfeldMap_comm]
  rw [traceElt]

/-- On a module of infinite dimension, which has no quantum character, the element is zero. -/
theorem traceElt_eq_zero (hV : ¬ Module.Finite k V) : traceElt ρ = 0 := by
  rw [traceElt, SmallSlTwo.traceForm_eq_zero ρ hV, LinearMap.rTensor_zero, LinearMap.zero_apply,
    map_zero]

end Quotient

section Official

open _root_.QuantumGroup

variable {k : Type u} [Field k] (ζ : kˣ) (ℓ : ℕ) [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]
  {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]

/-- **The element of a quantum trace** in the official small quantum group: the value, at the
official quantum character with the group-like element `K⁻¹`, of the official map for the inverse of
the official R-matrix. -/
theorem ofQuotient_traceElt (ρ : SmallSlTwo ζ ℓ →ₐ[k] Module.End k V) :
    SmallSlTwo.ofQuotient ζ ℓ (traceElt (ρ.comp (SmallSlTwo.ofQuotient ζ ℓ))) =
      drinfeldMap k (Ring.inverse (SmallSlTwo.rMatrix ζ ℓ))
        (Hopf.quantumCharacter ρ (SmallSlTwo.K ζ ℓ ^ (ℓ - 1))) := by
  let φ := (SmallSlTwo.algEquivQuotient ζ ℓ).symm
  have hφ : φ.toAlgHom = SmallSlTwo.ofQuotient ζ ℓ := rfl
  have hR : Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom
      (TensorProduct.comm k _ _ (rMatrix ζ ℓ)) = Ring.inverse (SmallSlTwo.rMatrix ζ ℓ) := by
    refine Eq.trans ?_ (Ring.inverse_unit ⟨_, _, (SmallSlTwo.rMatrix_mul_comm ζ ℓ).1,
      (SmallSlTwo.rMatrix_mul_comm ζ ℓ).2⟩).symm
    rw [hφ]
    show _ = TensorProduct.comm k _ _ _
    generalize rMatrix ζ ℓ = X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul a b => simp
  have hf : Hopf.quantumCharacter (ρ.comp (SmallSlTwo.ofQuotient ζ ℓ))
      (toSmall ζ ℓ (gen Gen.Kinv)) =
        Hopf.quantumCharacter ρ (SmallSlTwo.K ζ ℓ ^ (ℓ - 1)) ∘ₗ φ.toLinearMap := by
    refine LinearMap.ext fun x => congrArg (fun y => LinearMap.trace k V (ρ y)) ?_
    show SmallSlTwo.ofQuotient ζ ℓ (toSmall ζ ℓ (gen Gen.Kinv) * x) = _
    rw [map_mul, SmallSlTwo.ofQuotient_gen]
    rfl
  rw [traceElt_eq_drinfeldMap, hf, ← hR]
  exact map_drinfeldMap (A := SmallU ζ ℓ) φ _ _

end Official

end Published2.Links.TraceElement

end
