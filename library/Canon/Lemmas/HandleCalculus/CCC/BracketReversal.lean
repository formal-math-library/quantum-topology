/-
The trisection bracket does not depend on the directions of the curves.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Reversal
import Canon.Trisection.Code

/-!
# The bracket of a reversed curve

Running an `α`-curve backwards reverses its list and changes the signs of its crossings; for a
doublet of involutory algebras the bracket stays the same.

## Main results

* `HandleCalculus.bracket_reverse`.
-/

open Coalgebra WithConv Trisection

noncomputable section

namespace HandleCalculus

universe u

variable {k : Type u} {A B C : Type u} [Field k] [CharZero k] [Ring A] [HopfAlgebra k A]
  [FiniteDimensional k A] [Ring B] [HopfAlgebra k B] [FiniteDimensional k B] [Ring C]
  [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)

open Classical in
/-- For a doublet of involutory algebras the bracket does not change when an `α`-curve is run
backwards: its list is reversed and the sign of each of its crossings changes. -/
theorem bracket_reverse (hA : Hopf.IsInvolutory k A) (hC : Hopf.IsInvolutory k C)
    (hR : Hopf.IsDoubletPairing R) {g : ℕ} (D : Code g) (i : Fin g)
    {LA : Fin g → List (Fin D.numAB ⊕ Fin D.numCA)}
    (oA : (List.ofFn LA).flatten.Nodup ∧ ∀ x, x ∈ (List.ofFn LA).flatten)
    (hi : LA i = (D.curveA i).reverse) (hne : ∀ j, j ≠ i → LA j = D.curveA j) :
    (⟨D.numAB, D.numBC, D.numCA, LA, D.curveB, D.curveC,
      fun x => if Sum.inl x ∈ D.curveA i then -D.signAB x else D.signAB x, D.signBC,
      fun z => if Sum.inr z ∈ D.curveA i then -D.signCA z else D.signCA z,
      oA, D.curveB_once, D.curveC_once⟩ : Code g).bracket P Q R = D.bracket P Q R := by
  change Code.stateSum _ P Q R (Hopf.regularElement k A) (Hopf.regularElement k B)
    (Hopf.regularElement k C) = D.stateSum P Q R (Hopf.regularElement k A)
      (Hopf.regularElement k B) (Hopf.regularElement k C)
  rw [← TripleCode.value_ofCode, ← TripleCode.value_ofCode]
  exact TripleCode.value_reverse P Q R _ _ _ hR hA hC (isCotrace_regularElement hA).antipode_eq
    _ _ (TripleCode.isSimple_ofCode D) (TripleCode.isSimple_ofCode _) i hi hne rfl rfl rfl
    (fun _ h => if_pos h) (fun _ h => if_neg h) (fun _ h => if_pos h) (fun _ h => if_neg h)

end HandleCalculus

end
