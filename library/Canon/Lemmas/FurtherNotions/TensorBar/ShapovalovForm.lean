/-
The bar involution of a tensor product of integrable modules, the Shapovalov form and the standard
vectors.
-/
import Canon.Lemmas.FurtherNotions.TensorBar
import Canon.Lemmas.FurtherNotions.TensorBar.QuasiR
import Canon.Lemmas.QuantumGroup.TwistedShapovalov
import Canon.QuantumGroup.LatticeTwistedShapovalov
import Canon.QuantumGroup.StandardVector

/-!
# The bar involution, the Shapovalov form and the standard vectors of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`

Let `c` be the tensor product of the bar involutions of the factors.  The Shapovalov form
`⟨Θ v, w⟩_Ш` of the tensor product at `(c v, c w)` is the form `Carrier.twistedShapovalov` at
`(v, w)`, which is invariant for the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`
(`twistedShapovalov_tensorBar`), and `c` takes the standard vectors formed with that coproduct to
those formed with its bar-conjugate (`tensorBar_standardVector`).
-/

open scoped TensorProduct

namespace FurtherNotions.TensorBar

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

section RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The quasi-R-matrix is the conjugate of its bar-conjugate: `Θ (c x) = c (Θ̄ x)`. -/
theorem quasiR_piTensorBar (x : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.quasiR C lam (piTensorBar C lam x) = piTensorBar C lam (Carrier.quasiRBar C lam x) := by
  rw [quasiR_apply, piTensorBar_piTensorBar]

/-- The factor-wise q-Shapovalov form twisted by the quasi-R-matrix at `(c v, c w)` is the form that
is invariant for the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` at `(v, w)`. -/
theorem piTensorShapovalov_quasiR_piTensorBar
    (v w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    Carrier.piTensorShapovalov C lam (Carrier.quasiR C lam (piTensorBar C lam v))
        (piTensorBar C lam w) = Carrier.twistedShapovalov C lam v w := by
  rw [quasiR_piTensorBar, piTensorShapovalov_piTensorBar]
  exact (piTensorShapovalovFlip_eq_flip C lam (Carrier.quasiRBar C lam v) w).symm

/-- The bar involution takes the standard vector of a double Stendhal triple to the one formed with
the bar-conjugate coproduct. -/
theorem piTensorBar_standardVector {ν : Multiset I} (s : KLR.StendhalTriple lam ν)
    (up : Fin (Multiset.card ν) → Bool) :
    piTensorBar C lam (Carrier.standardVector C lam s up) =
      Carrier.standardVector C lam s up true := by
  have h : ∀ (n : ℕ) (f g : (⨂[RatFunc ℚ] m, Carrier C (lam m)) → Fin n →
      ⨂[RatFunc ℚ] m, Carrier C (lam m)) (x : ⨂[RatFunc ℚ] m, Carrier C (lam m)),
      (∀ x a, piTensorBar C lam (f x a) = g (piTensorBar C lam x) a) →
      piTensorBar C lam (Fin.foldl n f x) = Fin.foldl n g (piTensorBar C lam x) := by
    intro n
    induction n with
    | zero => exact fun f g x _ => by rw [Fin.foldl_zero, Fin.foldl_zero]
    | succ n ih =>
      intro f g x hfg
      rw [Fin.foldl_succ, Fin.foldl_succ,
        ih (fun x a => f x a.succ) (fun x a => g x a.succ) _ fun x a => hfg x a.succ, hfg]
  unfold Carrier.standardVector
  rw [h _ _ _ _ fun x a => ?_, piTensorBar_tprod_vector]
  cases up a
  · exact piTensorBar_lowerGen C lam _ _ x
  · exact piTensorBar_raiseGen C lam _ _ x

end RootForm

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  {l : ℕ} (lam : Fin l → P) (hlam : ∀ m, W.IsDominant (lam m))

/-- The bar involution takes the standard vectors of the coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` to those
of its bar-conjugate. -/
theorem tensorBar_standardVector {ν : Multiset I}
    (s : KLR.StendhalTriple (fun m i => (W.coroot i (lam m)).toNat) ν) :
    tensorBar W lam hlam (standardVector W lam hlam s) =
      standardVector W lam hlam s (bar := true) :=
  piTensorBar_standardVector C (fun m => labels W (lam m)) s _

/-- The Shapovalov form of the tensor product at `(c v, c w)` is the form that is invariant for the
coproduct `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` at `(v, w)`. -/
theorem twistedShapovalov_tensorBar
    (v w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule W (lam m) (hlam m)) :
    twistedShapovalov W lam hlam (tensorBar W lam hlam v) (tensorBar W lam hlam w) =
      Carrier.twistedShapovalov C (fun m => labels W (lam m)) v w :=
  piTensorShapovalov_quasiR_piTensorBar C (fun m => labels W (lam m)) v w

end FurtherNotions.TensorBar
