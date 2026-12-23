/-
The action of the generators on a tensor product of two modules of a quantum group.
-/
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice
import Canon.Lemmas.QuantumGroup.TensorAction
import Canon.Lemmas.QuantumGroup.TorusTensor
import Canon.Lemmas.Tilting.Ribbon.TensorBar

/-!
# The generator `F_i` on a tensor product of two modules

The operator `QuantumGroup.tensorActF` on `V ⊗ V'` is the action of `F_i` on the tensor product of
the two representations of the Hopf algebra `U_q(𝔤)`. The operator
`QuantumGroup.IntegrableModule.piTensorF` on a product of integrable highest weight modules is
taken for the opposite coproduct, so for two factors it is the same operator after their exchange.

## Main statements

* `Published2.Links.QuantumGroup.tensorActF_eq_tensorRep`: the tensor product of representations.
* `Published2.Links.QuantumGroup.finTwoRev_piTensorF`: the product of two modules `V(λ)`.
-/

open scoped TensorProduct

namespace Published2.Links.QuantumGroup

open _root_.QuantumGroup _root_.QuantumGroup.IntegrableModule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (C : CartanDatum ι)

/-- For every field, parameter and pair of modules the operator `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` is the
action of `F_i` on the tensor product of the two representations of the Hopf algebra `U_q(𝔤)`. -/
theorem tensorActF_eq_tensorRep {k : Type*} [Field k] (s : kˣ) (V V' : Type*)
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V]
    [Module (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V']
    [IsScalarTower k (Uq k (s ^ C.index) (RootDatum.rootLattice C)) V'] (i : ι) :
    tensorActF C s V V' i =
      Hopf.tensorRep (A := Uq k (s ^ C.index) (RootDatum.rootLattice C))
        (Algebra.lsmul k k V) (Algebra.lsmul k k V')
        (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i) :=
  (tensorRep_F C s V V' i).symm

variable {C} {P : Type*} [AddCommGroup P] (W : WeightLattice C P) (lam : Fin 2 → P)
  (hlam : ∀ m, W.IsDominant (lam m)) (s : (RatFunc ℚ)ˣ)
  {V V' : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V] [AddCommGroup V'] [Module (RatFunc ℚ) V']
  [Module (Uq (RatFunc ℚ) (s ^ C.index) (RootDatum.rootLattice C)) V]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (s ^ C.index) (RootDatum.rootLattice C)) V]
  [Module (Uq (RatFunc ℚ) (s ^ C.index) (RootDatum.rootLattice C)) V']
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (s ^ C.index) (RootDatum.rootLattice C)) V']

/-- Let `V` and `V'` be the modules `V(λ₁)` and `V(λ₀)`: there are isomorphisms that respect the
operators `F_i` and `K_i⁻¹`.  Then the operator `F_i` of `V ⊗ V'` is the operator `F_i` of the
product of the two modules `V(λ₀)`, `V(λ₁)`, with the factors exchanged. -/
theorem finTwoRev_piTensorF (e : V ≃ₗ[RatFunc ℚ] IntegrableModule W (lam 1) (hlam 1))
    (e' : V' ≃ₗ[RatFunc ℚ] IntegrableModule W (lam 0) (hlam 0)) (i : ι)
    (heF : ∀ v, e (Uq.F (RatFunc ℚ) (s ^ C.index) (RootDatum.rootLattice C) i • v) =
      Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i • e v)
    (heK : ∀ v,
      e (Uq.K (RatFunc ℚ) (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1) • v) =
        Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum (-W.torusDatum.root i) • e v)
    (heF' : ∀ v, e' (Uq.F (RatFunc ℚ) (s ^ C.index) (RootDatum.rootLattice C) i • v) =
      Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i • e' v) (t : V ⊗[RatFunc ℚ] V') :
    PiTensorProduct.finTwoRev (RatFunc ℚ) _
        (piTensorF W lam hlam i ((PiTensorProduct.finTwoRev (RatFunc ℚ) _).symm
          (TensorProduct.congr e e' t))) =
      TensorProduct.congr e e' (tensorActF C s V V' i t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul v w =>
    rw [tensorActF_tmul, TensorProduct.congr_tmul, PiTensorProduct.finTwoRev_symm_tmul,
      piTensorF_eq_sum_lsmul, LinearMap.sum_apply]
    simp [Fin.sum_univ_two, heF, heF', heK]
    exact add_comm _ _

end Published2.Links.QuantumGroup
