import Canon.Lemmas.Links.Proofs.Hecke.WordTensor
import Canon.Lemmas.QuantumSchurWeyl.LabellingModule

/-!
# Jimbo's representation of the Hecke algebra and its image

Jimbo's action of the Hecke algebra `T i * T i = (q - q⁻¹) • T i + 1` on the tensor power `V^{⊗n}`
is `Published.Hecke.tensorRep`, with the image `Published.Hecke.exchangeAlgebra`. On the words in
`N` letters, which are a basis of `V^{⊗n}`, `QuantumSchurWeyl.tensorHecke q` is the action of the
Hecke algebra `T i * T i = (q² - 1) • T i + q²`, and `QuantumSchurWeyl.exchangeAlgebra q` is the
algebra that the exchanges of neighbouring letters generate. For every unit `q` the representations
and the algebras are the same.

## Main results

* `Published.Links.TensorHecke.exchangeAlgebra_eq`: the two algebras of operators.
* `Published.Links.TensorHecke.tensorHecke_eq`: the two representations, after the rescaling
  `T i ↦ q⁻¹ • T i` of the generators.
-/

namespace Published.Links.TensorHecke

open HeckeAlgebraB HeckeAlgebraB.TensorRep QuantumSchurWeyl WordTensor

variable {K : Type*} [Field K] {N n : ℕ}

/-- **Jimbo's representation.** For every unit `q`, `QuantumSchurWeyl.tensorHecke q` is the
representation `Published.Hecke.tensorRep`, written in the basis of words. The two Hecke algebras
are identified by `HeckeAlgebraB.sqEquiv`, which sends the generator `T i` to `q⁻¹ • T i`. -/
theorem tensorHecke_eq (q : Kˣ) (x : HeckeAlgebraB K ((q : K) - ((q⁻¹ : Kˣ) : K)) 1 n) :
    tensorHecke (N := N) (q : K) (sqEquiv q x) = toWords K N n (Hecke.tensorRep q N n x) := by
  refine DFunLike.congr_fun (f := (tensorHecke (N := N) (q : K)).comp (sqEquiv q).toAlgHom)
    (g := (toWords K N n).toAlgHom.comp (Hecke.tensorRep q N n)) (algHom_ext _ _ fun i => ?_) x
  change tensorHecke (q : K) (sqEquiv q _) = toWords K N n (Hecke.tensorRep q N n (T _ _ i))
  rw [sqEquiv_T, map_smul, toWords_tensorRep_T, tensorHecke, rep_T, Units.val_inv_eq_inv_val]
  rfl

/-- **The algebra of the exchange operators.** For every unit `q`,
`QuantumSchurWeyl.exchangeAlgebra q` is the algebra `Published.Hecke.exchangeAlgebra` of operators
on the tensor power, written in the basis of words. -/
theorem exchangeAlgebra_eq (q : Kˣ) :
    exchangeAlgebra (N := N) (n := n) (q : K) =
      (Hecke.exchangeAlgebra q N n).map (toWords K N n).toAlgHom :=
  (Hecke.map_exchangeAlgebra q N n).symm

end Published.Links.TensorHecke
