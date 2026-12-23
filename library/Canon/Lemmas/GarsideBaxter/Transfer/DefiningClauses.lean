/-
The defining clauses of the notions of twisted transfer matrices.
-/
import Canon.Lemmas.QuantumAffine.RaisingIntertwiner
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# Defining clauses of the transfer-matrix notions

The development uses the notions `IsNodeZeroPair`, `weightPairing`, the relations `IsRaisingIntertwiner`,
`IsTensorOfSimples` and the sums behind the transfer matrices through the statements below.  The
coefficients `transferCoefficient`, and the two transfer matrices made of them, are `twistedTrace`,
`torusSum` and `loweringSeries` applied to it, once their hypotheses on `Θ` and `h` are given; the
lemmas are about the latter, so that they hold without these hypotheses.

## Main statements

* `GarsideBaxter.Transfer.isNodeZeroPair_iff`, `GarsideBaxter.Transfer.isRaisingIntertwiner_iff`.
* `GarsideBaxter.Transfer.transferCoefficient_def`, `GarsideBaxter.Transfer.transferMatrix_def`,
  `GarsideBaxter.Transfer.coeff_transferSeriesMatrix`.
* `GarsideBaxter.Transfer.weightPairing_def`.
* `GarsideBaxter.Transfer.isTensorOfSimples_induction`.
-/

open TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

section node

variable {e₀ : borel C q} {f₀ : QuantumLoop C q}
  {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}

/-- A pair of generators of the node `0`: multiples of Beck's brackets along a path with the
normalised commutator. -/
theorem isNodeZeroPair_iff :
    IsNodeZeroPair C q e₀ f₀ ↔ ∃ l j, IsHighestRootPath C l j ∧
      (∃ c : ℂˣ, (e₀ : QuantumLoop C q) = (c : ℂ) • toLoop C q (eZero C q l j)) ∧
      (∃ c : ℂˣ, f₀ = (c : ℂ) • toLoop C q (fZero C q l j)) ∧
      (((q ^ (C.rootNorm C.highestRoot / 2) : ℂˣ) : ℂ) -
            ((q ^ (C.rootNorm C.highestRoot / 2))⁻¹ : ℂˣ)) •
          ((e₀ : QuantumLoop C q) * f₀ - f₀ * e₀) =
        (Borel.kZero C q 1 : QuantumLoop C q) - (Borel.kZero C q (-1) : QuantumLoop C q) :=
  Iff.rfl

/-- An R-matrix family: a pair of generators, the component `1` in degree zero, components in the
spans of monomials of their degree, and the exchange of the two coproducts. -/
theorem isRaisingIntertwiner_iff :
    IsRaisingIntertwiner C q e₀ f₀ Θ ↔ IsNodeZeroPair C q e₀ f₀ ∧ Θ 0 = 1 ∧
      (∀ β, Θ β ∈ Submodule.span ℂ {t | ∃ l l' : List (Option I),
        (∀ o, l.count o = β o) ∧ (∀ o, l'.count o = β o) ∧
          t = (l.map (nodeE C q e₀)).prod ⊗ₜ[ℂ] (l'.map (nodeF C q f₀)).prod}) ∧
      ∀ (β : Option I → ℕ) (o : Option I),
        Θ β * ((1 : borel C q) ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) +
            (if β o = 0 then 0 else Θ (β - Pi.single o 1)) *
              (nodeE C q e₀ o ⊗ₜ[ℂ] (nodeK C q (-1) o : QuantumLoop C q)) =
          ((1 : borel C q) ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) * Θ β +
            (nodeE C q e₀ o ⊗ₜ[ℂ] (nodeK C q 1 o : QuantumLoop C q)) *
              (if β o = 0 then 0 else Θ (β - Pi.single o 1)) :=
  Iff.rfl

/-- The generators of an R-matrix family are a pair of generators of the node `0`. -/
theorem rMatrix_nodePair (h : IsRaisingIntertwiner C q e₀ f₀ Θ) : IsNodeZeroPair C q e₀ f₀ :=
  (isRaisingIntertwiner_iff.1 h).1

/-- The component of degree zero of an R-matrix family is `1`. -/
theorem rMatrix_zero (h : IsRaisingIntertwiner C q e₀ f₀ Θ) : Θ 0 = 1 :=
  (isRaisingIntertwiner_iff.1 h).2.1

/-- The component of degree `β` is a combination of products of monomials of degree `β`. -/
theorem rMatrix_mem_span (h : IsRaisingIntertwiner C q e₀ f₀ Θ) (β : Option I → ℕ) :
    Θ β ∈ Submodule.span ℂ {t | ∃ l l' : List (Option I),
      (∀ o, l.count o = β o) ∧ (∀ o, l'.count o = β o) ∧
        t = (l.map (nodeE C q e₀)).prod ⊗ₜ[ℂ] (l'.map (nodeF C q f₀)).prod} :=
  (isRaisingIntertwiner_iff.1 h).2.2.1 β

/-- The components exchange the two coproducts of the `e_o`. -/
theorem rMatrix_exchange (h : IsRaisingIntertwiner C q e₀ f₀ Θ) (β : Option I → ℕ) (o : Option I) :
    Θ β * ((1 : borel C q) ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) +
        (if β o = 0 then 0 else Θ (β - Pi.single o 1)) *
          (nodeE C q e₀ o ⊗ₜ[ℂ] (nodeK C q (-1) o : QuantumLoop C q)) =
      ((1 : borel C q) ⊗ₜ[ℂ] (nodeE C q e₀ o : QuantumLoop C q)) * Θ β +
        (nodeE C q e₀ o ⊗ₜ[ℂ] (nodeK C q 1 o : QuantumLoop C q)) *
          (if β o = 0 then 0 else Θ (β - Pi.single o 1)) :=
  (isRaisingIntertwiner_iff.1 h).2.2.2 β o

end node

section transfer

variable (Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q) (h : ℂ)
  (V : ModuleCat.{0} (borel C q)) (W : TypeOneModule C q) (m : ℕ)

/-- The coefficient of `u^y z^m` as the weight trace of `Θ_{mδ}` times the Cartan factor. -/
theorem transferCoefficient_def (y : I → ℤ) :
    twistedTrace C q Θ h V W m y =
      TensorProduct.lift
          ((LinearMap.lsmul ℂ (Module.End ℂ W)).compl₁₂ (weightTrace C q V y)
            W.loopEnd.toLinearMap)
          (Θ (imaginaryDegree C m)) *
        cartanFactor C q h y W :=
  rfl

/-- The transfer matrix at a point of the torus as the sum of its coefficients. -/
theorem transferMatrix_def (u : I → ℂˣ) :
    (torusSum (twistedTrace C q Θ h V W m) u) =
      ∑ᶠ y : I → ℤ, ((∏ i, u i ^ y i : ℂˣ) : ℂ) • twistedTrace C q Θ h V W m y :=
  rfl

/-- The coefficient at `y^n` of an entry of the series matrix. -/
theorem coeff_transferSeriesMatrix {D : ℕ} (b : Module.Basis (Fin D) ℂ W) (n : I →₀ ℕ)
    (r c : Fin D) :
    MvPowerSeries.coeff n ((loweringSeries C b (twistedTrace C q Θ h V W m)) r c) =
      b.repr (twistedTrace C q Θ h V W m
        (fun j => -∑ i, C.cartan j i * (n i : ℤ)) (b c)) r :=
  rfl

end transfer

/-- The invariant form of two weights, through the inverse of the Cartan matrix. -/
theorem weightPairing_def (y z : I → ℤ) :
    weightPairing C y z =
      ∑ i, (C.d i : ℚ) * ((C.cartan.map (Int.castRingHom ℚ))⁻¹.mulVec fun j => (y j : ℚ)) i *
        (z i : ℚ) :=
  rfl

/-- A simple type 1 module is a tensor product of simple modules. -/
theorem isTensorOfSimples_of_isSimpleModule (S : TypeOneModule C q)
    (hS : IsSimpleModule (QuantumAffine C q) S) : IsTensorOfSimples C q S :=
  .simple S hS

/-- A property of simple modules that passes to the product with one more simple factor holds for
all tensor products of simple modules. -/
theorem isTensorOfSimples_induction {motive : TypeOneModule C q → Prop}
    (simple : ∀ S : TypeOneModule C q, IsSimpleModule (QuantumAffine C q) S → motive S)
    (tensor : ∀ W S T : TypeOneModule C q, motive W → IsSimpleModule (QuantumAffine C q) S →
      IsTensorProduct C q W S T → motive T)
    {W : TypeOneModule C q} (hW : IsTensorOfSimples C q W) : motive W := by
  induction hW with
  | simple S hS => exact simple S hS
  | tensor W S T _ hS hT ih => exact tensor W S T ih hS hT

end GarsideBaxter.Transfer
