/-
Tensor products of direct sums of nets.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.DirectSumNet
import Canon.Lemmas.FurtherNotions.ConformalNets.OppositeDualizable
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFinite

/-!
# Tensor products of direct sums of nets

A tensor product of two finite direct sums of nets is the direct sum of tensor products of their
members.

## Main results

* `FurtherNotions.ConformalNets.isDirectSum_tensorProduct`: distributivity.
-/

open ConformalNet VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- **Tensor products distribute over direct sums.** -/
theorem isDirectSum_tensorProduct {m n : ℕ} {A B T : Net} {A' : Fin m → Net} {B' : Fin n → Net}
    {U : Fin m × Fin n → Net} (τ : Net.TensorProduct A B T) (hA : A.IsDirectSum A')
    (hB : B.IsDirectSum B') (σ : ∀ k, Net.TensorProduct (A' k.1) (B' k.2) (U k)) :
    T.IsDirectSum fun l : Fin (m * n) => U (finProdFinEquiv.symm l) := by
  obtain ⟨P, hP, hP₁, hA⟩ := exists_centralFamily_of_isDirectSum hA
  obtain ⟨Q, hQ, hQ₁, hB⟩ := exists_centralFamily_of_isDirectSum hB
  choose ρ hρ hρn using hA
  choose θ hθ hθn using hB
  choose α _ using fun i => NetIso.exists_inverse (A := (P i).summand) (B := A' i)
    ⟨fun I => ⟨ρ i I, isNormalMap_of_bijective (ρ i I) (hρ i I)⟩, hρ i, hρn i⟩
  choose β _ using fun j => NetIso.exists_inverse (A := (Q j).summand) (B := B' j)
    ⟨fun I => ⟨θ j I, isNormalMap_of_bijective (θ j I) (hθ j I)⟩, hθ j, hθn j⟩
  choose σ' _ using fun k : Fin m × Fin n => exists_tensorProduct_congr (σ k) (α k.1).hom
    (α k.1).bijective (α k.1).natural (β k.2).hom (β k.2).bijective (β k.2).natural
  exact isDirectSum_of_tensorProduct τ P Q hP hP₁ hQ hQ₁ U σ'

end FurtherNotions.ConformalNets
