/-
The Cartan data of the classical series.
-/
import Canon.Hopf.FRT.Classical.Datum
import Canon.Lemmas.Links2.Proofs.QuantumGroup.Datum
import Canon.Other.Proofs.QuantumGroup.CartanDatum.Classical

/-!
# The Cartan data of the classical series

The Cartan data `Canon.CartanDatum.typeB n`, `typeC n` and `typeD n` are the official Cartan data of
the classical series for `so_{2n+1}`, `sp_{2n}` and `so_{2n}`, for every `n`, under the equivalence
`Published2.Links.QuantumGroup.cartanDatum` of the two types of Cartan data.
-/

namespace Published2.Links.ClassicalDatum

open Published2.Links.QuantumGroup

/-- The Cartan datum of type `B n` is the official one of the series `B`, for every `n`. -/
theorem cartanDatum_typeB (n : ℕ) :
    cartanDatum (Canon.CartanDatum.typeB n) = ClassicalSeries.cartanDatum .B n := rfl

/-- The Cartan datum of type `C n` is the official one of the series `C`, for every `n`. -/
theorem cartanDatum_typeC (n : ℕ) :
    cartanDatum (Canon.CartanDatum.typeC n) = ClassicalSeries.cartanDatum .C n := rfl

/-- The Cartan datum of type `D n` is the official one of the series `D`, for every `n`. -/
theorem cartanDatum_typeD (n : ℕ) :
    cartanDatum (Canon.CartanDatum.typeD n) = ClassicalSeries.cartanDatum .D n := rfl

end Published2.Links.ClassicalDatum
