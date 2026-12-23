/-
The values of surfaces of genus one and two.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Proofs.OperatorLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.TwistedTraces

/-!
# The values of surfaces of genus one and two

The values for the products of a torus with the circle are known.  The numbers of the product of a
surface of genus two and a torus are traces, and their limits determine the values for genus two.

## Main result

* `FurtherProofs.InstantonKnot.exists_hasValues`: the values.
-/

open Module Function InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {o₀ : ∀ N : FloerSlice, N.datum.Signs} (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
  (hσ : ∀ {ι κ : Type} [Finite ι] [Finite κ] {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {X : Bordism N N'} (m : X.Model) {r : ι → ℕ} {r' : κ → ℕ}, Injective r → Injective r' →
    ∀ Q : Perturbation m.bundle, Nonempty (Bordism.SignSystem m.ends Q o₀ r r'))
  (hS : ∀ N : FloerSlice, ∃ η d τ, N.HasOfficialSigns η d (o₀ N) ∧
    Official.IsCarried N.orientation d τ)
include ho₀ hσ hS

/-- **The values of surfaces of genus one and two.** -/
theorem exists_hasValues {g : ℕ} (hg : 0 < g) (hg' : g ≤ 2) :
    ∃ (A : Marked) (a : FloerData A.orientation A.curve) (d : OrientationData a),
      A.IsTwistedProduct g ∧ HasValues (d.muOfMap A.surface) d.muPoint g ∧
        finrank ℂ ↥(topEigenspace (d.muOfMap A.surface) d.muPoint g) = 1 := by
  obtain rfl | rfl : g = 1 ∨ g = 2 := by omega
  · obtain ⟨a, d, -⟩ := exists_muPoint_threeTorus
    exact ⟨threeTorus, a, d, isProductOf_threeTorus.isTwistedProduct,
      (isProductOf_threeTorus.hasValues_one d).2.2.2⟩
  obtain ⟨V⟩ := (numbers ho₀ hσ hS).nonempty_values
  have O : OperatorLaws := operatorLaws fun N => (hS N).imp fun _ ⟨d, τ, h, h'⟩ =>
    ⟨d, τ, o₀ N, h, h', ho₀ N⟩
  obtain ⟨p₁, q₁, p₂, q₂, p₃, q₃, h₁, h₂, h₃, -, h32, h⟩ := exists_areTwistedTraces ho₀ hσ hS
  exact V.exists_hasValues_of_tendsto O h₁ h₂ h₃ h32 h

end FurtherProofs.InstantonKnot
