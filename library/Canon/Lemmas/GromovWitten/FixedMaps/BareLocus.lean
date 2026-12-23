/-
The classes of the virtual localisation formula at the fixed maps without a closed part.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BareDeformations
import Canon.Lemmas.GromovWitten.FixedMaps.OpenLocalization

/-!
# The fixed maps without a closed part in the virtual localisation formula

If the stable maps `f : (Σ, ∂Σ) → (X, L)` that the circle fixes have no closed part, there is one of
them (`GromovWitten.FixedMaps.fixedLocus_eq_discs`), which consists of one or two discs.  We show
that the two classes in the formula for the open invariants
(`GromovWitten.FixedMaps.openInvariant_eq_locusIntegral`) are those that the deformations of `f`
give.

## Main results

* `GromovWitten.FixedMaps.locusVirtualClass_eq_one`: the virtual class.
* `GromovWitten.FixedMaps.locusNormalClass_eq_bareTangentEuler`: the virtual normal bundle.
* `GromovWitten.FixedMaps.openInvariant_eq_bareTangentEuler`: the open invariants.
-/

open GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q g d h n : ℕ} {μ : Fin h → ℕ} (ε : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q)
  (hμ : ∀ j, 0 < μ j) (hgd : ¬(0 < d ∨ 2 < 2 * g + (h + n)))

include hgd

/-- **The virtual class** of the space of the fixed maps without a closed part is `1`, and the
circle fixes no obstruction `H¹(Σ, f^*TX)`. -/
theorem locusVirtualClass_eq_one : weightPart (bareH1 P Q ε μ).ρ 0 = ⊥ ∧
    locusVirtualClass (g := g) (d := d) (n := n) ε hP hQ hPQ hμ = 1 :=
  ⟨weightPart_zero_bareH1 hP hQ hμ, dif_neg hgd⟩

/-- **The Euler class of the virtual normal bundle** of the space of the fixed maps without a closed
part is that of the moving part of `H⁰(Σ, f^*TX) + Def Σ - H¹(Σ, f^*TX) - Aut Σ`. -/
theorem locusNormalClass_eq_bareTangentEuler (h0 : 0 < h) :
    locusNormalClass (g := g) (d := d) (n := n) ε hP hQ hPQ hμ =
      algebraMap ℂ _ (bareTangentEuler P Q ε μ n) := by
  rw [locusNormalClass, dif_neg hgd, bareNormalClass_eq hP hQ ε hμ h0 (by omega)]

omit hgd

include hPQ in
/-- **The open invariants without a closed part** are given by the deformations of the fixed map:
the product of the classes, divided by the Euler class of the virtual normal bundle and by the
number of automorphisms. -/
theorem openInvariant_eq_bareTangentEuler (h0 : 0 < h) (hn : h + n ≤ 2) (γ : Fin n → Fin 2 → ℚ) :
    (openInvariant P Q 0 0 μ (List.ofFn γ) : ℂ) = (∏ k, (γ k 0 : ℂ)) /
      (bareTangentEuler P Q ε μ n * Nat.card (discs (n := n) ε hP hQ hμ h0 hn).automorphisms) := by
  rw [openInvariant_eq_bareNormalClass (Nat.add_pos_left hP Q) hμ h0 _ (by simpa),
    List.length_ofFn, bareNormalClass_eq hP hQ ε hμ h0 hn, card_automorphisms_discs hPQ,
    List.map_ofFn, List.prod_ofFn, Nat.cast_prod]
  rfl

end GromovWitten.FixedMaps
