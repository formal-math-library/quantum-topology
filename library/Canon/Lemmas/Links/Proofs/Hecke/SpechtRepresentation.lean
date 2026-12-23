import Canon.Lemmas.Links.Hecke.SeminormalRepresentation
import Canon.Lemmas.QuantumSchurWeyl.LabellingModule

/-!
# Specht modules in Jimbo's normalisation

Let `v` be a unit of a field such that `v ^ 2` is generic. The Specht module of a Young diagram `μ`
is a representation `HeckeAlgebraB.spechtRep` of the Hecke algebra with the quadratic relation
`(T - v) (T + v⁻¹) = 0`. It is the seminormal representation
`Published.Hecke.seminormalRepresentation` of `μ` for the parameters `q = v ^ 2` and `s = v⁻¹`.

## Main definitions

* `Published.Links.SpechtRepresentation.spechtEquiv`: the isomorphism of the two vector spaces.

## Main results

* `Published.Links.SpechtRepresentation.spechtRep_spechtEquiv`: it commutes with the Hecke algebra.
-/

noncomputable section

open HeckeAlgebraB Published.Young

namespace Published.Links.SpechtRepresentation

universe u

variable {k : Type u} [Field k] {n : ℕ} {v : kˣ}
  (hv : HeckeAlgebraB.Seminormal.IsGeneric ((v : k) * v)) (μ : YoungDiagram) (hμ : μ.card = n)

/-- The isomorphism of the vector space with a basis indexed by the standard tableaux of a Young
diagram with its Specht module: it takes a tableau to itself. -/
def spechtEquiv : (StandardTableau μ.cells n →₀ k) ≃ₗ[k] (spechtRep v hv μ hμ).V :=
  SeminormalRepresentation.tableauEquiv (Seminormal.ordConnected_cells μ)

/-- **Specht modules.** The representation `HeckeAlgebraB.spechtRep` on the Specht module of a Young
diagram agrees with `Published.Hecke.seminormalRepresentation` for the parameters `q = v ^ 2` and
`s = v⁻¹`: the isomorphism `spechtEquiv` commutes with the action of every element of the Hecke
algebra. -/
theorem spechtRep_spechtEquiv (x : HeckeAlgebraB k ((v : k) - ((v⁻¹ : kˣ) : k)) 1 n)
    (w : StandardTableau μ.cells n →₀ k) :
    (spechtRep v hv μ hμ).ρ x (spechtEquiv hv μ hμ w) = spechtEquiv hv μ hμ
      (Hecke.seminormalRepresentation (s := v⁻¹) ((SeminormalQInt.isGeneric_iff _).1 hv)
        (by rw [mul_sub, Units.inv_mul_cancel_left, mul_one])
        (by rw [sq, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul]) μ.cells
        (Seminormal.ordConnected_cells μ) n x w) := by
  let e := SeminormalRepresentation.tableauEquiv (K := k) (m := n) (Seminormal.ordConnected_cells μ)
  suffices h : (Seminormal.rep hv (Seminormal.ordConnected_cells μ) n).comp (sqEquiv v).toAlgHom =
      (e.conjAlgEquiv k).toAlgHom.comp (Hecke.seminormalRepresentation (s := v⁻¹)
        ((SeminormalQInt.isGeneric_iff _).1 hv) _ _ μ.cells (Seminormal.ordConnected_cells μ) n) by
    exact (LinearMap.congr_fun (DFunLike.congr_fun h x) (e w)).trans (by simp; rfl)
  refine HeckeAlgebraB.algHom_ext _ _ fun i => LinearMap.ext fun w => ?_
  obtain ⟨w, rfl⟩ := e.surjective w
  simpa [sqEquiv_T, -Units.val_inv_eq_inv_val] using
    SeminormalRepresentation.smul_rep_tableauEquiv (s := v⁻¹) hv _ _ _ i w

end Published.Links.SpechtRepresentation
