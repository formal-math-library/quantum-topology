import Canon.Lemmas.Links3.Complex.HermitianLineBundle
import Canon.Lemmas.Links3.Proofs.Complex.LineFields
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.LineFieldOps

/-!
# The dual of a line field

The proof of the Hodge-Riemann relations takes the dual of a line field in the conjugate
coordinates.  Its Hermitian line bundle is the official dual bundle.

## Main result

* `Published3.Links.LineFields.isIsometric_dual`: the two dual bundles are isometric.
-/

open HodgeRiemann Set
open scoped ComplexConjugate

namespace Published3.Links.LineFields

open GluedAtlas

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} {m : Type} [Fintype m]
  (L : X.LineField (EuclideanSpace ℂ m))

/-- The dual vectors of two charts differ by the inverse factor. -/
theorem frame_dual {σ τ : ι} {x : Space X} (hx : x ∈ range (param X σ) ∩ range (param X τ)) :
    frame L.dual σ x = (ratio L σ τ x)⁻¹ • frame L.dual τ x := by
  have h : L.vec σ (chart X σ x) = ratio L σ τ x • L.vec τ (chart X τ x) := frame_eq L hx
  have h0 : conj (ratio L σ τ x) ≠ 0 := fun h0 => L.ne_zero σ (chart X σ x) (by
    rw [h, (map_eq_zero _).1 h0, zero_smul])
  ext i
  simp only [frame, ChartAtlas.LineField.dual, h, norm_smul, mul_pow, ← Complex.normSq_eq_norm_sq,
    PiLp.smul_apply, smul_eq_mul, map_mul, mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.normSq_eq_conj_mul_self]
  field_simp

/-- **The dual of a line field.**  For every line field in `ℂ^m`, the Hermitian line bundle of the
dual line field is isometric to the dual of the Hermitian line bundle. -/
theorem isIsometric_dual : HermitianLineBundle.IsIsometric (bundle L.dual) (bundle L).dual :=
  isIsometric_bundle id (fun _ => subset_rfl)
    (fun σ τ x hx => (frame_dual L hx).trans (congrArg (· • frame L.dual τ x)
      (((bundle L).transition_dual σ τ x).trans
        (congrArg Inv.inv (mul_one (ratio L σ τ x)))).symm))
    fun σ _ _ => L.norm_sq_dual σ _

end Published3.Links.LineFields
