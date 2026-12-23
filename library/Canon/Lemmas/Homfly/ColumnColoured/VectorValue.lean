/-
The quantum invariant of the vector representation is the HOMFLY polynomial.
-/
import Canon.Lemmas.Homfly.ColumnColoured.Framing
import Canon.Lemmas.Homfly.ColumnColoured.SingleBox
import Canon.Lemmas.Homfly.InvariantSpecialization
import Canon.Lemmas.Homfly.QuantumSpecialization
import Canon.Lemmas.Homfly.SymmetricColoured.CableTrace

/-!
# The invariant of the vector representation of `sl_N`

The invariant of `sl_N` of a link with framing zero, with the vector representation on every
component, is the HOMFLY polynomial at `a = q ^ N` and `z = q - q⁻¹`, times the quantum integer `N`
and a power of `q` that the linking numbers give.

## Main results

* `Homfly.IsHomflyPolynomial.specialises`: the values of the HOMFLY polynomial.
* `Homfly.eq_of_isLinkValue_vector`: the comparison.
-/

noncomputable section

namespace Homfly

open HeckeAlgebraB HeckeAlgebraB.ContentRep MvPolynomial QuantumGroup QuantumInvariant SymColour
open YoungDiagram
open LMOV.Cable (rankParam)
open scoped Manifold

/-- The HOMFLY polynomial over `ℚ(a, q)` has the HOMFLY polynomial with the values of its
parameters as value. -/
theorem IsHomflyPolynomial.specialises {F : Type*} [Field F] [Algebra ℚ F]
    {φ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F} {a z : AQFieldˣ} {a' z' : Fˣ}
    (ha : Specialises φ (a : AQField) a') (hz : Specialises φ (z : AQField) z')
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      AQField} (hP : IsHomflyPolynomial a (z : AQField) P)
    {P' : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → F}
    (hP' : IsHomflyPolynomial a' (z' : F) P') {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) :
    Specialises φ (P n K) (P' n K) := by
  obtain ⟨α, rfl, rfl⟩ := exists_specUnit ha
  obtain ⟨ζ, rfl, rfl⟩ := exists_specUnit hz
  have h1 := map_polynomial_eq_of_isHomflyPolynomial
    ((specRing φ).subtype.comp (laurentHom α⁻¹ ζ)) (RingHom.id AQField)
    (by simp [laurentHom_C_T]) (by simp [laurentHom_T]) (Units.ne_zero _) hP K
  have h2 := map_polynomial_eq_of_isHomflyPolynomial
    ((specValue φ).comp (laurentHom α⁻¹ ζ)) (RingHom.id F)
    (by simp [laurentHom_C_T]) (by simp [laurentHom_T]) (Units.ne_zero _) hP' K
  rw [RingHom.id_apply] at h1 h2
  rw [← h1, ← h2]
  exact specialises_specValue φ _

/-- **The vector representation of `sl_N`.**  The invariant of `sl_N`, `N = n + 1`, of a link with
framing zero and the vector representation on every component is the HOMFLY polynomial at
`a = q ^ N` and `z = q - q⁻¹` times the quantum integer `N` and a power of `q ^ (1 / N)` that the
linking numbers give.  Here `q` is `s ^ N` for the variable `s`. -/
theorem eq_of_isLinkValue_vector {k n : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k.succ} {y : RatFunc ℚ}
    (hy : IsLinkValue (CartanDatum.typeA n) rankParam ⟨L.toSphere, 0⟩
      (fun _ i => if (i : ℕ) + 1 = 1 then 1 else 0) y)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      RatFunc ℚ}
    (hP : IsHomflyPolynomial (rankParam ^ ((n + 1) * (n + 1)))
      ((RatFunc.X : RatFunc ℚ) ^ (n + 1) - (RatFunc.X ^ (n + 1))⁻¹) P) :
    y = RatFunc.X ^ (((n + 1 : ℤ) * (n + 1) - 1) *
        (2 * ∑ i, ∑ j, if i < j then L.linkingNumber i j else 0)) *
      ((RatFunc.X ^ ((n + 1) * (n + 1)) - (RatFunc.X ^ ((n + 1) * (n + 1)))⁻¹) /
        (RatFunc.X ^ (n + 1) - (RatFunc.X ^ (n + 1))⁻¹) * P k L.toSphere) := by
  obtain ⟨_, _, _, -, -, -, -, hW⟩ := LMOV.Cable.exists_isColouredHomfly_colouredValue L
  have hc : (Std.column 1).shape.card = 1 := Std.card_shape _
  have h1 := hW.hasValueAtRank (A := fun _ => (Std.column 1).shape) (n := n) (y := y)
    (fun _ => (ColumnColoured.colLen_column 1).trans_le (by omega)) (by
      convert hy using 3
      · rfl
      · simp only [ColumnColoured.rowLen_column]
        split_ifs <;> simp_all)
  have hl : linkingCorrection L (fun _ => (Std.column 1).shape) =
      2 * ∑ i, ∑ j, if i < j then L.linkingNumber i j else 0 := by
    simp [linkingCorrection, hc]
  have hz : (AQField.q : AQField) - (AQField.q : AQField)⁻¹ ≠ 0 :=
    Units.val_inv_eq_inv_val AQField.q ▸ sub_inv_ne_zero_of_transcendental transcendental_q
  obtain ⟨Q, hQ⟩ := exists_isHomflyPolynomial (v := AQField.a⁻¹) hz
  rw [inv_inv] at hQ
  rw [hW.apply_of_card_eq_one (fun _ => hc) hQ, hl] at h1
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have ha : Specialises (atRank (n + 1)) (AQField.a : AQField)
      ((rankParam ^ ((n + 1) * (n + 1)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
    have h := Specialises.algebraMap (φ := atRank (n + 1)) (MvPolynomial.X 0)
    rwa [atRank, aeval_X] at h
  have hq : Specialises (atRank (n + 1)) (AQField.q : AQField) (RatFunc.X ^ (n + 1)) := by
    have h := Specialises.algebraMap (φ := atRank (n + 1)) (MvPolynomial.X 1)
    rwa [atRank, aeval_X] at h
  have hz' : (RatFunc.X : RatFunc ℚ) ^ (n + 1) - (RatFunc.X ^ (n + 1))⁻¹ ≠ 0 := hP.2.2.2.ne_zero
  have h2 := (ha.zpow (Units.ne_zero _)
    (2 * ∑ i, ∑ j, if i < j then L.linkingNumber i j else 0)).mul (((ha.sub
      (ha.inv (Units.ne_zero _))).div (hq.sub (hq.inv (pow_ne_zero _ hX))) hz').mul
      (IsHomflyPolynomial.specialises (z := Units.mk0 _ hz) (z' := Units.mk0 _ hz') ha
        (hq.sub (hq.inv (pow_ne_zero _ hX))) hQ hP L.toSphere))
  refine mul_left_cancel₀ (zpow_ne_zero _ hX) ((Specialises.unique h1 h2).trans ?_)
  rw [Units.val_pow_eq_pow_val, LMOV.Cable.rankParam, Units.val_mk0]
  refine (congrArg (· * _) ?_).trans (mul_assoc _ _ _)
  rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hX]
  exact congrArg _ (by push_cast; ring)

end Homfly

end
