/-
The elliptic Hall algebra with equal parameters is the specialised algebra.
-/
import Canon.EllipticHall.Basic
import Canon.Lemmas.EllipticHall.QuantumTorus

/-!
# The elliptic Hall algebra at `q = t = s⁻²`

## Main results

* `FurtherTheorems.MortonSamuelson.nonempty_algEquiv_diagonalAlgebra_hallAlgebra`: at `q = t = s⁻²` the
  elliptic Hall algebra is `EllipticHall.DiagonalAlgebra`.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open EllipticHall

variable {K : Type*} [Field K] [CharZero K] {s : Kˣ}

/-- At `q = t = s⁻²` the cancelled quotient `α_d / α₁` is the square of the balanced quantum
integer `[d]_s`. -/
theorem alphaRatio_inv_sq (hs : (s : K) ^ 2 ≠ 1) (d : ℕ) :
    alphaRatio ((s : K)⁻¹ ^ 2) ((s : K)⁻¹ ^ 2) d = QuantumGroup.qInt s d ^ 2 := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [alphaRatio, QuantumGroup.qInt]
  have hd : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h1 : (s : K) ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hs
  have hq : qDiff s 1 ≠ 0 := fun h => hs (by
    simpa [pow_two] using congrArg (· * (s : K)) (sub_eq_zero.1 h))
  rw [eq_div_of_mul_eq hq ((mul_comm _ _).trans (qDiff_one_mul_qInt s d)), alphaRatio,
    geom_sum_eq (by simpa using hs), geom_sum_eq (by simpa using hs)]
  simp only [qDiff]
  simp
  field_simp
  ring

/-- At `q = t = s⁻²` the elliptic Hall algebra is the specialised algebra. -/
theorem nonempty_algEquiv_diagonalAlgebra_hallAlgebra (hs : (s : K) ^ 2 ≠ 1) :
    Nonempty (DiagonalAlgebra s ≃ₐ[K] HallAlgebra ((s : K)⁻¹ ^ 2) ((s : K)⁻¹ ^ 2)) := by
  have h : diagonalTerm s = hallTerm ((s : K)⁻¹ ^ 2) ((s : K)⁻¹ ^ 2) := funext fun z => by
    rw [hallTerm_of_eq _ _ (by simp [alpha]), alphaRatio_inv_sq hs]
    rfl
  have key : ∀ T : Index → FreeAlgebra K Index, diagonalTerm s = T →
      Nonempty (DiagonalAlgebra s ≃ₐ[K] RingQuot (IsHallRelation T)) := by
    rintro _ rfl
    exact ⟨AlgEquiv.refl⟩
  exact key _ h

end FurtherTheorems.MortonSamuelson

end
