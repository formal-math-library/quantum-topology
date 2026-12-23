/-
The trisection invariant of the triplet of a morphism out of a Drinfeld double, with the root of
the stabilising bracket named.
-/
import Canon.Lemmas.HandleCalculus.CCC.AlgebraStabilising
import Canon.Trisection.Invariant
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The normalisation of the invariant of a double triplet

For `D = dim H`, `d = dim K`, `r = D m / d` and a diagram of genus `g`, the invariant is the bracket
divided by `D^(g + j) d^(g - j) m^j`, times `r^((3 j - g) / 3)`, for every `j ≤ g`.

## Main results

* `HandleCalculus.doubleTriplet_exists_pos`: the number `r` is positive.
* `HandleCalculus.isInvariantValue_doubleTriplet_iff`: the invariant in this normalisation.
-/

noncomputable section

open Coalgebra

namespace HandleCalculus

/-- Dividing by the cube root of `D⁴ d² m` and multiplying by the powers of the normalisation
gives a power of `D m / d`. -/
theorem root_pow_inv_mul_eq_rpow {D d m ξ : ℝ} (hD : 0 < D) (hd : 0 < d) (hm : 0 < m)
    (hξ : 0 < ξ) (h : ξ ^ 3 = D ^ 4 * d ^ 2 * m) {g j : ℕ} (hj : j ≤ g) :
    (ξ ^ g)⁻¹ * (D ^ (g + j) * d ^ (g - j) * m ^ j) =
      (D * m / d) ^ ((3 * (j : ℝ) - g) / 3) := by
  have hr : 0 < D * m / d := by positivity
  refine (pow_left_inj₀ (by positivity) (Real.rpow_nonneg hr.le _) (n := 3) (by norm_num)).1 ?_
  rw [← Real.rpow_natCast ((D * m / d) ^ _) 3, ← Real.rpow_mul hr.le, mul_pow, inv_pow,
    ← pow_mul ξ g 3, mul_comm g 3, pow_mul ξ 3 g, h]
  rw [show (3 * (j : ℝ) - g) / 3 * ((3 : ℕ) : ℝ) = ((3 * j : ℕ) : ℝ) - ((g : ℕ) : ℝ) by
    push_cast; ring, Real.rpow_sub hr, Real.rpow_natCast, Real.rpow_natCast]
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left, div_pow, div_pow, div_div_div_eq, inv_mul_eq_div,
    div_eq_div_iff (by positivity) (by positivity)]
  ring

variable {H K : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
  [Ring K] [HopfAlgebra ℂ K] [FiniteDimensional ℂ K] [IsSemisimpleRing K]

/-- The dimension of a Hopf algebra is a positive real number. -/
theorem finrank_cast_pos (H : Type) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] :
    0 < (Module.finrank ℂ H : ℝ) := by
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h0 => finrank_ne_zero ℂ H ?_)
  rw [h0, Nat.cast_zero]

omit [IsSemisimpleRing K] in
/-- The number `dim H * m / dim K` of the comparison is a positive real number. -/
theorem doubleTriplet_exists_pos (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K) {e : H}
    (hl : Hopf.IsLeftIntegral ℂ e) (hε : counit (R := ℂ) e = 1) :
    ∃ r : ℝ, 0 < r ∧ (r : ℂ) = (Module.finrank ℂ H : ℂ) *
      LinearMap.trace ℂ K (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ •
        φ (Hopf.DrinfeldDouble.dualInclusion ℂ H (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
          Hopf.DrinfeldDouble.inrBialgHom ℂ H e))) / (Module.finrank ℂ K : ℂ) := by
  obtain ⟨m, hm, hmc⟩ := exists_pos_natCast_eq_mulTrace_map φ hl hε
  refine ⟨(Module.finrank ℂ H : ℝ) * (m : ℝ) / (Module.finrank ℂ K : ℝ),
    div_pos (mul_pos (finrank_cast_pos H) (Nat.cast_pos.2 hm)) (finrank_cast_pos K), ?_⟩
  rw [hmc]
  norm_num

/-- The trisection invariant of the triplet of `φ : D(H) → K` in the normalisation of the
dichromatic invariant. -/
theorem isInvariantValue_doubleTriplet_iff (φ : Hopf.DrinfeldDouble ℂ H →ₐc[ℂ] K) {e : H}
    (hl : Hopf.IsLeftIntegral ℂ e) (hr : Hopf.IsRightIntegral ℂ e)
    (hε : counit (R := ℂ) e = 1) {m : ℕ} (hm : 0 < m)
    (hmc : LinearMap.trace ℂ K (LinearMap.mulLeft ℂ ((Module.finrank ℂ H : ℂ)⁻¹ •
      φ (Hopf.DrinfeldDouble.dualInclusion ℂ H (LinearMap.trace ℂ H ∘ₗ LinearMap.mul ℂ H) *
        Hopf.DrinfeldDouble.inrBialgHom ℂ H e))) = (m : ℂ))
    (T : Trisection.Diagram) {j : ℕ} (hj : j ≤ T.genus) (z : ℂ) :
    Trisection.IsInvariantValue (Hopf.doubleTriplet φ).pairAB (Hopf.doubleTriplet φ).pairBC
        (Hopf.doubleTriplet φ).pairCA T z ↔
      ∃ C : Trisection.Code T.genus, Trisection.IsCode T C ∧
        z = ((((Module.finrank ℂ H : ℝ) * (m : ℝ) / (Module.finrank ℂ K : ℝ)) ^
            ((3 * (j : ℝ) - T.genus) / 3) : ℝ) : ℂ) *
          (C.bracket (Hopf.doubleTriplet φ).pairAB (Hopf.doubleTriplet φ).pairBC
              (Hopf.doubleTriplet φ).pairCA /
            ((Module.finrank ℂ H : ℂ) ^ (T.genus + j) * (Module.finrank ℂ K : ℂ) ^ (T.genus - j) *
              (m : ℂ) ^ j)) := by
  set D : ℝ := (Module.finrank ℂ H : ℝ) with hD
  set d : ℝ := (Module.finrank ℂ K : ℝ) with hd
  have hD0 : 0 < D := finrank_cast_pos H
  have hd0 : 0 < d := finrank_cast_pos K
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hb : Trisection.Code.stabilising.bracket (Hopf.doubleTriplet φ).pairAB
      (Hopf.doubleTriplet φ).pairBC (Hopf.doubleTriplet φ).pairCA =
        ((D ^ 4 * d ^ 2 * (m : ℝ) : ℝ) : ℂ) := by
    rw [stabilising_bracket_doubleTriplet φ hl hr hε, hmc, hD, hd]
    norm_num
  have hscale : ∀ ξ : ℝ, 0 < ξ → (ξ : ℂ) ^ 3 = ((D ^ 4 * d ^ 2 * (m : ℝ) : ℝ) : ℂ) → ∀ b : ℂ,
      ((ξ : ℂ) ^ T.genus)⁻¹ * b = (((D * m / d) ^ ((3 * (j : ℝ) - T.genus) / 3) : ℝ) : ℂ) *
        (b / ((Module.finrank ℂ H : ℂ) ^ (T.genus + j) *
          (Module.finrank ℂ K : ℂ) ^ (T.genus - j) * (m : ℂ) ^ j)) := by
    intro ξ hξ h3 b
    rw [← root_pow_inv_mul_eq_rpow hD0 hd0 hm0 hξ (by exact_mod_cast h3) hj, hD, hd]
    have h1 : (Module.finrank ℂ H : ℂ) ≠ 0 := finrank_ne_zero ℂ H
    have h2 : (Module.finrank ℂ K : ℂ) ≠ 0 := finrank_ne_zero ℂ K
    have h4 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    push_cast
    field_simp
  constructor
  · rintro ⟨ξ, hξ, -, h3, C, hC, rfl⟩
    exact ⟨C, hC, hscale ξ hξ (h3.trans hb) _⟩
  · rintro ⟨C, hC, rfl⟩
    have hpos : 0 < D ^ 4 * d ^ 2 * (m : ℝ) := by positivity
    refine ⟨(D ^ 4 * d ^ 2 * (m : ℝ)) ^ ((1 : ℝ) / 3), Real.rpow_pos_of_pos hpos _,
      (Hopf.doubleTriplet φ).isTriplet, ?_, C, hC, ?_⟩
    · rw [Units.val_mk0, hb, ← Complex.ofReal_pow, ← Real.rpow_natCast _ 3,
        ← Real.rpow_mul hpos.le]
      norm_num
    · refine (hscale _ (Real.rpow_pos_of_pos hpos _) ?_ _).symm
      rw [← Complex.ofReal_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le]
      norm_num

end HandleCalculus
