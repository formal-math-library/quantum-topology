/-
The isomorphism of Morton and Samuelson exists over every field of characteristic zero.
-/
import Canon.Lemmas.Homfly.FramedSkein.Spanning.CurveAlgebra
import Canon.Lemmas.FurtherTheorems.MortonSamuelson.TorusGrading
import Canon.Lemmas.SkeinStructure.Parameters

/-!
# Existence of the isomorphism of Morton and Samuelson

Over a field of characteristic zero in which `s` is no root of unity the elements `P_x` of the skein
algebra of the thickened torus satisfy the commutator law of the elliptic Hall algebra and their
ordered products are independent, so that `P_x ↦ w_x` extends to an isomorphism.  As the `P_x`
generate, there is no other, and it commutes with `SL₂(ℤ)` and respects the gradings because it does
so on the `P_x`.

## Main results

* `FurtherTheory.existsUnique_algEquiv_w_of_pow_ne_one`: there is exactly one isomorphism of Morton
  and Samuelson.
* `FurtherTheory.existsUnique_algEquiv_w`: the case of the field `ℚ(s, v)`.
-/

noncomputable section

namespace FurtherTheory

open Homfly Homfly.TorusAlgebra SkeinStructure EllipticHall Matrix Supplements

/-- **The isomorphism of Morton and Samuelson.**  Let `v` and `s` be units of a field of
characteristic zero, `s` no root of unity.  There is exactly one isomorphism from the skein algebra
of the thickened torus to the elliptic Hall algebra at `q = t = s⁻²` which sends `P_x` to `w_x` for
every `x ≠ 0`, commutes with `SL₂(ℤ)`, and carries the combinations of links of homology class `n`
onto the elements of degree `n`. -/
theorem existsUnique_algEquiv_w_of_pow_ne_one {K : Type*} [Field K] [CharZero K] {v s : Kˣ}
    (hs : ∀ j : ℕ, 0 < j → (s : K) ^ (2 * j) ≠ 1) :
    ∃! Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s,
      (∀ (x : ℤ × ℤ) (hx : x ≠ 0), (∃ P, IsSlopePowerSum v s x P) ∧
        ∀ P, IsSlopePowerSum v s x P → Φ P = DiagonalAlgebra.w s ⟨x, hx⟩) ∧
      (∀ (γ : SpecialLinearGroup (Fin 2) ℤ) (P : TorusAlgebra v s),
        Φ (mappingClassMap _ _ _ γ P) = DiagonalAlgebra.slAction s γ (Φ P)) ∧
      ∀ n : ℤ × ℤ, (gradedPiece v s n).map Φ.toLinearMap = DiagonalAlgebra.gradedPiece s n := by
  classical
  have hgen : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn h => hs n.natAbs (Int.natAbs_pos.2 hn) (by
    rw [mul_comm, pow_mul, ← Units.val_pow_eq_pow_val, pow_natAbs_eq_one.2 h, Units.val_one,
      one_pow])
  have hz : (s : K) - ↑s⁻¹ ≠ 0 := by simpa [qDiff] using qDiff_ne_zero s hgen one_ne_zero
  let r : ℤ × ℤ → ℤ × ℤ → Prop := fun x y => toLex x ≤ toLex y
  have : Std.Total r := ⟨fun x y => le_total (toLex x) (toLex y)⟩
  have : IsTrans (ℤ × ℤ) r := ⟨fun _ _ _ => le_trans⟩
  have : Std.Antisymm r := ⟨fun _ _ h h' => toLex.injective (le_antisymm h h')⟩
  obtain ⟨W, h0, hW⟩ := exists_slopeFamily (v := v) hgen
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_w hgen h0 hW (satisfiesBracket_slopeFamily hgen h0 hW) r
    ((isCurveFamily_slopeFamily hgen h0 hW).linearIndependent (v := v)
      (fun _ hn => (qDiff_ne_zero s hgen hn).isUnit) rfl rfl (mul_div_cancel₀ _ hz) r)
  refine ⟨Φ, ⟨fun x hx => ⟨exists_isSlopePowerSum_of_generic hgen hx, hΦ x hx⟩,
    map_mappingClassMap_of_forall hs hΦ,
    FurtherTheorems.TorusGrading.map_gradedPiece_torus hgen Φ hΦ⟩, fun Ψ hΨ => ?_⟩
  have h : AlgHom.equalizer (Ψ : TorusAlgebra v s →ₐ[K] DiagonalAlgebra s) Φ = ⊤ :=
    eq_top_of_isSlopePowerSum_mem hs fun x P hP =>
      have hx := TorusAlgebra.ne_zero_of_isSlopePowerSum hP
      ((hΨ.1 x hx).2 P hP).trans (hΦ x hx P hP).symm
  exact AlgEquiv.ext fun P => (h.ge trivial : P ∈ AlgHom.equalizer _ _)

/-- Over `ℚ(s, v)` there is exactly one isomorphism from the skein algebra of the thickened torus to
the elliptic Hall algebra at `q = t = s⁻²` which sends `P_x` to `w_x` for every `x ≠ 0`, commutes
with `SL₂(ℤ)`, and carries the combinations of links of homology class `n` onto the elements of
degree `n`. -/
theorem existsUnique_algEquiv_w {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (_hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) :
    ∃! Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s,
      (∀ (x : ℤ × ℤ) (hx : x ≠ 0), (∃ P, IsSlopePowerSum v s x P) ∧
        ∀ P, IsSlopePowerSum v s x P → Φ P = DiagonalAlgebra.w s ⟨x, hx⟩) ∧
      (∀ (γ : SpecialLinearGroup (Fin 2) ℤ) (P : TorusAlgebra v s),
        Φ (mappingClassMap _ _ _ γ P) = DiagonalAlgebra.slAction s γ (Φ P)) ∧
      ∀ n : ℤ × ℤ, (gradedPiece v s n).map Φ.toLinearMap = DiagonalAlgebra.gradedPiece s n :=
  have := charZero_of_algebra_mvPolynomial K
  existsUnique_algEquiv_w_of_pow_ne_one
    (pow_two_mul_ne_one fun _ hn => zpow_parameter_ne_one hs hn)

end FurtherTheory

end
