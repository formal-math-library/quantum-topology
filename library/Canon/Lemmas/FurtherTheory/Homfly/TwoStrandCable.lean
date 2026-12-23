/-
The cables with two strands of the core of the solid torus.
-/
import Canon.Lemmas.SkeinStructure.Meridian.ClosureEigen
import Canon.Lemmas.SkeinStructure.Independence.EmbeddingParameters
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.TorusLoops.Relations
import Canon.Lemmas.SymmetricFunction.TwoBoxes
import Canon.Lemmas.SkeinStructure.Deformation.BaseInputs
import Canon.Lemmas.SkeinStructure.SolidTorus.IdempotentUnique
import Canon.Lemmas.SkeinStructure.SolidTorus.PowerSumImage

/-!
# Curves of the slopes `(2, n)` glued to the empty link

The twist of the solid torus with `j` turns carries the longitude to the curve of class `(1, j)`,
and the bracket of the curves of classes `(1, j)` and `(1, j + 1)` is the curve of class
`(2, 2 j + 1)`.  So the latter, glued to the empty link, is a combination of the closed
idempotents of the two diagrams of two cells.

## Main results

* `FurtherTheory.boundaryAction_slope_two`: that combination.
-/

noncomputable section

namespace FurtherTheory

open MvPolynomial SymmetricFunction YoungDiagram Homfly Homfly.FramedAnnulus SkeinStructure
open SkeinStructure.Meridian
open EllipticHall (moveVec qDiff)

variable {K : Type} [Field K] {v s : Kˣ}

/-- **Two-strand curves glued to the empty link**: for `n = 2 j + 1` the curve of class `(2, n)` on
the boundary gives `v ^ n (s ^ (-n) Q_(2) - s ^ n Q_(1,1))`. -/
theorem boundaryAction_slope_two [Algebra (MvPolynomial (Fin 2) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1)) (j : ℤ)
    (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (h₀ : γ 0 0 = 2) (h₁ : γ 1 0 = 2 * j + 1)
    (Q Q' : AnnulusAlgebra v s)
    (hQ : IsIdempotentClosure v s (ofRowLens [2] (by decide)) Q)
    (hQ' : IsIdempotentClosure v s (ofRowLens [1, 1] (by decide)) Q') :
    boundaryAction v s (TorusAlgebra.decorate _ _ _ γ (closure _ _ _ (n := 1) [])) 1 =
      ((v ^ (2 * j + 1) : Kˣ) : K) • (((s ^ (-(2 * j + 1)) : Kˣ) : K) • Q -
        ((s ^ (2 * j + 1) : Kˣ) : K) • Q') := by
  have : CharZero K := charZero_of_algebra_mvPolynomial K
  have hsne : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => zpow_parameter_ne_one hs hn
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨ι, -, -, hschur⟩ := exists_schurEmbedding_parameters s v hs hv
  obtain ⟨W, -, -, hP, hW⟩ := TorusLoops.exists_bracketFamily_torus (v := v) hsne
  have hcore : ι (complete K 1) = closure _ _ _ (n := 1) [] := by
    rw [← SkeinStructure.Deformation.powerSum_one_eq_complete,
      SkeinStructure.map_powerSum τ hτ htr hblock ι hschur
        (exists_subfield_transcendental_parameters hs hv).1 1 one_pos, SkeinStructure.powerSum_one]
  have hQr : Q = ι (schur K (ofRowLens [2] (by decide))) :=
    SkeinStructure.isIdempotentClosure_unique (τ _) (hτ _) hQ (hschur _)
  have hQc : Q' = ι (schur K (ofRowLens [1, 1] (by decide))) :=
    SkeinStructure.isIdempotentClosure_unique (τ _) (hτ _) hQ' (hschur _)
  have hT : ∀ (k : ℤ) μ (c : ℕ) (e : ℤ), μ.cells.card = c → μ.contentSum = e →
      annulusTwist _ _ _ k (ι (schur K μ)) =
        ((v ^ (k * c) * s ^ (-(2 * e * k)) : Kˣ) : K) • ι (schur K μ) :=
    fun k μ c e hc he => hc ▸ he ▸
      annulusTwist_eq_smul_of_isIdempotentClosure (admissible_sq hsne) (τ _) (hτ _) (hschur μ) k
  obtain ⟨box, hb, hbc, hbe⟩ : ∃ μ : YoungDiagram, schur K μ = complete K 1 ∧
      μ.cells.card = 1 ∧ μ.contentSum = 0 := by
    refine ⟨ofRowLens [1] (by decide), ?_, by decide, by decide⟩
    rw [SmallDiagrams.schur_row_eq_X K (n := 0)
      (SmallDiagrams.colLen_eq fun i => by rcases i with _ | i <;> simp [mem_ofRowLens])
      (SmallDiagrams.rowLen_eq fun i => by rcases i with _ | i <;> simp [mem_ofRowLens])]
    simp [complete]
  have hsq : complete K 1 * complete K 1 =
      schur K (ofRowLens [2] (by decide)) + schur K (ofRowLens [1, 1] (by decide)) := by
    rw [TwoBoxes.schur_column, SmallDiagrams.schur_row_eq_X K (n := 1) TwoBoxes.row_values.1
      TwoBoxes.row_values.2.1]
    simp [complete]
  have hslope : ∀ (k : ℤ) (c : AnnulusAlgebra v s),
      boundaryAction v s (W (1, k)) (annulusTwist _ _ _ k c) =
        annulusTwist _ _ _ k (closure _ _ _ (n := 1) [] * c) := by
    intro k c
    have h := hP _ _
      (isSlopePowerSum_map v s (isSlopePowerSum_decorate_one v s hsne) (twistMatrix k))
    rw [show moveVec (twistMatrix k) (1, 0) = (1, k) by simp [moveVec, twistMatrix]] at h
    rw [← h, ← annulusTwist_boundaryAction, boundaryAction_longitude]
  have hone : ∀ k : ℤ, boundaryAction v s (W (1, k)) 1 =
      ((v ^ k : Kˣ) : K) • closure _ _ _ (n := 1) [] := by
    intro k
    have h := hslope k (ι (schur K ⊥))
    rw [hT k ⊥ 0 0 (by simp) (by simp [YoungDiagram.contentSum]), SmallDiagrams.schur_bot, map_one,
      mul_one, ← hcore, ← hb, hT k box 1 0 hbc hbe, hb, hcore] at h
    simpa using h
  have hnext : ∀ k : ℤ, boundaryAction v s (W (1, k)) (closure _ _ _ (n := 1) []) =
      ((v ^ k : Kˣ) : K) • (((s ^ (-(2 * k)) : Kˣ) : K) • Q + ((s ^ (2 * k) : Kˣ) : K) • Q') := by
    intro k
    have h := hslope k (ι (schur K box))
    rw [hT k box 1 0 hbc hbe, map_smul, hb] at h
    rw [← hcore, ← map_mul, hsq, map_add, map_add,
      hT k _ 2 1 (by decide) (by decide), hT k _ 2 (-1) (by decide) (by decide),
      ← hQr, ← hQc] at h
    rw [← hcore]
    refine smul_right_injective _ (Units.ne_zero (v ^ k : Kˣ)) ?_
    simp only [Nat.cast_one, mul_one, mul_zero, zero_mul, neg_zero, zpow_zero] at h
    dsimp only
    rw [h]
    simp only [Nat.cast_ofNat, mul_two, zpow_add, Units.val_mul, mul_neg, neg_mul, neg_neg,
      mul_one, smul_add, smul_smul]
    match_scalars <;> ring
  have hbr := congrArg (fun f : Module.End K (AnnulusAlgebra v s) => f 1)
    (bracket_boundaryAction hW (1, j) (1, j + 1))
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, hone, map_smul,
    hnext] at hbr
  rw [show EllipticHall.det (1, j) (1, j + 1) = 1 by simp [EllipticHall.det],
    show ((1, j) + (1, j + 1) : ℤ × ℤ) = (2, 2 * j + 1) by ext <;> simp <;> ring] at hbr
  rw [← SkeinStructure.powerSum_one, hP (2, 2 * j + 1) _ (isSlopePowerSum_decorate v s γ one_pos
    (by simp [h₀, h₁]) fun i hi _ => pow_two_mul_ne_one hsne i hi)]
  refine smul_right_injective _ (EllipticHall.qDiff_ne_zero s hsne one_ne_zero) ?_
  dsimp only
  rw [← hbr]
  simp only [qDiff, zpow_neg, zpow_add, zpow_one, two_mul, Units.val_mul,
    Units.val_inv_eq_inv_val, neg_add_rev]
  match_scalars <;> field_simp <;> ring

end FurtherTheory

end
