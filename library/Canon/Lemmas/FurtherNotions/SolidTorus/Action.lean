/-
Four elements of the torus skein determine how it acts on the solid torus.
-/
import Canon.Lemmas.Homfly.FramedSkein.Cables.Independence
import Canon.Lemmas.Homfly.FramedSkein.SlopeBracket
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Independence.CoreClosure
import Canon.Lemmas.SkeinStructure.Independence.EmbeddingParameters
import Canon.Lemmas.SkeinStructure.Meridian.ClosureEigen
import Canon.Lemmas.SkeinStructure.SolidTorus.IdempotentUnique
import Canon.Lemmas.SkeinStructure.Spanning.TorusGeneration
import Canon.Lemmas.SkeinStructure.TorusLoops.Relations

/-!
# How links of the boundary torus act on the solid torus

Morton and Samuelson give this action by the values of the four elements `P_(±1,0)`, `P_(0,±1)` on
a basis, and note that these elements generate the whole algebra.  This file proves the generation
and the values on the closed idempotents; `SkeinStructure.Meridian.boundaryAction_meridian_schur`
is the value of one meridian, and the other one follows from it by an opposite twist.

## Main results

* `FurtherNotions.SolidTorusAction.adjoin_four_eq_top`: the elements `P_(±1,0)`, `P_(0,±1)` generate
  the skein algebra of the torus.
* `FurtherNotions.SolidTorusAction.boundaryAction_core_idempotent`,
  `boundaryAction_meridian_idempotent`, `boundaryAction_reversed_meridian_idempotent`: the values
  of `P_(1,0)`, `P_(0,1)` and `P_(0,-1)` on the closed idempotents, over `ℚ(s, v)`.
-/

noncomputable section

namespace FurtherNotions.SolidTorusAction

open SkeinStructure SkeinStructure.Meridian Homfly Homfly.FramedAnnulus SymmetricFunction Braid
open EllipticHall (qDiff qDiff_ne_zero moveVec)

variable {K : Type*} [Field K] {v s : Kˣ}

/-- A subalgebra which contains the four elements `W (±1, 0)`, `W (0, ±1)` of a family with the
brackets of the torus contains the whole family. -/
theorem mem_of_four_mem {T : Type*} [Ring T] [Algebra K T] (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    {W : ℤ × ℤ → T} (h0 : W 0 = 0)
    (hW : ∀ x y, W x * W y - W y * W x = qDiff s (EllipticHall.det x y) • W (x + y))
    {B : Subalgebra K T} (h1 : W (1, 0) ∈ B) (h2 : W (-1, 0) ∈ B) (h3 : W (0, 1) ∈ B)
    (h4 : W (0, -1) ∈ B) : ∀ m k : ℤ, W (m, k) ∈ B := by
  have step : ∀ {a b c d : ℤ}, W (a, b) ∈ B → W (c, d) ∈ B → a * d - b * c ≠ 0 →
      W (a + c, b + d) ∈ B := by
    intro a b c d hx hy hdet
    have h : W (a + c, b + d) = (qDiff s (EllipticHall.det (a, b) (c, d)))⁻¹ •
        (W (a, b) * W (c, d) - W (c, d) * W (a, b)) := by
      rw [hW]
      exact (inv_smul_smul₀ (qDiff_ne_zero s hs hdet) _).symm
    rw [h]
    exact B.smul_mem (B.sub_mem (B.mul_mem hx hy) (B.mul_mem hy hx)) _
  -- the columns `1` and `-1`
  have hcol : ∀ e : ℤ, e ≠ 0 → W (e, 0) ∈ B → ∀ k : ℤ, W (e, k) ∈ B := fun e he hWe k => by
    induction k with
    | zero => exact hWe
    | succ k ih => simpa using step ih h3 (by simpa using he)
    | pred k ih => simpa [sub_eq_add_neg] using step ih h4 (by simpa using he)
  -- the columns to the right and to the left
  have hall : ∀ e : ℤ, e ≠ 0 → W (e, 0) ∈ B → ∀ (m : ℕ) (k : ℤ), W ((m + 1) * e, k) ∈ B := by
    intro e he hWe m
    induction m with
    | zero => simpa using hcol e he hWe
    | succ m ih =>
      intro k
      obtain ⟨j, hj⟩ : ∃ j : ℤ, (m + 1) * e * (k - j) - j * e ≠ 0 := by
        by_cases hk : k = 0
        · refine ⟨1, ?_⟩
          have : (m + 1) * e * (k - 1) - 1 * e = -((m + 2) * e) := by rw [hk]; ring
          rw [this, neg_ne_zero]
          exact mul_ne_zero (by positivity) he
        · refine ⟨0, ?_⟩
          simpa using ⟨⟨by positivity, he⟩, hk⟩
      have h := step (ih j) (hcol e he hWe (k - j)) hj
      rw [add_sub_cancel] at h
      convert h using 3
      push_cast
      ring
  intro m k
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · have h := hall (-1) (by norm_num) h2 (-m - 1).toNat k
    rwa [Int.toNat_of_nonneg (by omega), show (-m - 1 + 1) * -1 = m by ring] at h
  · by_cases hk : k = 0
    · rw [hk]
      exact h0 ▸ B.zero_mem
    · have h := step (hcol 1 one_ne_zero h1 0) (hcol (-1) (by norm_num) h2 k) (by simpa using hk)
      simpa using h
  · have h := hall 1 one_ne_zero h1 (m - 1).toNat k
    rwa [Int.toNat_of_nonneg (by omega), mul_one, sub_add_cancel] at h

/-- **The elements `P_(±1,0)` and `P_(0,±1)` generate the skein algebra of the torus.** -/
theorem adjoin_four_eq_top [CharZero K] (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    {A B C D : TorusAlgebra v s} (hA : TorusAlgebra.IsSlopePowerSum v s (1, 0) A)
    (hB : TorusAlgebra.IsSlopePowerSum v s (-1, 0) B)
    (hC : TorusAlgebra.IsSlopePowerSum v s (0, 1) C)
    (hD : TorusAlgebra.IsSlopePowerSum v s (0, -1) D) :
    Algebra.adjoin K {A, B, C, D} = ⊤ := by
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨W, h0, -, hP, hW⟩ := TorusLoops.exists_bracketFamily_torus (v := v) hs
  rw [eq_top_iff, ← Spanning.adjoin_isSlopePowerSum_eq_top v s τ hτ htr hblock fun n h =>
    by_contra fun hn => hs n hn h]
  refine Algebra.adjoin_le ?_
  rintro P ⟨⟨m, k⟩, hmk⟩
  rw [hP _ _ hmk]
  refine mem_of_four_mem hs h0 hW ?_ ?_ ?_ ?_ m k
  · exact hP _ _ hA ▸ Algebra.subset_adjoin (by simp)
  · exact hP _ _ hB ▸ Algebra.subset_adjoin (by simp)
  · exact hP _ _ hC ▸ Algebra.subset_adjoin (by simp)
  · exact hP _ _ hD ▸ Algebra.subset_adjoin (by simp)

/-- The meridian run backwards takes the empty link to the value of the circle. -/
theorem boundaryAction_reversed_meridian_one (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    {A : TorusAlgebra v s} (hA : TorusAlgebra.IsSlopePowerSum v s (0, -1) A) :
    boundaryAction v s A (1 : AnnulusAlgebra v s) =
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) • (1 : AnnulusAlgebra v s) := by
  obtain ⟨P, h0, hP⟩ := TorusAlgebra.exists_slopeFamily (v := v) hs
  obtain ⟨ρ, hρ⟩ := FramedSkein.exists_algHom_collarAction (↑v⁻¹ : K) ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) Skein.Lens.isCollarOfEnd_shell
  rw [boundaryAction_eq_collarAction, TorusAlgebra.eq_slopeFamily hP hA, ← hρ]
  refine (Cables.apply_vertical hP hs hρ
    (TorusAlgebra.satisfiesBracket_slopeFamily hs h0 hP) (n := -1) (by norm_num)).trans ?_
  congr 1
  simp only [EllipticHall.Difference.vacuumEigen, qDiff, neg_neg, zpow_one, zpow_neg]
  rw [← neg_sub, ← neg_sub (s : K), neg_div_neg_eq]

/-- The meridian run backwards has the images of the Schur functions as eigenvectors, when these
are the closed idempotents. -/
theorem boundaryAction_reversed_meridian_schur
    (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K] AnnulusAlgebra v s)
    (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      τ n (SkeinAlgebra.ofBraid _ _ (BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w)
    (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) {W : ℤ × ℤ → TorusAlgebra v s}
    (hP : ∀ x Q, TorusAlgebra.IsSlopePowerSum v s x Q → Q = W x)
    (hW : ∀ x y, W x * W y - W y * W x = qDiff s (EllipticHall.det x y) • W (x + y))
    (ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s)
    (hcore : ι (complete K 1) = closure _ _ _ (n := 1) [])
    (hschur : ∀ μ : YoungDiagram, IsIdempotentClosure v s μ (ι (schur K μ))) (μ : YoungDiagram) :
    boundaryAction v s (W (0, -1)) (ι (schur K μ)) =
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) + qDiff s 1 * (↑v⁻¹ : K) *
        ∑ a ∈ μ.cells, (((s ^ (2 : ℤ)) ^ ((a.2 : ℤ) - a.1) : Kˣ) : K)) • ι (schur K μ) := by
  have h10 := hP _ _ (isSlopePowerSum_decorate_one v s hs)
  obtain ⟨P, hP01, -⟩ := existsUnique_isSlopePowerSum v s (x := (0, -1)) (by simp)
    fun j hj _ => pow_two_mul_ne_one hs j hj
  obtain rfl := hP _ _ hP01
  have htwist : moveVec (twistMatrix (-1)) (1, 0) = (1, -1) ∧
      moveVec (twistMatrix (-1)) (0, -1) = (0, -1) := by simp [moveVec, twistMatrix]
  have h11 := hP _ _
    (isSlopePowerSum_map v s (isSlopePowerSum_decorate_one v s hs) (twistMatrix (-1)))
  have h01 := hP _ _ (isSlopePowerSum_map v s hP01 (twistMatrix (-1)))
  rw [htwist.1] at h11
  rw [htwist.2] at h01
  have h := apply_eq_smul_of_twist (T := annulusTwist _ _ _ (-1)) (e := fun μ => ι (schur K μ))
    (A := boundaryAction v s (W (1, 0))) (B := boundaryAction v s (W (0, -1)))
    (C := boundaryAction v s (W (1, -1))) (d := qDiff s (-1)) (u := v⁻¹) (q := s ^ (2 : ℤ))
    (α := ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
    (fun n hn h => hs (2 * n) (by omega) (by rw [zpow_mul, h])) ?_ ?_ ?_ (fun μ => ?_)
    (fun μ => ?_) ?_ μ
  · rw [h, EllipticHall.qDiff_neg, neg_mul (qDiff s 1), neg_neg]
  · exact bracket_boundaryAction hW (1, 0) (0, -1)
  · refine LinearMap.ext fun c => ?_
    simp only [Module.End.mul_apply]
    rw [annulusTwist_boundaryAction, h01]
  · refine LinearMap.ext fun c => ?_
    simp only [Module.End.mul_apply]
    rw [annulusTwist_boundaryAction, ← h10, h11]
  · rw [annulusTwist_eq_smul_of_isIdempotentClosure
      (admissible_sq hs) (τ _) (hτ _) (hschur μ) (-1), ← zpow_natCast, ← zpow_mul, mul_neg_one,
      neg_neg, neg_one_mul, zpow_neg, inv_zpow]
  · rw [← h10]
    exact boundaryAction_longitude_schur v s ι hcore μ
  · rw [SmallDiagrams.schur_bot, map_one]
    exact boundaryAction_reversed_meridian_one hs hP01

section Generic

variable {K : Type} [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
  [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] {s v : Kˣ}
  (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
  (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1))

include hs hv

/-- Over `ℚ(s, v)` the core adds one cell to the closed idempotents in all ways. -/
theorem boundaryAction_core_idempotent {A : TorusAlgebra v s}
    (hA : TorusAlgebra.IsSlopePowerSum v s (1, 0) A) {Q : YoungDiagram → AnnulusAlgebra v s}
    (hQ : ∀ μ, IsIdempotentClosure v s μ (Q μ)) (μ : YoungDiagram) :
    boundaryAction v s A (Q μ) = ∑ ν ∈ μ.upperCovers, Q ν := by
  have : CharZero K := charZero_of_algebra_mvPolynomial K
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => zpow_parameter_ne_one hs hn
  obtain ⟨τ, hτ, -, -⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨W, -, -, hP, -⟩ := TorusLoops.exists_bracketFamily_torus (v := v) hs'
  obtain ⟨ι, -, -, hschur⟩ := exists_schurEmbedding_parameters s v hs hv
  have h : ∀ μ, Q μ = ι (schur K μ) := fun μ =>
    isIdempotentClosure_unique (τ _) (hτ _) (hQ μ) (hschur μ)
  rw [hP _ _ hA, ← hP _ _ (isSlopePowerSum_decorate_one v s hs'), h]
  simp only [h]
  exact boundaryAction_longitude_schur v s ι (map_complete_one_eq_core τ hτ hschur) μ

/-- Over `ℚ(s, v)` the closed idempotents are eigenvectors of the meridian run backwards. -/
theorem boundaryAction_reversed_meridian_idempotent {A : TorusAlgebra v s}
    (hA : TorusAlgebra.IsSlopePowerSum v s (0, -1) A) {μ : YoungDiagram}
    {Q : AnnulusAlgebra v s} (hQ : IsIdempotentClosure v s μ Q) :
    boundaryAction v s A Q =
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) + ((s : K) - ↑s⁻¹) * (↑v⁻¹ : K) *
        ∑ a ∈ μ.cells, (((s ^ (2 : ℤ)) ^ ((a.2 : ℤ) - a.1) : Kˣ) : K)) • Q := by
  have : CharZero K := charZero_of_algebra_mvPolynomial K
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => zpow_parameter_ne_one hs hn
  obtain ⟨τ, hτ, -, -⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨W, -, -, hP, hW⟩ := TorusLoops.exists_bracketFamily_torus (v := v) hs'
  obtain ⟨ι, -, -, hschur⟩ := exists_schurEmbedding_parameters s v hs hv
  have h := boundaryAction_reversed_meridian_schur τ hτ hs' hP hW ι
    (map_complete_one_eq_core τ hτ hschur) hschur μ
  rw [← hP _ _ hA, ← isIdempotentClosure_unique (τ _) (hτ _) hQ (hschur μ)] at h
  simpa only [qDiff, zpow_one, zpow_neg] using h

/-- Over `ℚ(s, v)` the closed idempotents are eigenvectors of the meridian. -/
theorem boundaryAction_meridian_idempotent {A : TorusAlgebra v s}
    (hA : TorusAlgebra.IsSlopePowerSum v s (0, 1) A) {μ : YoungDiagram}
    {Q : AnnulusAlgebra v s} (hQ : IsIdempotentClosure v s μ Q) :
    boundaryAction v s A Q =
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) + -(((s : K) - ↑s⁻¹) * (v : K)) *
        ∑ a ∈ μ.cells, (((s ^ (-2 : ℤ)) ^ ((a.2 : ℤ) - a.1) : Kˣ) : K)) • Q := by
  have : CharZero K := charZero_of_algebra_mvPolynomial K
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => zpow_parameter_ne_one hs hn
  obtain ⟨τ, hτ, -, -⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨W, -, -, hP, hW⟩ := TorusLoops.exists_bracketFamily_torus (v := v) hs'
  obtain ⟨ι, -, -, hschur⟩ := exists_schurEmbedding_parameters s v hs hv
  have h := boundaryAction_meridian_schur τ hτ hs' hP hW ι
    (map_complete_one_eq_core τ hτ hschur) hschur μ
  rw [← hP _ _ hA, ← isIdempotentClosure_unique (τ _) (hτ _) hQ (hschur μ)] at h
  simpa only [qDiff, zpow_one, zpow_neg] using h

end Generic

end FurtherNotions.SolidTorusAction
