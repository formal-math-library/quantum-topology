/-
The Arf invariant of a link does not depend on the Seifert surface.
-/
import Canon.Knot.Arf
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Braid.ClosedBraidDeterminant
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.JonesSeifertMatrix
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Canon.Lemmas.LinkPoly.JonesFourthRootLink
import Canon.Lemmas.QuadraticForm.ArfSignedCount

/-!
# The Arf invariant of a link is independent of the Seifert surface

For a Seifert matrix `S` with `r` rows of a link with `n ≥ 1` components, the value `V` of the
Jones polynomial of the link at `t ^ (1 / 2) = e ^ (iπ / 4)` satisfies
`V (√2) ^ r = (-1) ^ (n - 1) G`, where `G` is the signed count of the quadratic form of `S`
modulo `2` (`Knot.IsSeifertMatrix.jonesAt_mul_eq_signedCount`).  The number `V` belongs to the
link, not to the matrix, so the signed counts of two Seifert matrices of one link, from any two
Seifert surfaces and of any sizes, have the same sign; and the Arf invariant of a form is the
class of the sign of its signed count.

## Main results

* `Knot.IsSeifertMatrix.signClass_signedCount_eq`: the signed counts of the forms of two Seifert
  matrices of one link have the same sign.
* `Knot.IsSeifertMatrix.seifertMatrixArf_eq`: two Seifert matrices of one link have the same Arf
  invariant.
* `Knot.IsSeifertMatrix.exists_of_link`: every link of `ℝ³` with at least one component has a
  Seifert matrix.
-/

open scoped Manifold

namespace Knot

/-- The signed counts of the quadratic forms modulo `2` of two Seifert matrices of one link with
at least one component have the same sign: both are, up to a positive factor, the value of the
Jones polynomial of the link at `t = i` times `(-1) ^ (n - 1)`. -/
theorem IsSeifertMatrix.signClass_signedCount_eq {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r r' : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    {S' : Matrix (Fin r') (Fin r') ℤ} (hS : IsSeifertMatrix L S) (hS' : IsSeifertMatrix L S') :
    QuadraticForm.signClass (QuadraticForm.signedCount
        (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2)))) =
      QuadraticForm.signClass (QuadraticForm.signedCount
        (Matrix.toQuadraticForm' (S'.map (Int.cast : ℤ → ZMod 2)))) := by
  obtain ⟨N, w, hQ⟩ := Braid.exists_closureDiagram_isDiagramOf hn L
  obtain ⟨x, hx⟩ : ∃ x : ℂˣ, (x : ℂ) = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) :=
    ⟨Units.mk0 _ (Complex.exp_ne_zero _), rfl⟩
  have h1 := hS.jonesAt_mul_eq_signedCount hn hQ x hx
  have h2 := hS'.jonesAt_mul_eq_signedCount hn hQ x hx
  generalize QuadraticForm.signedCount
    (Matrix.toQuadraticForm' (S.map (Int.cast : ℤ → ZMod 2))) = G at h1 ⊢
  generalize QuadraticForm.signedCount
    (Matrix.toQuadraticForm' (S'.map (Int.cast : ℤ → ZMod 2))) = G' at h2 ⊢
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have key : (G : ℝ) * Real.sqrt 2 ^ r' = (G' : ℝ) * Real.sqrt 2 ^ r := by
    have hne : (-1 : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hc : (G : ℂ) * (Real.sqrt 2 : ℂ) ^ r' = (G' : ℂ) * (Real.sqrt 2 : ℂ) ^ r := by
      apply mul_left_cancel₀ hne
      linear_combination (-((Real.sqrt 2 : ℂ) ^ r')) * h1 + (Real.sqrt 2 : ℂ) ^ r * h2
    exact_mod_cast hc
  have hr : (0 : ℝ) < Real.sqrt 2 ^ r := pow_pos hs r
  have hr' : (0 : ℝ) < Real.sqrt 2 ^ r' := pow_pos hs r'
  rcases lt_trichotomy G 0 with hG | hG | hG
  · have hG' : G' < 0 := by
      have h3 : (G' : ℝ) * Real.sqrt 2 ^ r < 0 := by
        rw [← key]
        exact mul_neg_of_neg_of_pos (by exact_mod_cast hG) hr'
      have h4 : (G' : ℝ) < 0 := by
        by_contra h5
        exact absurd h3 (not_lt.2 (mul_nonneg (not_lt.1 h5) hr.le))
      exact_mod_cast h4
    rw [QuadraticForm.signClass_of_neg hG, QuadraticForm.signClass_of_neg hG']
  · have hG' : G' = 0 := by
      have h3 : (G' : ℝ) * Real.sqrt 2 ^ r = 0 := by
        rw [← key, hG]
        simp
      have h4 : (G' : ℝ) = 0 := (mul_eq_zero.1 h3).resolve_right hr.ne'
      exact_mod_cast h4
    rw [hG, hG']
  · have hG' : 0 < G' := by
      have h3 : 0 < (G' : ℝ) * Real.sqrt 2 ^ r := by
        rw [← key]
        exact mul_pos (by exact_mod_cast hG) hr'
      have h4 : (0 : ℝ) < G' := by
        by_contra h5
        exact absurd h3 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h5) hr.le))
      exact_mod_cast h4
    rw [QuadraticForm.signClass_of_pos hG, QuadraticForm.signClass_of_pos hG']

/-- **Two Seifert matrices of one link have the same Arf invariant.**  The matrices may come
from different Seifert surfaces of the link and have different sizes; the link has any number
`n ≥ 1` of components, and the common value may be `⊤`. -/
theorem IsSeifertMatrix.seifertMatrixArf_eq {n : ℕ} (hn : 0 < n)
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r r' : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    {S' : Matrix (Fin r') (Fin r') ℤ} (hS : IsSeifertMatrix L S) (hS' : IsSeifertMatrix L S') :
    IsArfInvariant.seifertMatrixArf S = IsArfInvariant.seifertMatrixArf S' := by
  rw [IsArfInvariant.seifertMatrixArf, IsArfInvariant.seifertMatrixArf,
    QuadraticForm.arfInvariant_eq_signClass, QuadraticForm.arfInvariant_eq_signClass]
  exact hS.signClass_signedCount_eq hn hS'

/-- **Every link of `ℝ³` with at least one component has a Seifert matrix.**  By Alexander's
theorem the link is isotopic to a closed braid; a closed braid has a Seifert matrix, and a
Seifert matrix is carried along an isotopy. -/
theorem IsSeifertMatrix.exists_of_link {n : ℕ} (hn : 0 < n)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ (r : ℕ) (S : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L S := by
  obtain ⟨L₁, h01, hbr⟩ := L.exists_isotopic_braided
  obtain ⟨N, β, w₀, L₀, -, hL₀, hiso₀⟩ := Braid.IsBraided.exists_isClosure (K := L₁) hbr
  have hN : 0 < N := by
    obtain ⟨f, -⟩ := hL₀
    exact Nat.pos_of_ne_zero fun h0 => by subst h0; exact (f ⟨0, hn⟩).elim0
  obtain ⟨r, A, F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ :=
    Braid.IsClosedBraid.exists_isSeifertMatrix_of_word hN hL₀
  exact ⟨r, A, exists_seifertSurface_of_isotopic (hiso₀.trans h01.symm) hF hint hedge hν h1 ho
    hon⟩

end Knot
