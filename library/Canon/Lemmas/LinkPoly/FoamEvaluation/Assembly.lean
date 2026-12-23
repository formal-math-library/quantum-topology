import Canon.Lemmas.LinkPoly.FoamEvaluation.KempeClass
import Canon.Lemmas.LinkPoly.FoamEvaluation.Transposition

/-!
# From symmetry and regularity to a symmetric polynomial

* `GlFoam.DecoratedFoam.exists_isSymmetric_of_kempeSign`: with the sign rule for Kempe moves the
  evaluation of a closed foam is a symmetric polynomial with integer coefficients.
-/

namespace GlFoam

open Triangulation LinkPoly.FoamEvaluation

variable {α : Type} [DecidableEq α]

section Denominators

variable {σ : Type*}

/-- A rational function has a denominator made of differences of variables. -/
def HasDiagonalDenominator (x : FractionRing (MvPolynomial σ ℤ)) : Prop :=
  ∃ (M : List (σ × σ)) (A : MvPolynomial σ ℤ), (∀ p ∈ M, p.1 ≠ p.2) ∧
    x * algebraMap _ (FractionRing (MvPolynomial σ ℤ))
      (M.map fun p => (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial σ ℤ)).prod =
        algebraMap _ _ A

/-- A polynomial has such a denominator. -/
theorem hasDiagonalDenominator_algebraMap (A : MvPolynomial σ ℤ) :
    HasDiagonalDenominator (algebraMap _ (FractionRing (MvPolynomial σ ℤ)) A) :=
  ⟨[], A, by simp, by simp⟩

/-- Such denominators multiply. -/
theorem HasDiagonalDenominator.mul {x y : FractionRing (MvPolynomial σ ℤ)}
    (hx : HasDiagonalDenominator x) (hy : HasDiagonalDenominator y) :
    HasDiagonalDenominator (x * y) := by
  obtain ⟨M, A, hM, hA⟩ := hx
  obtain ⟨M', B, hM', hB⟩ := hy
  refine ⟨M ++ M', A * B, fun p hp => (List.mem_append.1 hp).elim (hM p) (hM' p), ?_⟩
  rw [List.map_append, List.prod_append, map_mul, map_mul, ← hA, ← hB]
  exact mul_mul_mul_comm _ _ _ _

/-- Such denominators have common multiples. -/
theorem HasDiagonalDenominator.add {x y : FractionRing (MvPolynomial σ ℤ)}
    (hx : HasDiagonalDenominator x) (hy : HasDiagonalDenominator y) :
    HasDiagonalDenominator (x + y) := by
  obtain ⟨M, A, hM, hA⟩ := hx
  obtain ⟨M', B, hM', hB⟩ := hy
  refine ⟨M ++ M', A * (M'.map fun p => MvPolynomial.X p.1 - MvPolynomial.X p.2).prod +
    B * (M.map fun p => MvPolynomial.X p.1 - MvPolynomial.X p.2).prod,
    fun p hp => (List.mem_append.1 hp).elim (hM p) (hM' p), ?_⟩
  rw [List.map_append, List.prod_append, map_mul, map_add, map_mul, map_mul, ← hA, ← hB]
  ring

/-- An integral power of a difference of variables has such a denominator. -/
theorem hasDiagonalDenominator_zpow {a b : σ} (hab : a ≠ b) (n : ℤ) :
    HasDiagonalDenominator (diagonal ℤ a b ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, diagonal, ← map_pow]
    exact hasDiagonalDenominator_algebraMap _
  · refine ⟨List.replicate m (a, b), 1, fun p hp => ?_, ?_⟩
    · rw [List.eq_of_mem_replicate hp]; exact hab
    · rw [List.map_replicate, List.prod_replicate, map_pow, map_one, zpow_neg, zpow_natCast]
      exact inv_mul_cancel₀ (pow_ne_zero _ (diagonal_ne_zero hab))

/-- A sum of such functions is one. -/
theorem HasDiagonalDenominator.sum {ι : Type*} (s : Finset ι)
    {f : ι → FractionRing (MvPolynomial σ ℤ)} (h : ∀ i ∈ s, HasDiagonalDenominator (f i)) :
    HasDiagonalDenominator (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDiagonalDenominator_algebraMap (0 : MvPolynomial σ ℤ)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A product of such functions is one. -/
theorem HasDiagonalDenominator.prod {ι : Type*} (s : Finset ι)
    {f : ι → FractionRing (MvPolynomial σ ℤ)} (h : ∀ i ∈ s, HasDiagonalDenominator (f i)) :
    HasDiagonalDenominator (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDiagonalDenominator_algebraMap (1 : MvPolynomial σ ℤ)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Denominators

namespace DecoratedFoam

/-- The evaluation has a denominator made of differences of variables. -/
theorem hasDiagonalDenominator_evaluation (F : DecoratedFoam α) (N : ℕ) :
    HasDiagonalDenominator (F.evaluation N) := by
  refine HasDiagonalDenominator.sum _ fun c _ => HasDiagonalDenominator.mul ?_ ?_
  · rcases Int.even_or_odd (c.sign) with h | h
    · rw [h.neg_one_zpow]
      simpa using hasDiagonalDenominator_algebraMap (1 : MvPolynomial (Fin N) ℤ)
    · rw [h.neg_one_zpow]
      simpa using hasDiagonalDenominator_algebraMap (-1 : MvPolynomial (Fin N) ℤ)
  · rw [div_eq_mul_inv, Colouring.denominator, ← Finset.prod_inv_distrib]
    refine (hasDiagonalDenominator_algebraMap _).mul (HasDiagonalDenominator.prod _ fun p hp => ?_)
    rw [← zpow_neg]
    exact hasDiagonalDenominator_zpow (Finset.mem_filter.1 hp).2.ne _

/-- The evaluation of a closed foam is fixed by every permutation of the variables. -/
theorem permuteVars_evaluation_eq_self (F : DecoratedFoam α) (hF : F.toFoam.IsClosed) (N : ℕ)
    (π : Equiv.Perm (Fin N)) :
    permuteVars π (F.evaluation N) = F.evaluation N := by
  rcases N with _ | n
  · rw [Subsingleton.elim π 1, permuteVars_one]
  · exact permuteVars_evaluation F hF π

/-- With the sign rule for Kempe moves of the first two pigments, the evaluation of a closed foam
is a symmetric polynomial with integer coefficients. -/
theorem exists_isSymmetric_of_kempeSign (F : DecoratedFoam α) (hF : F.toFoam.IsClosed) (N : ℕ)
    (hsign : ∀ a b : Fin N, a < b → (∀ k, k ≠ a → k ≠ b → (a < k ↔ b < k)) →
      ∀ (c : Colouring N F.toFoam) (A : Finset (Fin F.numTriangles))
        (hA : c.IsKempeClosed a b A),
        Even ((c.kempe hA).sign - c.sign -
          eulerChar F.vertex A / 2)) :
    ∃ p : MvPolynomial (Fin N) ℤ, p.IsSymmetric ∧
      algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ)) p =
        F.evaluation N := by
  obtain ⟨M, A, hM, hA⟩ := hasDiagonalDenominator_evaluation F N
  have hfix := permuteVars_evaluation_eq_self F hF N
  refine exists_isSymmetric_algebraMap_eq hfix (fun h l hhl => ?_) M hM hA
  rcases N with _ | _ | n
  · exact h.elim0
  · exact absurd (Fin.subsingleton_one.elim h l) hhl
  · have hlt : (0 : Fin (n + 2)) < 1 := Fin.zero_lt_one
    have hside : ∀ k : Fin (n + 2), k ≠ 0 → k ≠ 1 → (0 < k ↔ 1 < k) := fun k hk hk' => by
      simp only [Ne, Fin.ext_iff, Fin.lt_def, Fin.val_zero, Fin.val_one] at *
      omega
    exact mem_regularAlong_of_fixed hfix hlt.ne
      (evaluation_mem_regularAlong hF hlt hside (hsign 0 1 hlt hside)) hhl

end DecoratedFoam

end GlFoam
