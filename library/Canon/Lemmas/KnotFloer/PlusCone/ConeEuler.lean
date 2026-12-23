/-
The reduced Euler characteristic of a surgery cone.
-/
import Canon.Lemmas.KnotFloer.PlusCone.ReducedEuler
import Canon.Lemmas.KnotFloer.PlusCone.WindowCount
import Canon.Lemmas.KnotFloer.SurgeryFormula.ConeDelta

/-!
# The reduced Euler characteristic of a surgery cone

For labels that grow, with a window `[M, N)` and half shifts `σ`, the tower has a lowest degree
`2 δ` and the reduced Euler characteristic is `δ - σ M + ∑ T`; for labels that fall, read on the
reversed labels with the step `-1`, it is `δ - σ' (M - 1) - ∑ T` for the lowest degree `2 δ - 1`.
This is the computation behind the Euler characteristic of the reduced group of a surgery, with
no absolute grading.

## Main results

* `KnotFloer.PlusCone.exists_reducedEuler_of_isWindow`: increasing labels.
* `KnotFloer.PlusCone.exists_reducedEuler_of_isWindow_neg`: decreasing labels.
-/

noncomputable section

open Finsupp HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.ConeTails
open scoped Polynomial

namespace KnotFloer.PlusCone

open SurgeryFormula

variable {G : Type*} {C : KnotComplex G} (hC : HasFlipEquivalence C) {s : ℤ → ℤ} {step M N : ℤ}
  {σ : ℤ → ℤ} {b : ℤ → (bComplex C).Chain}

/-- The pieces of a cone with a window, counted on the window. -/
theorem exists_pieceRank_window (hb : (columnTower C).IsSphereSeq b)
    (hσ : ∀ n, σ (n + step) = σ n + s n) (hW : IsWindow C s step M N) :
    ∃ _ : IsPlusComplex (windowEnd (coneU C s) (window C s step M N)) (winD hC)
        (winGrading C s step M N fun n => 2 * σ n),
      ∃ L R₀ K,
        (∀ k < L, homologyPiece (coneU C s) (coneDifferential C hC s step)
          (shiftGrading C s fun n => 2 * σ n) k = ⊥) ∧
        (∀ k, gradedBetti (winD hC) (winGrading C s step M N fun n => 2 * σ n) k = 0 →
          homologyPiece (coneU C s) (coneDifferential C hC s step)
            (shiftGrading C s fun n => 2 * σ n) k = ⊥) ∧
        (∀ d ≥ R₀, IsHighDegree C s σ step M N K d) ∧
        ∀ R, R₀ ≤ 2 * R →
          ∑ k ∈ Finset.Icc L (2 * R), (k.negOnePow : ℤ) *
              pieceRank (homologyPiece (coneU C s) (coneDifferential C hC s step)
                (shiftGrading C s fun n => 2 * σ n)) k =
            ∑ n ∈ Finset.Ico M N, (R - σ n + 1 + torsionSum C (s n)) -
              ∑ n ∈ Finset.Ico (M + step) N, (R - σ n + 1) := by
  have hsh : ∀ n, (fun n => 2 * σ n) (n + step) = (fun n => 2 * σ n) n + 2 * s n := fun n => by
    simp only [hσ]
    ring
  have H := hasPlusWindow_cone hC (sh := fun n => 2 * σ n) hsh hW.1 hW.2.1 hW.2.2.1 hW.2.2.2
  have PW : IsPlusComplex (windowEnd (coneU C s) (window C s step M N)) (winD hC)
      (winGrading C s step M N fun n => 2 * σ n) := H.isPlusComplex
  obtain ⟨φ, hφ⟩ := H.equiv
  obtain ⟨L, K, D, hL, hD⟩ := exists_isLowDegree_isHighDegree C s step M N σ
  have hlow : ∀ x, L ≤ winGrading C s step M N (fun n => 2 * σ n) x := by
    rintro ⟨⟨n, p⟩ | ⟨n, p⟩, hx⟩
    · have hn : n ∈ winLabels step M N :=
        Finset.mem_union_left _ (Finset.mem_Ico.2 (show M ≤ n ∧ n < N from hx))
      have h := (hL n hn).2.1 p
      show L ≤ (aTower C (s n)).gr p + 2 * σ n
      omega
    · have hn : n ∈ winLabels step M N :=
        Finset.mem_union_right _ (Finset.mem_Ico.2 (show M + step ≤ n ∧ n < N from hx))
      have h := (hL n hn).2.2.1 p
      show L ≤ (columnTower C).gr p + 2 * σ n - 1
      omega
  have hcard : ∀ k, Nat.card (homologyPiece (coneU C s) (coneDifferential C hC s step)
      (shiftGrading C s fun n => 2 * σ n) k) =
        2 ^ (gradedBetti (winD hC) (winGrading C s step M N fun n => 2 * σ n) k).toNat := fun k =>
    (Nat.card_congr (φ.toEquiv.subtypeEquiv (hφ k))).trans
      (natCard_homologyPiece PW.commute PW.sq_zero PW.differential_homogeneous
        (finite_winGrading k)).1
  have hrank : ∀ k, (pieceRank (homologyPiece (coneU C s) (coneDifferential C hC s step)
      (shiftGrading C s fun n => 2 * σ n)) k : ℤ) =
        gradedBetti (winD hC) (winGrading C s step M N fun n => 2 * σ n) k := fun k => by
    rw [pieceRank, hcard, Nat.log_pow one_lt_two, Int.toNat_of_nonneg (natCard_homologyPiece
      PW.commute PW.sq_zero PW.differential_homogeneous (finite_winGrading k)).2]
  refine ⟨PW, L, max D L, K, fun k hk => ?_, fun k hk => ?_, fun d hd => hD d (by omega),
    fun R hR => ?_⟩
  · refine (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_
    have h := eq_zero_of_mem_piece PW.commute (fun p (hp : winGrading C s step M N (fun n => 2 * σ n) p = k) => by have := hlow p; omega)
      ((hφ k x).1 hx)
    simpa using congrArg φ.symm h
  · refine AddSubgroup.card_eq_one.1 ?_
    rw [hcard, hk]
    simp
  · simp only [hrank]
    exact sum_gradedBetti_window hC hσ hb hL (hD _ (by omega)) (by omega) hlow

/-- **The cone with increasing labels.**  Its tower has a lowest degree `2 δ` and its reduced
Euler characteristic is `δ - σ M + ∑ T` over the labels of the window. -/
theorem exists_reducedEuler_of_isWindow (hb : (columnTower C).IsSphereSeq b)
    (hW : IsWindow C s 1 M N) (hσ : ∀ n, coneShift s 1 n = 2 * σ n) :
    ∃ δ, IsLeast (towerDegrees (ZMod 2) (coneHomologyDegree C hC s 1)) (2 * δ) ∧
      HasReducedEuler (coneHomologyDegree C hC s 1)
        (δ - σ M + ∑ n ∈ Finset.Ico M N, torsionSum C (s n)) := by
  have hσs : ∀ n, σ (n + 1) = σ n + s n := fun n => by
    have := coneShift_succ s n
    rw [hσ, hσ] at this
    omega
  have hgr : shiftGrading C s (fun n => 2 * σ n) = coneGrading C s 1 := by
    rw [← funext hσ]
    exact shiftGrading_coneShift C s 1 zero_le_one
  obtain ⟨PW, L, R₀, K, hlow, hzero, hhigh, hsum⟩ := exists_pieceRank_window hC hb hσs hW
  have hplus := isPlusType_cone hC (sh := fun n => 2 * σ n)
    (fun n => by simp only [hσs]; ring) hW.1 hW.2.1 hW.2.2.1 hW.2.2.2
  have hodd : ∀ k ≥ R₀ + 1, ¬ Even (k - 0) → homologyPiece (coneU C s) (coneDifferential C hC s 1)
      (shiftGrading C s fun n => 2 * σ n) k = ⊥ := fun k hk hev => hzero k <| by
    rw [sub_zero, Int.not_even_iff_odd] at hev
    obtain ⟨j, rfl⟩ := hev
    exact gradedBetti_window_odd hC hσs hb PW.sq_zero (hhigh _ (by omega))
  obtain ⟨δ, hδ, hχ⟩ := exists_isLeast_hasReducedEuler hplus (r := 0)
    (c := 1 - σ M + ∑ n ∈ Finset.Ico M N, torsionSum C (s n)) (L := L) hlow hodd (R₀ := max R₀ 0)
    fun R hR => by
    rw [zero_add]
    simp only [sub_zero]
    rw [hsum R (by omega), show Finset.Ico M N = insert M (Finset.Ico (M + 1) N) by
      have := hW.1
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_add_distrib (f := fun n => R - σ n + 1)]
    ring
  rw [hgr] at hδ hχ
  rw [zero_add] at hδ
  rw [show 1 - σ M + ∑ n ∈ Finset.Ico M N, torsionSum C (s n) + δ - 1 =
    δ - σ M + ∑ n ∈ Finset.Ico M N, torsionSum C (s n) by ring] at hχ
  exact ⟨δ, hδ, hχ⟩

/-- **The cone with decreasing labels**, read on the reversed labels with their half shifts
`σ' n = σ (-n)`: its tower has a lowest degree `2 δ - 1` and its reduced Euler characteristic is
`δ - σ' (M - 1) - ∑ T` over the labels of the window. -/
theorem exists_reducedEuler_of_isWindow_neg (hb : (columnTower C).IsSphereSeq b)
    (hW : IsWindow C (fun k => s (-k)) (-1) M N) (hσ : ∀ n, coneShift s 1 n = 2 * σ n) :
    ∃ δ, IsLeast (towerDegrees (ZMod 2) (coneHomologyDegree C hC s 1)) (2 * δ - 1) ∧
      HasReducedEuler (coneHomologyDegree C hC s 1)
        (δ - σ (-(M - 1)) - ∑ n ∈ Finset.Ico M N, torsionSum C (s (-n))) := by
  set s' : ℤ → ℤ := fun k => s (-k) with hs'
  set σ' : ℤ → ℤ := fun k => σ (-k) with hσ'
  have hσs : ∀ n, σ' (n + -1) = σ' n + s' n := fun n => by
    have := coneShift_succ s (-n)
    rw [hσ, hσ] at this
    simp only [hσ', hs', show -(n + -1) = -n + 1 by ring]
    omega
  have hrev : reverseShift s = fun n => 2 * σ' n := funext fun n => hσ (-n)
  obtain ⟨Φ, hΦ⟩ := exists_gradedEquiv_reverse (s := s) hC
  rw [hrev] at hΦ
  obtain ⟨PW, L, R₀, K, hlow, hzero, hhigh, hsum⟩ := exists_pieceRank_window hC hb hσs hW
  have hplus := isPlusType_cone hC (sh := fun n => 2 * σ' n)
    (fun n => by simp only [hσs]; ring) hW.1 hW.2.1 hW.2.2.1 hW.2.2.2
  have heven : ∀ j, R₀ ≤ 2 * j → gradedBetti (winD hC)
      (winGrading C s' (-1) M N fun n => 2 * σ' n) (2 * j) = 0 := fun j hj =>
    gradedBetti_window_even hC hσs hb PW.sq_zero (hhigh _ hj)
  have hodd : ∀ k ≥ R₀, ¬ Even (k - -1) → homologyPiece (coneU C s')
      (coneDifferential C hC s' (-1)) (shiftGrading C s' fun n => 2 * σ' n) k = ⊥ :=
    fun k hk hev => hzero k <| by
    rw [sub_neg_eq_add, Int.not_even_iff_odd] at hev
    obtain ⟨j, hj⟩ := hev
    rw [show k = 2 * j by omega]
    exact heven j (by omega)
  obtain ⟨δ, hδ, hχ⟩ := exists_isLeast_hasReducedEuler hplus (r := -1)
    (c := 1 - σ' (M - 1) - ∑ n ∈ Finset.Ico M N, torsionSum C (s' n)) (L := L) hlow hodd
    (R₀ := max R₀ (max L 0)) fun R hR => by
    have h := hsum R (by omega)
    rw [show Finset.Icc L (2 * R) = insert (2 * R) (Finset.Icc L (-1 + 2 * R)) by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), pieceRank_eq_zero (hzero _ (heven R (by omega))),
      Nat.cast_zero, mul_zero, zero_add] at h
    simp only [sub_neg_eq_add, Int.negOnePow_add, Int.negOnePow_one]
    push_cast
    simp only [mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]
    rw [h, show Finset.Ico (M + -1) N = insert (M - 1) (Finset.Ico M N) by
      have := hW.2.1
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), Finset.sum_add_distrib (f := fun n => R - σ' n + 1)]
    ring
  refine ⟨δ, ⟨?_, fun k hk => ?_⟩, ?_⟩
  · have h := (mem_towerDegrees_of_equiv Φ hΦ _).1 hδ.1
    rwa [add_zero, show -1 + 2 * δ = 2 * δ - 1 by ring] at h
  · have h := hδ.2 ((mem_towerDegrees_of_equiv Φ hΦ k).2 (by rwa [add_zero]))
    omega
  · have h := hχ.of_equiv ⟨Φ, 0, hΦ⟩
    rw [show 1 - σ' (M - 1) - ∑ n ∈ Finset.Ico M N, torsionSum C (s' n) + δ - 1 =
      δ - σ (-(M - 1)) - ∑ n ∈ Finset.Ico M N, torsionSum C (s (-n)) by
        simp only [hσ', hs']; ring] at h
    exact h

end KnotFloer.PlusCone
