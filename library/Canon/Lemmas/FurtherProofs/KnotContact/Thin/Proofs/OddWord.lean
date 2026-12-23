import Canon.Braid.Alexander.Proofs
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.GammaGroup.CycleBraid
import Canon.Lemmas.Braid.TwistGrid
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Words with odd numbers of letters

Every knot is the closure of a braid word on an even number of strands in which each generator
and its inverse together occur an odd number of times: the braid relation is a word for the
trivial braid that changes the parities of two neighbouring generators, and the last parity is
fixed by the sign of the permutation of the strands, which is one cycle.
-/

open scoped Manifold

namespace Braid

variable {n : ℕ}

/-- The permutation of a word has the sign of the number of letters. -/
theorem sign_toPerm_mk (w : List (Fin (n - 1) × Bool)) :
    Equiv.Perm.sign (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk w))) =
      (-1) ^ w.length := by
  induction w with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, map_one, map_one, List.length_nil, pow_zero]
  | cons g w ih =>
    have hs : Equiv.Perm.sign (BraidGroup.toPerm n (BraidGroup.σ g.1)) = -1 := by
      rw [BraidGroup.toPerm_σ_eq_swap]
      exact Equiv.Perm.sign_swap fun h => by simpa using congrArg Fin.val h
    have hg : Equiv.Perm.sign (BraidGroup.toPerm n (BraidGroup.mk n (FreeGroup.mk [g]))) = -1 := by
      obtain ⟨i, b⟩ := g
      cases b
      · have h : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [h, map_inv, map_inv, map_inv, BraidGroup.mk_of, hs, inv_neg, inv_one]
      · have h : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
        rw [h, BraidGroup.mk_of, hs]
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, map_mul, hg, ih,
      List.length_append, List.length_singleton, pow_add, pow_one]

/-- The word of the braid relation: it represents the trivial braid and has three letters of each
of two neighbouring generators. -/
theorem mk_append_braidRelation (w : List (Fin (n - 1) × Bool)) {i j : Fin (n - 1)}
    (h : i.val + 1 = j.val) :
    BraidGroup.mk n (FreeGroup.mk (w ++
        [(i, true), (j, true), (i, true), (j, false), (i, false), (j, false)])) =
      BraidGroup.mk n (FreeGroup.mk w) := by
  have hr : FreeGroup.mk [(i, true), (j, true), (i, true), (j, false), (i, false), (j, false)] =
      FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ := rfl
  rw [← FreeGroup.mul_mk, map_mul, hr]
  simp only [map_mul, map_inv, BraidGroup.mk_of]
  rw [BraidGroup.σ_braid h, mul_inv_cancel, mul_one]

/-- Every braid has a word in which all generators but the last occur an odd number of times. -/
theorem exists_mk_eq_forall_odd (w : List (Fin (n - 1) × Bool)) (m : ℕ) (hm : m + 1 ≤ n - 1) :
    ∃ w' : List (Fin (n - 1) × Bool),
      BraidGroup.mk n (FreeGroup.mk w') = BraidGroup.mk n (FreeGroup.mk w) ∧
        ∀ k : Fin (n - 1), k.val < m → Odd (w'.countP fun g => g.1 = k) := by
  induction m with
  | zero => exact ⟨w, rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨w', hw', hodd⟩ := ih (by omega)
    by_cases h : Odd (w'.countP fun g => g.1 = (⟨m, by omega⟩ : Fin (n - 1)))
    · refine ⟨w', hw', fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
      · exact hodd k hk
      · rwa [show k = ⟨m, by omega⟩ from Fin.ext hk]
    · have hij : (⟨m, by omega⟩ : Fin (n - 1)).val + 1 = (⟨m + 1, by omega⟩ : Fin (n - 1)).val :=
        rfl
      refine ⟨_, (mk_append_braidRelation w' hij).trans hw', fun k hk => ?_⟩
      rw [List.countP_append]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
      · have h0 : ([((⟨m, by omega⟩ : Fin (n - 1)), true), (⟨m + 1, by omega⟩, true),
            (⟨m, by omega⟩, true), (⟨m + 1, by omega⟩, false), (⟨m, by omega⟩, false),
            (⟨m + 1, by omega⟩, false)] : List (Fin (n - 1) × Bool)).countP
              (fun g => g.1 = k) = 0 := by
          simp [Fin.ext_iff]
          omega
        rw [h0, add_zero]
        exact hodd k hk
      · have h3 : ([((⟨m, by omega⟩ : Fin (n - 1)), true), (⟨m + 1, by omega⟩, true),
            (⟨m, by omega⟩, true), (⟨m + 1, by omega⟩, false), (⟨m, by omega⟩, false),
            (⟨m + 1, by omega⟩, false)] : List (Fin (n - 1) × Bool)).countP
              (fun g => g.1 = k) = 3 := by
          simp [Fin.ext_iff, hk]
        rw [h3, show k = ⟨m, by omega⟩ from Fin.ext hk]
        exact (Nat.not_odd_iff_even.1 h).add_odd (by decide)

/-- The numbers of letters of the single generators add up to the length of the word. -/
theorem sum_countP_fst {N : ℕ} (w : List (Fin N × Bool)) :
    ∑ k, w.countP (fun g => g.1 = k) = w.length := by
  induction w with
  | nil => simp
  | cons g w ih => simp [List.countP_cons, Finset.sum_add_distrib, ih]

/-- **Words with odd numbers of letters.** Every knot is the closure of a braid word on an even
number of strands in which each generator and its inverse together occur an odd number of times. -/
theorem exists_isClosure_odd
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), 0 < n ∧ Even n ∧
      (∀ k, Odd (w.countP fun g => g.1 = k)) ∧
      IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K := by
  obtain ⟨n, β, hβ, hn⟩ : ∃ (n : ℕ) (β : BraidGroup n), IsClosure β K ∧ Even n := by
    obtain ⟨n, β, hβ⟩ := exists_isClosure_proved K
    rcases Nat.even_or_odd n with hn | hn
    · exact ⟨n, β, hβ, hn⟩
    · have h0 := hn.pos
      exact ⟨n + 1, _, hβ.stabilise ⟨n - 1, by omega⟩ (by simp only; omega) true, hn.add_one⟩
  have h0 : 0 < n := by
    obtain ⟨-, -, -, ⟨f, -⟩, -⟩ := hβ
    exact (f 0).pos
  have h2 : 2 ≤ n := by
    obtain ⟨k, rfl⟩ := hn
    omega
  obtain ⟨w₀, hw₀⟩ := BraidGroup.exists_word β
  obtain ⟨w, hw, hodd⟩ := exists_mk_eq_forall_odd w₀ (n - 2) (by omega)
  rw [hw₀] at hw
  have hlen : Odd w.length := by
    have hc : ∀ i j, (finRotate n).SameCycle i j := fun i j => by
      rw [← toPerm_cycleBraid]
      exact sameCycle_toPerm_cycleBraid n i j
    have hs := sign_toPerm_mk w
    rw [hw, isConj_iff_eq.1 (Equiv.Perm.sign.map_isConj
      (Equiv.Perm.isConj_of_forall_sameCycle hβ.sameCycle_toPerm hc)), sign_finRotate,
      (Nat.Even.sub_odd h0 hn odd_one).neg_one_pow] at hs
    by_contra h
    rw [(Nat.not_odd_iff_even.1 h).neg_one_pow] at hs
    exact absurd hs (by decide)
  refine ⟨n, w, h0, hn, fun k => ?_, hw ▸ hβ⟩
  by_contra hk
  have hfilter : ({i | Odd (w.countP fun g => g.1 = i)} : Finset (Fin (n - 1))) =
      Finset.univ.erase k := by
    ext i
    simp only [Finset.mem_filter_univ, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun hi h => hk (h ▸ hi), fun hi => hodd i ?_⟩
    have hk' : ¬ k.val < n - 2 := fun h => hk (hodd k h)
    have := Fin.val_ne_of_ne hi
    omega
  rw [← sum_countP_fst, Finset.odd_sum_iff_odd_card_odd, hfilter,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at hlen
  obtain ⟨a, ha⟩ := hn
  obtain ⟨b, hb⟩ := hlen
  omega

end Braid
