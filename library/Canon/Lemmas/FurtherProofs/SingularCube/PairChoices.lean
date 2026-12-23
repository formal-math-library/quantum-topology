/-
Perturbations of the pairs of vertices of a cube, which are chosen one after the other.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.PairSums

/-!
# Choices of perturbations of pairs

The perturbations of the pairs of vertices of a cube are chosen one after the other: first those of
the edges, then those of pairs with more and more pieces in between.  One more perturbation of a
pair is added to the sums at both of its vertices.

## Main definition

* `FurtherProofs.SingularCube.edgeTerm x y`: the perturbations of an edge.

## Main results

* `FurtherProofs.SingularCube.pairSum_eq_add_before`,
  `FurtherProofs.SingularCube.pairSum_eq_add_after`: one more perturbation.
* `FurtherProofs.SingularCube.exists_pairTerms`: the choices.
-/

open SingularInstanton Finset
open scoped ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

variable {N : ℕ} {v s r u : Fin N → Fin 2} {τ : Fin N → ℝ} {a a' R T : ℝ}
  {d d' : (Fin N → Fin 2) → (Fin N → Fin 2) → PairTerm N}

/-! ### No perturbation -/

/-- The pair without a perturbation. -/
instance : Zero (PairTerm N) := ⟨⟨0, 0, 0⟩⟩

theorem PairTerm.isFor_zero (R : ℝ) (v u : Fin N → Fin 2) : (0 : PairTerm N).IsFor R v u where
  contDiff_coefficient := contDiff_const
  contDiff_before := contDiff_const
  contDiff_after := contDiff_const
  coefficient_congr _ := rfl
  le_add h := (h rfl).elim
  before_ne_zero h := (h rfl).elim
  after_ne_zero h := (h rfl).elim

/-! ### Edges -/

theorem contDiff_endBump : ContDiff ℝ ∞ endBump :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

theorem mem_Icc_of_endBump_ne_zero (h : endBump a ≠ 0) : a ∈ Set.Icc (1 / 4) (3 / 4) := by
  by_contra h1
  refine h (mul_eq_zero.2 ((not_and_or.1 h1).imp (fun h2 => ?_) fun h2 => ?_)) <;>
    exact Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 h2])

/-- **The perturbations of an edge**: they are `x` before the piece and `y` after it, times a bump
function. -/
def edgeTerm (x y : SumSpace) : PairTerm N :=
  ⟨fun _ => 1, fun a => endBump a • x, fun a => endBump a • y⟩

theorem isFor_edgeTerm {i : Fin N} (hi : differing v u = {i}) (hR : 0 ≤ R) (x y : SumSpace) :
    (edgeTerm x y).IsFor R v u where
  contDiff_coefficient := contDiff_const
  contDiff_before := contDiff_endBump.smul contDiff_const
  contDiff_after := contDiff_endBump.smul contDiff_const
  coefficient_congr _ := rfl
  le_add _ j hj k hk := by
    rw [hi, mem_singleton] at hj hk
    rw [hj, hk]
    linarith
  before_ne_zero ha :=
    have h := mem_Icc_of_endBump_ne_zero fun h => ha (by simp [edgeTerm, h])
    ⟨h.1, h.2, .inr ⟨i, hi⟩⟩
  after_ne_zero ha :=
    have h := mem_Icc_of_endBump_ne_zero fun h => ha (by simp [edgeTerm, h])
    ⟨h.1, h.2, .inr ⟨i, hi⟩⟩

/-! ### One more perturbation -/

/-- The sum only depends on the perturbations of the pairs between the two vertices. -/
theorem pairSum_eq_of_forall (hu : u ≤ s) (hv : s ≤ v)
    (h : ∀ s r, u ≤ r → r < s → s ≤ v → d' s r = d s r) :
    pairSum d' T v s u τ a a' = pairSum d T v s u τ a a' := by
  refine sum_congr rfl fun r hr => congrArg _ ?_
  obtain ⟨hr, hr'⟩ := mem_Icc.1 hr
  rw [pairPath, pairPath]
  split_ifs with h1 h2
  exacts [by rw [h s r hr h1 hv], by rw [h r s hu h2 hr'], rfl]

section Add

variable (h : ∀ s r, u ≤ r → r < s → s ≤ v → ¬(s = v ∧ r = u) → d' s r = d s r)
  (h0 : d v u = 0)
include h

/-- Away from both vertices the perturbation of this pair does not act. -/
theorem pairSum_eq_of_ne (hu : u < s) (hv : s < v) :
    pairSum d' T v s u τ a a' = pairSum d T v s u τ a a' := by
  refine sum_congr rfl fun r hr => congrArg _ ?_
  obtain ⟨hr, hr'⟩ := mem_Icc.1 hr
  rw [pairPath, pairPath]
  split_ifs with h1 h2
  exacts [by rw [h s r hr h1 hv.le fun h3 => hv.ne h3.1],
    by rw [h r s hu.le h2 hr' fun h3 => hu.ne' h3.2], rfl]

include h0

/-- At the first vertex the perturbation of this pair is added. -/
theorem pairSum_eq_add_before (huv : u < v) : pairSum d' T v v u τ a a' =
    pairSum d T v v u τ a a' + (d' v u).coefficient τ • (d' v u).before a' := by
  have h1 : u ∈ Icc u v := left_mem_Icc.2 huv.le
  have h2 : pairPath d v u τ a a' = 0 := by
    rw [pairPath_of_lt huv, h0]
    exact zero_smul ℝ _
  rw [pairSum, pairSum, ← add_sum_erase _ _ h1, ← add_sum_erase _ _ h1, add_comm,
    pairPath_of_lt huv, h2, smul_zero, zero_add, cylinderWeight_self_left,
    cylinderWeight_self_right, one_mul, one_smul]
  refine congrArg (· + _) (sum_congr rfl fun r hr => congrArg _ ?_)
  obtain ⟨hr, hr'⟩ := mem_erase.1 hr
  obtain ⟨hr', hr1⟩ := mem_Icc.1 hr'
  rw [pairPath, pairPath]
  split_ifs with h2 h3
  exacts [by rw [h v r hr' h2 le_rfl fun h3 => hr h3.2], (h3.not_ge hr1).elim, rfl]

/-- At the last vertex the perturbation of this pair is added. -/
theorem pairSum_eq_add_after (huv : u < v) : pairSum d' T v u u τ a a' =
    pairSum d T v u u τ a a' + (d' v u).coefficient τ • (d' v u).after a := by
  have h1 : v ∈ Icc u v := right_mem_Icc.2 huv.le
  have h2 : pairPath d u v τ a a' = 0 := by
    rw [pairPath_of_gt huv, h0]
    exact zero_smul ℝ _
  rw [pairSum, pairSum, ← add_sum_erase _ _ h1, ← add_sum_erase _ _ h1, add_comm,
    pairPath_of_gt huv, h2, smul_zero, zero_add, cylinderWeight_self_left,
    cylinderWeight_self_right, one_mul, one_smul]
  refine congrArg (· + _) (sum_congr rfl fun r hr => congrArg _ ?_)
  obtain ⟨hr, hr'⟩ := mem_erase.1 hr
  obtain ⟨hr', hr1⟩ := mem_Icc.1 hr'
  rw [pairPath, pairPath]
  split_ifs with h2 h3
  exacts [(h2.not_ge hr').elim, by rw [h r u le_rfl h3 hr1 fun h3 => hr h3.1], rfl]

end Add

/-! ### Choices one after the other -/

/-- There are less pieces between vertices in between. -/
theorem card_differing_lt (hr : u ≤ r) (hrs : r ≤ s) (hs : s ≤ v) (h : ¬(s = v ∧ r = u)) :
    (differing s r).card < (differing v u).card := by
  have key : ∀ a b c d : Fin 2, d ≤ c → c ≤ b → b ≤ a → (b ≠ c → a ≠ d) ∧
      (b ≠ a ∨ c ≠ d → b = c ∧ a ≠ d) := by decide
  refine card_lt_card ⟨fun i hi => mem_differing.2 ((key _ _ _ _ (hr i) (hrs i) (hs i)).1
    (mem_differing.1 hi)), fun h1 => h ?_⟩
  have h2 (i) : ¬(s i ≠ v i ∨ r i ≠ u i) := fun h3 => by
    obtain ⟨h4, h5⟩ := (key _ _ _ _ (hr i) (hrs i) (hs i)).2 h3
    exact mem_differing.1 (h1 (mem_differing.2 h5)) h4
  exact ⟨funext fun i => not_not.1 fun h3 => h2 i (.inl h3),
    funext fun i => not_not.1 fun h3 => h2 i (.inr h3)⟩

/-- **Perturbations of all pairs**, which are chosen one after the other.  The property `Φ d v u`
only depends on the perturbations of the pairs between `v` and `u`, and it can be reached by a
choice for the pair of `v` and `u` if it is true of all smaller pairs. -/
theorem exists_pairTerms {Φ : ((Fin N → Fin 2) → (Fin N → Fin 2) → PairTerm N) →
      (Fin N → Fin 2) → (Fin N → Fin 2) → Prop}
    (hΦ : ∀ ⦃d d' v u⦄, u < v → (∀ s r, u ≤ r → r < s → s ≤ v → d' s r = d s r) →
      Φ d v u → Φ d' v u)
    (h : ∀ ⦃d R v u⦄, u < v → (∀ s r, r < s → (d s r).IsFor R s r) → d v u = 0 →
      (∀ s r, u ≤ r → r < s → s ≤ v → ¬(s = v ∧ r = u) → Φ d s r) →
      ∃ (x : PairTerm N) (R' : ℝ), x.IsFor R' v u ∧ ∀ d' R₁,
        (∀ s r, r < s → (d' s r).IsFor R₁ s r) → d' v u = x →
        (∀ s r, u ≤ r → r < s → s ≤ v → ¬(s = v ∧ r = u) → d' s r = d s r) → Φ d' v u) :
    ∃ d R, (∀ s r, r < s → (d s r).IsFor R s r) ∧ ∀ v u, u < v → Φ d v u := by
  classical
  have key (k : ℕ) : ∃ d R, (∀ s r, r < s → (d s r).IsFor R s r) ∧
      (∀ v u, u < v → k ≤ (differing v u).card → d v u = 0) ∧
        ∀ v u, u < v → (differing v u).card < k → Φ d v u := by
    induction k with
    | zero => exact ⟨fun _ _ => 0, 0, fun s r _ => PairTerm.isFor_zero 0 s r, fun _ _ _ _ => rfl,
        fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨d, R, h1, h2, h3⟩ := ih
      have h4 (v u : Fin N → Fin 2) : ∃ (x : PairTerm N) (R' : ℝ), x.IsFor R' v u ∧
          (u < v → (differing v u).card = k → ∀ d' R₁, (∀ s r, r < s → (d' s r).IsFor R₁ s r) →
            d' v u = x → (∀ s r, u ≤ r → r < s → s ≤ v → ¬(s = v ∧ r = u) → d' s r = d s r) →
              Φ d' v u) := by
        by_cases hc : u < v ∧ (differing v u).card = k
        · obtain ⟨x, R', h5, h6⟩ := h hc.1 h1 (h2 v u hc.1 hc.2.ge) fun s r hr hrs hs hn =>
            h3 s r hrs (hc.2 ▸ card_differing_lt hr hrs.le hs hn)
          exact ⟨x, R', h5, fun _ _ => h6⟩
        · exact ⟨0, 0, PairTerm.isFor_zero 0 v u, fun h5 h6 => (hc ⟨h5, h6⟩).elim⟩
      choose x R' h5 h6 using h4
      obtain ⟨C, hC⟩ := (Set.finite_range fun z : (Fin N → Fin 2) × (Fin N → Fin 2) =>
        R' z.1 z.2).bddAbove
      let d' (v u : Fin N → Fin 2) : PairTerm N := if (differing v u).card = k then x v u else d v u
      have h7 (s r) (hrs : r < s) : (d' s r).IsFor (max R C) s r := by
        show (if _ then _ else _ : PairTerm N).IsFor _ s r
        split_ifs
        exacts [(h5 s r).mono ((hC ⟨(s, r), rfl⟩).trans (le_max_right _ _)),
          (h1 s r hrs).mono (le_max_left _ _)]
      refine ⟨d', max R C, h7, fun v u huv hk => ?_, fun v u huv hk => ?_⟩
      · exact (if_neg (by omega)).trans (h2 v u huv (by omega))
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h8 | h8
      · refine hΦ huv (fun s r hr hrs hs => if_neg fun h9 => ?_) (h3 v u huv h8)
        by_cases hn : s = v ∧ r = u
        · rw [hn.1, hn.2] at h9
          omega
        · have := card_differing_lt hr hrs.le hs hn
          omega
      · exact h6 v u huv h8 d' _ h7 (if_pos h8) fun s r hr hrs hs hn =>
          if_neg (h8 ▸ card_differing_lt hr hrs.le hs hn).ne
  obtain ⟨d, R, h1, -, h2⟩ := key (N + 1)
  exact ⟨d, R, h1, fun v u huv => h2 v u huv (Nat.lt_succ_of_le ((card_le_univ _).trans_eq
    (Fintype.card_fin N)))⟩

end FurtherProofs.SingularCube
