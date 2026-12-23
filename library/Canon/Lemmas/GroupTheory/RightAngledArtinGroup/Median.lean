/-
Medians in the Cayley graph of a right-angled Artin group.
-/
import Canon.Lemmas.GroupTheory.RightAngledArtinGroup.Walls
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Medians in the Cayley graph of a right-angled Artin group

Any three elements have exactly one element between each two of them, their median. From `a`,
the walls up to the median of `a`, `b`, `c` are those that separate `a` both from `b` and
from `c`.
-/

namespace SimpleGraph.RightAngledArtinGroup

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Two reduced words without a common first letter give a reduced word from the end of one to
the end of the other. -/
theorem Reduced.invRev_append {u v : List (V × Bool)} (hu : Reduced G u) (hv : Reduced G v)
    (h : ∀ x, ¬(IsFirstLetter (wordProd G u) x ∧ IsFirstLetter (wordProd G v) x)) :
    Reduced G (FreeGroup.invRev u ++ v) := by
  induction u generalizing v with
  | nil => simpa using hv
  | cons x u ih =>
    have e : FreeGroup.invRev (x :: u) ++ v = FreeGroup.invRev u ++ (letterInv x :: v) := by
      simp [FreeGroup.invRev, letterInv]
    have hx : IsFirstLetter (wordProd G (x :: u)) x :=
      hu.isFirstLetter_iff.2 ⟨u, takeLetter_cons_self x u⟩
    have hxv : takeLetter G x v = none := by
      rcases e : takeLetter G x v with _ | v'
      · rfl
      · exact absurd ⟨hx, hv.isFirstLetter_iff.2 ⟨v', e⟩⟩ (h x)
    have hv' : Reduced G (letterInv x :: v) := ⟨hv, by rwa [letterInv_letterInv]⟩
    rw [e]
    refine ih hu.1 hv' fun y hy => ?_
    obtain ⟨u', hu'⟩ := hu.1.isFirstLetter_iff.1 hy.1
    obtain ⟨w, hw⟩ := hv'.isFirstLetter_iff.1 hy.2
    by_cases hyx : letterInv x = y
    · subst hyx
      rw [hu.2] at hu'
      simp at hu'
    · obtain ⟨ha, t, ht, -⟩ := adj_of_takeLetter_cons hyx hw
      refine h y ⟨hu.isFirstLetter_iff.2 ⟨x :: u', ?_⟩, hv.isFirstLetter_iff.2 ⟨t, ht⟩⟩
      rw [takeLetter_cons_of_adj (x := y) (y := x) ha, hu']
      rfl

/-- A median of three elements exists. -/
theorem exists_median (a b c : G.RightAngledArtinGroup) :
    ∃ m, Between a m b ∧ Between b m c ∧ Between a m c := by
  induction hn : length (a⁻¹ * b) + length (a⁻¹ * c) using Nat.strong_induction_on
    generalizing a with
  | _ n ih =>
    by_cases h : ∃ x, IsFirstLetter (a⁻¹ * b) x ∧ IsFirstLetter (a⁻¹ * c) x
    · obtain ⟨x, hb, hc⟩ := h
      have hb' := hb.length_eq
      have hc' := hc.length_eq
      obtain ⟨m, h1, h2, h3⟩ := ih _ (by
        simp only [mul_inv_rev, mul_assoc] at hb' hc' ⊢
        omega) (a * letterVal G x) rfl
      refine ⟨m, ?_, h2, ?_⟩
      all_goals
        unfold Between at h1 h3 ⊢
        have t1 := length_inv_mul_le a (a * letterVal G x) m
        have t2 := length_inv_mul_le a m b
        have t3 := length_inv_mul_le a m c
        simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, length_letterVal] at h1 h3 hb' hc' t1
        omega
    · refine ⟨a, ?_, ?_, ?_⟩
      · simp [Between]
      · have hr := (reduced_normalWord (a⁻¹ * b)).invRev_append (reduced_normalWord (a⁻¹ * c))
          (by simpa only [wordProd_normalWord] using not_exists.1 h)
        have he := hr.length_eq
        simp only [wordProd_append, wordProd_invRev, wordProd_normalWord, List.length_append,
          FreeGroup.invRev_length, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at he
        rw [Between, length_inv_mul_comm b a]
        exact he.symm
      · simp [Between]

/-- The walls between `a` and a median of `a`, `b`, `c`. -/
theorem mem_sep_of_median {a b c m : G.RightAngledArtinGroup} (hab : Between a m b)
    (hbc : Between b m c) (hac : Between a m c) (W : Wall G) :
    W ∈ sep a m ↔ W ∈ sep a b ∧ W ∈ sep a c := by
  classical
  refine ⟨fun h => ⟨hab.sep_subset h, hac.sep_subset h⟩, fun ⟨hb, hc⟩ => ?_⟩
  by_contra h
  rw [mem_sep_trans a m b] at hb
  rw [mem_sep_trans a m c] at hc
  have h1 : W ∈ sep b m := by
    rw [sep_comm]
    tauto
  exact Finset.disjoint_left.1 (between_iff_disjoint_sep.1 hbc) h1 (by tauto)

/-- The median of three elements is unique. -/
theorem median_unique {a b c m m' : G.RightAngledArtinGroup}
    (h : Between a m b ∧ Between b m c ∧ Between a m c)
    (h' : Between a m' b ∧ Between b m' c ∧ Between a m' c) : m = m' := by
  refine sep_eq_empty_iff.1 (Finset.eq_empty_of_forall_notMem fun W hW => ?_)
  rw [mem_sep_trans m a m', sep_comm m a, mem_sep_of_median h.1 h.2.1 h.2.2,
    mem_sep_of_median h'.1 h'.2.1 h'.2.2] at hW
  exact hW Iff.rfl

/-- The median of three elements. -/
noncomputable def median (a b c : G.RightAngledArtinGroup) : G.RightAngledArtinGroup :=
  (exists_median a b c).choose

/-- The median lies between each two of the three elements. -/
theorem median_spec (a b c : G.RightAngledArtinGroup) :
    Between a (median a b c) b ∧ Between b (median a b c) c ∧ Between a (median a b c) c :=
  (exists_median a b c).choose_spec

/-- The walls between `a` and the median are those separating `a` from both other elements. -/
theorem mem_sep_median {a b c : G.RightAngledArtinGroup} {W : Wall G} :
    W ∈ sep a (median a b c) ↔ W ∈ sep a b ∧ W ∈ sep a c :=
  mem_sep_of_median (median_spec a b c).1 (median_spec a b c).2.1 (median_spec a b c).2.2 W

/-- If every wall between `y` and `v` separates `y` from an element of `M`, and these elements
are within distance `R` of `y`, then `v` is within `R` times their number of `y`. -/
theorem length_inv_mul_le_of_forall_mem_sep {y v : G.RightAngledArtinGroup}
    {M : Finset G.RightAngledArtinGroup} {R : ℕ} (hR : ∀ m ∈ M, length (y⁻¹ * m) ≤ R)
    (hcover : ∀ W ∈ sep y v, ∃ m ∈ M, W ∈ sep y m) :
    length (y⁻¹ * v) ≤ R * M.card := by
  classical
  rw [← card_sep]
  calc (sep y v).card ≤ (M.biUnion (sep y)).card :=
        Finset.card_le_card fun W hW => Finset.mem_biUnion.2 (hcover W hW)
    _ ≤ ∑ m ∈ M, (sep y m).card := Finset.card_biUnion_le
    _ ≤ R * M.card := by
        rw [mul_comm, ← smul_eq_mul]
        exact Finset.sum_le_card_nsmul _ _ _ fun m hm => by rw [card_sep]; exact hR m hm

/-- **Haglund's lemma.** If the intervals between elements of `Y` stay within distance `κ` of
`Y`, then every element that no wall separates from the whole of `Y` is within a bounded distance
of `Y`, for a finitely generated right-angled Artin group. -/
theorem exists_bound_of_forall_mem_sep [Finite V] (κ : ℕ) : ∃ R : ℕ,
    ∀ Y : Set G.RightAngledArtinGroup, Y.Nonempty →
      (∀ y ∈ Y, ∀ z ∈ Y, ∀ m, Between y m z → ∃ y' ∈ Y, length (m⁻¹ * y') ≤ κ) →
      ∀ v, (∀ y ∈ Y, ∀ W ∈ sep y v, ∃ z ∈ Y, W ∈ sep y z) →
        ∃ y ∈ Y, length (y⁻¹ * v) ≤ R := by
  classical
  refine ⟨κ * (finite_setOf_length_le (G := G) κ).toFinset.card, fun Y hY hqc v hv => ?_⟩
  obtain ⟨y, hy, hmin⟩ : ∃ y ∈ Y, ∀ z ∈ Y, length (y⁻¹ * v) ≤ length (z⁻¹ * v) :=
    ⟨_, Function.argminOn_mem _ Y hY, fun z hz => Function.argminOn_le (fun y => length (y⁻¹ * v)) Y hz⟩
  refine ⟨y, hy, ?_⟩
  let M := ((finite_setOf_length_le (G := G) κ).toFinset).image (y * ·)
  refine (length_inv_mul_le_of_forall_mem_sep (M := M) (R := κ) ?_ fun W hW => ?_).trans
    (Nat.mul_le_mul_left _ Finset.card_image_le)
  · intro m hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hm
    simpa using hk
  · obtain ⟨z, hz, hWz⟩ := hv y hy W hW
    refine ⟨median y z v, ?_, mem_sep_median.2 ⟨hWz, hW⟩⟩
    obtain ⟨y', hy', hd⟩ := hqc y hy z hz _ (median_spec y z v).1
    have hmv := (median_spec y z v).2.2
    have hle := hmin y' hy'
    have t := length_inv_mul_le y' (median y z v) v
    have hc := length_inv_mul_comm (median y z v) y'
    unfold Between at hmv
    refine Finset.mem_image.2 ⟨y⁻¹ * median y z v, ?_, by simp⟩
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega

end SimpleGraph.RightAngledArtinGroup
