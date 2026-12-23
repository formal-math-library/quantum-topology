/-
One cycle of a walk with turns, and one circle after smoothing the chords of its Gauss word.
-/
import Canon.Lemmas.Jacobi.ConwayState
import Canon.Lemmas.Perm.SingleCycle

/-!
# Smoothing the chords of a Gauss word, and walks with turns

Let `σ` be a permutation with one cycle, some of whose points are marked in pairs, and let `τ`
exchange the two points of every pair.  The walk `σ * τ`, which turns to the other point of the
pair at every marked point, runs through all the points in one cycle exactly when smoothing all
the chords of the Gauss word read along `σ` leaves one circle.

The proof follows the walk from one marked point to the next: between two marked points it runs
along `σ`, so its first-return map to the marked points is the step to the other place with the
same letter followed by the step to the next place, and this map is conjugate to the inverse of
the smoothing of the word.

## Main results

* `Jacobi.forall_sameCycle_mul_iff_smoothingPerm`: the walk with turns has one cycle exactly when
  the smoothing of the Gauss word has one.
* `Equiv.Perm.pow_card_apply_of_forall_sameCycle`, `Equiv.Perm.exists_lt_card_pow_apply_eq`,
  `Equiv.Perm.eq_of_pow_apply_eq_of_lt_card`: a permutation of a finite set with one cycle runs
  through all the points, once each, in as many steps as the set has points.
-/

namespace List

/-- Filtering and mapping in one pass is filtering by definedness and then mapping. -/
theorem filterMap_eq_map_filter_getD {α β : Type*} (f : α → Option β) (d : β) (l : List α) :
    l.filterMap f = (l.filter fun x => (f x).isSome).map fun x => (f x).getD d := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases h : f x with
    | none => simp [h, ih]
    | some b => simp [h, ih]

/-- The cyclic permutation of the places `0, …, n - 1` sends a place to the next one, and the
last place to the first. -/
theorem coe_formPerm_finRange {n : ℕ} (q : Fin n) :
    ((List.finRange n).formPerm q : ℕ) = if (q : ℕ) + 1 < n then (q : ℕ) + 1 else 0 := by
  have hq : (q : ℕ) < (List.finRange n).length := by
    rw [List.length_finRange]
    exact q.2
  have h := List.formPerm_apply_getElem (List.finRange n) (List.nodup_finRange n) q hq
  rw [List.getElem_finRange, List.getElem_finRange] at h
  have h' : (List.finRange n).formPerm q = Fin.cast (List.length_finRange (n := n))
      ⟨((q : ℕ) + 1) % (List.finRange n).length, Nat.mod_lt _ (by omega)⟩ := h
  rw [h']
  simp only [Fin.val_cast, List.length_finRange]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · have hn : (q : ℕ) + 1 = n := by omega
    rw [hn, Nat.mod_self]

end List

namespace Equiv.Perm

/-- A permutation of a finite set with one cycle returns to every point after as many steps as
the set has points. -/
theorem pow_card_apply_of_forall_sameCycle {A : Type*} [Fintype A] (σ : Perm A)
    (hσ : ∀ x y, σ.SameCycle x y) (a : A) : (σ ^ Fintype.card A) a = a := by
  classical
  by_cases ha : σ a = a
  · have hsub : ∀ x, x = a := fun x => by
      obtain ⟨i, hi⟩ := hσ a x
      rw [← hi]
      exact zpow_apply_eq_self_of_apply_eq_self ha i
    exact pow_apply_eq_self_of_apply_eq_self ha _
  · have hsupp : (σ.cycleOf a).support = Finset.univ := by
      ext y
      simp only [Finset.mem_univ, iff_true]
      rw [mem_support_cycleOf_iff]
      exact ⟨hσ a y, mem_support.2 ha⟩
    have h := pow_mod_card_support_cycleOf_self_apply σ (Fintype.card A) a
    rw [hsupp, Finset.card_univ, Nat.mod_self, pow_zero] at h
    exact h.symm

/-- A permutation of a finite set with one cycle reaches every point from a given one in fewer
steps than the set has points. -/
theorem exists_lt_card_pow_apply_eq {A : Type*} [Fintype A] (σ : Perm A)
    (hσ : ∀ x y, σ.SameCycle x y) (a x : A) : ∃ i < Fintype.card A, (σ ^ i) a = x := by
  have hpos : 0 < Fintype.card A := Fintype.card_pos_iff.2 ⟨a⟩
  obtain ⟨n, hn⟩ := (hσ a x).exists_nat_pow_eq
  refine ⟨n % Fintype.card A, Nat.mod_lt _ hpos, ?_⟩
  have hfix : ∀ q : ℕ, (σ ^ (Fintype.card A * q)) a = a := fun q => by
    rw [pow_mul]
    exact pow_apply_eq_self_of_apply_eq_self
      (pow_card_apply_of_forall_sameCycle σ hσ a) q
  rw [← hn]
  conv_rhs => rw [← Nat.mod_add_div n (Fintype.card A), pow_add, mul_apply, hfix]

/-- The first points of the orbit of a permutation of a finite set with one cycle, as many as
the set has points, are distinct. -/
theorem eq_of_pow_apply_eq_of_lt_card {A : Type*} [Fintype A] (σ : Perm A)
    (hσ : ∀ x y, σ.SameCycle x y) (a : A) {i j : ℕ} (hi : i < Fintype.card A)
    (hj : j < Fintype.card A) (h : (σ ^ i) a = (σ ^ j) a) : i = j := by
  have hsurj : Function.Surjective fun k : Fin (Fintype.card A) => (σ ^ (k : ℕ)) a := fun x => by
    obtain ⟨k, hk, hx⟩ := exists_lt_card_pow_apply_eq σ hσ a x
    exact ⟨⟨k, hk⟩, hx⟩
  have hbij := (Fintype.bijective_iff_surjective_and_card _).2 ⟨hsurj, by simp⟩
  exact congrArg Fin.val (hbij.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h)

end Equiv.Perm

namespace Jacobi

/-- The walk with turns and the smoothing of the Gauss word, for the word written as the labels
of the list of marked steps. -/
private theorem forall_sameCycle_mul_iff_smoothingPerm_aux {A : Type*} [Fintype A]
    (σ τ : Equiv.Perm A) (hσ : ∀ x y, σ.SameCycle x y) (hτ : ∀ x, τ (τ x) = x) (lab : A → Option ℕ)
    (h1 : ∀ x, lab x = none ↔ τ x = x)
    (h2 : ∀ x y, lab x ≠ none → (lab y = lab x ↔ y = x ∨ y = τ x)) (a : A) (I : List ℕ)
    (hI : I = (List.range (Fintype.card A)).filter fun i => (lab ((σ ^ i) a)).isSome)
    (hw : ∀ b ∈ I.map (fun i => (lab ((σ ^ i) a)).getD 0),
      (I.map fun i => (lab ((σ ^ i) a)).getD 0).count b = 2) :
    (∀ x y, (σ * τ).SameCycle x y) ↔
      ∀ p q, (smoothingPerm (I.map fun i => (lab ((σ ^ i) a)).getD 0) hw).SameCycle p q := by
  classical
  have hcard := Equiv.Perm.pow_card_apply_of_forall_sameCycle σ hσ a
  have hstep : ∀ i, σ ((σ ^ i) a) = (σ ^ (i + 1)) a := fun i => by
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hper : ∀ i, (σ ^ (i + Fintype.card A)) a = (σ ^ i) a := fun i => by
    rw [pow_add, Equiv.Perm.mul_apply, hcard]
  have hImem : ∀ i, i ∈ I ↔ i < Fintype.card A ∧ lab ((σ ^ i) a) ≠ none := fun i => by
    rw [hI, List.mem_filter, List.mem_range, Option.isSome_iff_ne_none]
  have hIsorted : I.Pairwise (· < ·) := by
    rw [hI]
    exact List.Pairwise.filter _ List.pairwise_lt_range
  have hlen : (I.map fun i => (lab ((σ ^ i) a)).getD 0).length = I.length := List.length_map _
  -- the step at which the walk along `σ` meets the marked point of a place
  obtain ⟨E, hE⟩ : ∃ E : Fin (I.map fun i => (lab ((σ ^ i) a)).getD 0).length → ℕ,
      ∀ p, E p = I[(p : ℕ)]'(hlen ▸ p.2) := ⟨fun p => I[(p : ℕ)]'(hlen ▸ p.2), fun _ => rfl⟩
  have hEmono : ∀ p q, p < q → E p < E q := fun p q hpq => by
    rw [hE, hE]
    exact List.pairwise_iff_getElem.1 hIsorted _ _ _ _ hpq
  have hElt_iff : ∀ r s, E r < E s ↔ r < s := fun r s => by
    refine ⟨fun h => ?_, hEmono r s⟩
    rcases lt_trichotomy r s with h' | h' | h'
    · exact h'
    · rw [h'] at h
      exact absurd h (lt_irrefl _)
    · exact absurd (hEmono s r h') (not_lt.2 h.le)
  have hEmem : ∀ p, E p ∈ I := fun p => by
    rw [hE]
    exact List.getElem_mem _
  have hElt : ∀ p, E p < Fintype.card A := fun p => ((hImem _).1 (hEmem p)).1
  have hElab : ∀ p, lab ((σ ^ E p) a) =
      some ((I.map fun i => (lab ((σ ^ i) a)).getD 0).get p) := fun p => by
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 ((hImem _).1 (hEmem p)).2
    rw [List.get_eq_getElem, List.getElem_map, ← hE, hb]
    rfl
  have hEsurj : ∀ j, j < Fintype.card A → lab ((σ ^ j) a) ≠ none → ∃ p, E p = j := by
    intro j hj hne
    obtain ⟨i, hi, hij⟩ := List.getElem_of_mem ((hImem j).2 ⟨hj, hne⟩)
    exact ⟨⟨i, hlen.symm ▸ hi⟩, by rw [hE]; exact hij⟩
  -- the marked points
  have hΨinj : Function.Injective fun p => (σ ^ E p) a := fun p q hpq => by
    have h := Equiv.Perm.eq_of_pow_apply_eq_of_lt_card σ hσ a (hElt p) (hElt q) hpq
    rcases lt_trichotomy p q with h' | h' | h'
    · exact absurd h (hEmono p q h').ne
    · exact h'
    · exact absurd h (hEmono q p h').ne'
  have hΨlab : ∀ p, lab ((σ ^ E p) a) ≠ none := fun p => by
    rw [hElab]
    exact Option.some_ne_none _
  have hrange : ∀ x, lab x ≠ none → ∃ p, (σ ^ E p) a = x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Equiv.Perm.exists_lt_card_pow_apply_eq σ hσ a x
    obtain ⟨p, hp⟩ := hEsurj j hj hx
    exact ⟨p, by rw [hp]⟩
  have hτΨ : ∀ p, τ ((σ ^ E p) a) =
      (σ ^ E (chordPartner (I.map fun i => (lab ((σ ^ i) a)).getD 0) p)) a := by
    intro p
    have hq := (chordPartner_spec hw p _).mp rfl
    have hlabq : lab ((σ ^ E (chordPartner (I.map fun i => (lab ((σ ^ i) a)).getD 0) p)) a) =
        lab ((σ ^ E p) a) := by
      rw [hElab, hElab, hq.2]
    rcases (h2 _ _ (hΨlab p)).1 hlabq with h | h
    · exact absurd (hΨinj h) hq.1
    · exact h.symm
  have hunmarked : ∀ x, lab x = none → (σ * τ) x = σ x := fun x hx => by
    rw [Equiv.Perm.mul_apply, (h1 x).1 hx]
  -- the first return of the walk along `σ` to the marked points
  have hret : ∀ q, ∃ n, 0 < n ∧
      (σ ^ (E q + n)) a = (σ ^ E ((List.finRange _).formPerm q)) a ∧
        ∀ i, 0 < i → i < n → lab ((σ ^ (E q + i)) a) = none := by
    intro q
    have hq' := List.coe_formPerm_finRange q
    by_cases hlt : (q : ℕ) + 1 < (I.map fun i => (lab ((σ ^ i) a)).getD 0).length
    · rw [if_pos hlt] at hq'
      have hqq' : q < (List.finRange _).formPerm q := Fin.lt_def.2 (by omega)
      have hlt' := hEmono _ _ hqq'
      refine ⟨E ((List.finRange _).formPerm q) - E q, by omega, ?_, fun i hi hin => ?_⟩
      · rw [Nat.add_sub_cancel' hlt'.le]
      · by_contra hne
        obtain ⟨r, hr⟩ := hEsurj (E q + i)
          (lt_trans (by omega) (hElt ((List.finRange _).formPerm q))) hne
        have hr1 : q < r := (hElt_iff _ _).1 (by omega)
        have hr2 : r < (List.finRange _).formPerm q := (hElt_iff _ _).1 (by omega)
        rw [Fin.lt_def] at hr1 hr2
        omega
    · rw [if_neg hlt] at hq'
      have hEq := hElt q
      refine ⟨Fintype.card A - E q + E ((List.finRange _).formPerm q), by omega, ?_,
        fun i hi hin => ?_⟩
      · have h3 : E q + (Fintype.card A - E q + E ((List.finRange _).formPerm q)) =
            E ((List.finRange _).formPerm q) + Fintype.card A := by omega
        rw [h3, hper]
      · by_contra hne
        by_cases hcase : E q + i < Fintype.card A
        · obtain ⟨r, hr⟩ := hEsurj (E q + i) hcase hne
          have hr1 : q < r := (hElt_iff _ _).1 (by omega)
          have hr2 := r.2
          rw [Fin.lt_def] at hr1
          omega
        · have h4 : E q + i = E q + i - Fintype.card A + Fintype.card A := by omega
          rw [h4, hper] at hne
          obtain ⟨r, hr⟩ := hEsurj (E q + i - Fintype.card A)
            (lt_of_lt_of_le (by omega) (hElt ((List.finRange _).formPerm q)).le) hne
          have hr1 : r < (List.finRange _).formPerm q := (hElt_iff _ _).1 (by omega)
          rw [Fin.lt_def] at hr1
          omega
  -- the two permutations of the places
  obtain ⟨C, hC⟩ : ∃ C : Equiv.Perm (Fin (I.map fun i => (lab ((σ ^ i) a)).getD 0).length),
      C = (List.finRange _).formPerm := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Equiv.Perm (Fin (I.map fun i => (lab ((σ ^ i) a)).getD 0).length),
      P = (chordPartner_involutive hw).toPerm := ⟨_, rfl⟩
  have hPapp : ∀ p, P p = chordPartner (I.map fun i => (lab ((σ ^ i) a)).getD 0) p := fun p => by
    rw [hP]
    rfl
  have hPP : P * P = 1 := by
    rw [hP]
    exact Equiv.ext fun x => chordPartner_involutive hw x
  have hPinv : P⁻¹ = P := inv_eq_of_mul_eq_one_left hPP
  have hsm : smoothingPerm (I.map fun i => (lab ((σ ^ i) a)).getD 0) hw = C⁻¹ * P := by
    rw [hC, hP]
    rfl
  -- the first return of the walk with turns to the marked points
  have hfr : ∀ p, ∃ n : ℕ, 0 < n ∧ ((σ * τ) ^ n) ((σ ^ E p) a) = (σ ^ E ((C * P) p)) a ∧
      ∀ i : ℕ, 0 < i → i < n →
        ((σ * τ) ^ i) ((σ ^ E p) a) ∉ Set.range fun p => (σ ^ E p) a := by
    intro p
    obtain ⟨n, hn, hnq, hnone⟩ := hret (P p)
    have hg : ∀ i, 0 < i → i ≤ n → ((σ * τ) ^ i) ((σ ^ E p) a) = (σ ^ (E (P p) + i)) a := by
      intro i
      induction i with
      | zero => intro h; exact absurd h (lt_irrefl _)
      | succ i ih =>
        intro _ hin
        rcases Nat.eq_zero_or_pos i with rfl | hipos
        · rw [zero_add, pow_one, Equiv.Perm.mul_apply, hτΨ p, hstep, hPapp]
        · rw [pow_succ', Equiv.Perm.mul_apply, ih hipos (by omega),
            hunmarked _ (hnone i hipos (by omega)), hstep]
          rfl
    refine ⟨n, hn, ?_, fun i hi hin => ?_⟩
    · rw [hg n hn le_rfl, hnq, Equiv.Perm.mul_apply, hC]
    · rintro ⟨r, hr⟩
      have hr' : (σ ^ E r) a = ((σ * τ) ^ i) ((σ ^ E p) a) := hr
      rw [hg i hi hin.le] at hr'
      exact hΨlab r (by rw [hr']; exact hnone i hi hin)
  have hconj : ∀ p q, (C⁻¹ * P).SameCycle p q ↔ (C * P).SameCycle (P p) (P q) := by
    intro p q
    have h3 : C⁻¹ * P = (P * (C * P) * P⁻¹)⁻¹ := by
      rw [mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_inv_rev, hPinv]
    rw [h3, Equiv.Perm.sameCycle_inv, Equiv.Perm.sameCycle_conj, hPinv]
  rw [hsm]
  by_cases hnil : (I.map fun i => (lab ((σ ^ i) a)).getD 0).length = 0
  · -- no marked point: the involution is the identity
    have hτ1 : τ = 1 := Equiv.ext fun x => by
      by_contra hx
      obtain ⟨p, -⟩ := hrange x fun hx' => hx ((h1 x).1 hx')
      exact (hnil ▸ p).elim0
    rw [hτ1, mul_one]
    exact ⟨fun _ p => (hnil ▸ p).elim0, fun _ => hσ⟩
  · have hcov : ∀ y : A, ∃ p, (σ * τ).SameCycle ((σ ^ E p) a) y := by
      have hD : ∀ d, ∃ p, (σ * τ).SameCycle ((σ ^ E p) a)
          ((σ ^ (E ⟨0, Nat.pos_of_ne_zero hnil⟩ + d)) a) := by
        intro d
        induction d with
        | zero => exact ⟨_, Equiv.Perm.SameCycle.refl _ _⟩
        | succ d ih =>
          have h3 : (σ ^ (E ⟨0, Nat.pos_of_ne_zero hnil⟩ + (d + 1))) a =
              (σ * τ) (τ ((σ ^ (E ⟨0, Nat.pos_of_ne_zero hnil⟩ + d)) a)) := by
            rw [Equiv.Perm.mul_apply, hτ, hstep]
            rfl
          rw [h3]
          by_cases hm : lab ((σ ^ (E ⟨0, Nat.pos_of_ne_zero hnil⟩ + d)) a) = none
          · obtain ⟨p, hp⟩ := ih
            rw [(h1 _).1 hm]
            exact ⟨p, Equiv.Perm.sameCycle_apply_right.2 hp⟩
          · obtain ⟨r, hr⟩ := hrange _ hm
            rw [← hr, hτΨ r]
            exact ⟨_, Equiv.Perm.sameCycle_apply_right.2 (Equiv.Perm.SameCycle.refl _ _)⟩
      intro y
      obtain ⟨j, hj, rfl⟩ := Equiv.Perm.exists_lt_card_pow_apply_eq σ hσ a y
      have h0 := hElt ⟨0, Nat.pos_of_ne_zero hnil⟩
      obtain ⟨p, hp⟩ := hD (j + Fintype.card A - E ⟨0, Nat.pos_of_ne_zero hnil⟩)
      have h4 : E ⟨0, Nat.pos_of_ne_zero hnil⟩ +
          (j + Fintype.card A - E ⟨0, Nat.pos_of_ne_zero hnil⟩) = j + Fintype.card A := by omega
      rw [h4, hper] at hp
      exact ⟨p, hp⟩
    rw [Equiv.Perm.forall_sameCycle_iff_of_first_return (C * P) (σ * τ)
      (fun p => (σ ^ E p) a) hΨinj hfr hcov]
    constructor
    · intro h p q
      exact (hconj p q).2 (h _ _)
    · intro h x x'
      have h5 := (hconj (P x) (P x')).1 (h _ _)
      have h6 : ∀ z, P (P z) = z := fun z => by
        rw [← Equiv.Perm.mul_apply, hPP]
        rfl
      rwa [h6, h6] at h5

/-- Let `σ` be a permutation of a finite set with one cycle, `τ` an involution, and `lab` a
labelling of the points moved by `τ`, two points having the same label exactly when `τ`
exchanges them.  Reading the labels along the cycle of `σ` from a point `a` gives a Gauss word,
and `σ * τ` has one cycle exactly when the smoothing of all the chords of this word has one. -/
theorem forall_sameCycle_mul_iff_smoothingPerm {A : Type*} [Fintype A] (σ τ : Equiv.Perm A)
    (hσ : ∀ x y, σ.SameCycle x y) (hτ : ∀ x, τ (τ x) = x) (lab : A → Option ℕ)
    (h1 : ∀ x, lab x = none ↔ τ x = x)
    (h2 : ∀ x y, lab x ≠ none → (lab y = lab x ↔ y = x ∨ y = τ x)) (a : A)
    (hw : ∀ b ∈ (List.range (Fintype.card A)).filterMap (fun i => lab ((σ ^ i) a)),
      ((List.range (Fintype.card A)).filterMap fun i => lab ((σ ^ i) a)).count b = 2) :
    (∀ x y, (σ * τ).SameCycle x y) ↔
      ∀ p q, (smoothingPerm
        ((List.range (Fintype.card A)).filterMap fun i => lab ((σ ^ i) a)) hw).SameCycle p q := by
  have key := List.filterMap_eq_map_filter_getD (fun i => lab ((σ ^ i) a)) 0
    (List.range (Fintype.card A))
  revert hw
  rw [key]
  intro hw
  exact forall_sameCycle_mul_iff_smoothingPerm_aux σ τ hσ hτ lab h1 h2 a _ rfl hw

end Jacobi
