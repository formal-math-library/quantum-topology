import Canon.Topology.Knot.Khovanov.TemperleyLieb.Flat
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Words that cancel and crossingless matchings

A word cancels for an involution `σ` when it reduces to the empty word by deleting adjacent pairs
`σ l, l`. These are exactly the words whose positions carry a crossingless matching pairing every
letter with its image under `σ`.
-/

namespace Khovanov.SpringerFibre

variable {α : Type*}

/-- The word reduces to the empty word by deleting adjacent pairs `σ l, l`. -/
inductive Cancels (σ : α → α) : List α → Prop
  | nil : Cancels σ []
  | insert (y x : List α) (l : α) : Cancels σ (y ++ x) → Cancels σ (y ++ σ l :: l :: x)

/-- `a` pairs the numbers below `m` without crossings. -/
structure IsNatMatching (m : ℕ) (a : ℕ → ℕ) : Prop where
  lt : ∀ i < m, a i < m
  inv : ∀ i < m, a (a i) = i
  ne : ∀ i < m, a i ≠ i
  noncrossing : ∀ i < m, ∀ j < m, i < j → j < a i → a i < a j → False

/-- A nonempty crossingless matching has a pair of adjacent points. -/
theorem IsNatMatching.exists_adjacent {m : ℕ} {a : ℕ → ℕ} (h : IsNatMatching m a) (hm : 0 < m) :
    ∃ p, p + 1 < m ∧ a p = p + 1 ∧ a (p + 1) = p := by
  classical
  have hex : ∃ d i, i < m ∧ a i = i + d ∧ 0 < d := by
    have := h.ne 0 hm
    exact ⟨a 0, 0, hm, by omega, by omega⟩
  obtain ⟨i, hi, hai, hd⟩ := Nat.find_spec hex
  have hd1 : Nat.find hex = 1 := by
    by_contra hne
    have haim := h.lt i hi
    have hj : i + 1 < m := by omega
    have h1 := h.inv i hi
    have h2 := h.inv (i + 1) hj
    have hji : a (i + 1) ≠ i := fun e => by rw [e, hai] at h2; omega
    have hjne : a (i + 1) ≠ a i := fun e => by
      have := congrArg a e
      omega
    have hlt : a (i + 1) < a i := by
      rcases lt_trichotomy (a (i + 1)) (a i) with h3 | h3 | h3
      · exact h3
      · exact absurd h3 hjne
      · exact (h.noncrossing i hi (i + 1) hj (by omega) (by omega) h3).elim
    have hgt : i + 1 < a (i + 1) := by
      rcases lt_trichotomy (a (i + 1)) (i + 1) with h3 | h3 | h3
      · exact (h.noncrossing (a (i + 1)) (h.lt _ hj) i hi (by omega) (by omega) (by omega)).elim
      · exact absurd h3 (h.ne _ hj)
      · exact h3
    exact Nat.find_min hex (m := a (i + 1) - (i + 1)) (by omega)
      ⟨i + 1, hj, by omega, by omega⟩
  rw [hd1] at hai
  have hpm := h.lt i hi
  have hback := h.inv i hi
  rw [hai] at hpm hback
  exact ⟨i, hpm, hai, hback⟩

/-- The order embedding of the numbers that skips `p` and `p + 1`. -/
def skip (p i : ℕ) : ℕ := if i < p then i else i + 2

/-- The retraction of `skip p`. -/
def unskip (p i : ℕ) : ℕ := if i < p then i else i - 2

/-- Numbering without the pair at `p` undoes skipping it. -/
theorem unskip_skip (p i : ℕ) : unskip p (skip p i) = i := by
  unfold unskip skip
  split_ifs <;> omega

/-- Skipping undoes renumbering for positions outside the pair at `p`. -/
theorem skip_unskip {p i : ℕ} (h : i ≠ p) (h' : i ≠ p + 1) : skip p (unskip p i) = i := by
  unfold unskip skip
  split_ifs <;> omega

/-- Skipping never gives a position of the pair. -/
theorem skip_ne (p i : ℕ) : skip p i ≠ p ∧ skip p i ≠ p + 1 := by
  unfold skip
  split_ifs <;> omega

/-- Skipping a pair sends positions below `m` below `m + 2`. -/
theorem skip_lt {p m i : ℕ} (hi : i < m) : skip p i < m + 2 := by
  unfold skip
  split_ifs <;> omega

/-- Renumbering without a pair in range sends positions below `m + 2` below `m`. -/
theorem unskip_lt {p m i : ℕ} (h : i ≠ p) (h' : i ≠ p + 1) (hp : p + 1 < m + 2) (hi : i < m + 2) :
    unskip p i < m := by
  unfold unskip
  split_ifs <;> omega

/-- Skipping preserves and reflects the order. -/
theorem skip_lt_skip {p i j : ℕ} : skip p i < skip p j ↔ i < j := by
  unfold skip
  split_ifs <;> omega

/-- Deleting an adjacent pair leaves a crossingless matching. -/
theorem IsNatMatching.delete {m p : ℕ} {a : ℕ → ℕ} (h : IsNatMatching (m + 2) a)
    (hp : p + 1 < m + 2)
    (h1 : a p = p + 1) (h2 : a (p + 1) = p) :
    IsNatMatching m (fun i => unskip p (a (skip p i))) ∧
      ∀ i < m, skip p (unskip p (a (skip p i))) = a (skip p i) := by
  have key : ∀ i < m, a (skip p i) ≠ p ∧ a (skip p i) ≠ p + 1 := fun i hi => by
    have hi2 := h.inv _ (skip_lt (p := p) hi)
    obtain ⟨e1, e2⟩ := skip_ne p i
    exact ⟨fun e => e2 (by rw [e, h1] at hi2; exact hi2.symm),
      fun e => e1 (by rw [e, h2] at hi2; exact hi2.symm)⟩
  have hback : ∀ i < m, skip p (unskip p (a (skip p i))) = a (skip p i) := fun i hi =>
    skip_unskip (key i hi).1 (key i hi).2
  refine ⟨⟨fun i hi => unskip_lt (key i hi).1 (key i hi).2 hp (h.lt _ (skip_lt (p := p) hi)),
    fun i hi => ?_, fun i hi e => h.ne _ (skip_lt (p := p) hi) ?_,
      fun i hi j hj hij hja haij => ?_⟩,
    hback⟩
  · simp only [hback i hi, h.inv _ (skip_lt (p := p) hi), unskip_skip]
  · rw [← hback i hi]
    exact congrArg (skip p) e
  · refine h.noncrossing _ (skip_lt (p := p) hi) _ (skip_lt hj) (skip_lt_skip.2 hij) ?_ ?_
    · rw [← hback i hi]
      exact skip_lt_skip.2 hja
    · rw [← hback i hi, ← hback j hj]
      exact skip_lt_skip.2 haij

/-- Inserting an adjacent pair gives a crossingless matching. -/
theorem IsNatMatching.insert {m p : ℕ} {a : ℕ → ℕ} (h : IsNatMatching m a) (hp : p ≤ m) :
    IsNatMatching (m + 2)
      (fun i => if i = p then p + 1 else if i = p + 1 then p else skip p (a (unskip p i))) := by
  have hp' : p + 1 < m + 2 := by omega
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij hja haij => ?_⟩
  · split_ifs with h1 h2
    · exact hp'
    · omega
    · exact skip_lt (h.lt _ (unskip_lt h1 h2 hp' hi))
  · by_cases h1 : i = p
    · simp [h1]
    by_cases h2 : i = p + 1
    · simp [h2]
    · simp only [if_neg h1, if_neg h2, skip_ne, if_false, unskip_skip,
        h.inv _ (unskip_lt h1 h2 hp' hi)]
      exact skip_unskip h1 h2
  · split_ifs with h1 h2
    · omega
    · omega
    · intro e
      exact h.ne _ (unskip_lt h1 h2 hp' hi) (by
        have := congrArg (unskip p) e
        rwa [unskip_skip] at this)
  · by_cases h1 : i = p
    · simp only [if_pos h1] at hja
      omega
    by_cases h2 : i = p + 1
    · simp only [if_neg h1, if_pos h2] at hja
      omega
    simp only [if_neg h1, if_neg h2] at hja haij
    have hs := skip_ne p (a (unskip p i))
    by_cases h3 : j = p
    · simp only [if_pos h3] at haij
      omega
    by_cases h4 : j = p + 1
    · simp only [if_neg h3, if_pos h4] at haij
      omega
    simp only [if_neg h3, if_neg h4, skip_lt_skip] at haij
    refine h.noncrossing _ (unskip_lt h1 h2 hp' hi) _ (unskip_lt h3 h4 hp' hj) ?_ ?_ haij
    · rw [← skip_unskip h1 h2, ← skip_unskip h3 h4, skip_lt_skip] at hij
      exact hij
    · rw [← skip_unskip h3 h4, skip_lt_skip] at hja
      exact hja

/-- Partners in a crossingless matching have opposite parity. -/
theorem IsNatMatching.add_odd : ∀ {m : ℕ} {a : ℕ → ℕ}, IsNatMatching m a →
    ∀ i < m, (i + a i) % 2 = 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a h i hi
    obtain ⟨p, hp, h1, h2⟩ := h.exists_adjacent (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    by_cases e1 : i = p
    · rw [e1, h1]
      omega
    by_cases e2 : i = p + 1
    · rw [e2, h2]
      omega
    obtain ⟨h', hback⟩ := h.delete hp h1 h2
    have hlt := unskip_lt e1 e2 hp hi
    have hr := ih k (by omega) h' _ hlt
    have hb := hback _ hlt
    rw [skip_unskip e1 e2] at hb hr
    unfold skip at hb
    unfold unskip at hr hb hlt
    split_ifs at hr hb hlt <;> omega

/-- Partners in a crossingless matching of `2n` points have opposite parity. -/
theorem pair_add_odd {n : ℕ} (a : CrossinglessMatching n) (i : Fin (2 * n)) :
    ((i : ℕ) + a.pair i) % 2 = 1 := by
  have h : IsNatMatching (2 * n) (fun i => if h : i < 2 * n then a.pair ⟨i, h⟩ else i) := by
    refine ⟨fun i hi => by simp [hi], fun i hi => ?_, fun i hi e => ?_,
      fun i hi j hj h1 h2 h3 => ?_⟩
    · simp [hi, a.involutive ⟨i, hi⟩]
    · simp only [dif_pos hi] at e
      exact a.pair_ne ⟨i, hi⟩ (Fin.ext e)
    · simp only [dif_pos hi, dif_pos hj] at h2 h3
      exact a.noncrossing ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 h3
  simpa using h.add_odd i i.2

/-- The word carries a crossingless matching pairing each letter with its image under `σ`. -/
def Matched (σ : α → α) (x : List α) : Prop :=
  ∃ a, IsNatMatching x.length a ∧ ∀ i < x.length, x[a i]? = x[i]?.map σ

/-- Off the inserted pair the longer word has the letters of the shorter one. -/
theorem getElem?_insert_skip (y x : List α) (l l' : α) (i : ℕ) :
    (y ++ l' :: l :: x)[skip y.length i]? = (y ++ x)[i]? := by
  unfold skip
  split_ifs with h
  · rw [List.getElem?_append_left h, List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show i + 2 - y.length = i - y.length + 2 by omega]
    simp

/-- The first inserted letter stands right after the prefix. -/
theorem getElem?_insert_zero (y x : List α) (l l' : α) :
    (y ++ l' :: l :: x)[y.length]? = some l' := by
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

/-- The second inserted letter stands one after the first. -/
theorem getElem?_insert_one (y x : List α) (l l' : α) :
    (y ++ l' :: l :: x)[y.length + 1]? = some l := by
  rw [List.getElem?_append_right (by omega), show y.length + 1 - y.length = 1 by omega]
  rfl

/-- Cancelling words are the words with a crossingless matching. -/
theorem cancels_iff_matched {σ : α → α} (hσ : Function.Involutive σ) (x : List α) :
    Cancels σ x ↔ Matched σ x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | nil => exact ⟨id, ⟨by simp, by simp, by simp, by simp⟩, by simp⟩
    | insert y x l _ ih =>
      obtain ⟨a, ha, hv⟩ := ih
      refine ⟨fun i => if i = y.length then y.length + 1 else if i = y.length + 1 then y.length
        else skip y.length (a (unskip y.length i)), ?_, fun i hi => ?_⟩
      · have := ha.insert (p := y.length) (by simp)
        simp only [List.length_append, List.length_cons] at this ⊢
        exact this
      · dsimp only
        split_ifs with h1 h2
        · rw [h1, getElem?_insert_zero, getElem?_insert_one, Option.map_some, hσ]
        · rw [h2, getElem?_insert_zero, getElem?_insert_one, Option.map_some]
        · have hlt : unskip y.length i < (y ++ x).length := by
            simp only [List.length_append, List.length_cons] at hi ⊢
            exact unskip_lt h1 h2 (by omega) (by omega)
          rw [getElem?_insert_skip, hv _ hlt]
          conv_rhs => rw [← skip_unskip h1 h2, getElem?_insert_skip]
  · obtain ⟨k, hk⟩ : ∃ k, k = x.length := ⟨_, rfl⟩
    induction k using Nat.strong_induction_on generalizing x with
    | _ k ih =>
      obtain ⟨a, ha, hv⟩ := h
      rcases Nat.eq_zero_or_pos x.length with h0 | h0
      · rw [List.length_eq_zero_iff.1 h0]
        exact Cancels.nil
      obtain ⟨p, hp, h1, h2⟩ := ha.exists_adjacent h0
      obtain ⟨y, l', l, z, rfl, rfl⟩ : ∃ y l' l z, x = y ++ l' :: l :: z ∧ y.length = p :=
        ⟨x.take p, x[p], x[p + 1], x.drop (p + 2),
          by rw [List.cons_getElem_drop_succ, List.cons_getElem_drop_succ, List.take_append_drop],
          by simp; omega⟩
      have hl : σ l = l' := by
        have := hv _ (Nat.lt_of_succ_lt hp)
        rw [h1, getElem?_insert_one, getElem?_insert_zero, Option.map_some, Option.some.injEq]
          at this
        rw [this, hσ]
      subst hl
      have hlen : (y ++ σ l :: l :: z).length = (y ++ z).length + 2 := by
        simp; omega
      rw [hlen] at ha hp hv hk
      obtain ⟨ha', hback⟩ := ha.delete hp h1 h2
      refine Cancels.insert y z l (ih (y ++ z).length (by omega) _ ⟨_, ha', fun i hi => ?_⟩ rfl)
      have := hv (skip y.length i) (skip_lt hi)
      rw [getElem?_insert_skip, ← hback i hi, getElem?_insert_skip] at this
      exact this

/-- For words of length `2n`, matched means: matched by a crossingless matching of `2n` points. -/
theorem matched_ofFn_iff {σ : α → α} {n : ℕ} (x : Fin (2 * n) → α) :
    Matched σ (List.ofFn x) ↔
      ∃ a : CrossinglessMatching n, ∀ i, x (a.pair i) = σ (x i) := by
  classical
  refine ⟨fun ⟨a, ha, hv⟩ => ?_, fun ⟨a, hv⟩ => ?_⟩
  · rw [List.length_ofFn] at ha hv
    refine ⟨⟨fun i => ⟨a i, ha.lt i i.2⟩, fun i => Fin.ext (ha.inv i i.2),
      fun i e => ha.ne i i.2 (congrArg Fin.val e),
      fun i j h1 h2 h3 => ha.noncrossing i i.2 j j.2 h1 h2 h3⟩, fun i => ?_⟩
    have := hv i i.2
    simpa [List.getElem?_ofFn, ha.lt i i.2] using this
  · refine ⟨fun i => if h : i < 2 * n then a.pair ⟨i, h⟩ else i, ?_, ?_⟩
    · rw [List.length_ofFn]
      refine ⟨fun i hi => by simp [hi], fun i hi => ?_, fun i hi e => ?_,
        fun i hi j hj h1 h2 h3 => ?_⟩
      · simp [hi, a.involutive ⟨i, hi⟩]
      · simp only [dif_pos hi] at e
        exact a.pair_ne ⟨i, hi⟩ (Fin.ext e)
      · simp only [dif_pos hi, dif_pos hj] at h2 h3
        exact a.noncrossing ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 h3
    · intro i hi
      rw [List.length_ofFn] at hi
      simp [hi, hv]

end Khovanov.SpringerFibre
