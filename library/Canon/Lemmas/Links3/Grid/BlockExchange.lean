/-
Generalised exchange moves are sequences of commutations and cyclic permutations.
-/
import Canon.Grid.Moves
import Canon.Published3.Grid.GeneralisedExchange
import Canon.Published3.Grid.Symmetry
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Relation
import Mathlib.Order.PiLex

/-!
# Generalised exchange moves as sequences of elementary moves

Rows of a grid diagram may be permuted by commutations as long as the rows that change their order
do not interleave, and the same holds for columns.  A generalised exchange move is a composition of
such permutations: first the rows are sorted so that the columns of the two blocks do not interleave
any more, then the blocks change places, and then the rows are put back.
-/

namespace Published3.Grid

open Relation

variable {n : ℕ}

/-- Two positions `c` and `d` on the circle do not interleave with `a` and `b` if `a` lies on the
same side of `c` as of `d`, and so does `b`. -/
theorem onOneArc_of_lt_iff {a b c d : Fin n} (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hab : a ≠ b) (ha : a < c ↔ a < d) (hb : b < c ↔ b < d) :
    Grid.Diagram.OnOneArc a b c d := by
  simp only [Grid.Diagram.OnOneArc, Grid.InOpenArc, Fin.lt_def, Ne, Fin.ext_iff] at *
  omega

/-- Positions of an interval do not interleave with positions outside. -/
theorem onOneArc_of_mem_Ico {a b c d : Fin n} {p q : ℕ} (hab : a ≠ b)
    (h : (a : ℕ) ∈ Set.Ico p q ∧ (b : ℕ) ∈ Set.Ico p q)
    (h' : (c : ℕ) ∉ Set.Ico p q ∧ (d : ℕ) ∉ Set.Ico p q) : Grid.Diagram.OnOneArc a b c d := by
  simp only [Grid.Diagram.OnOneArc, Grid.InOpenArc, Fin.lt_def, Ne, Fin.ext_iff, Set.mem_Ico] at *
  omega

/-- A permutation that keeps the order of any two neighbours is the identity. -/
theorem eq_one_of_lt_succ {ρ : Equiv.Perm (Fin n)}
    (h : ∀ i j : Fin n, (j : ℕ) = i + 1 → ρ i < ρ j) : ρ = 1 := by
  have h1 : StrictMono ρ := by
    cases n with
    | zero => exact fun i => i.elim0
    | succ n => exact Fin.strictMono_iff_lt_succ.mpr fun i => h _ _ (by simp)
  exact Equiv.ext fun i => DFunLike.congr_fun
    (Subsingleton.elim (h1.orderIsoOfSurjective _ ρ.surjective) (OrderIso.refl _)) i

/-- The rows of a grid diagram may be permuted by commutations if the rows that change their order
do not interleave. -/
theorem reflTransGen_of_rows (ρ : Equiv.Perm (Fin n)) {G G' : Grid.Diagram n}
    (hO : G'.O = ρ * G.O) (hX : G'.X = ρ * G.X)
    (h : ∀ r s, r < s → ρ s < ρ r →
      Grid.Diagram.OnOneArc (G.O.symm r) (G.X.symm r) (G.O.symm s) (G.X.symm s)) :
    ReflTransGen Grid.Diagram.IsCommutation G G' := by
  suffices H : ∀ (x : Lex (Fin n → Fin n)) (ρ : Equiv.Perm (Fin n)) (G : Grid.Diagram n),
      toLex ⇑ρ = x → G'.O = ρ * G.O → G'.X = ρ * G.X →
      (∀ r s, r < s → ρ s < ρ r →
        Grid.Diagram.OnOneArc (G.O.symm r) (G.X.symm r) (G.O.symm s) (G.X.symm s)) →
      ReflTransGen Grid.Diagram.IsCommutation G G' from H _ ρ G rfl hO hX h
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
  rintro ρ G rfl hO hX h
  by_cases hm : ∀ i j : Fin n, (j : ℕ) = i + 1 → ρ i < ρ j
  · have h2 := eq_one_of_lt_succ hm
    have h3 : G = G' := by
      cases G
      cases G'
      simp_all
    rw [h3]
  · push Not at hm
    obtain ⟨i, j, hij, hji⟩ := hm
    have hlt : i < j := by rw [Fin.lt_def]; omega
    have hlt' : ρ j < ρ i := lt_of_le_of_ne hji fun h => hlt.ne' (ρ.injective h)
    let G₁ : Grid.Diagram n := ⟨Equiv.swap i j * G.O, Equiv.swap i j * G.X, fun k h =>
      G.O_ne_X k ((Equiv.swap i j).injective h)⟩
    refine ReflTransGen.head (b := G₁) (Or.inr ⟨i, j, hlt, by omega, h i j hlt hlt', rfl, rfl⟩)
      (ih _ (Pi.lex_desc hlt.le hlt') (ρ * Equiv.swap i j) G₁ rfl ?_ ?_ fun r s hrs hρ => ?_)
    · rw [hO, mul_assoc, Equiv.swap_mul_self_mul]
    · rw [hX, mul_assoc, Equiv.swap_mul_self_mul]
    · refine h (Equiv.swap i j r) (Equiv.swap i j s) (lt_of_not_ge fun hle => ?_) hρ
      obtain ⟨rfl, rfl⟩ : r = i ∧ s = j := by
        simp only [Equiv.swap_apply_def, Fin.le_def, Fin.lt_def, Fin.ext_iff] at hle hrs ⊢
        split_ifs at hle <;> omega
      exact hlt'.not_gt (by simpa using hρ)

/-- The columns of a grid diagram may be permuted by commutations if the columns that change their
order do not interleave. -/
theorem reflTransGen_of_columns (τ : Equiv.Perm (Fin n)) {G G' : Grid.Diagram n}
    (hO : ∀ i, G'.O (τ i) = G.O i) (hX : ∀ i, G'.X (τ i) = G.X i)
    (h : ∀ i j, i < j → τ j < τ i → Grid.Diagram.OnOneArc (G.O i) (G.X i) (G.O j) (G.X j)) :
    ReflTransGen Grid.Diagram.IsCommutation G G' := by
  have hT : ∀ A B : Grid.Diagram n, A.IsCommutation B →
      (transpose A).IsCommutation (transpose B) := by
    rintro A B (⟨i, j, h1, h2, h3, h4, h5⟩ | ⟨i, j, h1, h2, h3, h4, h5⟩)
    · refine Or.inr ⟨i, j, h1, h2, h3, ?_, ?_⟩ <;> ext k : 1
      · simp [transpose, h4, Equiv.symm_apply_eq]
      · simp [transpose, h5, Equiv.symm_apply_eq]
    · refine Or.inl ⟨i, j, h1, h2, h3, ?_, ?_⟩ <;> ext k : 1
      · simp [transpose, h4, Equiv.symm_apply_eq]
      · simp [transpose, h5, Equiv.symm_apply_eq]
  refine (reflTransGen_of_rows τ (G := transpose G) (G' := transpose G') ?_ ?_ h).lift transpose hT
  · ext k : 1
    rw [transpose, Equiv.symm_apply_eq, transpose, Equiv.Perm.mul_apply, hO, Equiv.apply_symm_apply]
  · ext k : 1
    rw [transpose, Equiv.symm_apply_eq, transpose, Equiv.Perm.mul_apply, hX, Equiv.apply_symm_apply]

/-- Two neighbouring blocks of columns change places by commutations, if every row below `u` has
both or none of its decorations in the second block and every other row both or none in the
first. -/
theorem reflTransGen_of_bottomBand {G G' : Grid.Diagram n} {a b c u : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hrow : ∀ r : Fin n, if (r : ℕ) < u then
      (G.O.symm r : ℕ) ∈ Set.Ico b c ↔ (G.X.symm r : ℕ) ∈ Set.Ico b c
      else (G.O.symm r : ℕ) ∈ Set.Ico a b ↔ (G.X.symm r : ℕ) ∈ Set.Ico a b) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ i j, i < j → (τ j < τ i ↔ (i : ℕ) ∈ Set.Ico a b ∧ (j : ℕ) ∈ Set.Ico b c))
    (hG : ∀ i, G'.O (τ i) = G.O i ∧ G'.X (τ i) = G.X i) :
    ReflTransGen Grid.Diagram.IsCommutation G G' := by
  -- rows that avoid or fill the second block below `u`, and the first block from `u` on
  let key : Fin n → ℕ := fun r =>
    if (r : ℕ) < u then if (G.O.symm r : ℕ) ∈ Set.Ico b c then 1 else 0
    else if (G.O.symm r : ℕ) ∈ Set.Ico a b then 3 else 2
  let σ := Tuple.sort key
  obtain ⟨hσ, hσ'⟩ := Tuple.eq_sort_iff.mp (rfl : σ = Tuple.sort key)
  have hkey : ∀ r s, key r < key s → σ.symm r < σ.symm s := fun r s hrs => by
    by_contra hle
    have := hσ (not_lt.mp hle)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    omega
  have hinv : ∀ r s, r < s → σ.symm s < σ.symm r → key s < key r := fun r s hrs hlt => by
    have h1 := hσ hlt.le
    have h2 := hσ' _ _ hlt
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
    exact lt_of_le_of_ne h1 fun he => hrs.not_gt (h2 he)
  have hne : ∀ r, G.O.symm r ≠ G.X.symm r := fun r hr => G.O_ne_X (G.O.symm r) (by
    rw [Equiv.apply_symm_apply, hr, Equiv.apply_symm_apply])
  have hrows : ∀ r s, r < s → σ.symm s < σ.symm r →
      (((G.O.symm r : ℕ) ∈ Set.Ico b c ∧ (G.X.symm r : ℕ) ∈ Set.Ico b c) ∧
        (G.O.symm s : ℕ) ∉ Set.Ico b c ∧ (G.X.symm s : ℕ) ∉ Set.Ico b c) ∨
      (((G.O.symm r : ℕ) ∈ Set.Ico a b ∧ (G.X.symm r : ℕ) ∈ Set.Ico a b) ∧
        (G.O.symm s : ℕ) ∉ Set.Ico a b ∧ (G.X.symm s : ℕ) ∉ Set.Ico a b) := by
    intro r s hrs hlt
    have h1 := hinv r s hrs hlt
    have h2 := hrow r
    have h3 := hrow s
    simp only [key, Set.mem_Ico] at h1 h2 h3 ⊢
    rw [Fin.lt_def] at hrs
    split_ifs at h1 h2 h3 <;> omega
  have hcol : ∀ i : Fin n, ((i : ℕ) ∈ Set.Ico a b → key (G.O i) ∈ ({0, 3} : Set ℕ) ∧
      key (G.X i) ∈ ({0, 3} : Set ℕ)) ∧ ((i : ℕ) ∈ Set.Ico b c → key (G.O i) ∈ ({1, 2} : Set ℕ) ∧
        key (G.X i) ∈ ({1, 2} : Set ℕ)) := by
    intro i
    have h2 := hrow (G.O i)
    have h3 := hrow (G.X i)
    simp only [key, Set.mem_Ico, Equiv.symm_apply_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff] at h2 h3 ⊢
    split_ifs at h2 h3 ⊢ <;> omega
  -- sort the rows, exchange the blocks of columns, and put the rows back
  let G₁ : Grid.Diagram n := ⟨σ.symm * G.O, σ.symm * G.X, fun i hi =>
    G.O_ne_X i (σ.symm.injective hi)⟩
  let G₂ : Grid.Diagram n := ⟨σ.symm * G'.O, σ.symm * G'.X, fun i hi =>
    G'.O_ne_X i (σ.symm.injective hi)⟩
  refine (reflTransGen_of_rows σ.symm (G' := G₁) rfl rfl fun r s hrs hlt => ?_).trans
    ((reflTransGen_of_columns τ (G := G₁) (G' := G₂) (fun i => congrArg σ.symm (hG i).1)
      (fun i => congrArg σ.symm (hG i).2) fun i j hij hlt => ?_).trans
    (reflTransGen_of_rows σ (G := G₂) ?_ ?_ fun r s hrs hlt => ?_))
  · rcases hrows r s hrs hlt with h | h <;> exact onOneArc_of_mem_Ico (hne r) h.1 h.2
  · obtain ⟨hi, hj⟩ := (hτ i j hij).mp hlt
    have hpq : ∀ p q, key p ∈ ({0, 3} : Set ℕ) → key q ∈ ({1, 2} : Set ℕ) →
        σ.symm p ≠ σ.symm q ∧ (σ.symm p < σ.symm q ↔ key p = 0) := by
      intro p q hp hq
      have h1 := hkey p q
      have h2 := hkey q p
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      constructor
      · intro he
        rw [σ.symm.injective he] at hp
        omega
      · constructor
        · intro h3
          by_contra h4
          exact (h2 (by omega)).not_gt h3
        · intro h3
          exact h1 (by omega)
    obtain ⟨h1, h2⟩ := (hcol i).1 hi
    obtain ⟨h3, h4⟩ := (hcol j).2 hj
    exact onOneArc_of_lt_iff (hpq _ _ h1 h3).1 (hpq _ _ h2 h3).1 (hpq _ _ h1 h4).1 (hpq _ _ h2 h4).1
      (fun h => G.O_ne_X i (σ.symm.injective h)) ((hpq _ _ h1 h3).2.trans (hpq _ _ h1 h4).2.symm)
      ((hpq _ _ h2 h3).2.trans (hpq _ _ h2 h4).2.symm)
  · ext i : 1
    simp [G₂]
  · ext i : 1
    simp [G₂]
  · have hO : ∀ r, G₂.O.symm r = τ (G.O.symm (σ r)) := fun r => by
      rw [Equiv.symm_apply_eq]
      change r = σ.symm (G'.O _)
      rw [(hG _).1, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hX : ∀ r, G₂.X.symm r = τ (G.X.symm (σ r)) := fun r => by
      rw [Equiv.symm_apply_eq]
      change r = σ.symm (G'.X _)
      rw [(hG _).2, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    have hlt' : ∀ i j : Fin n, i ≠ j → (τ i < τ j ↔
        (i < j ∧ ¬ ((i : ℕ) ∈ Set.Ico a b ∧ (j : ℕ) ∈ Set.Ico b c)) ∨
          (j < i ∧ (j : ℕ) ∈ Set.Ico a b ∧ (i : ℕ) ∈ Set.Ico b c)) := by
      intro i j hij
      have h1 := τ.injective.ne hij
      have h2 := hτ i j
      have h3 := hτ j i
      simp only [Set.mem_Ico, Fin.lt_def, Ne, Fin.ext_iff] at *
      omega
    have hside : ∀ {p q : ℕ}, (p = a ∧ q = b ∨ p = b ∧ q = c) → ∀ x y z : Fin n,
        (x : ℕ) ∈ Set.Ico p q → (y : ℕ) ∈ Set.Ico p q → (z : ℕ) ∉ Set.Ico p q →
        τ z ≠ τ x ∧ (τ z < τ x ↔ τ z < τ y) := by
      intro p q hpq x y z hx hy hz
      have hzx : z ≠ x := fun h => hz (h ▸ hx)
      have hzy : z ≠ y := fun h => hz (h ▸ hy)
      refine ⟨τ.injective.ne hzx, ?_⟩
      rw [hlt' z x hzx, hlt' z y hzy]
      simp only [Set.mem_Ico, Fin.lt_def] at *
      omega
    rw [hO, hX, hO, hX]
    have hrs' : σ.symm (σ r) < σ.symm (σ s) := by simpa using hrs
    obtain ⟨p, q, hpq, ⟨h1, h2⟩, h3, h4⟩ : ∃ p q : ℕ, (p = a ∧ q = b ∨ p = b ∧ q = c) ∧
        ((G.O.symm (σ s) : ℕ) ∈ Set.Ico p q ∧ (G.X.symm (σ s) : ℕ) ∈ Set.Ico p q) ∧
          (G.O.symm (σ r) : ℕ) ∉ Set.Ico p q ∧ (G.X.symm (σ r) : ℕ) ∉ Set.Ico p q := by
      rcases hrows _ _ hlt hrs' with h | h
      · exact ⟨b, c, Or.inr ⟨rfl, rfl⟩, h⟩
      · exact ⟨a, b, Or.inl ⟨rfl, rfl⟩, h⟩
    exact onOneArc_of_lt_iff (hside hpq _ _ _ h1 h2 h3).1 (hside hpq _ _ _ h1 h2 h4).1
      (hside hpq _ _ _ h2 h1 h3).1 (hside hpq _ _ _ h2 h1 h4).1 (τ.injective.ne (hne _))
      (hside hpq _ _ _ h1 h2 h3).2 (hside hpq _ _ _ h1 h2 h4).2

/-- Two neighbouring blocks of columns change places by commutations and cyclic permutations, if
every row of a band has both or none of its decorations in the second block and every other row both
or none in the first.  The rows are taken on a circle: the band consists of `m` rows from the row
`k` on, and it may run over the top and go on at the bottom. -/
theorem reflTransGen_of_circularBand {G G' : Grid.Diagram n} {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (k : Fin n) (m : ℕ) (hrow : ∀ r : Fin n, if ((finCycle (-k) r : Fin n) : ℕ) < m then
      (G.O.symm r : ℕ) ∈ Set.Ico b c ↔ (G.X.symm r : ℕ) ∈ Set.Ico b c
      else (G.O.symm r : ℕ) ∈ Set.Ico a b ↔ (G.X.symm r : ℕ) ∈ Set.Ico a b) (τ : Equiv.Perm (Fin n))
    (hτ : ∀ i j, i < j → (τ j < τ i ↔ (i : ℕ) ∈ Set.Ico a b ∧ (j : ℕ) ∈ Set.Ico b c))
    (hG : ∀ i, G'.O (τ i) = G.O i ∧ G'.X (τ i) = G.X i) :
    ReflTransGen (fun A B : Grid.Diagram n => A.IsCommutation B ∨ A.IsCyclicPermutation B)
      G G' := by
  have : NeZero n := ⟨by have := k.2; omega⟩
  let K : Grid.Diagram n → Grid.Diagram n := fun A =>
    ⟨finCycle (-k) * A.O, finCycle (-k) * A.X, fun i hi =>
      A.O_ne_X i ((finCycle (-k)).injective hi)⟩
  have hK : ∀ A : Grid.Diagram n, A.IsCyclicPermutation (K A) := fun A =>
    ⟨-k, 0, by ext; simp [K], by ext; simp [K]⟩
  have hK' : ∀ A : Grid.Diagram n, (K A).IsCyclicPermutation A := fun A =>
    ⟨k, 0, by ext; simp [K], by ext; simp [K]⟩
  refine ReflTransGen.head (Or.inr (hK G)) (ReflTransGen.tail ?_ (Or.inr (hK' G')))
  refine ReflTransGen.mono (fun _ _ => Or.inl) _ _ (reflTransGen_of_bottomBand (u := m) hab hbc
    (fun r => ?_) τ hτ fun i =>
      ⟨congrArg (finCycle (-k)) (hG i).1, congrArg (finCycle (-k)) (hG i).2⟩)
  obtain ⟨s, rfl⟩ := (finCycle (-k)).surjective r
  have hO : (K G).O.symm (finCycle (-k) s) = G.O.symm s := by
    rw [Equiv.symm_apply_eq]
    simp [K]
  have hX : (K G).X.symm (finCycle (-k) s) = G.X.symm s := by
    rw [Equiv.symm_apply_eq]
    simp [K]
  rw [hO, hX]
  exact hrow s

/-- Two neighbouring blocks of columns change places by commutations and cyclic permutations, if
every row of the set `S` has both or none of its decorations in the second block and every other row
both or none in the first, where `S` is an interval of rows or the complement of one: an interval on
the circle which the rows form. -/
theorem reflTransGen_of_band {G G' : Grid.Diagram n} {a b c t u : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (S : Set (Fin n)) (hS : (∀ r : Fin n, r ∈ S ↔ (r : ℕ) ∈ Set.Ico t u) ∨
      ∀ r : Fin n, r ∈ S ↔ (r : ℕ) ∉ Set.Ico t u)
    (h₁ : ∀ r ∈ S, (G.O.symm r : ℕ) ∈ Set.Ico b c ↔ (G.X.symm r : ℕ) ∈ Set.Ico b c)
    (h₂ : ∀ r ∉ S, (G.O.symm r : ℕ) ∈ Set.Ico a b ↔ (G.X.symm r : ℕ) ∈ Set.Ico a b)
    (τ : Equiv.Perm (Fin n))
    (hτ : ∀ i j, i < j → (τ j < τ i ↔ (i : ℕ) ∈ Set.Ico a b ∧ (j : ℕ) ∈ Set.Ico b c))
    (hG : ∀ i, G'.O (τ i) = G.O i ∧ G'.X (τ i) = G.X i) :
    ReflTransGen (fun A B : Grid.Diagram n => A.IsCommutation B ∨ A.IsCyclicPermutation B)
      G G' := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · have h3 : G = G' := by
      cases G
      cases G'
      congr 1 <;> exact Equiv.ext fun i => i.elim0
    rw [h3]
  suffices H : ∃ (k : Fin n) (m : ℕ), ∀ r : Fin n, r ∈ S ↔ ((finCycle (-k) r : Fin n) : ℕ) < m by
    obtain ⟨k, m, hk⟩ := H
    refine reflTransGen_of_circularBand hab hbc k m (fun r => ?_) τ hτ hG
    split_ifs with hr
    · exact h₁ r ((hk r).2 hr)
    · exact h₂ r (mt (hk r).1 hr)
  have : NeZero n := ⟨hn.ne'⟩
  have hrot : ∀ k r : Fin n, ((finCycle (-k) r : Fin n) : ℕ) =
      if (r : ℕ) < k then n - k + r else r - k := by
    intro k r
    rw [finCycle_apply, ← sub_eq_add_neg, Fin.sub_def]
    have hk := k.2
    have hr := r.2
    split_ifs with h
    · exact Nat.mod_eq_of_lt (by omega)
    · change (n - (k : ℕ) + r) % n = r - k
      rw [show n - (k : ℕ) + r = n + (r - k) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
  simp only [hrot]
  rcases hS with hS | hS <;> simp only [hS, Set.mem_Ico]
  · by_cases ht : t < n
    · refine ⟨⟨t, ht⟩, min u n - t, fun r => ?_⟩
      have hr := r.2
      dsimp only
      split_ifs <;> omega
    · exact ⟨⟨0, hn⟩, 0, fun r => by have hr := r.2; omega⟩
  · by_cases hu : u < n ∧ t ≤ u
    · refine ⟨⟨u, hu.1⟩, n - u + t, fun r => ?_⟩
      have hr := r.2
      dsimp only
      split_ifs <;> omega
    · refine ⟨⟨0, hn⟩, if t ≤ u then t else n, fun r => ?_⟩
      have hr := r.2
      dsimp only
      split_ifs <;> omega

/-- A generalised exchange move is a sequence of commutations and cyclic permutations. -/
theorem IsGeneralisedExchange.reflTransGen {G G' : Grid.Diagram n}
    (h : IsGeneralisedExchange G G') :
    ReflTransGen (fun A B : Grid.Diagram n => A.IsCommutation B ∨ A.IsCyclicPermutation B)
      G G' := by
  obtain ⟨a, b, c, t, u, ⟨hab, hbc, hrow⟩, τ, hτ, hG⟩ := h
  refine reflTransGen_of_band (t := min t u) (u := max t u) hab hbc
    {r : Fin n | t ≤ (r : ℕ) ∧ (r : ℕ) < u ∨ u < t ∧ (t ≤ (r : ℕ) ∨ (r : ℕ) < u)} ?_
    (fun r hr => (if_pos hr).mp (hrow r)) (fun r hr => (if_neg hr).mp (hrow r)) τ hτ hG
  simp only [Set.mem_ofPred_eq, Set.mem_Ico]
  rcases le_or_gt t u with h | h
  · exact .inl fun r => by omega
  · exact .inr fun r => by omega

end Published3.Grid
