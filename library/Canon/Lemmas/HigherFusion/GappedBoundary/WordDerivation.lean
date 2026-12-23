/-
The monotone maps of finite ordinals, presented by units and products.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Hom.Basic

/-!
# Words of letters and the maps between them

A new letter can be put into a word, and two neighbouring letters can be multiplied.  The laws of
units, associativity and the exchange of steps at different places are all the relations between
the maps of letters that are made in this way, and every monotone map of letters is made so.

## Main definitions

* `HigherFusion.WordDerivation.carry l`: the map of letters that the steps `l` make.
* `HigherFusion.WordDerivation.IsDerivation p q r m n l`: the steps `l` lead from a word of `n`
  letters to one of `m` letters.
* `HigherFusion.WordDerivation.Law`: one use of a law.

## Main results

* `HigherFusion.WordDerivation.exists_derivation`: every monotone map is made by steps.
* `HigherFusion.WordDerivation.join_of_carry_eq`: steps that make the same map are related by laws.
-/

namespace HigherFusion.WordDerivation

/-- What a step does to the letters: `(u, false)` puts a new letter behind the first `u` letters,
`(u, true)` multiplies the letters with the numbers `u` and `u + 1`. -/
def act (s : ℕ × Bool) (x : ℕ) : ℕ :=
  if s.2 then if x ≤ s.1 then x else x - 1 else if x < s.1 then x else x + 1

/-- The map of letters made by a list of steps. -/
def carry : List (ℕ × Bool) → ℕ → ℕ
  | [], x => x
  | s :: l, x => carry l (act s x)

/-- The steps `l` lead from a word of `n` letters to a word of `m` letters.  For `p` no letter is
put before the first one, for `q` none behind the last one, and for `r` there remain two letters. -/
def IsDerivation (p q r : Prop) (m : ℕ) : ℕ → List (ℕ × Bool) → Prop
  | n, [] => n = m
  | n, (u, false) :: l => u ≤ n ∧ (p → 0 < u) ∧ (q → u < n) ∧ IsDerivation p q r m (n + 1) l
  | n, (u, true) :: l => u + 2 ≤ n ∧ (r → 2 < n) ∧ IsDerivation p q r m (n - 1) l

/-- One list of steps is changed into another one by one law, used somewhere in the list: a new
letter multiplied by its neighbour disappears, the product is associative, and steps at different
places exchange their order. -/
inductive Law : List (ℕ × Bool) → List (ℕ × Bool) → Prop
  | unit_left (u : ℕ) : Law [(u, false), (u, true)] []
  | unit_right (u : ℕ) : Law [(u + 1, false), (u, true)] []
  | assoc (u : ℕ) : Law [(u + 1, true), (u, true)] [(u, true), (u, true)]
  | exchange (u k : ℕ) (b c : Bool) :
    Law [(u + (if c then 2 else 0) + k, b), (u, c)] [(u, c), (u + 1 + k, b)]
  | context (a b : List (ℕ × Bool)) {l l' : List (ℕ × Bool)} (h : Law l l') :
    Law (a ++ l ++ b) (a ++ l' ++ b)

variable {p q r : Prop} {m n : ℕ} {l l' : List (ℕ × Bool)}

theorem carry_append (l l' : List (ℕ × Bool)) (x : ℕ) :
    carry (l ++ l') x = carry l' (carry l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons s l ih => exact ih _

/-- The laws do not change the map of letters. -/
theorem Law.carry_eq (h : Law l l') : carry l = carry l' := by
  induction h with
  | unit_left u => funext x; simp only [carry, act]; split_ifs <;> grind
  | unit_right u => funext x; simp only [carry, act]; split_ifs <;> grind
  | assoc u => funext x; simp only [carry, act]; split_ifs <;> grind
  | exchange u k b c =>
    funext x
    cases b <;> cases c <;> simp only [carry, act] <;> split_ifs <;> grind
  | context a b _ ih => funext x; simp only [carry_append, ih]

/-- Steps one after the other. -/
theorem isDerivation_append {l l' : List (ℕ × Bool)} :
    IsDerivation p q r m n (l ++ l') ↔
      ∃ k, IsDerivation p q r k n l ∧ IsDerivation p q r m k l' := by
  induction l generalizing n with
  | nil => simp [IsDerivation]
  | cons s l ih =>
    obtain ⟨u, _ | _⟩ := s <;> simp only [List.cons_append, IsDerivation, ih] <;> grind

/-- The laws lead from derivations to derivations. -/
theorem Law.isDerivation (h : Law l l') (hr : r → q) (hl : IsDerivation p q r m n l) :
    IsDerivation p q r m n l' := by
  induction h generalizing m n with
  | unit_left u => simp only [IsDerivation] at hl ⊢; omega
  | unit_right u => simp only [IsDerivation] at hl ⊢; omega
  | assoc u => simp only [IsDerivation] at hl ⊢; grind
  | exchange u k b c => cases b <;> cases c <;> simp [IsDerivation] at hl ⊢ <;> grind
  | context a b _ ih =>
    simp only [isDerivation_append] at hl ⊢
    obtain ⟨i, ⟨j, h₁, h₂⟩, h₃⟩ := hl
    exact ⟨i, ⟨j, h₁, ih h₂⟩, h₃⟩

/-! ### Normal forms -/

/-- The steps which make one letter out of `k` letters behind the first `u` letters. -/
def block (u : ℕ) : ℕ → List (ℕ × Bool)
  | 0 => [(u, false)]
  | k + 1 => .replicate k (u, true)

/-- The steps which, behind the first `u` letters, make one letter out of `k` letters for every
member `k` of a list. -/
def blocks : ℕ → List ℕ → List (ℕ × Bool)
  | _, [] => []
  | u, k :: K => block u k ++ blocks (u + 1) K

/-- The number of the block with the letter `x`, for blocks of given lengths. -/
def place : List ℕ → ℕ → ℕ
  | [], _ => 0
  | k :: K, x => if x < k then 0 else place K (x - k) + 1

theorem carry_replicate (u k x : ℕ) :
    carry (.replicate k (u, true)) x = if x ≤ u then x else if x ≤ u + k then u else x - k := by
  induction k generalizing x with
  | zero => simp only [List.replicate_zero, carry]; split_ifs <;> omega
  | succ k ih => simp only [List.replicate_succ, carry, act, ih]; split_ifs <;> grind

theorem carry_block (u k x : ℕ) : carry (block u k) x =
    if x < u then x else if x < u + k then u else x + 1 - k := by
  cases k with
  | zero => simp only [block, carry, act]; split_ifs <;> grind
  | succ k => simp only [block, carry_replicate]; split_ifs <;> grind

/-- The map made by the steps of a normal form. -/
theorem carry_blocks (u : ℕ) (K : List ℕ) (x : ℕ) : carry (blocks u K) x =
    if x < u then x else if x < u + K.sum then u + place K (x - u) else x + K.length - K.sum := by
  induction K generalizing u x with
  | nil => by_cases h : x < u <;> simp [blocks, carry, h]
  | cons k K ih =>
    simp only [blocks, carry_append, carry_block, ih, List.sum_cons, List.length_cons, place]
    split_ifs <;> grind

/-- The lengths of the blocks can be read off. -/
theorem eq_of_place_eq {K K' : List ℕ} (hl : K.length = K'.length) (hs : K.sum = K'.sum)
    (h : ∀ x < K.sum, place K x = place K' x) : K = K' := by
  induction K generalizing K' with
  | nil => exact (List.length_eq_zero_iff.1 hl.symm).symm
  | cons k K ih =>
    obtain _ | ⟨k', K'⟩ := K'
    · simp at hl
    simp only [List.sum_cons, List.length_cons] at hs hl h
    have hk : k = k' := by
      rcases lt_trichotomy k k' with hk | hk | hk
      · have := h k (by omega)
        simp [place, hk] at this
      · exact hk
      · have := h k' (by omega)
        simp [place, hk] at this
    subst hk
    refine congrArg (k :: ·) (ih (by omega) (by omega) fun x hx => ?_)
    have := h (x + k) (by omega)
    rw [place, place, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel] at this
    omega

/-! ### Steps are changed into normal forms -/

open Relation (ReflTransGen)

/-- A change of a part of a list. -/
theorem reduces_context (a b : List (ℕ × Bool)) (h : ReflTransGen Law l l') :
    ReflTransGen Law (a ++ l ++ b) (a ++ l' ++ b) :=
  h.lift (fun x => a ++ x ++ b) fun _ _ => .context a b

/-- A last step is made before the steps on its right. -/
theorem reduces_exchange (u : ℕ) (c : Bool) (hl : ∀ s ∈ l, u < s.1) :
    ReflTransGen Law (l.map (fun s => (s.1 - 1 + if c then 2 else 0, s.2)) ++ [(u, c)])
      ((u, c) :: l) := by
  induction l with
  | nil => exact .refl
  | cons s l ih =>
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (hl s (by simp))
    have h := reduces_context [(s.1 - 1 + if c then 2 else 0, s.2)] []
      (ih fun t ht => hl t (by simp [ht]))
    simp only [List.append_nil] at h
    refine .trans (by simpa using h) (.single ?_)
    have := Law.context [] l (.exchange u k s.2 c)
    have h₁ : u + (if c then 2 else 0) + k = s.1 - 1 + if c then 2 else 0 := by omega
    have h₂ : u + 1 + k = s.1 := by omega
    rw [h₁, h₂] at this
    simpa using this

theorem block_succ (u k : ℕ) : block (u + 1) k = (block u k).map fun s => (s.1 + 1, s.2) := by
  cases k <;> simp [block]

theorem blocks_succ (u : ℕ) (K : List ℕ) :
    blocks (u + 1) K = (blocks u K).map fun s => (s.1 + 1, s.2) := by
  induction K generalizing u with
  | nil => rfl
  | cons k K ih => simp only [blocks, List.map_append, block_succ, ih]

theorem le_of_mem_blocks {u : ℕ} {K : List ℕ} {s : ℕ × Bool} (h : s ∈ blocks u K) : u ≤ s.1 := by
  induction K generalizing u with
  | nil => simp [blocks] at h
  | cons k K ih =>
    rcases List.mem_append.1 h with h | h
    · cases k <;> simp [block] at h <;> grind
    · exact (Nat.le_succ u).trans (ih h)

theorem blocks_append (u : ℕ) (K K' : List ℕ) :
    blocks u (K ++ K') = blocks u K ++ blocks (u + K.length) K' := by
  induction K generalizing u with
  | nil => rfl
  | cons k K ih =>
    simp only [List.cons_append, blocks, ih, List.append_assoc, List.length_cons]
    rw [Nat.add_right_comm, Nat.add_assoc]

/-- Products are multiplied with a letter on the left one after the other. -/
theorem reduces_assoc (u k : ℕ) : ReflTransGen Law (.replicate k (u + 1, true) ++ [(u, true)])
    (.replicate (k + 1) (u, true)) := by
  induction k with
  | zero => exact .refl
  | succ k ih =>
    have h := reduces_context [(u + 1, true)] [] ih
    simp only [List.append_nil] at h
    exact .trans (by simpa [List.replicate_succ] using h)
      (.single (by simpa [List.replicate_succ] using
        Law.context [] (.replicate k (u, true)) (.assoc u)))

/-- The product of two letters made from blocks is made from one block. -/
theorem reduces_block (u k j : ℕ) :
    ReflTransGen Law (block u k ++ block (u + 1) j ++ [(u, true)]) (block u (k + j)) := by
  obtain _ | j := j
  · exact .single (by simpa [block] using Law.context (block u k) [] (.unit_right u))
  have h := reduces_context (block u k) [] (reduces_assoc u j)
  simp only [List.append_nil] at h
  refine .trans (by simpa [block] using h) ?_
  obtain _ | k := k
  · have := Law.context [] (.replicate j (u, true)) (.unit_left u)
    exact .single (by simpa [block, List.replicate_succ] using this)
  · rw [show k + 1 + (j + 1) = k + (j + 1) + 1 by omega]
    simp [block, ReflTransGen.refl]

/-- The normal form of a derivation: every list of steps is changed by the laws into steps that make
the letters of the last word one after the other. -/
theorem exists_blocks (hl : IsDerivation p q r m n l) :
    ∃ K : List ℕ, K.length = m ∧ K.sum = n ∧ ReflTransGen Law l (blocks 0 K) := by
  induction l using List.reverseRecOn generalizing m with
  | nil =>
    have h (u : ℕ) : blocks u (.replicate m 1) = [] := by
      clear hl
      induction m generalizing u with
      | zero => rfl
      | succ m ih => simp [List.replicate_succ, blocks, block, ih]
    exact ⟨.replicate m 1, by simp, by simpa [IsDerivation] using hl.symm, h 0 ▸ .refl⟩
  | append_singleton l s ih =>
    obtain ⟨i, h₁, h₂⟩ := isDerivation_append.1 hl
    obtain ⟨K, rfl, hK, h⟩ := ih h₁
    have h := reduces_context [] [s] h
    simp only [List.nil_append] at h
    obtain ⟨u, _ | _⟩ := s
    · obtain ⟨hu, -, -, rfl⟩ := h₂
      obtain ⟨A, B, rfl, rfl⟩ : ∃ A B, K = A ++ B ∧ A.length = u :=
        ⟨K.take u, K.drop u, (List.take_append_drop u K).symm, by simp [hu]⟩
      refine ⟨A ++ 0 :: B, by simp; omega, by simpa using hK, h.trans ?_⟩
      have h' := reduces_exchange (l := blocks (A.length + 1) B) A.length false
        fun s hs => le_of_mem_blocks hs
      simpa [blocks_append, blocks_succ, blocks, block, Function.comp_def] using
        reduces_context (blocks 0 A) [] h'
    · obtain ⟨hu, -, rfl⟩ := h₂
      obtain ⟨A, B, rfl, rfl⟩ : ∃ A B, K = A ++ B ∧ A.length = u :=
        ⟨K.take u, K.drop u, (List.take_append_drop u K).symm, by simp; omega⟩
      obtain _ | ⟨k, _ | ⟨j, B⟩⟩ := B
      · simp only [List.append_nil] at hu; omega
      · simp at hu
      refine ⟨A ++ (k + j) :: B, by simp, by simpa [Nat.add_assoc] using hK, h.trans ?_⟩
      have h' := reduces_exchange (l := blocks (A.length + 1) B) A.length true
        fun s hs => le_of_mem_blocks hs
      have h₁ := reduces_context (blocks 0 A ++ block A.length k ++ block (A.length + 1) j) [] h'
      have h₂ := reduces_context (blocks 0 A) (blocks (A.length + 1) B) (reduces_block A.length k j)
      refine .trans (b := blocks 0 A ++ block A.length k ++ block (A.length + 1) j ++
        (A.length, true) :: blocks (A.length + 1) B) ?_ ?_
      · simpa [blocks_append, blocks_succ, blocks, Function.comp_def] using h₁
      · simpa [blocks_append, blocks] using h₂

/-- **The laws are all the relations.**  Two derivations that make the same map of letters are
changed by the laws into the same steps. -/
theorem join_of_carry_eq (hl : IsDerivation p q r m n l) (hl' : IsDerivation p q r m n l')
    (h : ∀ x < n, carry l x = carry l' x) : Relation.Join (ReflTransGen Law) l l' := by
  obtain ⟨K, hK, rfl, h₁⟩ := exists_blocks hl
  obtain ⟨K', hK', hs, h₁'⟩ := exists_blocks hl'
  have key {l l' : List (ℕ × Bool)} (h : ReflTransGen Law l l') : carry l = carry l' := by
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans h.carry_eq
  refine ⟨_, h₁, eq_of_place_eq (hK.trans hK'.symm) hs.symm (fun x hx => ?_) ▸ h₁'⟩
  have := h x hx
  rw [key h₁, key h₁', carry_blocks, carry_blocks] at this
  simpa [hx, hs] using this

/-- Derivations that make the same map have the same class. -/
theorem mk_eq_of_carry_eq (hr : r → q) (l l' : {l // IsDerivation p q r m n l})
    (h : ∀ x < n, carry l.1 x = carry l'.1 x) :
    Quot.mk (fun l l' : {l // IsDerivation p q r m n l} => Law l.1 l'.1) l = Quot.mk _ l' := by
  have key {a b : List (ℕ × Bool)} (h : ReflTransGen Law a b) (ha : IsDerivation p q r m n a) :
      ∃ hb : IsDerivation p q r m n b, Quot.mk
        (fun l l' : {l // IsDerivation p q r m n l} => Law l.1 l'.1) ⟨a, ha⟩ = .mk _ ⟨b, hb⟩ := by
    induction h with
    | refl => exact ⟨ha, rfl⟩
    | tail _ h ih =>
      obtain ⟨hb, e⟩ := ih
      exact ⟨h.isDerivation hr hb, e.trans (Quot.sound h)⟩
  obtain ⟨c, h₁, h₂⟩ := join_of_carry_eq l.2 l'.2 h
  obtain ⟨_, e₁⟩ := key h₁ l.2
  obtain ⟨_, e₂⟩ := key h₂ l'.2
  exact e₁.trans e₂.symm

/-! ### Every monotone map is made by steps -/

theorem isDerivation_replicate {u a : ℕ} (ha : u + 1 ≤ a) (hr : r → 2 ≤ a) (j : ℕ) :
    IsDerivation p q r a (a + j) (.replicate j (u, true)) := by
  induction j with
  | zero => rfl
  | succ j ih => exact ⟨by omega, fun h => by have := hr h; omega, ih⟩

theorem sum_pos_of_getLast? {K : List ℕ} (hK : K ≠ []) (h : K.getLast? ≠ some 0) : 0 < K.sum := by
  induction K with
  | nil => exact absurd rfl hK
  | cons k K ih =>
    obtain rfl | hK' := eq_or_ne K []
    · simpa [Nat.pos_iff_ne_zero] using h
    · have := ih hK' (by rwa [List.getLast?_cons_of_ne_nil hK'] at h)
      rw [List.sum_cons]
      omega

/-- The steps of a normal form are a derivation when the first and the last block are not empty. -/
theorem isDerivation_blocks {u : ℕ} {K : List ℕ} (hp : p → u = 0 → K.head? ≠ some 0)
    (hq : q → K.getLast? ≠ some 0) (hr : r → q ∧ 2 ≤ u + K.length) :
    IsDerivation p q r (u + K.length) (u + K.sum) (blocks u K) := by
  induction K generalizing u with
  | nil => rfl
  | cons k K ih =>
    have hq' (h : q) : K.getLast? ≠ some 0 := by
      obtain rfl | hK := eq_or_ne K []
      · simp
      · exact List.getLast?_cons_of_ne_nil hK ▸ hq h
    refine isDerivation_append.2 ⟨u + 1 + K.sum, ?_, ?_⟩
    · rw [List.sum_cons]
      obtain _ | k := k
      · refine ⟨by omega, fun h => Nat.pos_of_ne_zero fun hu => hp h hu rfl, fun h => ?_, by
          show _ = _; omega⟩
        have := sum_pos_of_getLast? (K := K) (fun hK => hq h (by simp [hK])) (hq' h)
        omega
      · have := isDerivation_replicate (p := p) (q := q) (r := r) (u := u) (a := u + 1 + K.sum)
          (by omega) (fun h => ?_) k
        · rwa [show u + 1 + K.sum + k = u + (k + 1 + K.sum) by omega] at this
        · have h₂ := (hr h).2
          obtain rfl | hK := eq_or_ne K []
          · simpa using h₂
          · have := sum_pos_of_getLast? hK (hq' (hr h).1)
            omega
    · rw [List.length_cons, show u + (K.length + 1) = u + 1 + K.length by omega]
      exact ih (fun _ h => absurd h (by omega)) hq' fun h =>
        ⟨(hr h).1, by have := (hr h).2; rw [List.length_cons] at this; omega⟩

/-- The lengths of the blocks on which a monotone map is constant. -/
theorem exists_place_eq {f : ℕ → ℕ} (hf : ∀ x y, x ≤ y → y < n → f x ≤ f y)
    (hm : ∀ x < n, f x < m) :
    ∃ K : List ℕ, K.length = m ∧ K.sum = n ∧ ∀ x < n, place K x = f x := by
  induction m generalizing n f with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun h => absurd (hm 0 h) (by omega)
    exact ⟨[], rfl, rfl, fun x hx => absurd hx (by omega)⟩
  | succ m ih =>
    classical
    have hex : ∃ k, k = n ∨ f k ≠ 0 := ⟨n, .inl rfl⟩
    obtain ⟨k, hk, hlt⟩ : ∃ k, (k = n ∨ f k ≠ 0) ∧ ∀ x < k, ¬ (x = n ∨ f x ≠ 0) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun _ => Nat.find_min hex⟩
    have hkn : k ≤ n := by
      by_contra h
      exact hlt n (by omega) (.inl rfl)
    have hpos (x : ℕ) (hx : x < n - k) : f (x + k) ≠ 0 := fun h => by
      rcases hk with hk | hk
      · omega
      · exact hk (Nat.le_zero.1 (h ▸ hf k (x + k) (by omega) (by omega)))
    obtain ⟨K, h₁, h₂, h₃⟩ := ih (n := n - k) (f := fun x => f (x + k) - 1)
      (fun x y hxy hy => Nat.sub_le_sub_right (hf _ _ (by omega) (by omega)) 1)
      fun x hx => by have := hm (x + k) (by omega); have := hpos x hx; omega
    refine ⟨k :: K, by simp [h₁], by simp [h₂]; omega, fun x hx => ?_⟩
    rw [place]
    split_ifs with h
    · have := hlt x h
      omega
    · have h₄ := hpos (x - k) (by omega)
      have h₅ := h₃ (x - k) (by omega)
      simp only [Nat.sub_add_cancel (Nat.le_of_not_lt h)] at h₄ h₅
      omega

/-- A letter of the first blocks. -/
theorem place_append {K : List ℕ} (K' : List ℕ) {x : ℕ} (hx : x < K.sum) :
    place (K ++ K') x < K.length := by
  induction K generalizing x with
  | nil => simp at hx
  | cons k K ih =>
    rw [List.sum_cons] at hx
    simp only [List.cons_append, place, List.length_cons]
    split_ifs with h
    · omega
    · have := ih (x := x - k) (by omega)
      omega

/-- **Every monotone map of letters is made by steps**: when the first and the last letter are
marked, they are reached. -/
theorem exists_derivation {f : ℕ → ℕ} (hf : ∀ x y, x ≤ y → y < n → f x ≤ f y)
    (hm : ∀ x < n, f x < m) (hp : p → 0 < m → ∃ x < n, f x = 0)
    (hq : q → 0 < m → ∃ x < n, f x + 1 = m) (hr : r → q ∧ 2 ≤ m) :
    ∃ l, IsDerivation p q r m n l ∧ ∀ x < n, carry l x = f x := by
  obtain ⟨K, rfl, rfl, h⟩ := exists_place_eq hf hm
  refine ⟨blocks 0 K, ?_, fun x hx => by rw [carry_blocks]; simp [hx, h]⟩
  have := isDerivation_blocks (p := p) (q := q) (r := r) (u := 0) (K := K) (fun h₁ _ h₂ => ?_)
    (fun h₁ h₂ => ?_) (by simpa using hr)
  · simpa using this
  · obtain ⟨K', rfl⟩ := List.head?_eq_some_iff.1 h₂
    obtain ⟨x, hx, h₃⟩ := hp h₁ (by simp)
    rw [← h x hx] at h₃
    simp [place] at h₃
  · obtain ⟨K', rfl⟩ := List.getLast?_eq_some_iff.1 h₂
    obtain ⟨x, hx, h₃⟩ := hq h₁ (by simp)
    have := place_append [0] (K := K') (x := x) (by simpa using hx)
    rw [h x hx] at this
    simp at h₃
    omega

/-! ### The maps made by steps are monotone -/

theorem IsDerivation.carry_mono (hl : IsDerivation p q r m n l) {x y : ℕ} (h : x ≤ y) :
    carry l x ≤ carry l y := by
  induction l generalizing x y n with
  | nil => exact h
  | cons s l ih =>
    obtain ⟨u, _ | _⟩ := s
    · exact ih hl.2.2.2 (by simp only [act]; split_ifs <;> omega)
    · exact ih hl.2.2 (by simp only [act]; split_ifs <;> omega)

theorem IsDerivation.carry_lt (hl : IsDerivation p q r m n l) {x : ℕ} (h : x < n) :
    carry l x < m := by
  induction l generalizing x n with
  | nil => exact hl ▸ h
  | cons s l ih =>
    obtain ⟨u, _ | _⟩ := s
    · exact ih hl.2.2.2 (by simp only [act]; split_ifs <;> omega)
    · obtain ⟨h₁, -, h₂⟩ := hl
      exact ih h₂ (by simp only [act]; split_ifs <;> omega)

/-- A marked first letter stays the first one. -/
theorem IsDerivation.carry_zero (hl : IsDerivation p q r m n l) (hp : p) : carry l 0 = 0 := by
  induction l generalizing n with
  | nil => rfl
  | cons s l ih =>
    obtain ⟨u, _ | _⟩ := s
    · exact (congrArg (carry l) (by simp [act, hl.2.1 hp])).trans (ih hl.2.2.2)
    · exact (congrArg (carry l) (by simp [act])).trans (ih hl.2.2)

/-- A marked last letter stays the last one. -/
theorem IsDerivation.carry_last (hl : IsDerivation p q r m n l) (hq : q) {x : ℕ} (hx : x + 1 = n) :
    carry l x + 1 = m := by
  induction l generalizing x n with
  | nil => exact hx.trans hl
  | cons s l ih =>
    obtain ⟨u, _ | _⟩ := s
    · have := hl.2.2.1 hq
      exact ih hl.2.2.2 (by simp only [act]; split_ifs <;> grind)
    · have := hl.1
      exact ih hl.2.2 (by simp only [act]; split_ifs <;> omega)

/-- Two marked letters are not multiplied. -/
theorem IsDerivation.two_le (hl : IsDerivation p q r m n l) (hr : r) (hn : 2 ≤ n) : 2 ≤ m := by
  induction l generalizing n with
  | nil => exact hl ▸ hn
  | cons s l ih =>
    obtain ⟨u, _ | _⟩ := s
    · exact ih hl.2.2.2 (by omega)
    · have := hl.2.1 hr
      exact ih hl.2.2 (by omega)

/-- Marked letters make no steps in an empty word. -/
theorem IsDerivation.eq_zero (hl : IsDerivation p q r m n l) (hn : n = 0) (h : p ∨ q) :
    m = 0 := by
  subst hn
  obtain _ | ⟨⟨u, _ | _⟩, l⟩ := l
  · exact hl.symm
  · obtain ⟨h₁, h₂, h₃, -⟩ := hl
    rcases h with h | h
    · have := h₂ h; omega
    · have := h₃ h; omega
  · have := hl.1
    omega

end HigherFusion.WordDerivation
