import Canon.Lemmas.Garside.Cycling
import Canon.Lemmas.Garside.LeftCanonicalForm

/-!
# The fellow traveller property of the left-canonical form

Let `S`, `Δ`, `ℓ` satisfy the hypotheses `Garside.Summit.Hyp S Δ ℓ`. The left-canonical form
`W = Δ ^ u * (A₁ * ⋯ * Aₖ)` is written as the word `normalWord Δ u [A₁, …, Aₖ]`: the letter `Δ`
or `Δ⁻¹` repeated `|u|` times, followed by the letters `A₁, …, Aₖ`.

* `Hyp.isMeet_prod_take_of_isGreedy`, `Hyp.isMeet_zpow_of_isLeftCanonicalForm`: the product of
  the first `j` factors of the left-canonical form is the greatest lower bound of `W` and
  `Δ ^ (u + j)` for the prefix relation.
* `Hyp.prod_take_normalWord_of_le`, `Hyp.isMeet_prod_take_normalWord`: the prefix of length `t`
  of the word of `W` represents `Δ ^ (-t)` for `t ≤ N` and the greatest lower bound of `W` and
  `Δ ^ (t - 2 * N)` for `t ≥ N`, where `N` is the number of letters `Δ⁻¹`.
* `Hyp.inv_mul_mem_simples_of_isMeet`: greatest lower bounds move by a simple element when
  both arguments move by a simple element.
* `Hyp.withinDist_take_of_mul_letter`, `Hyp.withinDist_mul_take_of_letter_mul`: **the two-sided
  fellow traveller property.** If `W * a = W'` or `a * W = W'` for a letter `a` (a simple
  element or the inverse of a simple element), then the prefixes of length `t` of the words
  of `W` and `W'` (the first multiplied on the left by `a` in the second case) differ by a
  product of at most three letters.
* `isChain_normalWord`: the words of left-canonical forms satisfy a condition on
  their letters and on their pairs of neighbouring letters.
-/

namespace Garside

namespace Summit

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- An element that is a prefix of another one is their greatest lower bound. -/
theorem isMeet_of_le_left {a b : G} (hba : Le S b a) : IsMeet S a b b :=
  ⟨hba, Le.refl b, fun _ _ ht => ht⟩

namespace Hyp

/-! ### Prefixes of the left-canonical form as greatest lower bounds -/

/-- If `c` is the head of a positive element `m` that is a prefix of `Δ ^ (j + 1)`, then
`c⁻¹ * m` is a prefix of `Δ ^ j`. -/
theorem inv_mul_le_pow_of_isHead (h : Hyp S Δ ℓ) {m c : G} {j : ℕ}
    (hm : m ∈ Submonoid.closure S) (hpre : Le S m (Δ ^ (j + 1)))
    (hc : IsHead (Submonoid.closure S) Δ m c) : Le S (c⁻¹ * m) (Δ ^ j) := by
  have hg := h.isGarside
  obtain ⟨L₀, hlen, hL₀, hprod⟩ := hg.exists_simples_of_prefix_pow hm hpre
  cases L₀ with
  | nil => simp at hlen
  | cons s L₁ =>
    have hs : IsSimple (Submonoid.closure S) Δ s := hL₀ s List.mem_cons_self
    have hL₁ : ∀ A ∈ L₁, IsSimple (Submonoid.closure S) Δ A := fun A hA =>
      hL₀ A (List.mem_cons_of_mem _ hA)
    rw [List.prod_cons] at hprod
    have hsm : Prefix (Submonoid.closure S) s m := by
      rw [← hprod]
      exact prefix_mul_right s (list_prod_mem_of_isSimple hL₁)
    have hsc : Prefix (Submonoid.closure S) s c := hc.2.2 s hs hsm
    have hdpre : Prefix (Submonoid.closure S) (s⁻¹ * c) L₁.prod := by
      have e : (s⁻¹ * c)⁻¹ * L₁.prod = c⁻¹ * m := by
        rw [← hprod]
        group
      rw [Prefix, e]
      exact hc.2.1
    obtain ⟨L', hlen', hL', hprod'⟩ := hg.exists_simples_of_prefix_prod hL₁ hsc hdpre
    have key := hg.prod_simples_prefix_pow hL'
    have e : L'.prod = c⁻¹ * m := by
      rw [hprod', ← hprod]
      group
    have hlen'' : L'.length = j := by
      rw [List.length_cons] at hlen
      omega
    rw [e, hlen''] at key
    exact key

/-- If `A` is the head of `A * y` and `q` is the greatest lower bound of `y` and `Δ ^ j`, then
`A * q` is the greatest lower bound of `A * y` and `Δ ^ (j + 1)`. -/
theorem isMeet_pow_succ_of_isHead (h : Hyp S Δ ℓ) {A y q : G} {j : ℕ}
    (hy : y ∈ Submonoid.closure S) (hA : IsHead (Submonoid.closure S) Δ (A * y) A)
    (hq : IsMeet S y (Δ ^ j) q) : IsMeet S (A * y) (Δ ^ (j + 1)) (A * q) := by
  have hAq := hq.mul_left A
  have hΔ : Le S Δ (Δ ^ (j + 1)) := by
    rw [Le, pow_succ', inv_mul_cancel_left]
    exact Submonoid.pow_mem _ h.delta_mem j
  refine ⟨hAq.1, ?_, fun t ht₁ ht₂ => ?_⟩
  · have h₁ : Le S (A * Δ ^ j) (Δ * Δ ^ j) := by
      have := h.le_mul_zpow hA.1.2 (j : ℤ)
      rwa [zpow_natCast] at this
    rw [pow_succ']
    exact Le.trans hAq.2.1 h₁
  · obtain ⟨m, hm⟩ := h.exists_isMeet (A * y) (Δ ^ (j + 1))
    have hmP : m ∈ Submonoid.closure S :=
      hm.mem (Submonoid.mul_mem _ hA.1.1 hy) (Submonoid.pow_mem _ h.delta_mem _)
    have hAm : Le S A m := hm.2.2 A (le_mul_of_mem A hy) (Le.trans hA.1.2 hΔ)
    have hhead : IsHead (Submonoid.closure S) Δ m A :=
      ⟨hA.1, hAm, fun s hs hsm => hA.2.2 s hs (Le.trans hsm hm.1)⟩
    have h₁ : Le S (A⁻¹ * m) (Δ ^ j) := h.inv_mul_le_pow_of_isHead hmP hm.2.1 hhead
    have h₂ : Le S (A⁻¹ * m) y := by simpa using hm.1.mul_left A⁻¹
    have h₃ : Le S (A⁻¹ * m) q := hq.2.2 _ h₂ h₁
    have h₄ : Le S m (A * q) := by simpa using h₃.mul_left A
    exact Le.trans (hm.2.2 t ht₁ ht₂) h₄

/-- The product of the first `j` factors of a greedy list is the greatest lower bound of the
product of the list and `Δ ^ j`. -/
theorem isMeet_prod_take_of_isGreedy (h : Hyp S Δ ℓ) {l : List G}
    (hl : IsGreedy (Submonoid.closure S) Δ l) (j : ℕ) :
    IsMeet S l.prod (Δ ^ j) (l.take j).prod := by
  induction j generalizing l with
  | zero =>
    rw [List.take_zero, List.prod_nil, pow_zero]
    exact ⟨(one_le_iff _).2 (list_prod_mem_of_isSimple hl.isSimple), Le.refl 1,
      fun _ _ ht => ht⟩
  | succ j ih =>
    cases l with
    | nil =>
      rw [List.take_nil, List.prod_nil]
      exact ⟨Le.refl 1, (one_le_iff _).2 (Submonoid.pow_mem _ h.delta_mem _), fun _ ht _ => ht⟩
    | cons A l =>
      rw [List.take_succ_cons, List.prod_cons, List.prod_cons]
      refine h.isMeet_pow_succ_of_isHead (list_prod_mem_of_isSimple hl.tail.isSimple) ?_
        (ih hl.tail)
      have := h.isGarside.isHead_prod_of_isGreedy hl
      rwa [List.prod_cons] at this

/-- **The prefixes of the left-canonical form are greatest lower bounds.** If
`W = Δ ^ u * l.prod` is in left-canonical form, then `Δ ^ u` times the product of the first `j`
factors is the greatest lower bound of `W` and `Δ ^ (u + j)`. -/
theorem isMeet_zpow_of_isLeftCanonicalForm (h : Hyp S Δ ℓ) {W : G} {u : ℤ} {l : List G}
    (hW : IsLeftCanonicalForm S Δ W u l) (j : ℕ) :
    IsMeet S W (Δ ^ (u + j)) (Δ ^ u * (l.take j).prod) := by
  obtain ⟨hl, -, rfl⟩ := h.isLeftCanonicalForm_iff.1 hW
  have := (h.isMeet_prod_take_of_isGreedy hl j).mul_left (Δ ^ u)
  rwa [← zpow_natCast, ← zpow_add] at this

end Hyp

/-! ### The word of a left-canonical form -/

/-- The word of the left-canonical form `Δ ^ u * l.prod`: the letter `Δ` repeated `u` times
when `u` is nonnegative, or the letter `Δ⁻¹` repeated `-u` times when `u` is negative,
followed by the letters of `l`. -/
def normalWord (Δ : G) (u : ℤ) (l : List G) : List G :=
  List.replicate u.toNat Δ ++ List.replicate (-u).toNat Δ⁻¹ ++ l

/-- The word of a left-canonical form with nonnegative exponent. -/
theorem normalWord_natCast (Δ : G) (a : ℕ) (l : List G) :
    normalWord Δ (a : ℤ) l = List.replicate a Δ ++ l := by
  simp [normalWord]

/-- The word of a left-canonical form with nonpositive exponent. -/
theorem normalWord_neg_natCast (Δ : G) (b : ℕ) (l : List G) :
    normalWord Δ (-(b : ℤ)) l = List.replicate b Δ⁻¹ ++ l := by
  simp [normalWord]

/-- The word of a left-canonical form represents the element. -/
theorem prod_normalWord (Δ : G) (u : ℤ) (l : List G) :
    (normalWord Δ u l).prod = Δ ^ u * l.prod := by
  rcases Int.eq_nat_or_neg u with ⟨a, rfl | rfl⟩
  · rw [normalWord_natCast, List.prod_append, List.prod_replicate, zpow_natCast]
  · rw [normalWord_neg_natCast, List.prod_append, List.prod_replicate, zpow_neg, zpow_natCast,
      inv_pow]

namespace Hyp

/-- A prefix of the word of a left-canonical form that consists of letters `Δ⁻¹` only. -/
theorem prod_take_normalWord_of_le (Δ : G) {u : ℤ} (l : List G) {t : ℕ}
    (ht : t ≤ (-u).toNat) : ((normalWord Δ u l).take t).prod = Δ ^ (-(t : ℤ)) := by
  rcases Int.eq_nat_or_neg u with ⟨a, rfl | rfl⟩
  · have ht0 : t = 0 := by
      have : (-(a : ℤ)).toNat = 0 := by simp
      omega
    subst ht0
    simp
  · have hta : t ≤ a := by simpa using ht
    rw [normalWord_neg_natCast, List.take_append_of_le_length (by simpa using hta),
      List.take_replicate, min_eq_left hta, List.prod_replicate, zpow_neg, zpow_natCast,
      inv_pow]

/-- **The prefixes of the word of a left-canonical form.** Past the letters `Δ⁻¹`, whose number
is `N`, the prefix of length `t` of the word of `W` represents the greatest lower bound of `W`
and `Δ ^ (t - 2 * N)`. -/
theorem isMeet_prod_take_normalWord (h : Hyp S Δ ℓ) {W : G} {u : ℤ} {l : List G}
    (hW : IsLeftCanonicalForm S Δ W u l) {t : ℕ} (ht : (-u).toNat ≤ t) :
    IsMeet S W (Δ ^ ((t : ℤ) - 2 * ((-u).toNat : ℤ))) ((normalWord Δ u l).take t).prod := by
  have hWu : Le S (Δ ^ u) W := by
    rw [hW.2.2]
    exact le_mul_of_mem _ (list_prod_mem_of_isSimple
      (h.isLeftCanonicalForm_iff.1 hW).1.isSimple)
  rcases Int.eq_nat_or_neg u with ⟨a, rfl | rfl⟩
  · have hN : (-(a : ℤ)).toNat = 0 := by simp
    rw [hN, normalWord_natCast]
    simp only [Nat.cast_zero, mul_zero, sub_zero]
    rcases le_total t a with hta | hta
    · rw [List.take_append_of_le_length (by simpa using hta), List.take_replicate,
        min_eq_left hta, List.prod_replicate, zpow_natCast]
      refine isMeet_of_le_left (Le.trans ?_ hWu)
      have := h.zpow_le_zpow (a := (t : ℤ)) (b := (a : ℤ)) (by exact_mod_cast hta)
      rwa [zpow_natCast] at this
    · have key := h.isMeet_zpow_of_isLeftCanonicalForm hW (t - a)
      have e : (a : ℤ) + ((t - a : ℕ) : ℤ) = (t : ℤ) := by omega
      rw [e] at key
      rw [List.take_append, List.take_of_length_le (by simpa using hta), List.prod_append,
        List.prod_replicate, List.length_replicate]
      rwa [zpow_natCast Δ a] at key
  · have hN : (-(-(a : ℤ))).toNat = a := by simp
    rw [hN] at ht ⊢
    have key := h.isMeet_zpow_of_isLeftCanonicalForm hW (t - a)
    have e : -(a : ℤ) + ((t - a : ℕ) : ℤ) = (t : ℤ) - 2 * (a : ℤ) := by omega
    rw [e] at key
    rw [normalWord_neg_natCast, List.take_append, List.take_of_length_le (by simpa using ht),
      List.prod_append, List.prod_replicate, List.length_replicate, inv_pow]
    rwa [zpow_neg, zpow_natCast] at key

/-! ### Greatest lower bounds under multiplication by simple elements -/

/-- **Greatest lower bounds move by a simple element.** If `g ≼ g' ≼ g * Δ` and
`a ≼ a' ≼ a * Δ`, then the greatest lower bound of `g'` and `a'` is the greatest lower bound of
`g` and `a` times a simple element. -/
theorem inv_mul_mem_simples_of_isMeet (h : Hyp S Δ ℓ) {g g' a a' p p' : G}
    (hp : IsMeet S g a p) (hp' : IsMeet S g' a' p') (hg : Le S g g') (hg' : Le S g' (g * Δ))
    (ha : Le S a a') (ha' : Le S a' (a * Δ)) : p⁻¹ * p' ∈ Garside.simples S Δ := by
  have h₁ : Le S p p' := hp'.2.2 p (Le.trans hp.1 hg) (Le.trans hp.2.1 ha)
  have hpΔ := h.isMeet_mul_zpow hp 1
  rw [zpow_one] at hpΔ
  have h₂ : Le S p' (p * Δ) := hpΔ.2.2 p' (Le.trans hp'.1 hg') (Le.trans hp'.2.1 ha')
  refine ⟨h₁, ?_⟩
  have e : (p⁻¹ * p')⁻¹ * Δ = p'⁻¹ * (p * Δ) := by group
  rw [e]
  exact h₂

/-- Multiplication on the right by a positive element does not lower the infimum. -/
theorem inf_le_inf_mul (h : Hyp S Δ ℓ) (g : G) {s : G} (hs : s ∈ Submonoid.closure S) :
    Garside.inf S Δ g ≤ Garside.inf S Δ (g * s) :=
  h.le_inf_iff.2 (Le.trans (h.inf_mem g) (le_mul_of_mem g hs))

/-- Multiplication on the right by a simple element raises the infimum by at most one. -/
theorem inf_mul_le (h : Hyp S Δ ℓ) (g : G) {s : G} (hs : s ∈ Garside.simples S Δ) :
    Garside.inf S Δ (g * s) ≤ Garside.inf S Δ g + 1 := by
  have h₁ : Le S (Δ ^ Garside.inf S Δ (g * s)) (g * Δ) :=
    Le.trans (h.inf_mem (g * s)) (Le.mul_left hs.2 g)
  have h₂ : Le S (Δ ^ (Garside.inf S Δ (g * s) - 1)) g := by
    have := h.le_mul_zpow h₁ (-1)
    rwa [← zpow_add, mul_assoc, zpow_neg_one, mul_inv_cancel, mul_one, ← sub_eq_add_neg]
      at this
  have := h.le_inf_iff.2 h₂
  omega

/-- Multiplication on the left by a positive element does not lower the infimum. -/
theorem inf_le_inf_mul_left (h : Hyp S Δ ℓ) (g : G) {s : G} (hs : s ∈ Submonoid.closure S) :
    Garside.inf S Δ g ≤ Garside.inf S Δ (s * g) := by
  refine h.le_inf_iff.2 ?_
  have h₁ : Le S (s * Δ ^ Garside.inf S Δ g) (s * g) := Le.mul_left (h.inf_mem g) s
  refine Le.trans ?_ h₁
  have := h.zpow_conj_mem (-Garside.inf S Δ g) hs
  have e : Δ ^ (-Garside.inf S Δ g) * s * (Δ ^ (-Garside.inf S Δ g))⁻¹ =
      (Δ ^ Garside.inf S Δ g)⁻¹ * (s * Δ ^ Garside.inf S Δ g) := by
    rw [zpow_neg]
    group
  rw [Le, ← e]
  exact this

/-- Multiplication on the left by a simple element raises the infimum by at most one. -/
theorem inf_mul_left_le (h : Hyp S Δ ℓ) (g : G) {s : G} (hs : s ∈ Garside.simples S Δ) :
    Garside.inf S Δ (s * g) ≤ Garside.inf S Δ g + 1 := by
  set r := Garside.inf S Δ (s * g) with hr
  have h₁ : (Δ ^ r)⁻¹ * (s * g) ∈ Submonoid.closure S := h.inf_mem (s * g)
  have h₂ := h.zpow_conj_mem (1 - r) hs.2
  have h₃ : Le S (Δ ^ (r - 1)) g := by
    have e : (Δ ^ (r - 1))⁻¹ * g =
        Δ ^ (1 - r) * (s⁻¹ * Δ) * (Δ ^ (1 - r))⁻¹ * ((Δ ^ r)⁻¹ * (s * g)) := by
      have e₁ : Δ ^ (1 - r) = (Δ ^ (r - 1))⁻¹ := by rw [← zpow_neg]; congr 1; ring
      have e₂ : (Δ ^ r)⁻¹ = (Δ ^ (r - 1))⁻¹ * Δ⁻¹ := by
        rw [← mul_inv_rev, ← zpow_one_add]
        congr 2
        ring
      rw [e₁, e₂]
      group
    rw [Le, e]
    exact Submonoid.mul_mem _ h₂ h₁
  have := h.le_inf_iff.2 h₃
  omega

end Hyp

/-! ### Distances -/

/-- `a` is a letter: a simple element or the inverse of a simple element. -/
def IsLetter (S : Set G) (Δ : G) (a : G) : Prop :=
  a ∈ Garside.simples S Δ ∨ a⁻¹ ∈ Garside.simples S Δ

/-- The inverse of a letter is a letter. -/
theorem IsLetter.inv {a : G} (ha : IsLetter S Δ a) : IsLetter S Δ a⁻¹ := by
  rcases ha with ha | ha
  · exact Or.inr (by rwa [inv_inv])
  · exact Or.inl ha

/-- `p` and `q` are at distance at most `k`: `p * r = q` for a product `r` of at most `k`
letters. -/
def WithinDist (S : Set G) (Δ : G) (k : ℕ) (p q : G) : Prop :=
  ∃ r : List G, r.length ≤ k ∧ (∀ a ∈ r, IsLetter S Δ a) ∧ p * r.prod = q

/-- Every element is at distance zero from itself. -/
theorem WithinDist.refl (p : G) : WithinDist S Δ 0 p p :=
  ⟨[], le_rfl, fun _ ha => absurd ha List.not_mem_nil, by simp⟩

/-- Two elements that differ by a simple element on the right are at distance at most one. -/
theorem WithinDist.of_mem_simples {p q : G} (hs : p⁻¹ * q ∈ Garside.simples S Δ) :
    WithinDist S Δ 1 p q :=
  ⟨[p⁻¹ * q], by simp, fun a ha => by
    rw [List.mem_singleton] at ha
    rw [ha]
    exact Or.inl hs, by simp⟩

/-- A bound on the distance can be enlarged. -/
theorem WithinDist.mono {j k : ℕ} {p q : G} (hpq : WithinDist S Δ j p q) (hjk : j ≤ k) :
    WithinDist S Δ k p q := by
  obtain ⟨r, hr, hl, hprod⟩ := hpq
  exact ⟨r, hr.trans hjk, hl, hprod⟩

/-- The triangle inequality. -/
theorem WithinDist.trans {j k : ℕ} {p q r : G} (hpq : WithinDist S Δ j p q)
    (hqr : WithinDist S Δ k q r) : WithinDist S Δ (j + k) p r := by
  obtain ⟨r₁, hr₁, hl₁, rfl⟩ := hpq
  obtain ⟨r₂, hr₂, hl₂, rfl⟩ := hqr
  refine ⟨r₁ ++ r₂, ?_, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact hl₁ a ha
    · exact hl₂ a ha
  · rw [List.prod_append, mul_assoc]

/-- The distance is symmetric. -/
theorem WithinDist.symm {k : ℕ} {p q : G} (hpq : WithinDist S Δ k p q) :
    WithinDist S Δ k q p := by
  obtain ⟨r, hr, hl, rfl⟩ := hpq
  refine ⟨(r.map fun a => a⁻¹).reverse, by simpa using hr, ?_, ?_⟩
  · intro a ha
    rw [List.mem_reverse, List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact (hl b hb).inv
  · rw [← List.prod_inv_reverse, mul_inv_cancel_right]

/-- The distance is invariant under multiplication on the left. -/
theorem WithinDist.mul_left {k : ℕ} {p q : G} (hpq : WithinDist S Δ k p q) (g : G) :
    WithinDist S Δ k (g * p) (g * q) := by
  obtain ⟨r, hr, hl, rfl⟩ := hpq
  exact ⟨r, hr, hl, mul_assoc g p r.prod⟩

namespace Hyp

/-- The greatest lower bounds of `g` with `Δ ^ m` and with `Δ ^ (m + k)` are at distance at
most `k`. -/
theorem withinDist_of_isMeet_zpow (h : Hyp S Δ ℓ) {g p p' : G} {m : ℤ} (k : ℕ)
    (hp : IsMeet S g (Δ ^ m) p) (hp' : IsMeet S g (Δ ^ (m + k)) p') :
    WithinDist S Δ k p p' := by
  induction k generalizing p' with
  | zero =>
    rw [Nat.cast_zero, add_zero] at hp'
    rw [h.isMeet_unique hp hp']
    exact WithinDist.refl p'
  | succ k ih =>
    obtain ⟨q, hq⟩ := h.exists_isMeet g (Δ ^ (m + k))
    have e : Δ ^ (m + (k + 1 : ℕ)) = Δ ^ (m + k) * Δ := by
      rw [← zpow_add_one]
      congr 1
      push_cast
      ring
    rw [e] at hp'
    exact (ih hq).trans (WithinDist.of_mem_simples
      (h.inv_mul_mem_simples_of_isMeet hq hp' (Le.refl g) (le_mul_of_mem g h.delta_mem)
        (le_mul_of_mem _ h.delta_mem) (Le.refl _)))

/-- **The fellow traveller property for multiplication on the right by a simple element.** If
`W' = W * s` for a simple element `s`, then the prefixes of length `t` of the words of `W` and
of `W'` are at distance at most three. -/
theorem withinDist_take_of_mul_simple (h : Hyp S Δ ℓ) {W W' : G} {u u' : ℤ} {l l' : List G}
    (hW : IsLeftCanonicalForm S Δ W u l) (hW' : IsLeftCanonicalForm S Δ W' u' l')
    (hs : W⁻¹ * W' ∈ Garside.simples S Δ) (t : ℕ) :
    WithinDist S Δ 3 ((normalWord Δ u l).take t).prod ((normalWord Δ u' l').take t).prod := by
  have hu := h.inf_eq_of_isLeftCanonicalForm hW
  have hu' := h.inf_eq_of_isLeftCanonicalForm hW'
  have hWW' : W * (W⁻¹ * W') = W' := by group
  have h₁ : u ≤ u' := by
    have := h.inf_le_inf_mul W hs.1
    rwa [hWW', hu, hu'] at this
  have h₂ : u' ≤ u + 1 := by
    have := h.inf_mul_le W hs
    rwa [hWW', hu, hu'] at this
  rcases le_or_gt t (-u').toNat with ht | ht
  · rw [prod_take_normalWord_of_le Δ l (t := t) (by omega),
      prod_take_normalWord_of_le Δ l' ht]
    exact (WithinDist.refl _).mono (by norm_num)
  · have hp := h.isMeet_prod_take_normalWord hW (t := t) (by omega)
    have hp' := h.isMeet_prod_take_normalWord hW' (t := t) (by omega)
    obtain ⟨q, hq⟩ := h.exists_isMeet W' (Δ ^ ((t : ℤ) - 2 * ((-u).toNat : ℤ)))
    have hpq := h.inv_mul_mem_simples_of_isMeet hp hq hs.1
      (by
        have e : W'⁻¹ * (W * Δ) = (W⁻¹ * W')⁻¹ * Δ := by group
        rw [Le, e]
        exact hs.2)
      (Le.refl _) (le_mul_of_mem _ h.delta_mem)
    have e : (t : ℤ) - 2 * ((-u').toNat : ℤ) =
        (t : ℤ) - 2 * ((-u).toNat : ℤ) + ((2 * ((-u).toNat - (-u').toNat) : ℕ) : ℤ) := by
      omega
    rw [e] at hp'
    exact ((WithinDist.of_mem_simples hpq).trans (h.withinDist_of_isMeet_zpow _ hq hp')).mono
      (by omega)

/-- **The fellow traveller property for multiplication on the left by a simple element.** If
`W' = s * W` for a simple element `s`, then `s` times the prefix of length `t` of the word of
`W` and the prefix of length `t` of the word of `W'` are at distance at most three. -/
theorem withinDist_mul_take_of_simple_mul (h : Hyp S Δ ℓ) {W W' s : G} {u u' : ℤ}
    {l l' : List G} (hW : IsLeftCanonicalForm S Δ W u l)
    (hW' : IsLeftCanonicalForm S Δ W' u' l') (hs : s ∈ Garside.simples S Δ)
    (hWW' : s * W = W') (t : ℕ) :
    WithinDist S Δ 3 (s * ((normalWord Δ u l).take t).prod)
      ((normalWord Δ u' l').take t).prod := by
  have hu := h.inf_eq_of_isLeftCanonicalForm hW
  have hu' := h.inf_eq_of_isLeftCanonicalForm hW'
  have h₁ : u ≤ u' := by
    have := h.inf_le_inf_mul_left W hs.1
    rwa [hWW', hu, hu'] at this
  have h₂ : u' ≤ u + 1 := by
    have := h.inf_mul_left_le W hs
    rwa [hWW', hu, hu'] at this
  rcases le_or_gt t (-u').toNat with ht | ht
  · rw [prod_take_normalWord_of_le Δ l (t := t) (by omega),
      prod_take_normalWord_of_le Δ l' ht]
    refine (WithinDist.symm (WithinDist.of_mem_simples ?_)).mono (by norm_num)
    have := h.isGarside.isSimple_conj_zpow (-(t : ℤ)) hs
    rwa [mul_assoc] at this
  · have hp := (h.isMeet_prod_take_normalWord hW (t := t) (by omega)).mul_left s
    rw [hWW'] at hp
    have hp' := h.isMeet_prod_take_normalWord hW' (t := t) (by omega)
    obtain ⟨q, hq⟩ := h.exists_isMeet W' (Δ ^ ((t : ℤ) - 2 * ((-u).toNat : ℤ)))
    have hconj := h.isGarside.isSimple_conj_zpow ((t : ℤ) - 2 * ((-u).toNat : ℤ)) hs
    have hqp := h.inv_mul_mem_simples_of_isMeet hq hp (Le.refl W')
      (le_mul_of_mem W' h.delta_mem)
      (by
        rw [Le, ← mul_assoc]
        exact hconj.1)
      (by
        have e : (s * Δ ^ ((t : ℤ) - 2 * ((-u).toNat : ℤ)))⁻¹ *
            (Δ ^ ((t : ℤ) - 2 * ((-u).toNat : ℤ)) * Δ) =
            ((Δ ^ ((t : ℤ) - 2 * ((-u).toNat : ℤ)))⁻¹ * s *
              Δ ^ ((t : ℤ) - 2 * ((-u).toNat : ℤ)))⁻¹ * Δ := by group
        rw [Le, e]
        exact hconj.2)
    have e : (t : ℤ) - 2 * ((-u').toNat : ℤ) =
        (t : ℤ) - 2 * ((-u).toNat : ℤ) + ((2 * ((-u).toNat - (-u').toNat) : ℕ) : ℤ) := by
      omega
    rw [e] at hp'
    exact ((WithinDist.of_mem_simples hqp).symm.trans
      (h.withinDist_of_isMeet_zpow _ hq hp')).mono (by omega)

/-- **The fellow traveller property on the right.** If `W * a = W'` for a letter `a`, then
the prefixes of length `t` of the words of `W` and of `W'` are at distance at most three. -/
theorem withinDist_take_of_mul_letter (h : Hyp S Δ ℓ) {W W' a : G} {u u' : ℤ} {l l' : List G}
    (hW : IsLeftCanonicalForm S Δ W u l) (hW' : IsLeftCanonicalForm S Δ W' u' l')
    (ha : IsLetter S Δ a) (hWW' : W * a = W') (t : ℕ) :
    WithinDist S Δ 3 ((normalWord Δ u l).take t).prod ((normalWord Δ u' l').take t).prod := by
  rcases ha with ha | ha
  · refine h.withinDist_take_of_mul_simple hW hW' ?_ t
    rw [← hWW', inv_mul_cancel_left]
    exact ha
  · refine (h.withinDist_take_of_mul_simple hW' hW ?_ t).symm
    rw [← hWW', mul_inv_rev, inv_mul_cancel_right]
    exact ha

/-- **The fellow traveller property on the left.** If `a * W = W'` for a letter `a`, then
`a` times the prefix of length `t` of the word of `W` and the prefix of length `t` of the word
of `W'` are at distance at most three. -/
theorem withinDist_mul_take_of_letter_mul (h : Hyp S Δ ℓ) {W W' a : G} {u u' : ℤ}
    {l l' : List G} (hW : IsLeftCanonicalForm S Δ W u l)
    (hW' : IsLeftCanonicalForm S Δ W' u' l') (ha : IsLetter S Δ a) (hWW' : a * W = W')
    (t : ℕ) :
    WithinDist S Δ 3 (a * ((normalWord Δ u l).take t).prod)
      ((normalWord Δ u' l').take t).prod := by
  rcases ha with ha | ha
  · exact h.withinDist_mul_take_of_simple_mul hW hW' ha hWW' t
  · have key := (h.withinDist_mul_take_of_simple_mul hW' hW ha
      (by rw [← hWW', inv_mul_cancel_left]) t).mul_left a
    rw [mul_inv_cancel_left] at key
    exact key.symm

end Hyp

/-! ### The words of left-canonical forms as a local language -/

/-- `a` is a letter of the word of a left-canonical form: `Δ`, `Δ⁻¹`, or a simple element
other than `1` and `Δ`. -/
def IsNormalLetter (S : Set G) (Δ : G) (a : G) : Prop :=
  a = Δ ∨ a = Δ⁻¹ ∨ (a ∈ Garside.simples S Δ ∧ a ≠ 1 ∧ a ≠ Δ)

/-- `a` and `b` are neighbouring letters of the word of a left-canonical form: both are `Δ`,
or both are `Δ⁻¹`, or `a` is `Δ` or `Δ⁻¹` and `b` is a simple element other than `1` and `Δ`, or
both are simple elements other than `1` and `Δ` and the pair is left-weighted. -/
def IsNormalPair (S : Set G) (Δ : G) (a b : G) : Prop :=
  (a = Δ ∧ b = Δ) ∨ (a = Δ⁻¹ ∧ b = Δ⁻¹) ∨
    ((a = Δ ∨ a = Δ⁻¹) ∧ b ∈ Garside.simples S Δ ∧ b ≠ 1 ∧ b ≠ Δ) ∨
    ((a ∈ Garside.simples S Δ ∧ a ≠ 1 ∧ a ≠ Δ) ∧ (b ∈ Garside.simples S Δ ∧ b ≠ 1 ∧ b ≠ Δ) ∧
      IsLeftWeighted S Δ a b)

/-- Every letter of the word of a left-canonical form is a letter. -/
theorem IsNormalLetter.isLetter (h : Hyp S Δ ℓ) {a : G} (ha : IsNormalLetter S Δ a) :
    IsLetter S Δ a := by
  have hΔ : Δ ∈ Garside.simples S Δ := ⟨h.delta_mem, by simp⟩
  rcases ha with rfl | rfl | ha
  · exact Or.inl hΔ
  · exact Or.inr (by rwa [inv_inv])
  · exact Or.inl ha.1

/-- Adding the letter `Δ` in front of the word of a left-canonical form with nonnegative
exponent. -/
theorem cons_normalWord_natCast (Δ : G) (a : ℕ) (l : List G) :
    Δ :: normalWord Δ (a : ℤ) l = normalWord Δ ((a + 1 : ℕ) : ℤ) l := by
  rw [normalWord_natCast, normalWord_natCast, List.replicate_succ, List.cons_append]

/-- Adding the letter `Δ⁻¹` in front of the word of a left-canonical form with nonpositive
exponent. -/
theorem cons_normalWord_neg_natCast (Δ : G) (a : ℕ) (l : List G) :
    Δ⁻¹ :: normalWord Δ (-(a : ℤ)) l = normalWord Δ (-((a + 1 : ℕ) : ℤ)) l := by
  rw [normalWord_neg_natCast, normalWord_neg_natCast, List.replicate_succ, List.cons_append]

/-- The word of a left-canonical form with exponent zero is its list of factors. -/
theorem normalWord_zero (Δ : G) (l : List G) : normalWord Δ 0 l = l := by
  simp [normalWord]

/-- The word of a left-canonical form is its list of factors, or begins with `Δ`, or begins
with `Δ⁻¹`. -/
theorem normalWord_cases (Δ : G) (u : ℤ) (l : List G) :
    (u = 0 ∧ normalWord Δ u l = l) ∨
      (∃ a : ℕ, u = ((a + 1 : ℕ) : ℤ) ∧ normalWord Δ u l = Δ :: normalWord Δ (a : ℤ) l) ∨
      ∃ a : ℕ, u = -((a + 1 : ℕ) : ℤ) ∧ normalWord Δ u l = Δ⁻¹ :: normalWord Δ (-(a : ℤ)) l := by
  rcases Int.eq_nat_or_neg u with ⟨a, rfl | rfl⟩
  · cases a with
    | zero => exact Or.inl ⟨rfl, by simpa using normalWord_zero Δ l⟩
    | succ a => exact Or.inr (Or.inl ⟨a, rfl, (cons_normalWord_natCast Δ a l).symm⟩)
  · cases a with
    | zero => exact Or.inl ⟨by simp, by simpa using normalWord_zero Δ l⟩
    | succ a => exact Or.inr (Or.inr ⟨a, rfl, (cons_normalWord_neg_natCast Δ a l).symm⟩)

/-- **The word of a left-canonical form satisfies the local conditions.** -/
theorem isChain_normalWord {u : ℤ} {l : List G}
    (hl : ∀ A ∈ l, A ∈ Garside.simples S Δ ∧ A ≠ 1 ∧ A ≠ Δ)
    (hc : l.IsChain (IsLeftWeighted S Δ)) :
    (normalWord Δ u l).IsChain (IsNormalPair S Δ) ∧
      ∀ a ∈ normalWord Δ u l, IsNormalLetter S Δ a := by
  have hcl : l.IsChain (IsNormalPair S Δ) :=
    hc.imp_of_mem_imp fun a b ha hb hab => Or.inr (Or.inr (Or.inr ⟨hl a ha, hl b hb, hab⟩))
  have hll : ∀ a ∈ l, IsNormalLetter S Δ a := fun a ha => Or.inr (Or.inr (hl a ha))
  rcases Int.eq_nat_or_neg u with ⟨a, rfl | rfl⟩
  · rw [normalWord_natCast]
    refine ⟨List.isChain_append.2 ⟨List.isChain_replicate_of_rel a (Or.inl ⟨rfl, rfl⟩), hcl,
      fun x hx y hy => ?_⟩, fun x hx => ?_⟩
    · have hxΔ : x = Δ := List.eq_of_mem_replicate (List.mem_of_getLast? hx)
      exact Or.inr (Or.inr (Or.inl ⟨Or.inl hxΔ, hl y (List.mem_of_mem_head? hy)⟩))
    · rcases List.mem_append.1 hx with hx | hx
      · exact Or.inl (List.eq_of_mem_replicate hx)
      · exact hll x hx
  · rw [normalWord_neg_natCast]
    refine ⟨List.isChain_append.2 ⟨List.isChain_replicate_of_rel a (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hcl, fun x hx y hy => ?_⟩, fun x hx => ?_⟩
    · have hxΔ : x = Δ⁻¹ := List.eq_of_mem_replicate (List.mem_of_getLast? hx)
      exact Or.inr (Or.inr (Or.inl ⟨Or.inr hxΔ, hl y (List.mem_of_mem_head? hy)⟩))
    · rcases List.mem_append.1 hx with hx | hx
      · exact Or.inr (Or.inl (List.eq_of_mem_replicate hx))
      · exact hll x hx

namespace Hyp

/-- The inverse of `Δ` is not positive. -/
theorem delta_inv_notMem (h : Hyp S Δ ℓ) : Δ⁻¹ ∉ Submonoid.closure S := by
  intro hmem
  have h₁ := (h.len_nonneg hmem).1
  have h₂ := h.len_delta_pos
  rw [h.len_inv] at h₁
  omega

/-- The element `Δ` is not its own inverse. -/
theorem delta_inv_ne (h : Hyp S Δ ℓ) : Δ⁻¹ ≠ Δ := fun e =>
  h.delta_inv_notMem (by rw [e]; exact h.delta_mem)

/-- **A word that satisfies the local conditions is the word of a left-canonical form.** -/
theorem exists_eq_normalWord (h : Hyp S Δ ℓ) {w : List G}
    (hc : w.IsChain (IsNormalPair S Δ)) (hw : ∀ a ∈ w, IsNormalLetter S Δ a) :
    ∃ (u : ℤ) (l : List G), (∀ A ∈ l, A ∈ Garside.simples S Δ ∧ A ≠ 1 ∧ A ≠ Δ) ∧
      l.IsChain (IsLeftWeighted S Δ) ∧ w = normalWord Δ u l := by
  have hne := h.delta_inv_ne
  have hnm := h.delta_inv_notMem
  induction w with
  | nil => exact ⟨0, [], fun _ hA => absurd hA List.not_mem_nil, List.isChain_nil, by
      simp [normalWord]⟩
  | cons x w ih =>
    rw [List.isChain_cons] at hc
    obtain ⟨u, l, hl, hlc, rfl⟩ := ih hc.2 fun a ha => hw a (List.mem_cons_of_mem _ ha)
    have hhead := hc.1
    rcases hw x List.mem_cons_self with rfl | rfl | hx
    · -- the new letter is `Δ`
      rcases normalWord_cases x u l with ⟨rfl, -⟩ | ⟨a, rfl, -⟩ | ⟨a, rfl, e⟩
      · exact ⟨((0 + 1 : ℕ) : ℤ), l, hl, hlc, by
          rw [← cons_normalWord_natCast]
          rfl⟩
      · exact ⟨((a + 1 + 1 : ℕ) : ℤ), l, hl, hlc, cons_normalWord_natCast x (a + 1) l⟩
      · exfalso
        rw [e] at hhead
        rcases hhead x⁻¹ rfl with h₁ | h₁ | h₁ | h₁
        · exact hne h₁.2
        · exact hne h₁.1.symm
        · exact hnm h₁.2.1.1
        · exact h₁.1.2.2 rfl
    · -- the new letter is `Δ⁻¹`
      rcases normalWord_cases Δ u l with ⟨rfl, -⟩ | ⟨a, rfl, e⟩ | ⟨a, rfl, -⟩
      · exact ⟨-((0 + 1 : ℕ) : ℤ), l, hl, hlc, by
          rw [← cons_normalWord_neg_natCast]
          simp⟩
      · exfalso
        rw [e] at hhead
        rcases hhead Δ rfl with h₁ | h₁ | h₁ | h₁
        · exact hne h₁.1
        · exact hne h₁.2.symm
        · exact h₁.2.2.2 rfl
        · exact hnm h₁.1.1.1
      · exact ⟨-((a + 1 + 1 : ℕ) : ℤ), l, hl, hlc, cons_normalWord_neg_natCast Δ (a + 1) l⟩
    · -- the new letter is a simple element other than `1` and `Δ`
      have hxne : x ≠ Δ⁻¹ := fun e => hnm (e ▸ hx.1.1)
      rcases normalWord_cases Δ u l with ⟨rfl, e⟩ | ⟨a, rfl, e⟩ | ⟨a, rfl, e⟩
      · rw [e] at hhead ⊢
        refine ⟨0, x :: l, ?_, hlc.cons fun y hy => ?_, (normalWord_zero Δ (x :: l)).symm⟩
        · intro A hA
          rcases List.mem_cons.1 hA with rfl | hA
          · exact hx
          · exact hl A hA
        · rcases hhead y hy with h₁ | h₁ | h₁ | h₁
          · exact absurd h₁.1 hx.2.2
          · exact absurd h₁.1 hxne
          · rcases h₁.1 with h₂ | h₂
            · exact absurd h₂ hx.2.2
            · exact absurd h₂ hxne
          · exact h₁.2.2
      · exfalso
        rw [e] at hhead
        rcases hhead Δ rfl with h₁ | h₁ | h₁ | h₁
        · exact hx.2.2 h₁.1
        · exact hxne h₁.1
        · exact h₁.2.2.2 rfl
        · exact h₁.2.1.2.2 rfl
      · exfalso
        rw [e] at hhead
        rcases hhead Δ⁻¹ rfl with h₁ | h₁ | h₁ | h₁
        · exact hx.2.2 h₁.1
        · exact hxne h₁.1
        · exact hnm h₁.2.1.1
        · exact hnm h₁.2.1.1.1

end Hyp

end Summit

end Garside
