import Canon.Lemmas.KLR.NilHeckeDrag

/-!
# Monomials in the dots of the nilHecke ring

In the nilHecke ring on `n` strands let `M` and `N` be killed by all crossings, `M` from the right
and `N` from the left. A monomial in the dots with two equal exponents gives zero between `M` and
`N`, because an exchange of two neighbouring exponents changes the sign. So where the `n`-th power
of the first dot vanishes, the monomials of degree more than `n (n - 1) / 2` vanish between them.

## Main results

* `FurtherTheory.Webster.mul_dotMonomial_mul_eq_zero`: two equal exponents.
* `FurtherTheory.Webster.map_dot_pow_eq_zero`: a power of the first dot kills that of each dot.
* `FurtherTheory.Webster.map_mul_dots_mul_eq_zero`: the monomials of high degree.
-/

namespace FurtherTheory.Webster

open KLRAlgebra

variable {A : Type*} [Ring A] {X T : ℕ → A} {n : ℕ}

/-- The monomial in the first `m` dots with exponents `c`. -/
def dotMonomial (X : ℕ → A) (c : ℕ → ℕ) : ℕ → A
  | 0 => 1
  | m + 1 => dotMonomial X c m * X m ^ c m

/-- A monomial depends on the exponents of its dots. -/
theorem dotMonomial_congr {c c' : ℕ → ℕ} {m : ℕ} (h : ∀ a, a < m → c a = c' a) :
    dotMonomial X c m = dotMonomial X c' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [dotMonomial, dotMonomial, ih fun a ha => h a (by omega), h m m.lt_succ_self]

/-- What commutes with the dots commutes with a monomial. -/
theorem commute_dotMonomial {t : A} (c : ℕ → ℕ) {m : ℕ} (h : ∀ a, a < m → Commute t (X a)) :
    Commute t (dotMonomial X c m) := by
  induction m with
  | zero => exact Commute.one_right t
  | succ m ih => exact (ih fun a ha => h a (by omega)).mul_right ((h m m.lt_succ_self).pow_right _)

/-- A monomial with the factors of two neighbouring dots split off. -/
theorem dotMonomial_add (c : ℕ → ℕ) (a m : ℕ) :
    dotMonomial X c (a + 2 + m) = dotMonomial X c a * (X a ^ c a * X (a + 1) ^ c (a + 1)) *
      dotMonomial (fun b => X (a + 2 + b)) (fun b => c (a + 2 + b)) m := by
  induction m with
  | zero => simp only [dotMonomial, mul_assoc, mul_one]
  | succ m ih => rw [← add_assoc, dotMonomial, ih, dotMonomial, mul_assoc _ (dotMonomial _ _ m)]

section

variable (h : IsNilHecke X T n)

include h

/-- A crossing commutes with a sum that is symmetric in the dots on its strands. -/
theorem commute_cross_symm {a : ℕ} (ha : a + 1 < n) (p q : ℕ) :
    Commute (T a) (X a ^ p * X (a + 1) ^ q + X a ^ q * X (a + 1) ^ p) := by
  have hX : Commute (X a) (X (a + 1)) := h.dot_comm a (a + 1) (by omega) ha
  have key : ∀ t, Commute (T a) (X a ^ t + X (a + 1) ^ t) := fun t => by
    have h1 := h.dot_pow_mul_cross ha t
    have h2 := h.dot_succ_pow_mul_cross ha t
    have h3 : ∑ p ∈ Finset.range t, X a ^ p * X (a + 1) ^ (t - 1 - p) =
        ∑ p ∈ Finset.range t, X (a + 1) ^ (t - 1 - p) * X a ^ p :=
      Finset.sum_congr rfl fun p _ => (hX.pow_pow p _).eq
    show T a * _ = _ * T a
    rw [mul_add, add_mul, h1, h2, h3]
    abel
  have hpair : Commute (T a) (X a * X (a + 1)) := h.cross_mul_pair ha
  wlog hpq : p ≤ q generalizing p q
  · rw [add_comm]
    exact this q p (by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hpq
  have e : X a ^ p * X (a + 1) ^ (p + t) + X a ^ (p + t) * X (a + 1) ^ p =
      (X a * X (a + 1)) ^ p * (X a ^ t + X (a + 1) ^ t) := by
    rw [hX.mul_pow, pow_add, pow_add, mul_add, mul_assoc _ _ (X a ^ t), ← (hX.pow_pow t p).eq]
    simp only [mul_assoc]
    abel
  rw [e]
  exact (hpair.pow_right p).mul_right (key t)

variable {M N : A}

/-- What commutes with a crossing that kills `M` and `N` gives zero between them. -/
theorem mul_mul_eq_zero_of_commute {a : ℕ} (ha : a + 1 < n) (hM : M * T a = 0) (hN : T a * N = 0)
    {f : A} (hf : Commute (T a) f) : M * f * N = 0 := by
  have h1 : T a * (X a * N) = N := by
    rw [← mul_assoc, h.cross_dot_lo a ha, add_mul, one_mul, mul_assoc, hN, mul_zero, zero_add]
  rw [← h1, ← mul_assoc, mul_assoc M, ← hf.eq, ← mul_assoc M, hM, zero_mul, zero_mul]

variable (hM : ∀ a, a + 1 < n → M * T a = 0) (hN : ∀ a, a + 1 < n → T a * N = 0)

include hM hN

/-- An exchange of two neighbouring exponents changes the sign. -/
theorem mul_dotMonomial_swap_mul (c : ℕ → ℕ) {a : ℕ} (ha : a + 1 < n) :
    M * dotMonomial X (c ∘ Equiv.swap a (a + 1)) n * N = -(M * dotMonomial X c n * N) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show a + 2 ≤ n by omega)
  have h1 : dotMonomial X (c ∘ Equiv.swap a (a + 1)) a = dotMonomial X c a :=
    dotMonomial_congr fun b hb => congrArg c (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
  have h2 : (fun b => (c ∘ Equiv.swap a (a + 1)) (a + 2 + b)) = fun b => c (a + 2 + b) :=
    funext fun b => congrArg c (Equiv.swap_apply_of_ne_of_ne (by omega) (by omega))
  rw [eq_neg_iff_add_eq_zero, ← add_mul, ← mul_add, dotMonomial_add, dotMonomial_add, h1, h2]
  refine mul_mul_eq_zero_of_commute h ha (hM a ha) (hN a ha) ?_
  rw [← add_mul, ← mul_add, Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  refine ((commute_dotMonomial c fun b hb => ?_).mul_right (commute_cross_symm h ha _ _)).mul_right
    (commute_dotMonomial _ fun b hb => ?_)
  · exact h.cross_dot a b ha (by omega) (by omega) (by omega)
  · exact h.cross_dot a (a + 2 + b) ha (by omega) (by omega) (by omega)

/-- **A monomial with two equal exponents gives zero** between `M` and `N`. -/
theorem mul_dotMonomial_mul_eq_zero (c : ℕ → ℕ) {a b : ℕ} (hab : a < b) (hb : b < n)
    (hc : c a = c b) : M * dotMonomial X c n * N = 0 := by
  induction b, hab using Nat.le_induction generalizing c with
  | base =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show a + 2 ≤ n by omega)
    refine mul_mul_eq_zero_of_commute h hb (hM a hb) (hN a hb) ?_
    rw [dotMonomial_add, ← hc]
    have h1 : Commute (T a) (X a ^ c a * X (a + 1) ^ c a) := by
      rw [← (show Commute (X a) (X (a + 1)) from h.dot_comm a (a + 1) (by omega) hb).mul_pow]
      exact (show Commute (T a) (X a * X (a + 1)) from h.cross_mul_pair hb).pow_right _
    refine ((commute_dotMonomial c fun b' hb' => ?_).mul_right h1).mul_right
      (commute_dotMonomial _ fun b' hb' => ?_)
    · exact h.cross_dot a b' hb (by omega) (by omega) (by omega)
    · exact h.cross_dot a (a + 2 + b') hb (by omega) (by omega) (by omega)
  | succ b hab ih =>
    have h1 := mul_dotMonomial_swap_mul h hM hN c (a := b) hb
    rw [← neg_eq_zero, ← h1]
    refine ih _ (by omega) ?_
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), hc]

end

/-- A power of one dot splits off a monomial. -/
theorem exists_dotMonomial_eq (hX : ∀ a b, a < n → b < n → Commute (X a) (X b)) (c : ℕ → ℕ) {b : ℕ}
    (hb : b < n) : ∃ g, dotMonomial X c n = X b ^ c b * g := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hb
  have h1 : ∀ m, ∃ g, dotMonomial X c (b + 1 + m) = dotMonomial X c b * X b ^ c b * g := fun m => by
    induction m with
    | zero => exact ⟨1, (mul_one _).symm⟩
    | succ m ih =>
      obtain ⟨g, hg⟩ := ih
      exact ⟨g * X (b + 1 + m) ^ c (b + 1 + m), by rw [← add_assoc, dotMonomial, hg, mul_assoc]⟩
  obtain ⟨g, hg⟩ := h1 m
  have h2 := (commute_dotMonomial (t := X b) c (m := b) fun a ha =>
    hX b a (by omega) (by omega)).pow_left (c b)
  exact ⟨dotMonomial X c b * g, by
    rw [show b + m + 1 = b + 1 + m by omega, hg, ← h2.eq, mul_assoc]⟩

/-- A product of dots is a monomial of the same degree. -/
theorem exists_prod_eq_dotMonomial (hX : ∀ a b, a < n → b < n → Commute (X a) (X b)) (l : List ℕ)
    (hl : ∀ a ∈ l, a < n) :
    ∃ c, (l.map X).prod = dotMonomial X c n ∧ ∑ a ∈ Finset.range n, c a = l.length := by
  have h0 : ∀ m, dotMonomial X (fun _ => 0) m = 1 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [dotMonomial, ih, pow_zero, one_mul]
  induction l with
  | nil => exact ⟨fun _ => 0, by rw [List.map_nil, List.prod_nil, h0], by simp⟩
  | cons b l ih =>
    obtain ⟨c, hc, hs⟩ := ih fun a ha => hl a (List.mem_cons_of_mem b ha)
    have hb := hl b List.mem_cons_self
    refine ⟨Function.update c b (c b + 1), ?_, ?_⟩
    · have h1 : ∀ m, m ≤ n → dotMonomial X (Function.update c b (c b + 1)) m =
          if b < m then X b * dotMonomial X c m else dotMonomial X c m := fun m hm => by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [dotMonomial, dotMonomial, ih (by omega)]
          rcases lt_trichotomy b m with h | rfl | h
          · rw [if_pos h, if_pos (by omega), Function.update_of_ne (by omega), mul_assoc]
          · have h2 := commute_dotMonomial (t := X b) c (m := b) fun a ha => hX b a hb (by omega)
            rw [if_neg (lt_irrefl b), if_pos (by omega), Function.update_self, pow_succ',
              ← mul_assoc, ← mul_assoc, h2.eq]
          · rw [if_neg (by omega), if_neg (by omega), Function.update_of_ne (by omega)]
      rw [List.map_cons, List.prod_cons, hc, h1 n le_rfl, if_pos hb]
    · rw [List.length_cons, ← hs, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hb),
        ← Finset.add_sum_erase _ c (Finset.mem_range.2 hb), Function.update_self,
        Finset.sum_congr rfl fun a ha => Function.update_of_ne (Finset.ne_of_mem_erase ha) _ _]
      omega

/-- Exponents with a large sum are not both small and different. -/
theorem exists_le_or_exists_eq (c : ℕ → ℕ) (hc : n.choose 2 < ∑ a ∈ Finset.range n, c a) :
    (∃ b < n, n ≤ c b) ∨ ∃ a b, a < b ∧ b < n ∧ c a = c b := by
  by_contra! h
  have hinj : Set.InjOn c (Finset.range n) := fun a ha b hb hab => by
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd hab (h.2 a b h1 hb)
    · exact h1
    · exact absurd hab.symm (h.2 b a h1 ha)
  have himg : (Finset.range n).image c = Finset.range n :=
    Finset.eq_of_subset_of_card_le (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (h.1 a (Finset.mem_range.1 ha)))
      (Finset.card_image_of_injOn hinj).ge
  rw [← Finset.sum_image (f := fun x => x) hinj, himg, Finset.sum_range_id,
    ← Nat.choose_two_right] at hc
  exact lt_irrefl _ hc

variable {B : Type*} [NonUnitalRing B]

/-- Where a power of the first dot vanishes, the same power of each dot does. -/
theorem map_dot_pow_eq_zero (h : IsNilHecke X T n) (f : A →ₙ+* B) {m : ℕ} (hf : f (X 0 ^ m) = 0)
    {b : ℕ} (hb : b < n) : f (X b ^ m) = 0 := by
  induction b with
  | zero => exact hf
  | succ a ih =>
    have hX : Commute (X a) (X (a + 1)) := h.dot_comm a (a + 1) (by omega) hb
    have h1 := h.dot_succ_pow_mul_cross hb m
    set s := ∑ p ∈ Finset.range m, X (a + 1) ^ (m - 1 - p) * X a ^ p with hs
    have h2 : f (s * T a) = 0 := by
      have h3 := congrArg f (congrArg (· * T a) h1)
      have h4 : X (a + 1) ^ m * T a * T a = 0 := by rw [mul_assoc, h.cross_sq a hb, mul_zero]
      simp only [sub_mul, map_sub, h4, map_zero] at h3
      rw [map_mul f _ (T a), map_mul, ih (by omega), mul_zero, zero_mul, zero_sub] at h3
      exact neg_eq_zero.1 h3.symm
    have h3 : s * X (a + 1) = X (a + 1) * s := by
      rw [hs, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_assoc, (hX.pow_left p).eq, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_succ']
    have h4 : f s = 0 := by
      have h5 : s = s * T a * X a - X (a + 1) * (s * T a) := by
        rw [← mul_assoc, ← h3, mul_assoc s, h.cross_dot_lo a hb, mul_add, mul_one, mul_assoc]
        abel
      rw [h5, map_sub, map_mul f (s * T a), map_mul f (X (a + 1)), h2, zero_mul, mul_zero, sub_zero]
    have h5 : (X a - X (a + 1)) * s = X a ^ m - X (a + 1) ^ m := by
      rw [← hX.mul_geom_sum₂, hs]
      exact congrArg _ (Finset.sum_congr rfl fun p _ => (hX.pow_pow p _).eq.symm)
    have h6 : X (a + 1) ^ m = X a ^ m - (X a - X (a + 1)) * s := by rw [h5]; abel
    rw [h6, map_sub, map_mul, h4, mul_zero, sub_zero, ih (by omega)]

/-- **Where the `n`-th power of the first dot vanishes**, the products of more than `n (n - 1) / 2`
dots vanish between `M` and `N`. -/
theorem map_mul_dots_mul_eq_zero (h : IsNilHecke X T n) (f : A →ₙ+* B)
    (hf : 0 < n → f (X 0 ^ n) = 0)
    {M N : A} (hM : ∀ a, a + 1 < n → M * T a = 0) (hN : ∀ a, a + 1 < n → T a * N = 0) (l : List ℕ)
    (hl : ∀ a ∈ l, a < n) (hlen : n.choose 2 < l.length) : f (M * (l.map X).prod * N) = 0 := by
  obtain ⟨c, hc, hs⟩ := exists_prod_eq_dotMonomial (fun a b ha hb => h.dot_comm a b ha hb) l hl
  rw [hc]
  rcases exists_le_or_exists_eq c (hs ▸ hlen) with ⟨b, hb, hcb⟩ | ⟨a, b, hab, hb, hcab⟩
  · obtain ⟨g, hg⟩ := exists_dotMonomial_eq (fun a b ha hb => h.dot_comm a b ha hb) c hb
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hcb
    have h1 : M * dotMonomial X c n * N = M * X b ^ n * (X b ^ t * g * N) := by
      rw [hg, ht, pow_add]
      simp only [mul_assoc]
    rw [h1, map_mul, map_mul, map_dot_pow_eq_zero h f (hf (by omega)) hb, mul_zero, zero_mul]
  · rw [mul_dotMonomial_mul_eq_zero h hM hN c hab hb hcab, map_zero]

end FurtherTheory.Webster
