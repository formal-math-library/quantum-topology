import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Group

/-!
# Garside structures: prefix order, simple elements, heads

Let `G` be a group, `P` a submonoid (the positive elements), `Δ` an element and `ℓ : G → ℤ` an
additive length function. `IsGarside P Δ ℓ` collects the properties of the braid group with its
positive braids and the half twist (and of its dual structure with the band generators and
`δ`) from which the greedy normal form is derived:

* nontrivial positive elements have positive length;
* conjugation by `Δ` preserves `P`, and every element becomes positive after multiplication
  by a power of `Δ`;
* two positive elements with a common right multiple have a least one (in the prefix order
  `Prefix P a b ↔ a⁻¹ * b ∈ P`);
* every nontrivial positive element has a nontrivial simple prefix (a positive prefix of `Δ`).

Main results of this file: the prefix order is a partial order compatible with left
multiplication (`IsGarside.prefix_antisymm`); complements of simple elements are simple
(`IsGarside.exists_complement`); every positive element has a head, its greatest simple prefix
(`IsGarside.exists_isHead`); and the head of a product `x * y` is a prefix of `x * head y`
(`IsGarside.prefix_mul_head`).
-/

namespace Garside

variable {G : Type*} [Group G]

/-- `a` is a prefix of `b` with respect to the positive monoid `P`: `b = a * p` with `p ∈ P`. -/
def Prefix (P : Submonoid G) (a b : G) : Prop :=
  a⁻¹ * b ∈ P

/-- The simple elements: the positive prefixes of `Δ`. -/
def IsSimple (P : Submonoid G) (Δ : G) (s : G) : Prop :=
  s ∈ P ∧ Prefix P s Δ

/-- `h` is the head of `x`: the greatest simple prefix of `x`. -/
def IsHead (P : Submonoid G) (Δ : G) (x h : G) : Prop :=
  IsSimple P Δ h ∧ Prefix P h x ∧ ∀ s, IsSimple P Δ s → Prefix P s x → Prefix P s h

/-- A Garside structure on a group `G`: a positive monoid `P`, a Garside element `Δ` and an
additive length function `ℓ`, with the properties listed in the header of this file. -/
structure IsGarside (P : Submonoid G) (Δ : G) (ℓ : G → ℤ) : Prop where
  /-- The length is additive. -/
  len_mul : ∀ x y, ℓ (x * y) = ℓ x + ℓ y
  /-- Nontrivial positive elements have positive length. -/
  len_pos : ∀ x ∈ P, x ≠ 1 → 0 < ℓ x
  /-- The Garside element is positive. -/
  delta_mem : Δ ∈ P
  /-- The Garside element is not trivial. -/
  delta_ne_one : Δ ≠ 1
  /-- Conjugation by the Garside element preserves positivity. -/
  conj_mem : ∀ x ∈ P, Δ⁻¹ * x * Δ ∈ P
  /-- Conjugation by the inverse of the Garside element preserves positivity. -/
  conj_mem' : ∀ x ∈ P, Δ * x * Δ⁻¹ ∈ P
  /-- Every element becomes positive after left multiplication by a power of `Δ`. -/
  exists_pow_mul_mem : ∀ g : G, ∃ k : ℕ, Δ ^ k * g ∈ P
  /-- Two positive elements with a common right multiple have a least common right multiple. -/
  exists_lcm : ∀ a ∈ P, ∀ b ∈ P, ∀ c, Prefix P a c → Prefix P b c →
    ∃ m, Prefix P a m ∧ Prefix P b m ∧ ∀ d, Prefix P a d → Prefix P b d → Prefix P m d
  /-- Every nontrivial positive element has a nontrivial simple prefix. -/
  exists_simple_prefix : ∀ x ∈ P, x ≠ 1 → ∃ s, IsSimple P Δ s ∧ s ≠ 1 ∧ Prefix P s x

section Prefix

variable {P : Submonoid G}

/-- The prefix relation is reflexive. -/
theorem prefix_refl (P : Submonoid G) (a : G) : Prefix P a a := by
  simp [Prefix]

/-- The prefix relation is transitive. -/
theorem Prefix.trans {a b c : G} (h₁ : Prefix P a b) (h₂ : Prefix P b c) : Prefix P a c := by
  have : a⁻¹ * c = a⁻¹ * b * (b⁻¹ * c) := by group
  rw [Prefix, this]
  exact Submonoid.mul_mem _ h₁ h₂

/-- The elements with prefix `1` are the positive elements. -/
theorem prefix_one_iff {x : G} : Prefix P 1 x ↔ x ∈ P := by
  simp [Prefix]

/-- The prefix relation is invariant under left multiplication. -/
theorem prefix_mul_left_iff (g a b : G) : Prefix P (g * a) (g * b) ↔ Prefix P a b := by
  have : (g * a)⁻¹ * (g * b) = a⁻¹ * b := by group
  rw [Prefix, this, Prefix]

/-- Every element is a prefix of its product with a positive element on the right. -/
theorem prefix_mul_right (a : G) {x : G} (hx : x ∈ P) : Prefix P a (a * x) := by
  simpa [Prefix] using hx

/-- A prefix of `b` is a prefix of `b * x` for positive `x`. -/
theorem Prefix.mul_right {a b x : G} (h : Prefix P a b) (hx : x ∈ P) : Prefix P a (b * x) :=
  h.trans (prefix_mul_right b hx)

/-- A prefix of a positive element's multiple: the quotient is positive. -/
theorem Prefix.exists_eq_mul {a b : G} (h : Prefix P a b) : ∃ p ∈ P, b = a * p :=
  ⟨a⁻¹ * b, h, by group⟩

/-- An element with a positive prefix is positive. -/
theorem Prefix.mem {a b : G} (h : Prefix P a b) (ha : a ∈ P) : b ∈ P := by
  obtain ⟨p, hp, rfl⟩ := h.exists_eq_mul
  exact Submonoid.mul_mem _ ha hp

end Prefix

namespace IsGarside

variable {P : Submonoid G} {Δ : G} {ℓ : G → ℤ}

/-- The length of the unit is zero. -/
theorem len_one (h : IsGarside P Δ ℓ) : ℓ 1 = 0 := by
  have := h.len_mul 1 1
  rw [one_mul] at this
  linarith

/-- The length of an inverse is the opposite of the length. -/
theorem len_inv (h : IsGarside P Δ ℓ) (x : G) : ℓ x⁻¹ = -ℓ x := by
  have := h.len_mul x x⁻¹
  rw [mul_inv_cancel, h.len_one] at this
  linarith

/-- Positive elements have nonnegative length. -/
theorem len_nonneg (h : IsGarside P Δ ℓ) {x : G} (hx : x ∈ P) : 0 ≤ ℓ x := by
  by_cases hx1 : x = 1
  · rw [hx1, h.len_one]
  · exact (h.len_pos x hx hx1).le

/-- A positive element of length at most zero is the unit. -/
theorem eq_one_of_len_nonpos (h : IsGarside P Δ ℓ) {x : G} (hx : x ∈ P) (hl : ℓ x ≤ 0) :
    x = 1 := by
  by_contra hx1
  have := h.len_pos x hx hx1
  linarith

/-- The Garside element has positive length. -/
theorem len_delta_pos (h : IsGarside P Δ ℓ) : 0 < ℓ Δ :=
  h.len_pos Δ h.delta_mem h.delta_ne_one

/-- The length of a power. -/
theorem len_pow (h : IsGarside P Δ ℓ) (x : G) (k : ℕ) : ℓ (x ^ k) = k * ℓ x := by
  induction k with
  | zero => simp [h.len_one]
  | succ k ih => rw [pow_succ, h.len_mul, ih]; push_cast; ring

/-- The length of an integral power. -/
theorem len_zpow (h : IsGarside P Δ ℓ) (x : G) (k : ℤ) : ℓ (x ^ k) = k * ℓ x := by
  cases k with
  | ofNat k => simpa using h.len_pow x k
  | negSucc k =>
    rw [zpow_negSucc, h.len_inv, h.len_pow]
    push_cast
    rw [Int.negSucc_eq]
    ring

/-- The length is monotone for the prefix relation. -/
theorem len_le_of_prefix (h : IsGarside P Δ ℓ) {a b : G} (hab : Prefix P a b) : ℓ a ≤ ℓ b := by
  have h₁ := h.len_nonneg hab
  rw [h.len_mul, h.len_inv] at h₁
  linarith

/-- A prefix of `b` that is at least as long as `b` is equal to `b`. -/
theorem eq_of_prefix_of_len_le (h : IsGarside P Δ ℓ) {a b : G} (hab : Prefix P a b)
    (hl : ℓ b ≤ ℓ a) : a = b := by
  have h₁ : ℓ (a⁻¹ * b) ≤ 0 := by
    rw [h.len_mul, h.len_inv]; linarith
  have h₂ := h.eq_one_of_len_nonpos hab h₁
  exact inv_mul_eq_one.mp h₂

/-- The prefix relation is antisymmetric. -/
theorem prefix_antisymm (h : IsGarside P Δ ℓ) {a b : G} (hab : Prefix P a b)
    (hba : Prefix P b a) : a = b :=
  h.eq_of_prefix_of_len_le hab (h.len_le_of_prefix hba)

/-- Conjugation by a natural power of `Δ` preserves positivity. -/
theorem conj_pow_mem (h : IsGarside P Δ ℓ) (k : ℕ) {x : G} (hx : x ∈ P) :
    (Δ ^ k)⁻¹ * x * Δ ^ k ∈ P := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have := h.conj_mem _ ih
    have e : (Δ ^ (k + 1))⁻¹ * x * Δ ^ (k + 1) = Δ⁻¹ * ((Δ ^ k)⁻¹ * x * Δ ^ k) * Δ := by
      rw [pow_succ]; group
    rw [e]
    exact this

/-- Conjugation by the inverse of a natural power of `Δ` preserves positivity. -/
theorem conj_pow_mem' (h : IsGarside P Δ ℓ) (k : ℕ) {x : G} (hx : x ∈ P) :
    Δ ^ k * x * (Δ ^ k)⁻¹ ∈ P := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    have := h.conj_mem' _ ih
    have e : Δ ^ (k + 1) * x * (Δ ^ (k + 1))⁻¹ = Δ * (Δ ^ k * x * (Δ ^ k)⁻¹) * Δ⁻¹ := by
      rw [pow_succ']; group
    rw [e]
    exact this

/-- Conjugation by an integer power of `Δ` preserves positivity. -/
theorem conj_zpow_mem (h : IsGarside P Δ ℓ) (k : ℤ) {x : G} (hx : x ∈ P) :
    (Δ ^ k)⁻¹ * x * Δ ^ k ∈ P := by
  cases k with
  | ofNat k => simpa using h.conj_pow_mem k hx
  | negSucc k =>
    have := h.conj_pow_mem' (k + 1) hx
    simpa [zpow_negSucc] using this

/-- Nonnegative powers of `Δ` are positive. -/
theorem delta_zpow_mem (h : IsGarside P Δ ℓ) {k : ℤ} (hk : 0 ≤ k) : Δ ^ k ∈ P := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  rw [zpow_natCast]
  exact Submonoid.pow_mem _ h.delta_mem n

/-- The powers of `Δ` are ordered by their exponents. -/
theorem prefix_zpow_zpow (h : IsGarside P Δ ℓ) {j k : ℤ} (hjk : j ≤ k) :
    Prefix P (Δ ^ j) (Δ ^ k) := by
  have e : (Δ ^ j)⁻¹ * Δ ^ k = Δ ^ (k - j) := by
    rw [zpow_sub]; group
  rw [Prefix, e]
  exact h.delta_zpow_mem (by linarith)

/-- Every positive element is a prefix of its product with a power of `Δ` on the left, moved
to the right: `Δ ^ k ≼ x * Δ ^ k` for positive `x`. -/
theorem prefix_zpow_mul_zpow (h : IsGarside P Δ ℓ) (k : ℤ) {x : G} (hx : x ∈ P) :
    Prefix P (Δ ^ k) (x * Δ ^ k) := by
  have := h.conj_zpow_mem k hx
  simpa [Prefix, mul_assoc] using this

/-- Every element has a power of `Δ` as a prefix. -/
theorem exists_zpow_prefix (h : IsGarside P Δ ℓ) (g : G) :
    ∃ k : ℕ, Prefix P (Δ ^ (-(k : ℤ))) g := by
  obtain ⟨k, hk⟩ := h.exists_pow_mul_mem g
  refine ⟨k, ?_⟩
  simpa [Prefix, zpow_neg] using hk

/-- The unit is simple. -/
theorem isSimple_one (h : IsGarside P Δ ℓ) : IsSimple P Δ 1 :=
  ⟨Submonoid.one_mem _, by simpa [Prefix] using h.delta_mem⟩

/-- The Garside element is simple. -/
theorem isSimple_delta (h : IsGarside P Δ ℓ) : IsSimple P Δ Δ :=
  ⟨h.delta_mem, prefix_refl P Δ⟩

/-- A positive right factor of a simple element is simple. -/
theorem isSimple_of_mul (h : IsGarside P Δ ℓ) {x y : G} (hx : x ∈ P) (hy : y ∈ P)
    (hxy : IsSimple P Δ (x * y)) : IsSimple P Δ y := by
  refine ⟨hy, ?_⟩
  have e : y⁻¹ * Δ = (x * y)⁻¹ * Δ * (Δ⁻¹ * x * Δ) := by group
  rw [Prefix, e]
  exact Submonoid.mul_mem _ hxy.2 (h.conj_mem x hx)

/-- Conjugation by a power of `Δ` preserves simple elements. -/
theorem isSimple_conj_zpow (h : IsGarside P Δ ℓ) (k : ℤ) {s : G} (hs : IsSimple P Δ s) :
    IsSimple P Δ ((Δ ^ k)⁻¹ * s * Δ ^ k) := by
  refine ⟨h.conj_zpow_mem k hs.1, ?_⟩
  have e : ((Δ ^ k)⁻¹ * s * Δ ^ k)⁻¹ * Δ = (Δ ^ k)⁻¹ * (s⁻¹ * Δ) * Δ ^ k := by
    have hc : Δ ^ k * Δ = Δ * Δ ^ k := ((Commute.refl Δ).zpow_left k).eq
    calc ((Δ ^ k)⁻¹ * s * Δ ^ k)⁻¹ * Δ = (Δ ^ k)⁻¹ * s⁻¹ * (Δ ^ k * Δ) := by group
      _ = (Δ ^ k)⁻¹ * s⁻¹ * (Δ * Δ ^ k) := by rw [hc]
      _ = (Δ ^ k)⁻¹ * (s⁻¹ * Δ) * Δ ^ k := by group
  rw [Prefix, e]
  exact h.conj_zpow_mem k hs.2

/-- Every simple element is a prefix of `x * Δ` for positive `x`. -/
theorem prefix_mul_delta_of_isSimple (h : IsGarside P Δ ℓ) {x s : G} (hx : x ∈ P)
    (hs : IsSimple P Δ s) : Prefix P s (x * Δ) := by
  have := h.prefix_zpow_mul_zpow 1 hx
  rw [zpow_one] at this
  exact hs.2.trans this

/-- The complement of a simple element along a positive element: for positive `x` and simple
`s` there are a simple `t` and a positive `e` with `x * t = s * e`, and this common multiple is
the least one. -/
theorem exists_complement (h : IsGarside P Δ ℓ) {x s : G} (hx : x ∈ P) (hs : IsSimple P Δ s) :
    ∃ t e, IsSimple P Δ t ∧ e ∈ P ∧ x * t = s * e ∧
      ∀ d, Prefix P x d → Prefix P s d → Prefix P (x * t) d := by
  obtain ⟨m, hxm, hsm, hmin⟩ := h.exists_lcm x hx s hs.1 (x * Δ)
    (prefix_mul_right x h.delta_mem) (h.prefix_mul_delta_of_isSimple hx hs)
  refine ⟨x⁻¹ * m, s⁻¹ * m, ⟨hxm, ?_⟩, hsm, by group, ?_⟩
  · have h₁ := hmin (x * Δ) (prefix_mul_right x h.delta_mem)
      (h.prefix_mul_delta_of_isSimple hx hs)
    have e : (x⁻¹ * m)⁻¹ * Δ = m⁻¹ * (x * Δ) := by group
    rw [Prefix, e]
    exact h₁
  · intro d hxd hsd
    have e : x * (x⁻¹ * m) = m := by group
    rw [e]
    exact hmin d hxd hsd

/-- Every positive element has a head. -/
theorem exists_isHead (h : IsGarside P Δ ℓ) {x : G} (hx : x ∈ P) : ∃ a, IsHead P Δ x a := by
  -- the lengths of the simple prefixes of `x` are bounded by the length of `Δ`
  have hex : ∃ n : ℤ, ∃ s, IsSimple P Δ s ∧ Prefix P s x ∧ ℓ s = n :=
    ⟨ℓ 1, 1, h.isSimple_one, prefix_one_iff.2 hx, rfl⟩
  have hbd : ∀ n : ℤ, (∃ s, IsSimple P Δ s ∧ Prefix P s x ∧ ℓ s = n) → n ≤ ℓ Δ := by
    rintro n ⟨s, hs, -, rfl⟩
    exact h.len_le_of_prefix hs.2
  obtain ⟨n, ⟨a, ha, hax, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd ⟨ℓ Δ, hbd⟩ hex
  refine ⟨a, ha, hax, ?_⟩
  intro s hs hsx
  obtain ⟨m, ham, hsm, hmin⟩ := h.exists_lcm a ha.1 s hs.1 x hax hsx
  have hm : IsSimple P Δ m := ⟨ham.mem ha.1, hmin Δ ha.2 hs.2⟩
  have hle : ℓ m ≤ ℓ a := hmax (ℓ m) ⟨m, hm, hmin x hax hsx, rfl⟩
  have : a = m := h.eq_of_prefix_of_len_le ham hle
  rw [this]
  exact hsm

/-- The head of a positive element is unique. -/
theorem isHead_unique (h : IsGarside P Δ ℓ) {x a b : G} (ha : IsHead P Δ x a)
    (hb : IsHead P Δ x b) : a = b :=
  h.prefix_antisymm (hb.2.2 a ha.1 ha.2.1) (ha.2.2 b hb.1 hb.2.1)

/-- A simple element is its own head. -/
theorem isHead_self {s : G} (hs : IsSimple P Δ s) : IsHead P Δ s s :=
  ⟨hs, prefix_refl P s, fun _ _ h => h⟩

/-- The head of a nontrivial positive element is nontrivial. -/
theorem isHead_ne_one (h : IsGarside P Δ ℓ) {x a : G} (ha : IsHead P Δ x a) (hx : x ∈ P)
    (hx1 : x ≠ 1) : a ≠ 1 := by
  obtain ⟨s, hs, hs1, hsx⟩ := h.exists_simple_prefix x hx hx1
  intro ha1
  have h₁ := ha.2.2 s hs hsx
  rw [ha1] at h₁
  have h₂ : Prefix P 1 s := prefix_one_iff.2 hs.1
  exact hs1 (h.prefix_antisymm h₁ h₂)

/-- The head of `x` is `Δ` exactly when `Δ` is a prefix of `x`. -/
theorem isHead_delta_iff (h : IsGarside P Δ ℓ) {x : G} :
    IsHead P Δ x Δ ↔ Prefix P Δ x :=
  ⟨fun hx => hx.2.1, fun hx => ⟨h.isSimple_delta, hx, fun _ hs _ => hs.2⟩⟩

/-- If `Δ` is a prefix of `x`, then every head of `x` is `Δ`. -/
theorem isHead_eq_delta (h : IsGarside P Δ ℓ) {x a : G} (ha : IsHead P Δ x a)
    (hx : Prefix P Δ x) : a = Δ :=
  h.isHead_unique ha (h.isHead_delta_iff.2 hx)

/-- **The key lemma on heads.** A simple prefix of `x * y` is a prefix of `x * head y`. -/
theorem prefix_mul_head (h : IsGarside P Δ ℓ) {x y a s : G} (hx : x ∈ P) (hy : y ∈ P)
    (ha : IsHead P Δ y a) (hs : IsSimple P Δ s) (hsxy : Prefix P s (x * y)) :
    Prefix P s (x * a) := by
  obtain ⟨t, e, ht, he, hte, hmin⟩ := h.exists_complement hx hs
  have h₁ : Prefix P (x * t) (x * y) := hmin (x * y) (prefix_mul_right x hy) hsxy
  have h₂ : Prefix P t y := (prefix_mul_left_iff x t y).1 h₁
  have h₃ : Prefix P t a := ha.2.2 t ht h₂
  have h₄ : Prefix P (x * t) (x * a) := (prefix_mul_left_iff x t a).2 h₃
  have h₅ : Prefix P s (x * t) := by
    rw [hte]
    exact prefix_mul_right s he
  exact h₅.trans h₄

/-- The head of `x * y` is the head of `x * head y`. -/
theorem isHead_mul_head (h : IsGarside P Δ ℓ) {x y a b : G} (hx : x ∈ P) (hy : y ∈ P)
    (ha : IsHead P Δ y a) (hb : IsHead P Δ (x * a) b) : IsHead P Δ (x * y) b := by
  refine ⟨hb.1, ?_, ?_⟩
  · exact hb.2.1.trans ((prefix_mul_left_iff x a y).2 ha.2.1)
  · intro s hs hsxy
    exact hb.2.2 s hs (h.prefix_mul_head hx hy ha hs hsxy)

end IsGarside

end Garside
