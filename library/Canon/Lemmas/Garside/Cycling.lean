import Canon.Lemmas.Garside.SuperSummit
import Canon.Lemmas.Garside.SuperSummitConj

/-!
# Cycling, decycling and the super summit set (ElRifai and Morton)

Let `G` be a group with generators `S`, an element `Δ` and a length `ℓ` satisfying the
hypotheses `Garside.Summit.Hyp S Δ ℓ`, and write `x ≼ y` for the prefix relation
`Garside.Summit.Le S x y`. This file proves the facts on which the solution of the conjugacy
problem by super summit sets rests.

* Greatest lower bounds for the prefix relation exist and are unique
  (`Hyp.exists_isMeet`, `Hyp.isMeet_unique`), and they are carried to greatest lower bounds by
  left translations and by right multiplication by powers of `Δ`.
* The cycling of `W` is its conjugate by `Δ ^ p * x * (Δ ^ p)⁻¹`, where `p` is the infimum of
  `W` and `x` the greatest lower bound of `(Δ ^ p)⁻¹ * W` and `Δ` (`IsCyclingStep`); the
  decycling is the conjugate `f * W * f⁻¹`, where `f⁻¹ * Δ` is the greatest lower bound of
  `W⁻¹ * Δ ^ q` and `Δ` for the supremum `q` (`IsDecyclingStep`). Neither operation lowers the
  infimum or raises the supremum.
* `Hyp.cycling_step`, `Hyp.decycling_step`: if a positive element `a` conjugates `W` to an
  element of greater infimum (smaller supremum), then a strictly shorter positive element
  does the same for the cycling (decycling) of `W`. Hence `Hyp.exists_inf_lt_of_cycling` and
  `Hyp.exists_sup_lt_of_decycling`: iterated cycling raises an infimum that is not the
  greatest of the conjugacy class, and iterated decycling lowers a supremum that is not the
  least.
* `Hyp.inf_le_of_cycling_repeat`, `Hyp.sup_le_of_decycling_repeat`,
  `Hyp.mem_superSummitSet_of_repeat`: cycling until an element repeats and then decycling
  until an element repeats ends in the super summit set; repetitions occur
  (`Hyp.exists_cycling_repeat`, `Hyp.exists_decycling_repeat`).
* `Hyp.superSummitSet_convex`: if `V` and `b⁻¹ * V * b` lie in a super summit set, so does the
  conjugate of `V` by the greatest lower bound of `b` and `Δ`.
* `Hyp.superSummitSet_eq_reflTransGen`, `Hyp.superSummitSet_eq_sInter`,
  `Hyp.superSummitSet_subset_of_closed`: the super summit set is the closure of any one of its
  elements under conjugation by simple elements that keep the infimum and the supremum.

The proof of the step for cycling: if `a` is positive and `Δ ^ (p + 1)` is a prefix of
`a * W * a⁻¹`, then `Δ` is a prefix of `b * z` for `z = (Δ ^ p)⁻¹ * W` and the positive element
`b = (Δ ^ p)⁻¹ * a * Δ ^ p`; it is also a prefix of `b * Δ`, hence of `b * x`. So
`Δ⁻¹ * a * s` is positive for the conjugator `s` of the cycling, it conjugates the cycled
element to `Δ⁻¹ * (a * W * a⁻¹) * Δ`, and it is shorter than `a` because `x ≠ Δ`.
-/

namespace Garside

namespace Summit

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- `d` is a greatest lower bound of `a` and `b` for the prefix relation. -/
def IsMeet (S : Set G) (a b d : G) : Prop :=
  Le S d a ∧ Le S d b ∧ ∀ t, Le S t a → Le S t b → Le S t d

/-- The prefix relation is preserved by multiplication on the left. -/
theorem Le.mul_left {x y : G} (hxy : Le S x y) (g : G) : Le S (g * x) (g * y) :=
  (le_mul_left_iff g x y).2 hxy

/-- An element is a prefix of its product with a positive element. -/
theorem le_mul_of_mem (x : G) {p : G} (hp : p ∈ Submonoid.closure S) : Le S x (x * p) := by
  simpa [Le] using hp

/-- A greatest lower bound is carried by a left translation to a greatest lower bound. -/
theorem IsMeet.mul_left {a b d : G} (hd : IsMeet S a b d) (g : G) :
    IsMeet S (g * a) (g * b) (g * d) := by
  refine ⟨hd.1.mul_left g, hd.2.1.mul_left g, fun t hta htb => ?_⟩
  have h₁ : Le S (g⁻¹ * t) a := by simpa using hta.mul_left g⁻¹
  have h₂ : Le S (g⁻¹ * t) b := by simpa using htb.mul_left g⁻¹
  simpa using (hd.2.2 _ h₁ h₂).mul_left g

/-- A greatest lower bound of two positive elements is positive. -/
theorem IsMeet.mem {a b d : G} (hd : IsMeet S a b d) (ha : a ∈ Submonoid.closure S)
    (hb : b ∈ Submonoid.closure S) : d ∈ Submonoid.closure S :=
  (one_le_iff d).1 (hd.2.2 1 ((one_le_iff a).2 ha) ((one_le_iff b).2 hb))

namespace Hyp

/-- The prefix relation is antisymmetric. -/
theorem le_antisymm (h : Hyp S Δ ℓ) {x y : G} (hxy : Le S x y) (hyx : Le S y x) : x = y :=
  h.eq_of_le_of_len_le hxy (h.len_le_of_le hyx)

/-- The prefix relation is preserved by multiplication on the right by a power of `Δ`. -/
theorem le_mul_zpow (h : Hyp S Δ ℓ) {x y : G} (hxy : Le S x y) (k : ℤ) :
    Le S (x * Δ ^ k) (y * Δ ^ k) :=
  (h.le_mul_zpow_iff k x y).2 hxy

/-- The prefix relation is preserved by multiplication on the right by `Δ`. -/
theorem le_mul_delta (h : Hyp S Δ ℓ) {x y : G} (hxy : Le S x y) : Le S (x * Δ) (y * Δ) := by
  simpa using h.le_mul_zpow hxy 1

/-- The prefix relation is preserved by multiplication on the right by `Δ⁻¹`. -/
theorem le_mul_delta_inv (h : Hyp S Δ ℓ) {x y : G} (hxy : Le S x y) :
    Le S (x * Δ⁻¹) (y * Δ⁻¹) := by
  simpa using h.le_mul_zpow hxy (-1)

/-- The prefix relation is preserved by conjugation by a power of `Δ`. -/
theorem le_conj_zpow (h : Hyp S Δ ℓ) {x y : G} (hxy : Le S x y) (k : ℤ) :
    Le S (Δ ^ k * x * (Δ ^ k)⁻¹) (Δ ^ k * y * (Δ ^ k)⁻¹) := by
  have := h.le_mul_zpow (hxy.mul_left (Δ ^ k)) (-k)
  simpa [zpow_neg] using this

/-- A nonnegative power of `Δ` is positive. -/
theorem zpow_mem (h : Hyp S Δ ℓ) {k : ℤ} (hk : 0 ≤ k) : Δ ^ k ∈ Submonoid.closure S := by
  simpa [Le] using h.zpow_le_zpow hk

/-- The element `Δ` is a prefix of `p * Δ` for every positive `p`. -/
theorem delta_le_mul_delta (h : Hyp S Δ ℓ) {p : G} (hp : p ∈ Submonoid.closure S) :
    Le S Δ (p * Δ) := by
  have := h.conj_mem hp
  simpa [Le, mul_assoc] using this

/-- A greatest lower bound is carried by multiplication on the right by a power of `Δ` to a
greatest lower bound. -/
theorem isMeet_mul_zpow (h : Hyp S Δ ℓ) {a b d : G} (hd : IsMeet S a b d) (k : ℤ) :
    IsMeet S (a * Δ ^ k) (b * Δ ^ k) (d * Δ ^ k) := by
  refine ⟨h.le_mul_zpow hd.1 k, h.le_mul_zpow hd.2.1 k, fun t hta htb => ?_⟩
  have h₁ : Le S (t * Δ ^ (-k)) a := by simpa [mul_assoc] using h.le_mul_zpow hta (-k)
  have h₂ : Le S (t * Δ ^ (-k)) b := by simpa [mul_assoc] using h.le_mul_zpow htb (-k)
  simpa [mul_assoc] using h.le_mul_zpow (hd.2.2 _ h₁ h₂) k

/-- Two greatest lower bounds of the same pair are equal. -/
theorem isMeet_unique (h : Hyp S Δ ℓ) {a b d d' : G} (hd : IsMeet S a b d)
    (hd' : IsMeet S a b d') : d = d' :=
  h.le_antisymm (hd'.2.2 d hd.1 hd.2.1) (hd.2.2 d' hd'.1 hd'.2.1)

/-- Any two elements of the group have a greatest lower bound for the prefix relation. -/
theorem exists_isMeet (h : Hyp S Δ ℓ) (a b : G) : ∃ d, IsMeet S a b d := by
  classical
  obtain ⟨r₁, hr₁⟩ := h.exists_zpow_le a
  obtain ⟨r₂, hr₂⟩ := h.exists_zpow_le b
  have hbd : ∃ ub : ℤ, ∀ z : ℤ, (∃ s, (Le S s a ∧ Le S s b) ∧ ℓ s = z) → z ≤ ub := by
    refine ⟨ℓ a, ?_⟩
    rintro z ⟨s, ⟨hs, -⟩, rfl⟩
    exact h.len_le_of_le hs
  have hin : ∃ z : ℤ, ∃ s, (Le S s a ∧ Le S s b) ∧ ℓ s = z :=
    ⟨_, Δ ^ min r₁ r₂, ⟨(h.zpow_le_zpow (min_le_left _ _)).trans hr₁,
      (h.zpow_le_zpow (min_le_right _ _)).trans hr₂⟩, rfl⟩
  obtain ⟨_, ⟨c, ⟨hc₁, hc₂⟩, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd hbd hin
  refine ⟨c, hc₁, hc₂, fun t ht₁ ht₂ => ?_⟩
  obtain ⟨m, hcm, htm, hm⟩ := h.exists_join c t
  have hlen : ℓ m ≤ ℓ c := hmax _ ⟨m, ⟨hm _ hc₁ ht₁, hm _ hc₂ ht₂⟩, rfl⟩
  have : c = m := h.eq_of_le_of_len_le hcm hlen
  rw [this]
  exact htm

/-- If `z` is a prefix of `Δ ^ (k + 1)` and `x` is a greatest lower bound of `z` and `Δ`,
then `z` is a prefix of `x * Δ ^ k`: removing the head of `z` lowers the supremum. -/
theorem le_mul_zpow_of_isMeet (h : Hyp S Δ ℓ) {z x : G} (hx : IsMeet S z Δ x) {k : ℤ}
    (hk : 0 ≤ k) (hz : Le S z (Δ ^ (k + 1))) : Le S z (x * Δ ^ k) := by
  refine (h.isMeet_mul_zpow hx k).2.2 z (le_mul_of_mem z (h.zpow_mem hk)) ?_
  rwa [← zpow_one_add, add_comm]

end Hyp


namespace Hyp

/-! ### Cycling -/

/-- Conjugating `Δ` by one of its powers gives `Δ`. -/
theorem zpow_mul_delta_mul_inv (Δ : G) (p : ℤ) : Δ ^ p * Δ * (Δ ^ p)⁻¹ = Δ := by
  rw [← zpow_add_one, add_comm, zpow_add, zpow_one, mul_inv_cancel_right]

/-- Conjugating a power of `Δ` by a power of `Δ` gives the same power. -/
theorem zpow_mul_zpow_mul_inv (Δ : G) (p r : ℤ) : Δ ^ p * Δ ^ r * (Δ ^ p)⁻¹ = Δ ^ r := by
  rw [← zpow_add, add_comm, zpow_add, mul_inv_cancel_right]

/-- The length of a conjugate. -/
theorem len_conj (h : Hyp S Δ ℓ) (g x : G) : ℓ (g * x * g⁻¹) = ℓ x := by
  rw [h.len_mul, h.len_mul, h.len_inv]
  ring

/-- Conjugation by a power of `Δ` does not lower the infimum bound: if `Δ ^ r` is a prefix
of `V`, it is a prefix of the conjugate of `V` by `Δ ^ k`. -/
theorem zpow_le_conj_zpow (h : Hyp S Δ ℓ) {r : ℤ} {V : G} (hV : Le S (Δ ^ r) V) (k : ℤ) :
    Le S (Δ ^ r) (Δ ^ k * V * (Δ ^ k)⁻¹) := by
  have := h.le_conj_zpow hV k
  rwa [zpow_mul_zpow_mul_inv] at this

/-- Conjugation by a power of `Δ` does not raise the supremum bound. -/
theorem conj_zpow_le_zpow (h : Hyp S Δ ℓ) {r : ℤ} {V : G} (hV : Le S V (Δ ^ r)) (k : ℤ) :
    Le S (Δ ^ k * V * (Δ ^ k)⁻¹) (Δ ^ r) := by
  have := h.le_conj_zpow hV k
  rwa [zpow_mul_zpow_mul_inv] at this

/-- A cycling does not lower the infimum: if `Δ ^ p` is a prefix of `W` and `x` is a positive
prefix of `(Δ ^ p)⁻¹ * W`, then `Δ ^ p` is a prefix of the conjugate of `W` by
`Δ ^ p * x * (Δ ^ p)⁻¹`. -/
theorem zpow_le_cycling (h : Hyp S Δ ℓ) {W x : G} {p : ℤ} (hx : x ∈ Submonoid.closure S)
    (hxz : Le S x ((Δ ^ p)⁻¹ * W)) :
    Le S (Δ ^ p) ((Δ ^ p * x * (Δ ^ p)⁻¹)⁻¹ * W * (Δ ^ p * x * (Δ ^ p)⁻¹)) := by
  have h₁ := Submonoid.mul_mem _ hxz (h.zpow_conj_mem p hx)
  have e : (Δ ^ p)⁻¹ * ((Δ ^ p * x * (Δ ^ p)⁻¹)⁻¹ * W * (Δ ^ p * x * (Δ ^ p)⁻¹)) =
      x⁻¹ * ((Δ ^ p)⁻¹ * W) * (Δ ^ p * x * (Δ ^ p)⁻¹) := by
    generalize Δ ^ p = D
    group
  unfold Le
  rw [e]
  exact h₁

/-- A cycling does not raise the supremum: if `Δ ^ p` is a prefix of `W`, `W` is a prefix of
`Δ ^ q` and `x` is a greatest lower bound of `(Δ ^ p)⁻¹ * W` and `Δ`, then the conjugate of
`W` by `Δ ^ p * x * (Δ ^ p)⁻¹` is a prefix of `Δ ^ q`. -/
theorem cycling_le_zpow (h : Hyp S Δ ℓ) {W x : G} {p q : ℤ} (hp : Le S (Δ ^ p) W)
    (hq : Le S W (Δ ^ q)) (hx : IsMeet S ((Δ ^ p)⁻¹ * W) Δ x) :
    Le S ((Δ ^ p * x * (Δ ^ p)⁻¹)⁻¹ * W * (Δ ^ p * x * (Δ ^ p)⁻¹)) (Δ ^ q) := by
  have hz : (Δ ^ p)⁻¹ * W ∈ Submonoid.closure S := hp
  have hxP : x ∈ Submonoid.closure S := hx.mem hz h.delta_mem
  -- `z = (Δ ^ p)⁻¹ * W` is a prefix of `Δ ^ (q - p)`
  have hzr : Le S ((Δ ^ p)⁻¹ * W) (Δ ^ (q - p)) := by
    have := hq.mul_left (Δ ^ p)⁻¹
    rwa [← zpow_neg, ← zpow_add, neg_add_eq_sub, zpow_neg] at this
  have hr : 0 ≤ q - p := by
    by_contra hneg
    have h₁ := h.len_le_of_le hzr
    have h₂ := (h.len_nonneg hz).1
    rw [h.len_zpow] at h₁
    have h₃ := h.len_delta_pos
    nlinarith
  rcases hr.eq_or_lt with hr0 | hrpos
  · -- `W = Δ ^ p`, the cycling is trivial
    rw [← hr0, zpow_zero] at hzr
    have hz1 : (Δ ^ p)⁻¹ * W = 1 := h.le_antisymm hzr ((one_le_iff _).2 hz)
    have hx1 : x = 1 := by
      have := hx.1
      rw [hz1] at this
      exact h.le_antisymm this ((one_le_iff _).2 hxP)
    subst hx1
    simpa using hq
  · -- the head is removed, and a simple element is appended
    have hk : 0 ≤ q - p - 1 := by omega
    have hzk : Le S ((Δ ^ p)⁻¹ * W) (x * Δ ^ (q - p - 1)) :=
      h.le_mul_zpow_of_isMeet hx hk (by rwa [sub_add_cancel])
    -- `x⁻¹ * z ≼ Δ ^ (q - p - 1)`
    have h₁ : Le S (x⁻¹ * ((Δ ^ p)⁻¹ * W)) (Δ ^ (q - p - 1)) := by
      simpa using hzk.mul_left x⁻¹
    -- `Δ ^ p * x * (Δ ^ p)⁻¹ ≼ Δ`
    have h₂ : Le S (Δ ^ p * x * (Δ ^ p)⁻¹) Δ := by
      have := h.le_conj_zpow hx.2.1 p
      rwa [zpow_mul_delta_mul_inv] at this
    have h₃ : Le S (x⁻¹ * ((Δ ^ p)⁻¹ * W) * (Δ ^ p * x * (Δ ^ p)⁻¹))
        (Δ ^ (q - p - 1) * Δ) :=
      (h₂.mul_left _).trans (h.le_mul_delta h₁)
    have h₄ := h₃.mul_left (Δ ^ p)
    have e₁ : Δ ^ p * (Δ ^ (q - p - 1) * Δ) = Δ ^ q := by
      rw [← zpow_add_one, ← zpow_add]
      congr 1
      ring
    have e₂ : Δ ^ p * (x⁻¹ * ((Δ ^ p)⁻¹ * W) * (Δ ^ p * x * (Δ ^ p)⁻¹)) =
        (Δ ^ p * x * (Δ ^ p)⁻¹)⁻¹ * W * (Δ ^ p * x * (Δ ^ p)⁻¹) := by
      generalize Δ ^ p = D
      group
    rwa [e₁, e₂] at h₄

/-- **The step of ElRifai and Morton.** Let `Δ ^ p` be a prefix of `W` but `Δ ^ (p + 1)` not,
let `x` be a greatest lower bound of `(Δ ^ p)⁻¹ * W` and `Δ`, and let
`s = Δ ^ p * x * (Δ ^ p)⁻¹` be the conjugator of the cycling. If a positive `a` conjugates `W`
to an element `a * W * a⁻¹` having `Δ ^ (p + 1)` as a prefix, then `Δ⁻¹ * a * s` is positive,
strictly shorter than `a`, and conjugates the cycled element `s⁻¹ * W * s` to an element
having `Δ ^ (p + 1)` as a prefix. -/
theorem cycling_step (h : Hyp S Δ ℓ) {W x a : G} {p : ℤ} (hp : Le S (Δ ^ p) W)
    (hp' : ¬ Le S (Δ ^ (p + 1)) W) (hx : IsMeet S ((Δ ^ p)⁻¹ * W) Δ x)
    (ha : a ∈ Submonoid.closure S) (haW : Le S (Δ ^ (p + 1)) (a * W * a⁻¹)) :
    Δ⁻¹ * a * (Δ ^ p * x * (Δ ^ p)⁻¹) ∈ Submonoid.closure S ∧
      ℓ (Δ⁻¹ * a * (Δ ^ p * x * (Δ ^ p)⁻¹)) < ℓ a ∧
      Le S (Δ ^ (p + 1)) ((Δ⁻¹ * a * (Δ ^ p * x * (Δ ^ p)⁻¹)) *
        ((Δ ^ p * x * (Δ ^ p)⁻¹)⁻¹ * W * (Δ ^ p * x * (Δ ^ p)⁻¹)) *
        (Δ⁻¹ * a * (Δ ^ p * x * (Δ ^ p)⁻¹))⁻¹) := by
  have hz : (Δ ^ p)⁻¹ * W ∈ Submonoid.closure S := hp
  -- `b = (Δ ^ p)⁻¹ * a * Δ ^ p` is positive
  have hb : (Δ ^ p)⁻¹ * a * Δ ^ p ∈ Submonoid.closure S := by
    have := h.zpow_conj_mem (-p) ha
    simpa [zpow_neg] using this
  -- `Δ ≼ b * z`
  have h₁ : Le S Δ ((Δ ^ p)⁻¹ * a * Δ ^ p * ((Δ ^ p)⁻¹ * W)) := by
    have h₁₁ := haW.mul_left (Δ ^ p)⁻¹
    have h₁₂ : Le S ((Δ ^ p)⁻¹ * (a * W * a⁻¹)) ((Δ ^ p)⁻¹ * (a * W * a⁻¹) * a) :=
      le_mul_of_mem _ ha
    have e₁ : (Δ ^ p)⁻¹ * Δ ^ (p + 1) = Δ := by
      rw [zpow_add_one, inv_mul_cancel_left]
    have e₂ : (Δ ^ p)⁻¹ * (a * W * a⁻¹) * a = (Δ ^ p)⁻¹ * a * Δ ^ p * ((Δ ^ p)⁻¹ * W) := by
      generalize Δ ^ p = D
      group
    rw [e₁] at h₁₁
    rw [e₂] at h₁₂
    exact h₁₁.trans h₁₂
  -- `Δ ≼ b * Δ`, hence `Δ ≼ b * x`
  have h₂ : Le S Δ ((Δ ^ p)⁻¹ * a * Δ ^ p * x) :=
    (hx.mul_left _).2.2 Δ h₁ (h.delta_le_mul_delta hb)
  -- conjugate back by `Δ ^ p`
  have h₃ : Le S Δ (a * (Δ ^ p * x * (Δ ^ p)⁻¹)) := by
    have := h.le_conj_zpow h₂ p
    rw [zpow_mul_delta_mul_inv] at this
    have e : Δ ^ p * ((Δ ^ p)⁻¹ * a * Δ ^ p * x) * (Δ ^ p)⁻¹ = a * (Δ ^ p * x * (Δ ^ p)⁻¹) := by
      generalize Δ ^ p = D
      group
    rwa [e] at this
  have hmem : Δ⁻¹ * a * (Δ ^ p * x * (Δ ^ p)⁻¹) ∈ Submonoid.closure S := by
    have : Δ⁻¹ * (a * (Δ ^ p * x * (Δ ^ p)⁻¹)) ∈ Submonoid.closure S := h₃
    simpa [mul_assoc] using this
  refine ⟨hmem, ?_, ?_⟩
  · -- the length drops because `x ≠ Δ`
    have hxΔ : x ≠ Δ := by
      intro hxe
      apply hp'
      have := hx.1.mul_left (Δ ^ p)
      rwa [hxe, mul_inv_cancel_left, ← zpow_add_one] at this
    have hlen : ℓ x < ℓ Δ := by
      by_contra hge
      exact hxΔ (h.eq_of_le_of_len_le hx.2.1 (not_lt.mp hge))
    rw [h.len_mul, h.len_mul, h.len_inv, h.len_conj]
    linarith
  · have := h.zpow_le_conj_zpow haW (-1)
    have e : Δ⁻¹ * a * (Δ ^ p * x * (Δ ^ p)⁻¹) *
        ((Δ ^ p * x * (Δ ^ p)⁻¹)⁻¹ * W * (Δ ^ p * x * (Δ ^ p)⁻¹)) *
        (Δ⁻¹ * a * (Δ ^ p * x * (Δ ^ p)⁻¹))⁻¹ =
        Δ ^ (-1 : ℤ) * (a * W * a⁻¹) * (Δ ^ (-1 : ℤ))⁻¹ := by
      rw [zpow_neg_one]
      generalize Δ ^ p = D
      group
    rwa [e]

/-! ### Decycling -/

/-- A decycling does not raise the supremum: if `W` is a prefix of `Δ ^ q` and `f⁻¹ * Δ` is a
greatest lower bound of `W⁻¹ * Δ ^ q` and `Δ`, then `f * W * f⁻¹` is a prefix of `Δ ^ q`. -/
theorem decycling_le_zpow (h : Hyp S Δ ℓ) {W f : G} {q : ℤ} (hq : Le S W (Δ ^ q))
    (hf : IsMeet S (W⁻¹ * Δ ^ q) Δ (f⁻¹ * Δ)) : Le S (f * W * f⁻¹) (Δ ^ q) := by
  have hw : W⁻¹ * Δ ^ q ∈ Submonoid.closure S := hq
  have he : f⁻¹ * Δ ∈ Submonoid.closure S := hf.mem hw h.delta_mem
  -- `W * f⁻¹ ≼ Δ ^ (q - 1)`
  have h₁ : Le S (W * f⁻¹) (Δ ^ (q - 1)) := by
    have := h.le_mul_delta_inv (hf.1.mul_left W)
    rw [mul_inv_cancel_left] at this
    have e₁ : W * (f⁻¹ * Δ) * Δ⁻¹ = W * f⁻¹ := by group
    have e₂ : Δ ^ q * Δ⁻¹ = Δ ^ (q - 1) := by rw [zpow_sub_one]
    rwa [e₁, e₂] at this
  -- `f * Δ ^ (q - 1) ≼ Δ ^ q`
  have h₂ : Le S (f * Δ ^ (q - 1)) (Δ ^ q) := by
    have hfΔ : Le S f Δ := he
    have := h.le_mul_zpow hfΔ (q - 1)
    rwa [← zpow_one_add, add_sub_cancel] at this
  have := (h₁.mul_left f).trans h₂
  simpa [mul_assoc] using this

/-- If `f⁻¹ * Δ` is a positive prefix of `Δ`, then `f` is positive. -/
theorem mem_of_inv_mul_delta_le (h : Hyp S Δ ℓ) {f : G} (hf : Le S (f⁻¹ * Δ) Δ) :
    f ∈ Submonoid.closure S := by
  have h₂ : (f⁻¹ * Δ)⁻¹ * Δ ∈ Submonoid.closure S := hf
  have h₃ := h.conj_mem' h₂
  have e : Δ * ((f⁻¹ * Δ)⁻¹ * Δ) * Δ⁻¹ = f := by group
  rwa [e] at h₃

/-- A decycling does not lower the infimum: if `Δ ^ p` is a prefix of `W`, `W` is a prefix of
`Δ ^ q` and `f⁻¹ * Δ` is a greatest lower bound of `W⁻¹ * Δ ^ q` and `Δ`, then `Δ ^ p` is a
prefix of `f * W * f⁻¹`. -/
theorem zpow_le_decycling (h : Hyp S Δ ℓ) {W f : G} {p q : ℤ} (hp : Le S (Δ ^ p) W)
    (hq : Le S W (Δ ^ q)) (hf : IsMeet S (W⁻¹ * Δ ^ q) Δ (f⁻¹ * Δ)) :
    Le S (Δ ^ p) (f * W * f⁻¹) := by
  have hz : (Δ ^ p)⁻¹ * W ∈ Submonoid.closure S := hp
  have hw : W⁻¹ * Δ ^ q ∈ Submonoid.closure S := hq
  have he : f⁻¹ * Δ ∈ Submonoid.closure S := hf.mem hw h.delta_mem
  have hfP : f ∈ Submonoid.closure S := h.mem_of_inv_mul_delta_le hf.2.1
  -- `z * w = Δ ^ (q - p)` for `z = (Δ ^ p)⁻¹ * W` and `w = W⁻¹ * Δ ^ q`
  have hzw : (Δ ^ p)⁻¹ * W * (W⁻¹ * Δ ^ q) = Δ ^ (q - p) := by
    rw [mul_assoc, mul_inv_cancel_left, ← zpow_neg, ← zpow_add, neg_add_eq_sub]
  have hr : 0 ≤ q - p := by
    by_contra hneg
    have h₁ := (h.len_nonneg (Submonoid.mul_mem _ hz hw)).1
    rw [hzw, h.len_zpow] at h₁
    have h₃ := h.len_delta_pos
    nlinarith
  -- `Δ ^ p ≼ f * Δ ^ p`
  have hfp : Le S (Δ ^ p) (f * Δ ^ p) := by
    have := h.zpow_conj_mem (-p) hfP
    simpa [Le, zpow_neg, mul_assoc] using this
  rcases hr.eq_or_lt with hr0 | hrpos
  · -- `W = Δ ^ p`
    have hz1 : (Δ ^ p)⁻¹ * W = 1 := by
      refine h.le_antisymm ?_ ((one_le_iff _).2 hz)
      have e : ((Δ ^ p)⁻¹ * W)⁻¹ * 1 = W⁻¹ * Δ ^ q * (Δ ^ (q - p))⁻¹ := by
        rw [zpow_sub]
        group
      unfold Le
      rw [e, ← hr0]
      simpa using hw
    have hW : W = Δ ^ p := by
      have := congrArg (fun t => Δ ^ p * t) hz1
      simpa using this
    have hqp : q = p := by omega
    have he1 : f⁻¹ * Δ = 1 := by
      have h₁ := hf.1
      rw [hW, hqp, inv_mul_cancel] at h₁
      exact h.le_antisymm h₁ ((one_le_iff _).2 he)
    have hfΔ : f = Δ := by
      have := congrArg (fun t => f * t) he1
      simpa using this.symm
    rw [hW, hfΔ]
    have e : Δ * Δ ^ p * Δ⁻¹ = Δ ^ p := by group
    rw [e]
    exact Le.refl _
  · -- it is enough to show `Δ ^ p ≼ W * f⁻¹`
    suffices hkey : Le S (Δ ^ p) (W * f⁻¹) by
      have := hfp.trans (hkey.mul_left f)
      simpa [mul_assoc] using this
    have hk : 0 ≤ q - p - 1 := by omega
    -- `w ≼ Δ ^ (q - p)`
    have hwr : Le S (W⁻¹ * Δ ^ q) (Δ ^ (q - p - 1 + 1)) := by
      have := h.zpow_conj_mem (-(q - p)) hz
      have e : (W⁻¹ * Δ ^ q)⁻¹ * Δ ^ (q - p - 1 + 1) =
          Δ ^ (-(q - p)) * ((Δ ^ p)⁻¹ * W) * (Δ ^ (-(q - p)))⁻¹ := by
        rw [sub_add_cancel, zpow_neg, zpow_sub]
        group
      unfold Le
      rw [e]
      exact this
    have h₁ : Le S (W⁻¹ * Δ ^ q) (f⁻¹ * Δ * Δ ^ (q - p - 1)) :=
      h.le_mul_zpow_of_isMeet hf hk hwr
    -- `Δ ^ (q - p) ≼ z * e * Δ ^ (q - p - 1)`
    have h₂ := h₁.mul_left ((Δ ^ p)⁻¹ * W)
    rw [hzw] at h₂
    -- `Δ ≼ z * e`
    have h₃ := h.le_mul_zpow h₂ (-(q - p - 1))
    have e₃ : Δ ^ (q - p) * Δ ^ (-(q - p - 1)) = Δ := by
      rw [← zpow_add]
      have : q - p + -(q - p - 1) = 1 := by ring
      rw [this, zpow_one]
    have e₄ : (Δ ^ p)⁻¹ * W * (f⁻¹ * Δ * Δ ^ (q - p - 1)) * Δ ^ (-(q - p - 1)) =
        (Δ ^ p)⁻¹ * W * (f⁻¹ * Δ) := by
      rw [zpow_neg]
      group
    rw [e₃, e₄] at h₃
    -- `Δ ^ (p + 1) ≼ W * e`, then `Δ ^ p ≼ W * e * Δ⁻¹ = W * f⁻¹`
    have h₄ := h.le_mul_delta_inv (h₃.mul_left (Δ ^ p))
    have e₅ : Δ ^ p * Δ * Δ⁻¹ = Δ ^ p := by group
    have e₆ : Δ ^ p * ((Δ ^ p)⁻¹ * W * (f⁻¹ * Δ)) * Δ⁻¹ = W * f⁻¹ := by group
    rwa [e₅, e₆] at h₄

/-- **The step of ElRifai and Morton for decycling.** Let `W` be a prefix of `Δ ^ q` but not
of `Δ ^ (q - 1)`, and let `f⁻¹ * Δ` be a greatest lower bound of `W⁻¹ * Δ ^ q` and `Δ`, so
that `f * W * f⁻¹` is the decycled element. If a positive `a` conjugates `W` to a prefix
`a * W * a⁻¹` of `Δ ^ (q - 1)`, then `a * f⁻¹` is positive, strictly shorter than `a`, and
conjugates the decycled element to the same element `a * W * a⁻¹`. -/
theorem decycling_step (h : Hyp S Δ ℓ) {W f a : G} {q : ℤ}
    (hq' : ¬ Le S W (Δ ^ (q - 1))) (hf : IsMeet S (W⁻¹ * Δ ^ q) Δ (f⁻¹ * Δ))
    (ha : a ∈ Submonoid.closure S) (haW : Le S (a * W * a⁻¹) (Δ ^ (q - 1))) :
    a * f⁻¹ ∈ Submonoid.closure S ∧ ℓ (a * f⁻¹) < ℓ a ∧
      a * f⁻¹ * (f * W * f⁻¹) * (a * f⁻¹)⁻¹ = a * W * a⁻¹ := by
  -- `Δ ≼ a * w` for `w = W⁻¹ * Δ ^ q`
  have hu : (a * W * a⁻¹)⁻¹ * Δ ^ (q - 1) ∈ Submonoid.closure S := haW
  have hb : Δ ^ (-(q - 1)) * a * (Δ ^ (-(q - 1)))⁻¹ ∈ Submonoid.closure S :=
    h.zpow_conj_mem (-(q - 1)) ha
  have hΔq : Δ ^ q = Δ ^ (q - 1) * Δ := by rw [← zpow_add_one, sub_add_cancel]
  have e : a * (W⁻¹ * Δ ^ q) = (a * W * a⁻¹)⁻¹ * Δ ^ (q - 1) *
      (Δ ^ (-(q - 1)) * a * (Δ ^ (-(q - 1)))⁻¹) * Δ := by
    rw [hΔq, zpow_neg]
    generalize Δ ^ (q - 1) = E
    group
  have h₁ : Le S Δ (a * (W⁻¹ * Δ ^ q)) := by
    rw [e]
    exact h.delta_le_mul_delta (Submonoid.mul_mem _ hu hb)
  -- hence `Δ ≼ a * (f⁻¹ * Δ)`
  have h₂ : Le S Δ (a * (f⁻¹ * Δ)) := (hf.mul_left a).2.2 Δ h₁ (h.delta_le_mul_delta ha)
  have hmem : a * f⁻¹ ∈ Submonoid.closure S := by
    have h₃ : Δ⁻¹ * (a * (f⁻¹ * Δ)) ∈ Submonoid.closure S := h₂
    have h₄ := h.conj_mem' h₃
    have e' : Δ * (Δ⁻¹ * (a * (f⁻¹ * Δ))) * Δ⁻¹ = a * f⁻¹ := by group
    rwa [e'] at h₄
  refine ⟨hmem, ?_, by group⟩
  -- the length drops because `f⁻¹ * Δ ≠ Δ`
  have hne : f⁻¹ * Δ ≠ Δ := by
    intro heq
    apply hq'
    have := h.le_mul_delta_inv (hf.1.mul_left W)
    rw [heq, mul_inv_cancel_left, mul_inv_cancel_right, ← zpow_sub_one] at this
    exact this
  have hlen : ℓ (f⁻¹ * Δ) < ℓ Δ := by
    by_contra hge
    exact hne (h.eq_of_le_of_len_le hf.2.1 (not_lt.mp hge))
  rw [h.len_mul, h.len_inv] at hlen
  rw [h.len_mul, h.len_inv]
  linarith

end Hyp

/-! ### Sequences of cyclings and of decyclings -/

/-- `W'` is the cycling of `W`: the conjugate of `W` by `Δ ^ p * x * (Δ ^ p)⁻¹`, where `p` is
the infimum of `W` and `x` is a greatest lower bound of `(Δ ^ p)⁻¹ * W` and `Δ`, that is,
the first factor of the left normal form of the positive part of `W`. -/
def IsCyclingStep (S : Set G) (Δ : G) (W W' : G) : Prop :=
  ∃ x, IsMeet S ((Δ ^ Garside.inf S Δ W)⁻¹ * W) Δ x ∧
    W' = (Δ ^ Garside.inf S Δ W * x * (Δ ^ Garside.inf S Δ W)⁻¹)⁻¹ * W *
      (Δ ^ Garside.inf S Δ W * x * (Δ ^ Garside.inf S Δ W)⁻¹)

/-- `W'` is the decycling of `W`: the conjugate `f * W * f⁻¹`, where `f⁻¹ * Δ` is a greatest
lower bound of `W⁻¹ * Δ ^ q` and `Δ` for the supremum `q` of `W`, that is, `f` is the last
factor of the left normal form of `W`. -/
def IsDecyclingStep (S : Set G) (Δ : G) (W W' : G) : Prop :=
  ∃ f, IsMeet S (W⁻¹ * Δ ^ Garside.sup S Δ W) Δ (f⁻¹ * Δ) ∧ W' = f * W * f⁻¹

/-- The cycling of an element is conjugate to it. -/
theorem IsCyclingStep.isConj {W W' : G} (hs : IsCyclingStep S Δ W W') : IsConj W W' := by
  obtain ⟨x, -, rfl⟩ := hs
  exact isConj_iff.mpr ⟨_, by rw [inv_inv]⟩

/-- The decycling of an element is conjugate to it. -/
theorem IsDecyclingStep.isConj {W W' : G} (hs : IsDecyclingStep S Δ W W') : IsConj W W' := by
  obtain ⟨f, -, rfl⟩ := hs
  exact isConj_iff.mpr ⟨f, rfl⟩

namespace Hyp

/-- Every element has a cycling. -/
theorem exists_isCyclingStep (h : Hyp S Δ ℓ) (W : G) : ∃ W', IsCyclingStep S Δ W W' := by
  obtain ⟨x, hx⟩ := h.exists_isMeet ((Δ ^ Garside.inf S Δ W)⁻¹ * W) Δ
  exact ⟨_, x, hx, rfl⟩

/-- Every element has a decycling. -/
theorem exists_isDecyclingStep (h : Hyp S Δ ℓ) (W : G) : ∃ W', IsDecyclingStep S Δ W W' := by
  obtain ⟨e, he⟩ := h.exists_isMeet (W⁻¹ * Δ ^ Garside.sup S Δ W) Δ
  refine ⟨_, Δ * e⁻¹, ?_, rfl⟩
  have : (Δ * e⁻¹)⁻¹ * Δ = e := by group
  rwa [this]

/-- The cycling of an element is unique. -/
theorem isCyclingStep_unique (h : Hyp S Δ ℓ) {W W₁ W₂ : G} (h₁ : IsCyclingStep S Δ W W₁)
    (h₂ : IsCyclingStep S Δ W W₂) : W₁ = W₂ := by
  obtain ⟨x₁, hx₁, rfl⟩ := h₁
  obtain ⟨x₂, hx₂, rfl⟩ := h₂
  rw [h.isMeet_unique hx₁ hx₂]

/-- The decycling of an element is unique. -/
theorem isDecyclingStep_unique (h : Hyp S Δ ℓ) {W W₁ W₂ : G} (h₁ : IsDecyclingStep S Δ W W₁)
    (h₂ : IsDecyclingStep S Δ W W₂) : W₁ = W₂ := by
  obtain ⟨f₁, hf₁, rfl⟩ := h₁
  obtain ⟨f₂, hf₂, rfl⟩ := h₂
  have := h.isMeet_unique hf₁ hf₂
  have hf : f₁ = f₂ := by
    have := mul_right_cancel this
    exact inv_injective this
  rw [hf]

/-- A cycling does not lower the infimum. -/
theorem inf_le_of_isCyclingStep (h : Hyp S Δ ℓ) {W W' : G} (hs : IsCyclingStep S Δ W W') :
    Garside.inf S Δ W ≤ Garside.inf S Δ W' := by
  obtain ⟨x, hx, rfl⟩ := hs
  have hz := h.inf_mem W
  exact h.le_inf_iff.2 (h.zpow_le_cycling (hx.mem hz h.delta_mem) hx.1)

/-- A cycling does not raise the supremum. -/
theorem sup_le_of_isCyclingStep (h : Hyp S Δ ℓ) {W W' : G} (hs : IsCyclingStep S Δ W W') :
    Garside.sup S Δ W' ≤ Garside.sup S Δ W := by
  obtain ⟨x, hx, rfl⟩ := hs
  exact h.sup_le_iff.2 (h.cycling_le_zpow (h.inf_mem W) (h.sup_mem W) hx)

/-- A decycling does not lower the infimum. -/
theorem inf_le_of_isDecyclingStep (h : Hyp S Δ ℓ) {W W' : G} (hs : IsDecyclingStep S Δ W W') :
    Garside.inf S Δ W ≤ Garside.inf S Δ W' := by
  obtain ⟨f, hf, rfl⟩ := hs
  exact h.le_inf_iff.2 (h.zpow_le_decycling (h.inf_mem W) (h.sup_mem W) hf)

/-- A decycling does not raise the supremum. -/
theorem sup_le_of_isDecyclingStep (h : Hyp S Δ ℓ) {W W' : G} (hs : IsDecyclingStep S Δ W W') :
    Garside.sup S Δ W' ≤ Garside.sup S Δ W := by
  obtain ⟨f, hf, rfl⟩ := hs
  exact h.sup_le_iff.2 (h.decycling_le_zpow (h.sup_mem W) hf)

end Hyp

/-- The terms of a sequence of cyclings are conjugate to the first one. -/
theorem isConj_of_cycling {c : ℕ → G} (hc : ∀ k, IsCyclingStep S Δ (c k) (c (k + 1))) (k : ℕ) :
    IsConj (c 0) (c k) := by
  induction k with
  | zero => exact IsConj.refl _
  | succ k ih => exact ih.trans (hc k).isConj

/-- The terms of a sequence of decyclings are conjugate to the first one. -/
theorem isConj_of_decycling {d : ℕ → G} (hd : ∀ k, IsDecyclingStep S Δ (d k) (d (k + 1)))
    (k : ℕ) : IsConj (d 0) (d k) := by
  induction k with
  | zero => exact IsConj.refl _
  | succ k ih => exact ih.trans (hd k).isConj

namespace Hyp

/-- Along a sequence of cyclings the infimum does not decrease. -/
theorem inf_mono_of_cycling (h : Hyp S Δ ℓ) {c : ℕ → G}
    (hc : ∀ k, IsCyclingStep S Δ (c k) (c (k + 1))) :
    Monotone fun k => Garside.inf S Δ (c k) :=
  monotone_nat_of_le_succ fun k => h.inf_le_of_isCyclingStep (hc k)

/-- Along a sequence of cyclings the supremum does not increase. -/
theorem sup_anti_of_cycling (h : Hyp S Δ ℓ) {c : ℕ → G}
    (hc : ∀ k, IsCyclingStep S Δ (c k) (c (k + 1))) :
    Antitone fun k => Garside.sup S Δ (c k) :=
  antitone_nat_of_succ_le fun k => h.sup_le_of_isCyclingStep (hc k)

/-- Along a sequence of decyclings the infimum does not decrease. -/
theorem inf_mono_of_decycling (h : Hyp S Δ ℓ) {d : ℕ → G}
    (hd : ∀ k, IsDecyclingStep S Δ (d k) (d (k + 1))) :
    Monotone fun k => Garside.inf S Δ (d k) :=
  monotone_nat_of_le_succ fun k => h.inf_le_of_isDecyclingStep (hd k)

/-- Along a sequence of decyclings the supremum does not increase. -/
theorem sup_anti_of_decycling (h : Hyp S Δ ℓ) {d : ℕ → G}
    (hd : ∀ k, IsDecyclingStep S Δ (d k) (d (k + 1))) :
    Antitone fun k => Garside.sup S Δ (d k) :=
  antitone_nat_of_succ_le fun k => h.sup_le_of_isDecyclingStep (hd k)

/-- If a positive element of length at most `n` conjugates the first term of a sequence of
cyclings to an element having `Δ ^ (p + 1)` as a prefix, and `Δ ^ p` is a prefix of the first
term, then `Δ ^ (p + 1)` is a prefix of one of the first `n + 1` terms. -/
theorem exists_zpow_le_of_cycling (h : Hyp S Δ ℓ) (n : ℕ) :
    ∀ c : ℕ → G, (∀ k, IsCyclingStep S Δ (c k) (c (k + 1))) → ∀ (p : ℤ) (a : G),
      a ∈ Submonoid.closure S → ℓ a ≤ n → Le S (Δ ^ p) (c 0) →
      Le S (Δ ^ (p + 1)) (a * c 0 * a⁻¹) → ∃ k, k ≤ n ∧ Le S (Δ ^ (p + 1)) (c k) := by
  induction n with
  | zero =>
    intro c _ p a ha hl _ haW
    have ha1 : a = 1 := (h.len_nonneg ha).2 (_root_.le_antisymm (by simpa using hl) (h.len_nonneg ha).1)
    rw [ha1] at haW
    exact ⟨0, le_rfl, by simpa using haW⟩
  | succ n ih =>
    intro c hc p a ha hl hp haW
    by_cases hge : Le S (Δ ^ (p + 1)) (c 0)
    · exact ⟨0, Nat.zero_le _, hge⟩
    · have hinf : Garside.inf S Δ (c 0) = p := by
        have h₁ : p ≤ Garside.inf S Δ (c 0) := h.le_inf_iff.2 hp
        have h₂ : ¬ p + 1 ≤ Garside.inf S Δ (c 0) := fun h' => hge (h.le_inf_iff.1 h')
        omega
      obtain ⟨x, hx, hc1⟩ := hc 0
      rw [hinf] at hx hc1
      obtain ⟨hmem, hlen, hle⟩ := h.cycling_step hp hge hx ha haW
      have hp1 : Le S (Δ ^ p) (c (0 + 1)) := by
        rw [hc1]
        exact h.zpow_le_cycling (hx.mem hp h.delta_mem) hx.1
      rw [← hc1] at hle
      have hl' : ℓ (Δ⁻¹ * a * (Δ ^ p * x * (Δ ^ p)⁻¹)) ≤ n := by
        push_cast at hl
        linarith
      obtain ⟨k, hk, hk'⟩ := ih (fun k => c (k + 1)) (fun k => hc (k + 1)) p _ hmem hl' hp1 hle
      exact ⟨k + 1, by omega, hk'⟩

/-- **ElRifai–Morton, cycling.** If some conjugate of the first term of a sequence of
cyclings has a greater infimum, then some term of the sequence has a greater infimum. -/
theorem exists_inf_lt_of_cycling (h : Hyp S Δ ℓ) {c : ℕ → G}
    (hc : ∀ k, IsCyclingStep S Δ (c k) (c (k + 1))) {V : G} (hV : IsConj (c 0) V)
    (hlt : Garside.inf S Δ (c 0) < Garside.inf S Δ V) :
    ∃ k, Garside.inf S Δ (c 0) < Garside.inf S Δ (c k) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hV
  obtain ⟨j, hj, -⟩ := h.exists_pow_mul_mem_both g
  have h₁ : Le S (Δ ^ (Garside.inf S Δ (c 0) + 1)) (g * c 0 * g⁻¹) :=
    h.le_inf_iff.1 (by omega)
  have h₂ := h.zpow_le_conj_zpow h₁ (j : ℤ)
  have e : Δ ^ (j : ℤ) * (g * c 0 * g⁻¹) * (Δ ^ (j : ℤ))⁻¹ =
      Δ ^ j * g * c 0 * (Δ ^ j * g)⁻¹ := by
    rw [zpow_natCast]
    group
  rw [e] at h₂
  obtain ⟨k, -, hk⟩ := h.exists_zpow_le_of_cycling (ℓ (Δ ^ j * g)).toNat c hc _ _ hj
    (Int.self_le_toNat _) (h.inf_mem (c 0)) h₂
  refine ⟨k, ?_⟩
  have := h.le_inf_iff.2 hk
  omega

/-- **Cycling to a repetition reaches the greatest infimum.** If a term of a sequence of
cyclings occurs twice, its infimum is the greatest infimum of the conjugacy class. -/
theorem inf_le_of_cycling_repeat (h : Hyp S Δ ℓ) {c : ℕ → G}
    (hc : ∀ k, IsCyclingStep S Δ (c k) (c (k + 1))) {i j : ℕ} (hij : i < j)
    (hrep : c i = c j) {V : G} (hV : IsConj (c 0) V) :
    Garside.inf S Δ V ≤ Garside.inf S Δ (c i) := by
  -- the sequence is periodic from `i` on
  have hper : ∀ m, c (i + m) = c (j + m) := by
    intro m
    induction m with
    | zero => exact hrep
    | succ m ih =>
      have h₁ := hc (i + m)
      rw [ih] at h₁
      exact h.isCyclingStep_unique h₁ (hc (j + m))
  have hmono := h.inf_mono_of_cycling hc
  -- so the infimum stays bounded by its value at `i`
  have hbound : ∀ m, Garside.inf S Δ (c (i + m)) ≤ Garside.inf S Δ (c i) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : i + m ≤ j
      · have := hmono hm
        simp only at this
        rwa [← hrep] at this
      · have e : i + m = j + (m - (j - i)) := by omega
        rw [e, ← hper]
        exact ih _ (by omega)
  by_contra hlt
  have hconj : IsConj (c i) V := (isConj_of_cycling hc i).symm.trans hV
  obtain ⟨k, hk⟩ := h.exists_inf_lt_of_cycling (c := fun k => c (i + k))
    (fun k => hc (i + k)) hconj (not_le.mp hlt)
  exact absurd (hbound k) (not_le.mpr hk)

/-- If a positive element of length at most `n` conjugates the first term of a sequence of
decyclings to a prefix of `Δ ^ (q - 1)`, and the first term is a prefix of `Δ ^ q`, then one
of the first `n + 1` terms is a prefix of `Δ ^ (q - 1)`. -/
theorem exists_le_zpow_of_decycling (h : Hyp S Δ ℓ) (n : ℕ) :
    ∀ d : ℕ → G, (∀ k, IsDecyclingStep S Δ (d k) (d (k + 1))) → ∀ (q : ℤ) (a : G),
      a ∈ Submonoid.closure S → ℓ a ≤ n → Le S (d 0) (Δ ^ q) →
      Le S (a * d 0 * a⁻¹) (Δ ^ (q - 1)) → ∃ k, k ≤ n ∧ Le S (d k) (Δ ^ (q - 1)) := by
  induction n with
  | zero =>
    intro d _ q a ha hl _ haW
    have ha1 : a = 1 := (h.len_nonneg ha).2 (_root_.le_antisymm (by simpa using hl) (h.len_nonneg ha).1)
    rw [ha1] at haW
    exact ⟨0, le_rfl, by simpa using haW⟩
  | succ n ih =>
    intro d hd q a ha hl hq haW
    by_cases hle : Le S (d 0) (Δ ^ (q - 1))
    · exact ⟨0, Nat.zero_le _, hle⟩
    · have hsup : Garside.sup S Δ (d 0) = q := by
        have h₁ : Garside.sup S Δ (d 0) ≤ q := h.sup_le_iff.2 hq
        have h₂ : ¬ Garside.sup S Δ (d 0) ≤ q - 1 := fun h' => hle (h.sup_le_iff.1 h')
        omega
      obtain ⟨f, hf, hd1⟩ := hd 0
      rw [hsup] at hf
      obtain ⟨hmem, hlen, heq⟩ := h.decycling_step hle hf ha haW
      have hq1 : Le S (d (0 + 1)) (Δ ^ q) := by
        rw [hd1]
        exact h.decycling_le_zpow hq hf
      have hle' : Le S (a * f⁻¹ * d (0 + 1) * (a * f⁻¹)⁻¹) (Δ ^ (q - 1)) := by
        rw [hd1, heq]
        exact haW
      have hl' : ℓ (a * f⁻¹) ≤ n := by
        push_cast at hl
        linarith
      obtain ⟨k, hk, hk'⟩ := ih (fun k => d (k + 1)) (fun k => hd (k + 1)) q _ hmem hl' hq1 hle'
      exact ⟨k + 1, by omega, hk'⟩

/-- **ElRifai–Morton, decycling.** If some conjugate of the first term of a sequence of
decyclings has a smaller supremum, then some term of the sequence has a smaller supremum. -/
theorem exists_sup_lt_of_decycling (h : Hyp S Δ ℓ) {d : ℕ → G}
    (hd : ∀ k, IsDecyclingStep S Δ (d k) (d (k + 1))) {V : G} (hV : IsConj (d 0) V)
    (hlt : Garside.sup S Δ V < Garside.sup S Δ (d 0)) :
    ∃ k, Garside.sup S Δ (d k) < Garside.sup S Δ (d 0) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hV
  obtain ⟨j, hj, -⟩ := h.exists_pow_mul_mem_both g
  have h₁ : Le S (g * d 0 * g⁻¹) (Δ ^ (Garside.sup S Δ (d 0) - 1)) :=
    h.sup_le_iff.1 (by omega)
  have h₂ := h.conj_zpow_le_zpow h₁ (j : ℤ)
  have e : Δ ^ (j : ℤ) * (g * d 0 * g⁻¹) * (Δ ^ (j : ℤ))⁻¹ =
      Δ ^ j * g * d 0 * (Δ ^ j * g)⁻¹ := by
    rw [zpow_natCast]
    group
  rw [e] at h₂
  obtain ⟨k, -, hk⟩ := h.exists_le_zpow_of_decycling (ℓ (Δ ^ j * g)).toNat d hd _ _ hj
    (Int.self_le_toNat _) (h.sup_mem (d 0)) h₂
  refine ⟨k, ?_⟩
  have := h.sup_le_iff.2 hk
  omega

/-- **Decycling to a repetition reaches the least supremum.** If a term of a sequence of
decyclings occurs twice, its supremum is the least supremum of the conjugacy class. -/
theorem sup_le_of_decycling_repeat (h : Hyp S Δ ℓ) {d : ℕ → G}
    (hd : ∀ k, IsDecyclingStep S Δ (d k) (d (k + 1))) {i j : ℕ} (hij : i < j)
    (hrep : d i = d j) {V : G} (hV : IsConj (d 0) V) :
    Garside.sup S Δ (d i) ≤ Garside.sup S Δ V := by
  have hper : ∀ m, d (i + m) = d (j + m) := by
    intro m
    induction m with
    | zero => exact hrep
    | succ m ih =>
      have h₁ := hd (i + m)
      rw [ih] at h₁
      exact h.isDecyclingStep_unique h₁ (hd (j + m))
  have hanti := h.sup_anti_of_decycling hd
  have hbound : ∀ m, Garside.sup S Δ (d i) ≤ Garside.sup S Δ (d (i + m)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : i + m ≤ j
      · have := hanti hm
        simp only at this
        rwa [← hrep] at this
      · have e : i + m = j + (m - (j - i)) := by omega
        rw [e, ← hper]
        exact ih _ (by omega)
  by_contra hlt
  have hconj : IsConj (d i) V := (isConj_of_decycling hd i).symm.trans hV
  obtain ⟨k, hk⟩ := h.exists_sup_lt_of_decycling (d := fun k => d (i + k))
    (fun k => hd (i + k)) hconj (not_le.mp hlt)
  exact absurd (hbound k) (not_le.mpr hk)

/-- **Decycling an element of greatest infimum to a repetition ends in the super summit
set.** Let `d` be a sequence of decyclings whose first term has the greatest infimum of its
conjugacy class. If `d i = d j` for some `i < j`, then `d i` lies in the super summit set of
`d 0`. -/
theorem mem_superSummitSet_of_decycling_repeat (h : Hyp S Δ ℓ) {d : ℕ → G}
    (hd : ∀ k, IsDecyclingStep S Δ (d k) (d (k + 1)))
    (hmax : ∀ V, IsConj (d 0) V → Garside.inf S Δ V ≤ Garside.inf S Δ (d 0)) {i j : ℕ}
    (hij : i < j) (hrep : d i = d j) : d i ∈ Garside.superSummitSet S Δ (d 0) :=
  ⟨isConj_of_decycling hd i,
    fun V' hV' => (hmax V' hV').trans (h.inf_mono_of_decycling hd (Nat.zero_le i)),
    fun _ hV' => h.sup_le_of_decycling_repeat hd hij hrep hV'⟩

/-- **Cycling to a repetition and then decycling to a repetition ends in the super summit
set.** Let `c` be a sequence of cyclings with `c i = c j` for some `i < j`, and `d` a sequence
of decyclings starting at `c i` with `d i' = d j'` for some `i' < j'`. Then `d i'` lies in the
super summit set of `c 0`. -/
theorem mem_superSummitSet_of_repeat (h : Hyp S Δ ℓ) {c d : ℕ → G}
    (hc : ∀ k, IsCyclingStep S Δ (c k) (c (k + 1)))
    (hd : ∀ k, IsDecyclingStep S Δ (d k) (d (k + 1))) {i j i' j' : ℕ} (hij : i < j)
    (hrep : c i = c j) (hd0 : d 0 = c i) (hij' : i' < j') (hrep' : d i' = d j') :
    d i' ∈ Garside.superSummitSet S Δ (c 0) := by
  have hconj : IsConj (c 0) (d 0) := by
    rw [hd0]
    exact isConj_of_cycling hc i
  have hmem := h.mem_superSummitSet_of_decycling_repeat hd (fun V hV => by
    rw [hd0]
    exact h.inf_le_of_cycling_repeat hc hij hrep (hconj.trans hV)) hij' hrep'
  rwa [Garside.superSummitSet_eq_of_isConj S Δ hconj] at hmem

end Hyp

namespace Hyp

/-- A sequence of cyclings takes some value twice. -/
theorem exists_cycling_repeat (h : Hyp S Δ ℓ) {c : ℕ → G}
    (hc : ∀ k, IsCyclingStep S Δ (c k) (c (k + 1))) : ∃ i j, i < j ∧ c i = c j := by
  refine Set.Finite.exists_lt_map_eq_of_forall_mem (fun k => ?_)
    (h.finite_between (Garside.inf S Δ (c 0)) (Garside.sup S Δ (c 0)))
  exact ⟨h.le_inf_iff.1 (h.inf_mono_of_cycling hc (Nat.zero_le k)),
    h.sup_le_iff.1 (h.sup_anti_of_cycling hc (Nat.zero_le k))⟩

/-- A sequence of decyclings takes some value twice. -/
theorem exists_decycling_repeat (h : Hyp S Δ ℓ) {d : ℕ → G}
    (hd : ∀ k, IsDecyclingStep S Δ (d k) (d (k + 1))) : ∃ i j, i < j ∧ d i = d j := by
  refine Set.Finite.exists_lt_map_eq_of_forall_mem (fun k => ?_)
    (h.finite_between (Garside.inf S Δ (d 0)) (Garside.sup S Δ (d 0)))
  exact ⟨h.le_inf_iff.1 (h.inf_mono_of_decycling hd (Nat.zero_le k)),
    h.sup_le_iff.1 (h.sup_anti_of_decycling hd (Nat.zero_le k))⟩

/-! ### Convexity of the super summit set -/

/-- The conjugators that keep `Δ ^ r` a prefix are closed under greatest lower bounds. -/
theorem zpow_le_conj_of_isMeet (h : Hyp S Δ ℓ) {V b c d : G} {r : ℤ}
    (hb : Le S (Δ ^ r) (b⁻¹ * V * b)) (hc : Le S (Δ ^ r) (c⁻¹ * V * c))
    (hd : IsMeet S b c d) : Le S (Δ ^ r) (d⁻¹ * V * d) := by
  have hb' : Le S (b * Δ ^ r) (V * b) := by simpa [mul_assoc] using hb.mul_left b
  have hc' : Le S (c * Δ ^ r) (V * c) := by simpa [mul_assoc] using hc.mul_left c
  have h₁ := (hd.mul_left V).2.2 (d * Δ ^ r) ((h.le_mul_zpow hd.1 r).trans hb')
    ((h.le_mul_zpow hd.2.1 r).trans hc')
  simpa [mul_assoc] using h₁.mul_left d⁻¹

/-- The conjugators that keep the conjugate a prefix of `Δ ^ r` are closed under greatest
lower bounds. -/
theorem conj_le_zpow_of_isMeet (h : Hyp S Δ ℓ) {V b c d : G} {r : ℤ}
    (hb : Le S (b⁻¹ * V * b) (Δ ^ r)) (hc : Le S (c⁻¹ * V * c) (Δ ^ r))
    (hd : IsMeet S b c d) : Le S (d⁻¹ * V * d) (Δ ^ r) := by
  have hb' : Le S (V * b) (b * Δ ^ r) := by simpa [mul_assoc] using hb.mul_left b
  have hc' : Le S (V * c) (c * Δ ^ r) := by simpa [mul_assoc] using hc.mul_left c
  have h₁ := (h.isMeet_mul_zpow hd r).2.2 (V * d) ((hd.1.mul_left V).trans hb')
    ((hd.2.1.mul_left V).trans hc')
  simpa [mul_assoc] using h₁.mul_left d⁻¹

/-- Conjugation by a power of `Δ` does not change the infimum. -/
theorem inf_conj_zpow (h : Hyp S Δ ℓ) (V : G) (k : ℤ) :
    Garside.inf S Δ (Δ ^ k * V * (Δ ^ k)⁻¹) = Garside.inf S Δ V := by
  refine _root_.le_antisymm ?_ (h.le_inf_iff.2 (h.zpow_le_conj_zpow (h.inf_mem V) k))
  have := h.zpow_le_conj_zpow (h.inf_mem (Δ ^ k * V * (Δ ^ k)⁻¹)) (-k)
  have e : Δ ^ (-k) * (Δ ^ k * V * (Δ ^ k)⁻¹) * (Δ ^ (-k))⁻¹ = V := by
    rw [zpow_neg]
    group
  rw [e] at this
  exact h.le_inf_iff.2 this

/-- Conjugation by a power of `Δ` does not change the supremum. -/
theorem sup_conj_zpow (h : Hyp S Δ ℓ) (V : G) (k : ℤ) :
    Garside.sup S Δ (Δ ^ k * V * (Δ ^ k)⁻¹) = Garside.sup S Δ V := by
  refine _root_.le_antisymm (h.sup_le_iff.2 (h.conj_zpow_le_zpow (h.sup_mem V) k)) ?_
  have := h.conj_zpow_le_zpow (h.sup_mem (Δ ^ k * V * (Δ ^ k)⁻¹)) (-k)
  have e : Δ ^ (-k) * (Δ ^ k * V * (Δ ^ k)⁻¹) * (Δ ^ (-k))⁻¹ = V := by
    rw [zpow_neg]
    group
  rw [e] at this
  exact h.sup_le_iff.2 this

/-- Two elements of one super summit set have the same infimum. -/
theorem inf_eq_of_mem_superSummitSet {W V V' : G} (hV : V ∈ Garside.superSummitSet S Δ W)
    (hV' : V' ∈ Garside.superSummitSet S Δ W) : Garside.inf S Δ V = Garside.inf S Δ V' :=
  _root_.le_antisymm (hV'.2.1 V hV.1) (hV.2.1 V' hV'.1)

/-- Two elements of one super summit set have the same supremum. -/
theorem sup_eq_of_mem_superSummitSet {W V V' : G} (hV : V ∈ Garside.superSummitSet S Δ W)
    (hV' : V' ∈ Garside.superSummitSet S Δ W) : Garside.sup S Δ V = Garside.sup S Δ V' :=
  _root_.le_antisymm (hV.2.2 V' hV'.1) (hV'.2.2 V hV.1)

/-- **Convexity of the super summit set.** If `V` and its conjugate `b⁻¹ * V * b` lie in the
super summit set of `W` and `x` is a greatest lower bound of `b` and `Δ`, then the conjugate
`x⁻¹ * V * x` lies in the super summit set of `W`. -/
theorem superSummitSet_convex (h : Hyp S Δ ℓ) {W V b x : G}
    (hV : V ∈ Garside.superSummitSet S Δ W) (hb : b⁻¹ * V * b ∈ Garside.superSummitSet S Δ W)
    (hx : IsMeet S b Δ x) : x⁻¹ * V * x ∈ Garside.superSummitSet S Δ W := by
  have hconj : IsConj W (x⁻¹ * V * x) :=
    hV.1.trans (isConj_iff.mpr ⟨x⁻¹, by rw [inv_inv]⟩)
  have eΔ : Δ⁻¹ * V * Δ = Δ ^ (-1 : ℤ) * V * (Δ ^ (-1 : ℤ))⁻¹ := by
    rw [zpow_neg_one, inv_inv]
  -- the infimum
  have h₁ : Le S (Δ ^ Garside.inf S Δ V) (b⁻¹ * V * b) := by
    rw [inf_eq_of_mem_superSummitSet hV hb]
    exact h.inf_mem _
  have h₂ : Le S (Δ ^ Garside.inf S Δ V) (Δ⁻¹ * V * Δ) := by
    rw [eΔ]
    exact h.zpow_le_conj_zpow (h.inf_mem V) (-1)
  have hinf : Garside.inf S Δ V ≤ Garside.inf S Δ (x⁻¹ * V * x) :=
    h.le_inf_iff.2 (h.zpow_le_conj_of_isMeet h₁ h₂ hx)
  -- the supremum
  have h₃ : Le S (b⁻¹ * V * b) (Δ ^ Garside.sup S Δ V) := by
    rw [sup_eq_of_mem_superSummitSet hV hb]
    exact h.sup_mem _
  have h₄ : Le S (Δ⁻¹ * V * Δ) (Δ ^ Garside.sup S Δ V) := by
    rw [eΔ]
    exact h.conj_zpow_le_zpow (h.sup_mem V) (-1)
  have hsup : Garside.sup S Δ (x⁻¹ * V * x) ≤ Garside.sup S Δ V :=
    h.sup_le_iff.2 (h.conj_le_zpow_of_isMeet h₃ h₄ hx)
  exact ⟨hconj, fun V' hV' => (hV.2.1 V' hV').trans hinf,
    fun V' hV' => hsup.trans (hV.2.2 V' hV')⟩

/-! ### The super summit set as a closure under conjugation by simple elements -/

/-- A positive element other than the unit has a generator as a prefix. -/
theorem exists_gen_le {b : G} (hb : b ∈ Submonoid.closure S) (hne : b ≠ 1) :
    ∃ s ∈ S, Le S s b := by
  induction hb using Submonoid.closure_induction_left with
  | one => exact absurd rfl hne
  | mul_left s hs y hy _ => exact ⟨s, hs, le_mul_of_mem s hy⟩

/-- Conjugation by a suitable positive power of `Δ` fixes a given element. -/
theorem exists_pow_conj_eq (h : Hyp S Δ ℓ) (X : G) :
    ∃ M : ℕ, 0 < M ∧ (Δ ^ M)⁻¹ * X * Δ ^ M = X := by
  have hmem : ∀ m : ℕ, (Δ ^ m)⁻¹ * X * Δ ^ m ∈
      {V : G | (Δ ^ Garside.inf S Δ X)⁻¹ * V ∈ Submonoid.closure S ∧
        V⁻¹ * Δ ^ Garside.sup S Δ X ∈ Submonoid.closure S} := by
    intro m
    have e : (Δ ^ m)⁻¹ * X * Δ ^ m = Δ ^ (-(m : ℤ)) * X * (Δ ^ (-(m : ℤ)))⁻¹ := by
      rw [zpow_neg, zpow_natCast, inv_inv]
    rw [e]
    exact ⟨h.zpow_le_conj_zpow (h.inf_mem X) _, h.conj_zpow_le_zpow (h.sup_mem X) _⟩
  obtain ⟨m, n, hmn, heq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem hmem
    (h.finite_between (Garside.inf S Δ X) (Garside.sup S Δ X))
  refine ⟨n - m, by omega, ?_⟩
  have hn : Δ ^ n = Δ ^ (n - m) * Δ ^ m := by
    rw [← pow_add]
    congr 1
    omega
  rw [hn] at heq
  have e : (Δ ^ (n - m) * Δ ^ m)⁻¹ * X * (Δ ^ (n - m) * Δ ^ m) =
      (Δ ^ m)⁻¹ * ((Δ ^ (n - m))⁻¹ * X * Δ ^ (n - m)) * Δ ^ m := by
    group
  rw [e] at heq
  exact (mul_left_cancel (mul_right_cancel heq)).symm

/-- Conjugation by every multiple of a power of `Δ` that fixes an element fixes it. -/
theorem pow_mul_conj_eq {X : G} {M : ℕ} (hM : (Δ ^ M)⁻¹ * X * Δ ^ M = X) (k : ℕ) :
    (Δ ^ (M * k))⁻¹ * X * Δ ^ (M * k) = X := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : (Δ ^ (M * (k + 1)))⁻¹ * X * Δ ^ (M * (k + 1)) =
        (Δ ^ M)⁻¹ * ((Δ ^ (M * k))⁻¹ * X * Δ ^ (M * k)) * Δ ^ M := by
      rw [Nat.mul_succ, pow_add]
      group
    rw [e, ih, hM]

/-- Inside a super summit set, an element and its conjugate by a positive element are joined
by a chain of conjugations by simple elements, each of which keeps the infimum and the
supremum. -/
theorem reflTransGen_conj_of_mem (h : Hyp S Δ ℓ) {W : G} (n : ℕ) :
    ∀ V b : G, V ∈ Garside.superSummitSet S Δ W → b ∈ Submonoid.closure S → ℓ b ≤ n →
      b⁻¹ * V * b ∈ Garside.superSummitSet S Δ W →
      Relation.ReflTransGen (fun X Y => ∃ t ∈ Garside.simples S Δ, Y = t⁻¹ * X * t ∧
        Garside.inf S Δ Y = Garside.inf S Δ X ∧ Garside.sup S Δ Y = Garside.sup S Δ X)
        V (b⁻¹ * V * b) := by
  induction n with
  | zero =>
    intro V b _ hb hl _
    have hb1 : b = 1 := (h.len_nonneg hb).2 (_root_.le_antisymm (by simpa using hl)
      (h.len_nonneg hb).1)
    rw [hb1, inv_one, one_mul, mul_one]
  | succ n ih =>
    intro V b hV hb hl hbV
    by_cases hb1 : b = 1
    · rw [hb1, inv_one, one_mul, mul_one]
    · obtain ⟨x, hx⟩ := h.exists_isMeet b Δ
      have hxP : x ∈ Submonoid.closure S := hx.mem hb h.delta_mem
      have hxV := h.superSummitSet_convex hV hbV hx
      -- `x` is a simple element other than the unit
      have hxs : x ∈ Garside.simples S Δ := ⟨hxP, hx.2.1⟩
      have hx1 : 0 < ℓ x := by
        obtain ⟨s, hs, hsb⟩ := exists_gen_le hb hb1
        have hsx : Le S s x := hx.2.2 s hsb (h.simple s hs)
        have := h.len_le_of_le hsx
        rw [h.len_gen s hs] at this
        linarith
      -- the rest of the conjugator
      have hb' : x⁻¹ * b ∈ Submonoid.closure S := hx.1
      have hl' : ℓ (x⁻¹ * b) ≤ n := by
        rw [h.len_mul, h.len_inv]
        push_cast at hl
        linarith
      have e : (x⁻¹ * b)⁻¹ * (x⁻¹ * V * x) * (x⁻¹ * b) = b⁻¹ * V * b := by group
      have hrest := ih (x⁻¹ * V * x) (x⁻¹ * b) hxV hb' hl' (by rw [e]; exact hbV)
      rw [e] at hrest
      exact Relation.ReflTransGen.head ⟨x, hxs, rfl, inf_eq_of_mem_superSummitSet hxV hV,
        sup_eq_of_mem_superSummitSet hxV hV⟩ hrest

/-- **The super summit set is the closure of any of its elements under conjugation by simple
elements that keep the infimum and the supremum.** -/
theorem superSummitSet_eq_reflTransGen (h : Hyp S Δ ℓ) {W V : G}
    (hV : V ∈ Garside.superSummitSet S Δ W) :
    Garside.superSummitSet S Δ W =
      {V' | Relation.ReflTransGen (fun X Y => ∃ t ∈ Garside.simples S Δ, Y = t⁻¹ * X * t ∧
        Garside.inf S Δ Y = Garside.inf S Δ X ∧ Garside.sup S Δ Y = Garside.sup S Δ X)
        V V'} := by
  ext V'
  constructor
  · intro hV'
    obtain ⟨g, hg⟩ := isConj_iff.mp (hV.1.symm.trans hV'.1)
    -- a positive conjugator from `V` to a `Δ`-conjugate of `V'`
    obtain ⟨k, hk, -⟩ := h.exists_pow_mul_mem_both g⁻¹
    obtain ⟨M, hM, hMV'⟩ := h.exists_pow_conj_eq V'
    have hpos : g⁻¹ * Δ ^ (M * k) ∈ Submonoid.closure S := by
      have h₁ : Δ ^ (M * k) * g⁻¹ ∈ Submonoid.closure S := by
        have := h.pow_mul_mem (M * k - k) hk
        rw [← mul_assoc, ← pow_add] at this
        have e : M * k - k + k = M * k := by
          have : k ≤ M * k := Nat.le_mul_of_pos_left k hM
          omega
        rwa [e] at this
      have h₂ := h.zpow_conj_mem (-((M * k : ℕ) : ℤ)) h₁
      have e : Δ ^ (-((M * k : ℕ) : ℤ)) * (Δ ^ (M * k) * g⁻¹) * (Δ ^ (-((M * k : ℕ) : ℤ)))⁻¹ =
          g⁻¹ * Δ ^ (M * k) := by
        rw [zpow_neg, zpow_natCast]
        group
      rwa [e] at h₂
    have e : (g⁻¹ * Δ ^ (M * k))⁻¹ * V * (g⁻¹ * Δ ^ (M * k)) = V' := by
      have : (g⁻¹ * Δ ^ (M * k))⁻¹ * V * (g⁻¹ * Δ ^ (M * k)) =
          (Δ ^ (M * k))⁻¹ * (g * V * g⁻¹) * Δ ^ (M * k) := by group
      rw [this, hg]
      exact pow_mul_conj_eq hMV' k
    have := h.reflTransGen_conj_of_mem (ℓ (g⁻¹ * Δ ^ (M * k))).toNat V _ hV hpos
      (Int.self_le_toNat _) (by rw [e]; exact hV')
    rwa [e] at this
  · intro hV'
    induction hV' with
    | refl => exact hV
    | tail _ hstep ih =>
      obtain ⟨t, -, rfl, hinf, hsup⟩ := hstep
      exact ⟨ih.1.trans (isConj_iff.mpr ⟨t⁻¹, by rw [inv_inv]⟩),
        fun V'' hV'' => (ih.2.1 V'' hV'').trans hinf.ge,
        fun V'' hV'' => hsup.le.trans (ih.2.2 V'' hV'')⟩

/-- A conjugate of an element of a super summit set that has the same infimum and the same
supremum lies in the super summit set. -/
theorem conj_mem_superSummitSet {W X : G} (hX : X ∈ Garside.superSummitSet S Δ W) (t : G)
    (hinf : Garside.inf S Δ (t⁻¹ * X * t) = Garside.inf S Δ X)
    (hsup : Garside.sup S Δ (t⁻¹ * X * t) = Garside.sup S Δ X) :
    t⁻¹ * X * t ∈ Garside.superSummitSet S Δ W :=
  ⟨hX.1.trans (isConj_iff.mpr ⟨t⁻¹, by rw [inv_inv]⟩),
    fun V' hV' => (hX.2.1 V' hV').trans hinf.ge, fun V' hV' => hsup.le.trans (hX.2.2 V' hV')⟩

/-- **The super summit set is contained in every set that contains one of its elements `V`
and is closed under conjugation by simple elements whenever the conjugate has the infimum
and the supremum of `V`.** -/
theorem superSummitSet_subset_of_closed (h : Hyp S Δ ℓ) {W V : G}
    (hV : V ∈ Garside.superSummitSet S Δ W) {T : Set G} (hVT : V ∈ T)
    (hT : ∀ X ∈ T, ∀ t ∈ Garside.simples S Δ,
      Garside.inf S Δ (t⁻¹ * X * t) = Garside.inf S Δ V →
      Garside.sup S Δ (t⁻¹ * X * t) = Garside.sup S Δ V → t⁻¹ * X * t ∈ T) :
    Garside.superSummitSet S Δ W ⊆ T := by
  intro V' hV'
  rw [h.superSummitSet_eq_reflTransGen hV] at hV'
  have key : V' ∈ T ∧ Garside.inf S Δ V' = Garside.inf S Δ V ∧
      Garside.sup S Δ V' = Garside.sup S Δ V := by
    induction hV' with
    | refl => exact ⟨hVT, rfl, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨t, ht, rfl, hinf, hsup⟩ := hstep
      have hi := hinf.trans ih.2.1
      have hs := hsup.trans ih.2.2
      exact ⟨hT _ ih.1 t ht hi hs, hi, hs⟩
  exact key.1

/-- **The super summit set is the least set that contains one of its elements `V` and is
closed under conjugation by simple elements whenever the conjugate has the infimum and the
supremum of `V`.** -/
theorem superSummitSet_eq_sInter (h : Hyp S Δ ℓ) {W V : G}
    (hV : V ∈ Garside.superSummitSet S Δ W) :
    Garside.superSummitSet S Δ W = ⋂₀ {T : Set G | V ∈ T ∧ ∀ X ∈ T, ∀ t ∈ Garside.simples S Δ,
      Garside.inf S Δ (t⁻¹ * X * t) = Garside.inf S Δ V →
      Garside.sup S Δ (t⁻¹ * X * t) = Garside.sup S Δ V → t⁻¹ * X * t ∈ T} := by
  refine Set.Subset.antisymm (fun V' hV' T hT => h.superSummitSet_subset_of_closed hV hT.1 hT.2 hV')
    (Set.sInter_subset_of_mem ⟨hV, fun X hX t _ hinf hsup => ?_⟩)
  exact conj_mem_superSummitSet hX t (hinf.trans (inf_eq_of_mem_superSummitSet hV hX))
    (hsup.trans (sup_eq_of_mem_superSummitSet hV hX))

end Hyp

end Summit

end Garside
