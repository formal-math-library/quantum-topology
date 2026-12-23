/-
Idempotents in a ring spanned by products of homogeneous elements.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Tactic.Abel

/-!
# Idempotents in a ring spanned by products of homogeneous elements

Let the products `m a b` of elements of two graded rings, of opposite degrees, span a ring up to an
ideal. An idempotent `ε` of the first ring with local corner and an idempotent `e` of the second,
whose corner consists of scalars in degrees up to zero, give an idempotent `m ε e` whose corner is
local up to the ideal: what is not a scalar is a sum of products of negative degree, and these are
nilpotent.

* `Supplements.cornerProducts`: the products of negative degree.
* `Supplements.mem_or_sub_mem_of_isLocal`: an idempotent of the corner of `m ε e`, or its
  complement, lies in the ideal.
-/

namespace Supplements

variable {A B R : Type*} [Ring A] [Ring B] [Ring R]

/-- The sums of the products `m a b` of elements of opposite degrees that lie in the corners of two
idempotents, with the degree of `a` at most `-j`. -/
def cornerProducts (𝒜 : ℤ → AddSubgroup A) (ℬ : ℤ → AddSubgroup B) (m : A →+ B →+ R) (ε : A)
    (e : B) (j : ℕ) : AddSubgroup R :=
  AddSubgroup.closure {r | ∃ d : ℤ, d ≤ -j ∧ ∃ a ∈ 𝒜 d, ∃ b ∈ ℬ (-d),
    ε * a = a ∧ a * ε = a ∧ e * b = b ∧ b * e = b ∧ r = m a b}

section

variable {𝒜 : ℤ → AddSubgroup A} {ℬ : ℤ → AddSubgroup B} {m : A →+ B →+ R} {ε : A} {e : B}

/-- The bounds on the degrees add up in a product. -/
theorem mul_mem_cornerProducts (hm : ∀ a a' b b', m a b * m a' b' = m (a * a') (b * b'))
    (h𝒜 : ∀ {i j a a'}, a ∈ 𝒜 i → a' ∈ 𝒜 j → a * a' ∈ 𝒜 (i + j))
    (hℬ : ∀ {i j b b'}, b ∈ ℬ i → b' ∈ ℬ j → b * b' ∈ ℬ (i + j)) {i j : ℕ} {x y : R}
    (hx : x ∈ cornerProducts 𝒜 ℬ m ε e i) (hy : y ∈ cornerProducts 𝒜 ℬ m ε e j) :
    x * y ∈ cornerProducts 𝒜 ℬ m ε e (i + j) := by
  induction hx using AddSubgroup.closure_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add x x' _ _ h h' => rw [add_mul]; exact add_mem h h'
  | neg x _ h => rw [neg_mul]; exact neg_mem h
  | mem x hx =>
    obtain ⟨d, hd, a, ha, b, hb, h1, h2, h3, h4, rfl⟩ := hx
    induction hy using AddSubgroup.closure_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add x x' _ _ h h' => rw [mul_add]; exact add_mem h h'
    | neg x _ h => rw [mul_neg]; exact neg_mem h
    | mem y hy =>
      obtain ⟨d', hd', a', ha', b', hb', h1', h2', h3', h4', rfl⟩ := hy
      refine AddSubgroup.subset_closure ⟨d + d', by push_cast; omega, a * a', h𝒜 ha ha', b * b',
        by rw [neg_add]; exact hℬ hb hb', ?_, ?_, ?_, ?_, hm _ _ _ _⟩
      · rw [← mul_assoc, h1]
      · rw [mul_assoc, h2']
      · rw [← mul_assoc, h3]
      · rw [mul_assoc, h4']

/-- A larger `j` is a stronger bound. -/
theorem cornerProducts_anti {i j : ℕ} (h : i ≤ j) :
    cornerProducts 𝒜 ℬ m ε e j ≤ cornerProducts 𝒜 ℬ m ε e i :=
  AddSubgroup.closure_mono fun _ ⟨d, hd, H⟩ => ⟨d, by omega, H⟩

/-- There are no products below the lowest degree. -/
theorem eq_zero_of_mem_cornerProducts {N : ℕ} (hN : ∀ d < -(N : ℤ), 𝒜 d = ⊥) {x : R}
    (hx : x ∈ cornerProducts 𝒜 ℬ m ε e (N + 1)) : x = 0 := by
  induction hx using AddSubgroup.closure_induction with
  | zero => rfl
  | add x x' _ _ h h' => rw [h, h', add_zero]
  | neg x _ h => rw [h, neg_zero]
  | mem x hx =>
    obtain ⟨d, hd, a, ha, b, hb, -, -, -, -, rfl⟩ := hx
    rw [hN d (by push_cast at hd; omega), AddSubgroup.mem_bot] at ha
    rw [ha, map_zero, AddMonoidHom.zero_apply]

/-- The products lie in the corner of `m ε e`. -/
theorem corner_mul_of_mem_cornerProducts
    (hm : ∀ a a' b b', m a b * m a' b' = m (a * a') (b * b')) {j : ℕ} {x : R}
    (hx : x ∈ cornerProducts 𝒜 ℬ m ε e j) : m ε e * x = x ∧ x * m ε e = x := by
  induction hx using AddSubgroup.closure_induction with
  | zero => exact ⟨mul_zero _, zero_mul _⟩
  | add x x' _ _ h h' => exact ⟨by rw [mul_add, h.1, h'.1], by rw [add_mul, h.2, h'.2]⟩
  | neg x _ h => exact ⟨by rw [mul_neg, h.1], by rw [neg_mul, h.2]⟩
  | mem x hx =>
    obtain ⟨d, hd, a, ha, b, hb, h1, h2, h3, h4, rfl⟩ := hx
    exact ⟨by rw [hm, h1, h3], by rw [hm, h2, h4]⟩

/-- An idempotent of a corner that is invertible up to products of negative degree and an ideal `J`
is the identity of the corner up to `J`. -/
theorem sub_mem_of_mul_sub_mem (hm : ∀ a a' b b', m a b * m a' b' = m (a * a') (b * b'))
    (h𝒜 : ∀ {i j a a'}, a ∈ 𝒜 i → a' ∈ 𝒜 j → a * a' ∈ 𝒜 (i + j))
    (hℬ : ∀ {i j b b'}, b ∈ ℬ i → b' ∈ ℬ j → b * b' ∈ ℬ (i + j))
    {N : ℕ} (hN : ∀ d < -(N : ℤ), 𝒜 d = ⊥) (hε : ε * ε = ε) (he : e * e = e)
    {R₀ : Subring R} (hR₀ : cornerProducts 𝒜 ℬ m ε e 0 ≤ R₀.toAddSubgroup) (hc : m ε e ∈ R₀)
    {J : AddSubgroup R} (hJ : ∀ x ∈ R₀, ∀ z ∈ J, x * z ∈ J ∧ z * x ∈ J)
    {f : R} (hf : f ∈ R₀) (hff : f * f = f) (hcf : m ε e * f = f) (hfc : f * m ε e = f)
    {u s : R} (hu : u ∈ R₀) (hs : s ∈ cornerProducts 𝒜 ℬ m ε e 1)
    (h : u * f - m ε e - s ∈ J) : m ε e - f ∈ J := by
  have hcc : m ε e * m ε e = m ε e := by rw [hm, hε, he]
  have key : ∀ j : ℕ, ∃ u ∈ R₀, ∃ s ∈ cornerProducts 𝒜 ℬ m ε e (j + 1), u * f - m ε e - s ∈ J := by
    intro j
    induction j with
    | zero => exact ⟨u, hu, s, hs, h⟩
    | succ j ih =>
      obtain ⟨u, hu, s, hs, h⟩ := ih
      have hsR : s ∈ R₀ := hR₀ (cornerProducts_anti (Nat.zero_le _) hs)
      obtain ⟨h1, h2⟩ := corner_mul_of_mem_cornerProducts hm hs
      refine ⟨(m ε e - s) * u, mul_mem (sub_mem hc hsR) hu, -(s * s),
        neg_mem (cornerProducts_anti (by omega) (mul_mem_cornerProducts hm h𝒜 hℬ hs hs)), ?_⟩
      have h3 : (m ε e - s) * u * f - m ε e - -(s * s) = (m ε e - s) * (u * f - m ε e - s) := by
        simp only [sub_mul, mul_sub, hcc, h1, h2, mul_assoc]
        abel
      rw [h3]
      exact (hJ _ (sub_mem hc hsR) _ h).1
  obtain ⟨u, hu, s, hs, h⟩ := key N
  rw [eq_zero_of_mem_cornerProducts hN hs, sub_zero] at h
  have h4 : m ε e - f = -((u * f - m ε e) * (m ε e - f)) := by
    simp only [sub_mul, mul_sub, hcc, hcf, hfc, hff, mul_assoc]
    abel
  rw [h4]
  exact neg_mem (hJ _ (sub_mem hc hf) _ h).2

/-- Let the products `m a b` of elements of opposite degrees span `R₀` up to an ideal `J`. Let `ε`
be an idempotent whose corner is local in degree zero, and let the corner of `e` vanish in
negative degrees and act by scalars in degree zero. Then an idempotent of the corner of `m ε e`
lies in `J`, or its complement does. -/
theorem mem_or_sub_mem_of_isLocal (hm : ∀ a a' b b', m a b * m a' b' = m (a * a') (b * b'))
    (h𝒜 : ∀ {i j a a'}, a ∈ 𝒜 i → a' ∈ 𝒜 j → a * a' ∈ 𝒜 (i + j))
    (hℬ : ∀ {i j b b'}, b ∈ ℬ i → b' ∈ ℬ j → b * b' ∈ ℬ (i + j))
    {N : ℕ} (hN : ∀ d < -(N : ℤ), 𝒜 d = ⊥) (hε0 : ε ∈ 𝒜 0) (hε : ε * ε = ε)
    (hloc : ∀ a ∈ 𝒜 0, ε * a * ε = a →
      (∃ a' ∈ 𝒜 0, ε * a' * ε = a' ∧ a' * a = ε) ∨ ∃ a' ∈ 𝒜 0, ε * a' * ε = a' ∧ a' * (ε - a) = ε)
    (he0 : e ∈ ℬ 0) (he : e * e = e) (hneg : ∀ d < 0, ∀ b ∈ ℬ d, e * b * e = 0)
    (hzero : ∀ b ∈ ℬ 0, ∀ a ∈ 𝒜 0, ε * a * ε = a →
      ∃ a' ∈ 𝒜 0, ε * a' * ε = a' ∧ m a (e * b * e) = m a' e)
    {R₀ : Subring R} (hR₀ : ∀ d : ℤ, ∀ a ∈ 𝒜 d, ∀ b ∈ ℬ (-d), m a b ∈ R₀)
    {J : AddSubgroup R} (hJ : ∀ x ∈ R₀, ∀ z ∈ J, x * z ∈ J ∧ z * x ∈ J)
    {f : R} (hf : f ∈ R₀) (hff : f * f = f) (hcf : m ε e * f * m ε e = f)
    (hfJ : ∃ x ∈ AddSubgroup.closure {r | ∃ d : ℤ, ∃ a ∈ 𝒜 d, ∃ b ∈ ℬ (-d), r = m a b}, f - x ∈ J) :
    f ∈ J ∨ m ε e - f ∈ J := by
  have hcc : m ε e * m ε e = m ε e := by rw [hm, hε, he]
  have hc : m ε e ∈ R₀ := hR₀ 0 ε hε0 e (by rwa [neg_zero])
  have hcf' : m ε e * f = f := by rw [← hcf]; simp only [← mul_assoc, hcc]
  have hfc' : f * m ε e = f := by rw [← hcf]; simp only [mul_assoc, hcc]
  have hS : cornerProducts 𝒜 ℬ m ε e 0 ≤ R₀.toAddSubgroup :=
    (AddSubgroup.closure_le _).2 fun _ ⟨d, _, a, ha, b, hb, _, _, _, _, h⟩ => h ▸ hR₀ d a ha b hb
  have corner : ∀ {x : A}, ε * x * ε = x → ε * x = x ∧ x * ε = x := fun {x} hx =>
    ⟨by rw [← hx]; simp only [← mul_assoc, hε], by rw [← hx]; simp only [mul_assoc, hε]⟩
  -- the part of degree zero and the part of negative degree
  have split : ∀ x ∈ AddSubgroup.closure {r | ∃ d : ℤ, ∃ a ∈ 𝒜 d, ∃ b ∈ ℬ (-d), r = m a b},
      ∃ a ∈ 𝒜 0, ε * a * ε = a ∧ ∃ s ∈ cornerProducts 𝒜 ℬ m ε e 1,
        m ε e * x * m ε e = m a e + s := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | zero => exact ⟨0, zero_mem _, by simp, 0, zero_mem _, by simp⟩
    | add x x' _ _ h h' =>
      obtain ⟨a, ha, h1, s, hs, h2⟩ := h
      obtain ⟨a', ha', h1', s', hs', h2'⟩ := h'
      exact ⟨a + a', add_mem ha ha', by rw [mul_add, add_mul, h1, h1'], s + s', add_mem hs hs', by
        rw [mul_add, add_mul, h2, h2', map_add, AddMonoidHom.add_apply]; abel⟩
    | neg x _ h =>
      obtain ⟨a, ha, h1, s, hs, h2⟩ := h
      exact ⟨-a, neg_mem ha, by rw [mul_neg, neg_mul, h1], -s, neg_mem hs, by
        rw [mul_neg, neg_mul, h2, map_neg, AddMonoidHom.neg_apply]; abel⟩
    | mem x hx =>
      obtain ⟨d, a, ha, b, hb, rfl⟩ := hx
      rw [hm, hm]
      have ha' : ε * a * ε ∈ 𝒜 d := by
        have := h𝒜 (h𝒜 hε0 ha) hε0
        rwa [zero_add, add_zero] at this
      have hb' : e * b * e ∈ ℬ (-d) := by
        have := hℬ (hℬ he0 hb) he0
        rwa [zero_add, add_zero] at this
      have hεε : ε * (ε * a * ε) * ε = ε * a * ε := by
        simp only [mul_assoc, hε]
        simp only [← mul_assoc, hε]
      rcases lt_trichotomy d 0 with hd | rfl | hd
      · refine ⟨0, zero_mem _, by simp, _, AddSubgroup.subset_closure ⟨d, by push_cast; omega, _,
          ha', _, hb', (corner hεε).1, (corner hεε).2, ?_, ?_, rfl⟩, by simp⟩
        · simp only [← mul_assoc, he]
        · simp only [mul_assoc, he]
      · obtain ⟨a', ha'', h1, h2⟩ := hzero b (by rwa [neg_zero] at hb) _ ha' hεε
        exact ⟨a', ha'', h1, 0, zero_mem _, by rw [h2, add_zero]⟩
      · exact ⟨0, zero_mem _, by simp, 0, zero_mem _, by rw [hneg (-d) (by omega) b hb]; simp⟩
  obtain ⟨x, hx, hfx⟩ := hfJ
  obtain ⟨a, ha, h1, s, hs, h2⟩ := split x hx
  have hfa : f - (m a e + s) ∈ J := by
    have h3 : f - (m a e + s) = m ε e * (f - x) * m ε e := by
      rw [mul_sub, sub_mul, hcf, h2]
    rw [h3]
    exact (hJ _ hc _ (hJ _ hc _ hfx).1).2
  have hmul : ∀ a' ∈ 𝒜 0, ε * a' * ε = a' → m a' e ∈ R₀ ∧ m a' e * s ∈ cornerProducts 𝒜 ℬ m ε e 1 :=
    fun a' ha' h' => ⟨hR₀ 0 a' ha' e (by rwa [neg_zero]), by
      have h5 : m a' e ∈ cornerProducts 𝒜 ℬ m ε e 0 := AddSubgroup.subset_closure
        ⟨0, by simp, a', ha', e, by rwa [neg_zero], (corner h').1, (corner h').2, he, he, rfl⟩
      have h6 := mul_mem_cornerProducts hm h𝒜 hℬ h5 hs
      rwa [zero_add] at h6⟩
  rcases hloc a ha h1 with ⟨a', ha', h', h4⟩ | ⟨a', ha', h', h4⟩
  · refine Or.inr (sub_mem_of_mul_sub_mem hm h𝒜 hℬ hN hε he hS hc hJ hf hff hcf' hfc'
      (hmul a' ha' h').1 (hmul a' ha' h').2 ?_)
    have h5 : m a' e * f - m ε e - m a' e * s = m a' e * (f - (m a e + s)) := by
      rw [mul_sub, mul_add, hm a' a, h4, he]
      abel
    rw [h5]
    exact (hJ _ (hmul a' ha' h').1 _ hfa).1
  · have h6 := sub_mem_of_mul_sub_mem hm h𝒜 hℬ hN hε he hS hc hJ (f := m ε e - f) (sub_mem hc hf)
      (by simp only [sub_mul, mul_sub, hcc, hcf', hfc', hff]; abel)
      (by rw [mul_sub, hcc, hcf']) (by rw [sub_mul, hcc, hfc'])
      (hmul a' ha' h').1 (neg_mem (hmul a' ha' h').2) ?_
    · rw [sub_sub_cancel] at h6
      exact Or.inl h6
    · have h5 : m a' e * (m ε e - f) - m ε e - -(m a' e * s) = -(m a' e * (f - (m a e + s))) := by
        have h7 : m a' e * m ε e - m a' e * m a e = m ε e := by
          rw [hm, hm, he, ← AddMonoidHom.sub_apply, ← map_sub, ← mul_sub, h4]
        rw [mul_sub, mul_sub, mul_add]
        nth_rewrite 2 [← h7]
        abel
      rw [h5]
      exact neg_mem (hJ _ (hmul a' ha' h').1 _ hfa).1

end

end Supplements
