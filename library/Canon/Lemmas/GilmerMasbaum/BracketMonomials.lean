/-
Monomials in the brackets of vectors of a plane with every degree even.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Bracket monomials of even degrees

For vectors `(u a, v a)` of a plane write `[a b] = u a * v b - v a * u b`.  When `2` is a unit, a
product of brackets in which every index occurs an even number of times is a combination, with
the same occurrences of the indices, of products of squares of brackets and at most one triangle
`[a b] [b c] [c a]`: a walk of five brackets reduces to three times a square, a closed walk of
four to products of two squares, and two triangles to products of three squares.

These are the invariants of a classical row of colours two, which index the products of
eyeglasses and one tripod at `A = -1`.

## Main definitions

* `BracketMonomial.bracket`, `BracketMonomial.ends`, `BracketMonomial.IsStandard`

## Main results

* `BracketMonomial.monomial_mem_standardSpan`
-/

namespace BracketMonomial

variable {ι R C : Type*} [CommRing R] [CommRing C] [Algebra R C] (u v : ι → C)

/-- The bracket of two vectors. -/
def bracket (a b : ι) : C :=
  u a * v b - v a * u b

/-- The product of the brackets of a list of pairs. -/
def monomial (E : List (ι × ι)) : C :=
  (E.map fun e => bracket u v e.1 e.2).prod

/-- The occurrences of the indices in a list of pairs. -/
def ends : List (ι × ι) → Multiset ι
  | [] => 0
  | e :: E => e.1 ::ₘ e.2 ::ₘ ends E

/-- Doubled pairs, with at most one triangle. -/
def IsStandard (E : List (ι × ι)) : Prop :=
  ∃ P : List (ι × ι), E = P ++ P ∨ ∃ a b c, E = [(a, b), (b, c), (c, a)] ++ (P ++ P)

variable (R) in
/-- The span of the standard monomials with given occurrences of the indices. -/
def standardSpan (m : Multiset ι) : Submodule R C :=
  Submodule.span R {x | ∃ F, IsStandard F ∧ ends F = m ∧ monomial u v F = x}

/-- The bracket is antisymmetric. -/
theorem bracket_swap (a b : ι) : bracket u v b a = -bracket u v a b := by
  simp only [bracket]; ring

/-- The bracket of a vector with itself is zero. -/
theorem bracket_self (a : ι) : bracket u v a a = 0 := by
  simp only [bracket]; ring

/-- The occurrences in a joined list are those in the two lists together. -/
theorem ends_append (E F : List (ι × ι)) : ends (E ++ F) = ends E + ends F := by
  induction E with
  | nil => simp [ends]
  | cons e E ih => simp [ends, ih]

/-- The monomial of a joined list is the product of the monomials. -/
theorem monomial_append (E F : List (ι × ι)) :
    monomial u v (E ++ F) = monomial u v E * monomial u v F := by
  simp [monomial]

/-- A square times a combination of standard monomials is one. -/
theorem sq_mul_mem (a b : ι) {m : Multiset ι} {x : C} (hx : x ∈ standardSpan R u v m) :
    bracket u v a b ^ 2 * x ∈ standardSpan R u v (a ::ₘ b ::ₘ a ::ₘ b ::ₘ m) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨F, hF, hm, rfl⟩ := hy
    obtain ⟨P, rfl | ⟨c, d, e, rfl⟩⟩ := hF
    · refine Submodule.subset_span ⟨((a, b) :: P) ++ ((a, b) :: P), ⟨_, .inl rfl⟩, ?_, ?_⟩
      · simp only [ends, ends_append, List.cons_append, ← hm, Multiset.add_cons]
      · simp only [monomial_append]
        simp only [monomial, List.map_cons, List.prod_cons]
        ring
    · refine Submodule.subset_span
        ⟨[(c, d), (d, e), (e, c)] ++ (((a, b) :: P) ++ ((a, b) :: P)),
          ⟨_, .inr ⟨c, d, e, rfl⟩⟩, ?_, ?_⟩
      · simp only [ends, ends_append, List.cons_append, List.nil_append, ← hm,
          ← Multiset.singleton_add]
        abel
      · simp only [monomial_append]
        simp only [monomial, List.map_cons, List.prod_cons]
        ring
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

variable {u v}

/-- Two triangles are a combination of products of three squares. -/
theorem triangle_mul_triangle (a b c d e f : ι) :
    2 * (bracket u v a b * bracket u v b c * bracket u v c a *
        (bracket u v d e * bracket u v e f * bracket u v f d)) =
      bracket u v a d ^ 2 * (bracket u v b e ^ 2 * bracket u v c f ^ 2) -
        bracket u v a d ^ 2 * (bracket u v b f ^ 2 * bracket u v c e ^ 2) -
        bracket u v a e ^ 2 * (bracket u v b d ^ 2 * bracket u v c f ^ 2) +
        bracket u v a e ^ 2 * (bracket u v b f ^ 2 * bracket u v c d ^ 2) +
        bracket u v a f ^ 2 * (bracket u v b d ^ 2 * bracket u v c e ^ 2) -
        bracket u v a f ^ 2 * (bracket u v b e ^ 2 * bracket u v c d ^ 2) := by
  simp only [bracket]; ring

/-- A closed walk of four brackets is a combination of products of two squares. -/
theorem square_eq (a b c d : ι) :
    2 * (bracket u v a b * bracket u v b c * bracket u v c d * bracket u v d a) =
      bracket u v a b ^ 2 * bracket u v c d ^ 2 - bracket u v a c ^ 2 * bracket u v b d ^ 2 +
        bracket u v a d ^ 2 * bracket u v b c ^ 2 := by
  simp only [bracket]; ring

/-- A walk of five brackets is a combination of squares times walks of three. -/
theorem walk_five (o a b c d w : ι) :
    4 * (bracket u v o a * bracket u v a b * bracket u v b c * bracket u v c d * bracket u v d w) =
      bracket u v c d ^ 2 * (bracket u v o b * bracket u v b a * bracket u v a w -
          bracket u v o a * bracket u v a b * bracket u v b w) -
        bracket u v b d ^ 2 * (bracket u v o c * bracket u v c a * bracket u v a w -
          bracket u v o a * bracket u v a c * bracket u v c w) +
        bracket u v a d ^ 2 * (bracket u v o c * bracket u v c b * bracket u v b w -
          bracket u v o b * bracket u v b c * bracket u v c w) +
        2 * (bracket u v a c ^ 2 * (bracket u v o b * bracket u v b d * bracket u v d w) -
          bracket u v a b ^ 2 * (bracket u v o c * bracket u v c d * bracket u v d w) -
          bracket u v b c ^ 2 * (bracket u v o a * bracket u v a d * bracket u v d w)) := by
  simp only [bracket]; ring

/-- An index that occurs an odd number of times is in a pair, which can be taken off. -/
theorem exists_pair_at [DecidableEq ι] (a : ι) (E : List (ι × ι))
    (h : Odd ((ends E).count a)) :
    ∃ (b : ι) (F : List (ι × ι)), F.length + 1 = E.length ∧ ends E = a ::ₘ b ::ₘ ends F ∧
      (monomial u v E = bracket u v a b * monomial u v F ∨
        monomial u v E = -(bracket u v a b * monomial u v F)) := by
  induction E with
  | nil => simp [ends] at h
  | cons e E ih =>
    obtain ⟨c, d⟩ := e
    by_cases hc : a = c
    · subst hc
      exact ⟨d, E, rfl, rfl, .inl (by simp [monomial])⟩
    by_cases hd : a = d
    · subst hd
      refine ⟨c, E, rfl, Multiset.cons_swap _ _ _, .inr ?_⟩
      simp [monomial, bracket_swap u v a c]
    have h' : Odd ((ends E).count a) := by simpa [ends, hc, hd] using h
    obtain ⟨b, F, hlen, he, hm⟩ := ih h'
    refine ⟨b, (c, d) :: F, by simp [← hlen], ?_, ?_⟩
    · simp only [ends, he, ← Multiset.singleton_add]
      abel
    · simp only [monomial, List.map_cons, List.prod_cons] at hm ⊢
      rcases hm with hm | hm <;> [left; right] <;> rw [hm] <;> ring

/-- When `2` is a unit, a submodule containing `2 x` contains `x`. -/
theorem two_smul_cancel (h2 : IsUnit (2 : R)) {N : Submodule R C} {x : C} (hx : 2 * x ∈ N) :
    x ∈ N := by
  obtain ⟨w, hw⟩ := h2
  have := N.smul_mem (↑w⁻¹ : R) hx
  rwa [two_mul, ← two_smul R x, smul_smul, ← hw, Units.inv_mul, one_smul] at this

/-- A triangle times a combination of standard monomials is one. -/
theorem triangle_mul_mem (h2 : IsUnit (2 : R)) (a b c : ι) {m : Multiset ι} {x : C}
    (hres : x ∈ standardSpan R u v m) :
    bracket u v a b * bracket u v b c * bracket u v c a * x ∈
      standardSpan R u v (a ::ₘ b ::ₘ b ::ₘ c ::ₘ c ::ₘ a ::ₘ m) := by
  induction hres using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨F, hF, hF', rfl⟩ := hy
    obtain ⟨P, rfl | ⟨a', b', c', rfl⟩⟩ := hF
    · refine Submodule.subset_span
        ⟨[(a, b), (b, c), (c, a)] ++ (P ++ P), ⟨P, .inr ⟨a, b, c, rfl⟩⟩, ?_, ?_⟩
      · simp only [ends, List.cons_append, List.nil_append, hF']
      · simp only [monomial_append]
        simp [monomial, mul_assoc]
    · refine two_smul_cancel h2 ?_
      rw [monomial_append u v [(a', b'), (b', c'), (c', a')]]
      set Z := monomial u v (P ++ P) with hZ
      rw [show monomial u v [(a', b'), (b', c'), (c', a')] =
          bracket u v a' b' * bracket u v b' c' * bracket u v c' a' by
        simp [monomial, mul_assoc],
        show ∀ s t : C, 2 * (s * (t * Z)) = 2 * (s * t) * Z by intros; ring,
        triangle_mul_triangle]
      simp only [add_mul, sub_mul, mul_assoc]
      have hP : Z ∈ standardSpan R u v (ends (P ++ P)) :=
        Submodule.subset_span ⟨_, ⟨P, .inl rfl⟩, rfl, hZ.symm⟩
      refine sub_mem (add_mem (add_mem (sub_mem (sub_mem ?_ ?_) ?_) ?_) ?_) ?_
      all_goals
        convert sq_mul_mem u v _ _ (sq_mul_mem u v _ _ (sq_mul_mem u v _ _ hP)) using 2
        simp only [← hF', ends, List.cons_append, List.nil_append, ← Multiset.singleton_add]
        abel
  | zero => simp
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- **Bracket monomials of even degrees.** -/
theorem monomial_mem_standardSpan [DecidableEq ι] (h2 : IsUnit (2 : R)) (E : List (ι × ι))
    (hE : ∀ a, Even ((ends E).count a)) : monomial u v E ∈ standardSpan R u v (ends E) := by
  suffices H : ∀ (n : ℕ) (E : List (ι × ι)), E.length ≤ n → (∀ a, Even ((ends E).count a)) →
      monomial u v E ∈ standardSpan R u v (ends E) from H _ E le_rfl hE
  intro n
  induction n with
  | zero =>
    intro E hn _
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hn)]
    exact Submodule.subset_span ⟨[], ⟨[], .inl rfl⟩, rfl, rfl⟩
  | succ n ih =>
    intro E hn hE
    rcases E with _ | ⟨⟨a, b⟩, E⟩
    · exact Submodule.subset_span ⟨[], ⟨[], .inl rfl⟩, rfl, rfl⟩
    rw [List.length_cons] at hn
    have hm : monomial u v ((a, b) :: E) = bracket u v a b * monomial u v E := by simp [monomial]
    rw [hm]
    have odd : ∀ (x : ι) (F : Multiset ι), (∀ y, Even ((a ::ₘ x ::ₘ F).count y)) → x ≠ a →
        Odd (F.count x) := by
      intro x F h hxa
      have e := h x
      rw [Multiset.count_cons_of_ne hxa, Multiset.count_cons_self, Nat.even_add_one] at e
      exact Nat.not_even_iff_odd.1 e
    by_cases hba : b = a
    · rw [hba, bracket_self, zero_mul]
      exact zero_mem _
    have p₁ : ∀ y, Even ((a ::ₘ b ::ₘ ends E).count y) := hE
    obtain ⟨c, E₁, hl₁, he₁, hm₁⟩ := exists_pair_at (u := u) (v := v) b E (odd b _ p₁ hba)
    -- it suffices to treat the product without the sign
    suffices key : bracket u v a b * (bracket u v b c * monomial u v E₁) ∈
        standardSpan R u v (a ::ₘ b ::ₘ b ::ₘ c ::ₘ ends E₁) by
      show _ ∈ standardSpan R u v (a ::ₘ b ::ₘ ends E)
      rw [he₁]
      rcases hm₁ with e | e <;> rw [e]
      · exact key
      · rw [mul_neg]; exact neg_mem key
    have p₂ : ∀ y, Even ((a ::ₘ c ::ₘ ends E₁).count y) := fun y => by
      have := p₁ y
      simp only [he₁, Multiset.count_cons, Nat.even_iff] at this ⊢
      omega
    by_cases hca : c = a
    · subst hca
      rw [bracket_swap u v c b, neg_mul, mul_neg, ← mul_assoc, ← sq]
      refine neg_mem ?_
      rw [show c ::ₘ b ::ₘ b ::ₘ c ::ₘ ends E₁ = c ::ₘ b ::ₘ c ::ₘ b ::ₘ ends E₁ by
        rw [Multiset.cons_swap b c]]
      refine sq_mul_mem u v c b (ih E₁ (by omega) fun y => ?_)
      have := p₂ y
      simp only [Multiset.count_cons, Nat.even_iff] at this ⊢
      omega
    obtain ⟨d, E₂, hl₂, he₂, hm₂⟩ := exists_pair_at (u := u) (v := v) c E₁ (odd c _ p₂ hca)
    suffices key : bracket u v a b * (bracket u v b c * (bracket u v c d * monomial u v E₂)) ∈
        standardSpan R u v (a ::ₘ b ::ₘ b ::ₘ c ::ₘ c ::ₘ d ::ₘ ends E₂) by
      rw [he₁.symm.trans he₁, he₂]
      rcases hm₂ with e | e <;> rw [e]
      · exact key
      · rw [mul_neg, mul_neg]; exact neg_mem key
    have p₃ : ∀ y, Even ((a ::ₘ d ::ₘ ends E₂).count y) := fun y => by
      have := p₂ y
      simp only [he₂, Multiset.count_cons, Nat.even_iff] at this ⊢
      omega
    have drop : ∀ F : List (ι × ι), (∀ y, Even ((a ::ₘ a ::ₘ ends F).count y)) →
        ∀ y, Even ((ends F).count y) := fun F h y => by
      have := h y
      simp only [Multiset.count_cons, Nat.even_iff] at this ⊢
      omega
    by_cases hda : d = a
    · rw [hda] at p₃ ⊢
      rw [show bracket u v a b * (bracket u v b c * (bracket u v c a * monomial u v E₂)) =
        bracket u v a b * bracket u v b c * bracket u v c a * monomial u v E₂ by ring]
      exact triangle_mul_mem h2 a b c (ih E₂ (by omega) (drop E₂ p₃))
    obtain ⟨e, E₃, hl₃, he₃, hm₃⟩ := exists_pair_at (u := u) (v := v) d E₂ (odd d _ p₃ hda)
    suffices key : bracket u v a b *
        (bracket u v b c * (bracket u v c d * (bracket u v d e * monomial u v E₃))) ∈
        standardSpan R u v (a ::ₘ b ::ₘ b ::ₘ c ::ₘ c ::ₘ d ::ₘ d ::ₘ e ::ₘ ends E₃) by
      rw [he₂.symm.trans he₂, he₃]
      rcases hm₃ with h | h <;> rw [h]
      · exact key
      · rw [mul_neg, mul_neg, mul_neg]; exact neg_mem key
    have p₄ : ∀ y, Even ((a ::ₘ e ::ₘ ends E₃).count y) := fun y => by
      have := p₃ y
      simp only [he₃, Multiset.count_cons, Nat.even_iff] at this ⊢
      omega
    by_cases hea : e = a
    · rw [hea] at p₄ ⊢
      refine two_smul_cancel h2 ?_
      rw [show 2 * (bracket u v a b *
          (bracket u v b c * (bracket u v c d * (bracket u v d a * monomial u v E₃)))) =
        2 * (bracket u v a b * bracket u v b c * bracket u v c d * bracket u v d a) *
          monomial u v E₃ by ring, square_eq]
      simp only [add_mul, sub_mul, mul_assoc]
      have hres := ih E₃ (by omega) (drop E₃ p₄)
      refine add_mem (sub_mem ?_ ?_) ?_
      all_goals
        convert sq_mul_mem u v _ _ (sq_mul_mem u v _ _ hres) using 2
        simp only [← Multiset.singleton_add]
        abel
    obtain ⟨w, E₄, hl₄, he₄, hm₄⟩ := exists_pair_at (u := u) (v := v) e E₃ (odd e _ p₄ hea)
    suffices key : bracket u v a b * (bracket u v b c * (bracket u v c d *
        (bracket u v d e * (bracket u v e w * monomial u v E₄)))) ∈ standardSpan R u v
          (a ::ₘ b ::ₘ b ::ₘ c ::ₘ c ::ₘ d ::ₘ d ::ₘ e ::ₘ e ::ₘ w ::ₘ ends E₄) by
      rw [he₃.symm.trans he₃, he₄]
      rcases hm₄ with h | h <;> rw [h]
      · exact key
      · rw [mul_neg, mul_neg, mul_neg, mul_neg]; exact neg_mem key
    refine two_smul_cancel h2 (two_smul_cancel h2 ?_)
    rw [show 2 * (2 * (bracket u v a b * (bracket u v b c * (bracket u v c d *
        (bracket u v d e * (bracket u v e w * monomial u v E₄)))))) =
      4 * (bracket u v a b * bracket u v b c * bracket u v c d * bracket u v d e *
        bracket u v e w) * monomial u v E₄ by ring, walk_five]
    have walk : ∀ p q : ι, bracket u v a p * (bracket u v p q * (bracket u v q w *
        monomial u v E₄)) ∈
          standardSpan R u v (a ::ₘ p ::ₘ p ::ₘ q ::ₘ q ::ₘ w ::ₘ ends E₄) := by
      intro p q
      have := ih ((a, p) :: (p, q) :: (q, w) :: E₄) (by simp only [List.length_cons]; omega)
        fun y => by
          have := p₄ y
          simp only [ends, he₄, Multiset.count_cons, Nat.even_iff] at this ⊢
          omega
      simpa [monomial, ends] using this
    simp only [two_mul, add_mul, sub_mul, mul_sub, mul_assoc]
    refine add_mem (add_mem (sub_mem (sub_mem ?_ ?_) (sub_mem ?_ ?_)) (sub_mem ?_ ?_))
      (sub_mem (sub_mem (add_mem ?_ ?_) (add_mem ?_ ?_)) (add_mem ?_ ?_))
    all_goals
      convert sq_mul_mem u v _ _ (walk _ _) using 2
      simp only [← Multiset.singleton_add]
      abel

end BracketMonomial
