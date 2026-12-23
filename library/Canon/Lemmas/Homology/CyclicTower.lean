/-
Towers of chains over an endomorphism of finite order of a graded group with a differential.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Abel

/-!
# Towers of chains over an endomorphism of finite order

Let `M` be a graded abelian group with a differential `d` and an endomorphism `t` that commutes
with `d` and satisfies `t ^ p = 1`; write `N = 1 + t + ⋯ + t ^ (p - 1)`.  A *tower* is a sequence
of chains `e₀`, `e₁`, `e₂`, `e₃` with

`d e₁ = t e₀ - e₀`, `d e₂ = N e₁`, `d e₃ = t e₂ - e₂`.

These are the first terms of a chain map from the periodic resolution of a cyclic group of order
`p`.  The chain `N e₃` is a cycle.  This file contains the algebra of towers:

* `CyclicTower.IsTower.exists_norm_sub_eq`: two towers over chains `e₀`, `e₀'` that differ by a
  boundary, in a complex without cycles other than boundaries in degrees `1` and `2`, have cycles
  `N e₃`, `N e₃'` that differ by `N z` for a cycle `z`;
* `CyclicTower.IsTower.pow`: a tower for `t` gives a tower for `t ^ k`, whose cycle is `k ^ 2`
  times the cycle of the given one;
* `CyclicTower.IsTower.map`: towers are carried along maps that commute with the differentials
  and the endomorphisms;
* `CyclicTower.IsTower.not_exists_d_eq_norm`: for a quotient map to a second graded group, with
  the kernels and images that the chains of a free action of a cyclic group of order `p` have,
  the cycle `N e₃` of a tower over a chain `e₀` of augmentation one is not a boundary, when
  the third homology of the quotient has no `p`-torsion.
-/

open Finset

namespace CyclicTower

variable {M : ℕ → Type*} [∀ n, AddCommGroup (M n)]

/-- The value of a product of endomorphisms of an abelian group. -/
theorem mul_apply {A : Type*} [AddCommGroup A] (f g : AddMonoid.End A) (x : A) :
    (f * g) x = f (g x) :=
  rfl

/-- The value of a finite sum of endomorphisms of an abelian group. -/
theorem sum_apply {A : Type*} [AddCommGroup A] {ι : Type*} (s : Finset ι)
    (f : ι → AddMonoid.End A) (x : A) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, ← ih]
    rfl

/-- The norm `1 + t + ⋯ + t ^ (p - 1)` of a family `t` of endomorphisms of the terms of a graded
abelian group, in degree `n`. -/
def norm (t : ∀ n, AddMonoid.End (M n)) (p n : ℕ) : AddMonoid.End (M n) :=
  ∑ i ∈ range p, t n ^ i

/-- The geometric sum of an endomorphism `t` with `t ^ p = 1`, over `k * p` terms, is `k` times
the sum over `p` terms. -/
theorem sum_range_mul_pow {A : Type*} [Ring A] {x : A} {p : ℕ} (hx : x ^ p = 1) (k : ℕ) :
    ∑ i ∈ range (k * p), x ^ i = k • ∑ i ∈ range p, x ^ i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, sum_range_add, ih, succ_nsmul]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_mul', hx, one_pow, one_mul]

/-- The product of the geometric sums `1 + x ^ k + ⋯ + (x ^ k) ^ (p - 1)` and
`1 + x + ⋯ + x ^ (k - 1)` is the geometric sum of `x` over `p * k` terms. -/
theorem sum_range_pow_mul_sum_range {A : Type*} [Ring A] (x : A) (p k : ℕ) :
    (∑ i ∈ range p, (x ^ k) ^ i) * ∑ j ∈ range k, x ^ j = ∑ i ∈ range (p * k), x ^ i := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, add_mul, ih, Nat.succ_mul, sum_range_add, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_add, mul_comm k p]

section

variable (d : ∀ n, M (n + 1) →+ M n) (t : ∀ n, AddMonoid.End (M n)) (p : ℕ)

/-- A tower of chains for the differential `d` and the endomorphism `t`: the boundary of `e₁` is
`t e₀ - e₀`, the boundary of `e₂` is the norm of `e₁`, and the boundary of `e₃` is
`t e₂ - e₂`. -/
structure IsTower (e₀ : M 0) (e₁ : M 1) (e₂ : M 2) (e₃ : M 3) : Prop where
  d_one : d 0 e₁ = t 0 e₀ - e₀
  d_two : d 1 e₂ = norm t p 1 e₁
  d_three : d 2 e₃ = t 2 e₂ - e₂

variable {d t p}

/-- The norm of `t x - x` vanishes when `t ^ p = 1`. -/
theorem norm_sub (htp : ∀ n, t n ^ p = 1) (n : ℕ) (x : M n) :
    norm t p n (t n x - x) = 0 := by
  have h : norm t p n * (t n - 1) = 0 := by
    rw [norm, geom_sum_mul, htp, sub_self]
  have h2 := congrArg (fun f : AddMonoid.End (M n) => f x) h
  exact h2

/-- The norm of a chain is fixed by `t` when `t ^ p = 1`. -/
theorem apply_norm (htp : ∀ n, t n ^ p = 1) (n : ℕ) (x : M n) :
    t n (norm t p n x) = norm t p n x := by
  have h : (t n - 1) * norm t p n = 0 := by
    rw [norm, mul_geom_sum, htp, sub_self]
  have h2 : t n (norm t p n x) - norm t p n x = 0 :=
    congrArg (fun f : AddMonoid.End (M n) => f x) h
  exact sub_eq_zero.1 h2

/-- The powers of `t` commute with the differential. -/
theorem d_pow (hdt : ∀ n x, d n (t (n + 1) x) = t n (d n x)) (n i : ℕ) (x : M (n + 1)) :
    d n ((t (n + 1) ^ i) x) = (t n ^ i) (d n x) := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_succ, mul_apply, mul_apply, ih, hdt]

/-- A finite sum of powers of `t` commutes with the differential. -/
theorem d_sum_pow (hdt : ∀ n x, d n (t (n + 1) x) = t n (d n x)) (n k : ℕ) (x : M (n + 1)) :
    d n ((∑ i ∈ range k, t (n + 1) ^ i) x) = (∑ i ∈ range k, t n ^ i) (d n x) := by
  rw [sum_apply, sum_apply, map_sum]
  exact sum_congr rfl fun i _ => d_pow hdt n i x

/-- The norm commutes with the differential. -/
theorem d_norm (hdt : ∀ n x, d n (t (n + 1) x) = t n (d n x)) (n : ℕ) (x : M (n + 1)) :
    d n (norm t p (n + 1) x) = norm t p n (d n x) :=
  d_sum_pow hdt n p x

/-- **Comparison of towers.**  Let `e` and `e'` be two towers such that `e₀' - e₀` is a
boundary, in a graded group in which the cycles of degrees `1` and `2` are boundaries.  Then
`N e₃' - N e₃ = N z` for a cycle `z` of degree `3`. -/
theorem IsTower.exists_norm_sub_eq
    (hdt : ∀ n x, d n (t (n + 1) x) = t n (d n x)) (htp : ∀ n, t n ^ p = 1)
    {e₀ e₀' : M 0} {e₁ e₁' : M 1} {e₂ e₂' : M 2} {e₃ e₃' : M 3}
    (h : IsTower d t p e₀ e₁ e₂ e₃) (h' : IsTower d t p e₀' e₁' e₂' e₃')
    (h0 : ∃ x, d 0 x = e₀' - e₀) (h1 : ∀ c : M 1, d 0 c = 0 → ∃ x, d 1 x = c)
    (h2 : ∀ c : M 2, d 1 c = 0 → ∃ x, d 2 x = c) :
    ∃ z : M 3, d 2 z = 0 ∧ norm t p 3 e₃' - norm t p 3 e₃ = norm t p 3 z := by
  obtain ⟨x₁, hx₁⟩ := h0
  obtain ⟨x₂, hx₂⟩ := h1 (e₁' - e₁ - (t 1 x₁ - x₁)) (by
    rw [map_sub, map_sub, map_sub, h'.d_one, h.d_one, hdt, hx₁, map_sub]
    abel)
  obtain ⟨x₃, hx₃⟩ := h2 (e₂' - e₂ - norm t p 2 x₂) (by
    rw [map_sub, map_sub, h'.d_two, h.d_two, d_norm hdt, hx₂, map_sub, map_sub, norm_sub htp]
    abel)
  refine ⟨e₃' - e₃ - (t 3 x₃ - x₃), ?_, ?_⟩
  · rw [map_sub, map_sub, map_sub, h'.d_three, h.d_three, hdt, hx₃, map_sub, map_sub,
      apply_norm htp]
    abel
  · rw [map_sub, map_sub, norm_sub htp, sub_zero]

/-- **Towers for a power.**  A tower `e` for `t` gives the tower `e₀`, `u e₁`, `k e₂`, `k u e₃`
for `t ^ k`, where `u = 1 + t + ⋯ + t ^ (k - 1)`. -/
theorem IsTower.pow (hdt : ∀ n x, d n (t (n + 1) x) = t n (d n x)) (htp : ∀ n, t n ^ p = 1)
    {e₀ : M 0} {e₁ : M 1} {e₂ : M 2} {e₃ : M 3} (h : IsTower d t p e₀ e₁ e₂ e₃) (k : ℕ) :
    IsTower d (fun n => t n ^ k) p e₀ ((∑ i ∈ range k, t 1 ^ i) e₁) (k • e₂)
      (k • (∑ i ∈ range k, t 3 ^ i) e₃) := by
  have hu : ∀ (n : ℕ) (x : M n),
      (∑ i ∈ range k, t n ^ i) (t n x - x) = (t n ^ k) x - x := by
    intro n x
    have h1 : (∑ i ∈ range k, t n ^ i) * (t n - 1) = t n ^ k - 1 := geom_sum_mul _ _
    exact congrArg (fun f : AddMonoid.End (M n) => f x) h1
  have hN : ∀ (n : ℕ) (x : M n),
      norm (fun n => t n ^ k) p n ((∑ i ∈ range k, t n ^ i) x) = k • norm t p n x := by
    intro n x
    have h1 : norm (fun n => t n ^ k) p n * (∑ i ∈ range k, t n ^ i) = k • norm t p n := by
      rw [norm, sum_range_pow_mul_sum_range, mul_comm p k, sum_range_mul_pow (htp n), norm]
    exact congrArg (fun f : AddMonoid.End (M n) => f x) h1
  refine ⟨?_, ?_, ?_⟩
  · rw [d_sum_pow hdt, h.d_one, hu]
  · rw [map_nsmul, h.d_two, hN]
  · rw [map_nsmul, d_sum_pow hdt, h.d_three, hu, nsmul_sub, map_nsmul]

/-- The cycle of the tower `IsTower.pow` for `t ^ k` is `k ^ 2` times the cycle of the given
tower. -/
theorem norm_pow_nsmul_sum (htp : ∀ n, t n ^ p = 1) (k n : ℕ) (x : M n) :
    norm (fun n => t n ^ k) p n (k • (∑ i ∈ range k, t n ^ i) x) = (k ^ 2) • norm t p n x := by
  have h1 : norm (fun n => t n ^ k) p n * (∑ i ∈ range k, t n ^ i) = k • norm t p n := by
    rw [norm, sum_range_pow_mul_sum_range, mul_comm p k, sum_range_mul_pow (htp n), norm]
  have h2 : norm (fun n => t n ^ k) p n ((∑ i ∈ range k, t n ^ i) x) = k • norm t p n x :=
    congrArg (fun f : AddMonoid.End (M n) => f x) h1
  rw [map_nsmul, h2, sq, mul_nsmul]

end

section Map

variable {M' : ℕ → Type*} [∀ n, AddCommGroup (M' n)]
  {d : ∀ n, M (n + 1) →+ M n} {t : ∀ n, AddMonoid.End (M n)}
  {d' : ∀ n, M' (n + 1) →+ M' n} {t' : ∀ n, AddMonoid.End (M' n)} {p : ℕ}
  (φ : ∀ n, M n →+ M' n)

/-- A map that intertwines two endomorphisms intertwines their norms. -/
theorem map_norm (hφt : ∀ n x, φ n (t n x) = t' n (φ n x)) (n : ℕ) (x : M n) :
    φ n (norm t p n x) = norm t' p n (φ n x) := by
  have hpow : ∀ (i : ℕ) (x : M n), φ n ((t n ^ i) x) = (t' n ^ i) (φ n x) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro x
      rw [pow_succ, pow_succ, mul_apply, mul_apply, ih, hφt]
  rw [norm, norm, sum_apply, sum_apply, map_sum]
  exact sum_congr rfl fun i _ => hpow i x

/-- **Towers are natural.**  A map of graded groups that commutes with the differentials and
intertwines the endomorphisms carries towers to towers. -/
theorem IsTower.map (hφd : ∀ n x, φ n (d n x) = d' n (φ (n + 1) x))
    (hφt : ∀ n x, φ n (t n x) = t' n (φ n x))
    {e₀ : M 0} {e₁ : M 1} {e₂ : M 2} {e₃ : M 3} (h : IsTower d t p e₀ e₁ e₂ e₃) :
    IsTower d' t' p (φ 0 e₀) (φ 1 e₁) (φ 2 e₂) (φ 3 e₃) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hφd, h.d_one, map_sub, hφt]
  · rw [← hφd, h.d_two, map_norm φ hφt]
  · rw [← hφd, h.d_three, map_sub, hφt]

/-- **The cycle of a tower is not a boundary.**  Let `φ` be a map of graded groups that commutes
with the differentials and satisfies `φ ∘ t = φ`, as the projection of the chains of a space with
a free action of a cyclic group of order `p` to the chains of the orbit space: it is onto in
degree `4`, its kernel in degree `3` consists of the chains `t x - x`, the chains fixed by `t` are
norms in degrees `0` and `2`, and the chains of norm zero are of the form `t x - x` in
degree `1`.  Suppose that a cycle `c` of degree `3` of the target is a boundary whenever `p c`
is one.  Then for a tower over a chain `e₀` on which a `t`-invariant augmentation `ε` takes the
value `1`, the cycle `N e₃` is not a boundary, if `p ≠ 1`. -/
theorem IsTower.not_exists_d_eq_norm (hp : p ≠ 1) (hdd : ∀ n x, d n (d (n + 1) x) = 0)
    (hdt : ∀ n x, d n (t (n + 1) x) = t n (d n x))
    (hφd : ∀ n x, φ n (d n x) = d' n (φ (n + 1) x)) (hφt : ∀ n x, φ n (t n x) = φ n x)
    (hsurj : ∀ c : M' 4, ∃ x, φ 4 x = c)
    (hker : ∀ c : M 3, φ 3 c = 0 → ∃ x, c = t 3 x - x)
    (hinv₂ : ∀ c : M 2, t 2 c = c → ∃ x, c = norm t p 2 x)
    (hnorm : ∀ c : M 1, norm t p 1 c = 0 → ∃ x, c = t 1 x - x)
    (hinv₀ : ∀ c : M 0, t 0 c = c → ∃ x, c = norm t p 0 x)
    (ε : M 0 →+ ℤ) (hεd : ∀ x, ε (d 0 x) = 0) (hεt : ∀ x, ε (t 0 x) = ε x)
    (htors : ∀ c : M' 3, d' 2 c = 0 → (∃ y, d' 3 y = p • c) → ∃ y, d' 3 y = c)
    {e₀ : M 0} {e₁ : M 1} {e₂ : M 2} {e₃ : M 3} (h : IsTower d t p e₀ e₁ e₂ e₃)
    (he₀ : ε e₀ = 1) : ¬ ∃ e₄ : M 4, d 3 e₄ = norm t p 3 e₃ := by
  rintro ⟨e₄, he₄⟩
  have hφN : ∀ x : M 3, φ 3 (norm t p 3 x) = p • φ 3 x := by
    intro x
    have hpow : ∀ (i : ℕ) (x : M 3), φ 3 ((t 3 ^ i) x) = φ 3 x := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro x
        rw [pow_succ, mul_apply, ih, hφt]
    rw [norm, sum_apply, map_sum, sum_congr rfl fun i _ => hpow i x,
      sum_const, card_range]
  have hεN : ∀ x : M 0, ε (norm t p 0 x) = p • ε x := by
    intro x
    have hpow : ∀ (i : ℕ) (x : M 0), ε ((t 0 ^ i) x) = ε x := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro x
        rw [pow_succ, mul_apply, ih, hεt]
    rw [norm, sum_apply, map_sum, sum_congr rfl fun i _ => hpow i x,
      sum_const, card_range]
  -- the image of `e₃` is a cycle, and `p` times it is a boundary
  have hc : d' 2 (φ 3 e₃) = 0 := by
    rw [← hφd, h.d_three, map_sub, hφt, sub_self]
  obtain ⟨c₄, hc₄⟩ := htors (φ 3 e₃) hc ⟨φ 4 e₄, by rw [← hφd, he₄, hφN]⟩
  obtain ⟨x₄, rfl⟩ := hsurj c₄
  obtain ⟨x₃, hx₃⟩ := hker (e₃ - d 3 x₄) (by rw [map_sub, hφd, hc₄, sub_self])
  -- degree 2
  have h2 : t 2 (e₂ - d 2 x₃) = e₂ - d 2 x₃ := by
    have h3 := congrArg (d 2) hx₃
    rw [map_sub, hdd, sub_zero, h.d_three, map_sub, hdt] at h3
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact h3
  obtain ⟨x₂, hx₂⟩ := hinv₂ _ h2
  -- degree 1
  have h1 : norm t p 1 (e₁ - d 1 x₂) = 0 := by
    have h3 := congrArg (d 1) hx₂
    rw [map_sub, hdd, sub_zero, h.d_two, d_norm hdt] at h3
    rw [map_sub, h3, sub_self]
  obtain ⟨x₁, hx₁⟩ := hnorm _ h1
  -- degree 0
  have h0 : t 0 (e₀ - d 0 x₁) = e₀ - d 0 x₁ := by
    have h3 := congrArg (d 0) hx₁
    rw [map_sub, hdd, sub_zero, h.d_one, map_sub, hdt] at h3
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact h3
  obtain ⟨x₀, hx₀⟩ := hinv₀ _ h0
  have h4 := congrArg ε hx₀
  rw [map_sub, hεd, sub_zero, he₀, hεN, nsmul_eq_mul] at h4
  have h5 : (p : ℤ) ∣ 1 := ⟨ε x₀, h4⟩
  exact hp (by exact_mod_cast Int.eq_one_of_dvd_one (Int.natCast_nonneg p) h5)

end Map

end CyclicTower
