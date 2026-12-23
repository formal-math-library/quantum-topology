/-
The symmetrisation of an exponential of rooted trees.
-/
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.Forest.SymmetrizedForest
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The symmetrisation of an exponential of rooted trees

The symmetrisation at a site carries the exponential of a series of rooted trees, whose roots lie
there, to the exponential of the series of their Lie polynomials in the struts.

## Main results

* `Jacobi.TangleSpace.degreeComponent_mul`: the parts of a product of diagrams.
* `Jacobi.symmetrization_component_exp`: exponentials of rooted trees.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}
  [Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The part of degree `n` of a product. -/
theorem degreeComponent_mul (n : ℕ) (a b : TangleSpace k κ) :
    degreeComponent k κ n (a * b) = ∑ p ∈ Finset.antidiagonal n,
      degreeComponent k κ p.1 a * degreeComponent k κ p.2 b := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hadd x y hx hy => simp only [add_mul, map_add, hx, hy, Finset.sum_add_distrib]
  | hsmul r x hx => simp only [smul_mul_assoc, map_smul, hx, Finset.smul_sum]
  | hof D =>
    induction b using TangleSpace.induction_on with
    | h0 => simp
    | hadd x y hx hy => simp only [mul_add, map_add, hx, hy, Finset.sum_add_distrib]
    | hsmul r x hx => simp only [mul_smul_comm, map_smul, hx, Finset.smul_sum]
    | hof E =>
      simp only [of_mul_of, degreeComponent_of, degree_stack, ite_mul, mul_ite, zero_mul, mul_zero]
      by_cases hn : D.degree + E.degree = n
      · rw [if_pos hn, Finset.sum_eq_single (D.degree, E.degree)]
        · rw [if_pos rfl, if_pos rfl]
        · exact fun p _ hp => by
            by_cases h1 : D.degree = p.1
            · rw [if_pos h1, if_neg fun h2 => hp (Prod.ext h1.symm h2.symm)]
            · rw [if_neg h1, ite_self]
        · exact fun h => absurd (Finset.mem_antidiagonal.2 hn) h
      · rw [if_neg hn]
        refine (Finset.sum_eq_zero fun p hp => ?_).symm
        split_ifs with h1 h2
        · exact absurd (h1 ▸ h2 ▸ Finset.mem_antidiagonal.1 hp) hn
        all_goals rfl

/-- Up to degree `N` the powers of a series are those of any element with the same parts. -/
theorem component_pow_eq_degreeComponent {X : GradedCompletion (degreePart k κ)}
    {P : TangleSpace k κ} {N : ℕ}
    (h : ∀ n ≤ N, GradedCompletion.component _ n X = degreeComponent k κ n P) (j : ℕ) {n : ℕ}
    (hn : n ≤ N) : GradedCompletion.component _ n (X ^ j) = degreeComponent k κ n (P ^ j) := by
  induction j generalizing n with
  | zero =>
    rw [pow_zero, pow_zero, GradedCompletion.component_one, stack_one_def, degreeComponent_of,
      degree_empty]
    exact if_congr eq_comm rfl rfl
  | succ j ih =>
    rw [pow_succ, pow_succ, GradedCompletion.component_mul, degreeComponent_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.mem_antidiagonal.1 hp
    rw [ih (by omega), h _ (by omega)]

/-- The sum of the first terms of a series has the same first parts. -/
theorem degreeComponent_sum_component (X : GradedCompletion (degreePart k κ)) {n N : ℕ}
    (hn : n < N) :
    degreeComponent k κ n (∑ i ∈ Finset.range N, GradedCompletion.component _ i X) =
      GradedCompletion.component _ n X := by
  rw [map_sum, Finset.sum_eq_single n]
  · exact degreeComponent_of_mem k κ (GradedCompletion.component_mem n X)
  · exact fun i _ hi => degreeComponent_of_mem_of_ne k κ hi (GradedCompletion.component_mem i X)
  · exact fun h => absurd (Finset.mem_range.2 hn) h

end TangleSpace

open TangleSpace

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ κ' : S → SiteKind} {z : S}
  [Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]
  [Fact (∀ t, κ' t = SiteKind.interval ∨ κ' t = SiteKind.asterisk)]
  (h : ∀ s ∈ [z], κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
  (hκ : ∀ t, t ∉ [z] → κ' t = κ t) {ι : Type*} {c : ι → S}

/-- **The symmetrisation of an exponential of rooted trees** is the exponential of their Lie
polynomials. -/
theorem symmetrization_component_exp (hc : ∀ i, κ' (c i) = SiteKind.asterisk)
    (hzc : ∀ i, z ≠ c i)
    {X : GradedCompletion (degreePart k κ)} {Y : GradedCompletion (degreePart k κ')}
    {w : ℕ → FreeLieAlgebra k ι}
    (hX : ∀ n, symmetrization k [z] κ κ' (List.nodup_singleton z) h hκ
      (GradedCompletion.component _ n X) = strutLie k κ' c z hzc (w n))
    (hY : ∀ n, GradedCompletion.component _ n Y = strutLie k κ' c z hzc (w n)) (n : ℕ) :
    symmetrization k [z] κ κ' (List.nodup_singleton z) h hκ
      (GradedCompletion.component _ n (GradedCompletion.exp X)) =
        GradedCompletion.component _ n (GradedCompletion.exp Y) := by
  rw [GradedCompletion.component_exp, GradedCompletion.component_exp, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  have hP := fun i (hi : i ≤ n) => (degreeComponent_sum_component X (Nat.lt_succ_of_le hi)).symm
  have hQ := fun i (hi : i ≤ n) => (degreeComponent_sum_component Y (Nat.lt_succ_of_le hi)).symm
  have hw : symmetrization k [z] κ κ' (List.nodup_singleton z) h hκ
      (∑ i ∈ Finset.range (n + 1), GradedCompletion.component _ i X) =
        strutLie k κ' c z hzc (∑ i ∈ Finset.range (n + 1), w i) := by
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hX i
  have hw' : ∑ i ∈ Finset.range (n + 1), GradedCompletion.component _ i Y =
      strutLie k κ' c z hzc (∑ i ∈ Finset.range (n + 1), w i) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => hY i
  rw [component_pow_eq_degreeComponent hP j le_rfl, component_pow_eq_degreeComponent hQ j le_rfl,
    map_degreeComponent _ fun e x hx => symmetrization_mem_span (List.nodup_singleton z) h hκ
      (P := fun D => D.degree = e) (fun _ _ _ h _ => h) hx,
    symmetrization_pow c h hκ hc hzc hw, hw']

end Jacobi

end
