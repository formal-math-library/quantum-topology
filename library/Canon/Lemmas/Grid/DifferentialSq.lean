/-
The differential of the grid complex squares to zero.
-/
import Canon.Grid.Complex
import Canon.Lemmas.Grid.Juxt

/-!
# The square of the differential of the grid complex

For a grid diagram `G` and a commutative ring `k`, the endomorphism `G.differential k S` of the
grid complex is evaluated on the grid states and its square is computed: the coefficient of a
state `z` in the square applied to `x` is a sum over the pairs of empty rectangles leading from
`x` to `z`, which cancel in pairs, apart from the thin annuli through `x`; the row through an `O`
and the column through the same `O` contribute the same variable, with opposite signs.

## Main results

* `Grid.Diagram.differential_comp_differential`: for a sign assignment, the differential squares
  to zero, over any commutative ring.
* `Grid.Diagram.differential_comp_differential_of_two_eq_zero`: when `2 = 0` in `k` the
  differential squares to zero for any choice of signs.
-/

open Finset

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]

/-- The monomial of a 2-chain `c` on the grid: the product, over the columns `i`, of the variable
`U_i` raised to the multiplicity of `c` at the cell of the `O` of column `i` (a negative
multiplicity counts as zero). -/
noncomputable def chainMonomial (c : Fin n × Fin n → ℤ) : MvPolynomial (Fin n) k :=
  ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ (c (i, G.O i)).toNat

/-- The monomial of a sum of two 2-chains with non-negative multiplicities is the product of
their monomials. -/
theorem chainMonomial_add {c d : Fin n × Fin n → ℤ} (hc : ∀ p, 0 ≤ c p) (hd : ∀ p, 0 ≤ d p) :
    G.chainMonomial k (c + d) = G.chainMonomial k c * G.chainMonomial k d := by
  simp only [chainMonomial, ← Finset.prod_mul_distrib, ← pow_add]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply, Int.toNat_add (hc _) (hd _)]

/-- The monomial of the juxtaposition of two empty rectangles is the product of the monomials of
the two rectangles. -/
theorem chainMonomial_juxt (r₁ r₂ : EmptyRectB n) :
    G.chainMonomial k (juxt r₁ r₂) =
      G.chainMonomial k r₁.rect.chain * G.chainMonomial k r₂.rect.chain := by
  have h0 : ∀ (r : RectB n) (p : Fin n × Fin n), 0 ≤ r.chain p := fun r p => by
    unfold RectB.chain
    split_ifs <;> simp
  exact G.chainMonomial_add k (h0 _) (h0 _)

/-- The monomial of the column to the right of the vertical circle `a` is the variable of that
column. -/
theorem chainMonomial_vAnnulus (hn : 2 ≤ n) (a : Fin n) :
    G.chainMonomial k (vAnnulus a (finRotate n a)) = MvPolynomial.X a := by
  unfold chainMonomial vAnnulus
  simp only [inArc_finRotate_iff hn]
  rw [Finset.prod_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- The monomial of the row above the horizontal circle `c` is the variable of the column whose
`O` lies in that row. -/
theorem chainMonomial_hAnnulus (hn : 2 ≤ n) (c : Fin n) :
    G.chainMonomial k (hAnnulus c (finRotate n c)) = MvPolynomial.X (G.O.symm c) := by
  unfold chainMonomial hAnnulus
  simp only [inArc_finRotate_iff hn]
  rw [Finset.prod_eq_single (G.O.symm c)]
  · simp
  · intro b _ hb
    have : G.O b ≠ c := fun h => hb (by rw [← h]; simp)
    simp [this]
  · simp

/-- The differential of the grid complex on a multiple `p · x` of a grid state: the sum over the
empty rectangles `r` starting at `x` of `p · S(r) · U^{O(r)}` times the state where `r` ends. -/
theorem differential_single (S : EmptyRectB n → ℤˣ) (x : Equiv.Perm (Fin n))
    (p : MvPolynomial (Fin n) k) :
    G.differential k S (Finsupp.single x p) =
      ∑ r ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        Finsupp.single r.tgt
          (p * ((((S r : ℤˣ) : ℤ) : MvPolynomial (Fin n) k) * G.chainMonomial k r.rect.chain)) := by
  simp only [differential, Finsupp.linearCombination_single, Finset.smul_sum, Finsupp.smul_single,
    smul_eq_mul]
  rfl

/-- The square of the differential of the grid complex on a grid state `x`: the sum over the
pairs of empty rectangles `r₁`, `r₂`, with `r₁` starting at `x` and `r₂` starting where `r₁` ends,
of the product of their signs times the monomial of their juxtaposition times the state where
`r₂` ends. -/
theorem differential_differential_single (S : EmptyRectB n → ℤˣ) (x : Equiv.Perm (Fin n)) :
    G.differential k S (G.differential k S (Finsupp.single x 1)) =
      ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          ((S r₁ * S r₂ : ℤˣ) : ℤ) •
            (Finsupp.single r₂.tgt (G.chainMonomial k (juxt r₁ r₂)) :
              Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) := by
  rw [differential_single, map_sum]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [differential_single]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [chainMonomial_juxt, Finsupp.smul_single, zsmul_eq_mul]
  congr 1
  push_cast
  ring

/-- **The differential of the grid complex squares to zero**, for a sign assignment and any
commutative ring of coefficients. -/
theorem differential_comp_differential (S : SignAssignment n) :
    G.differential k S.sign ∘ₗ G.differential k S.sign = 0 := by
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [differential_differential_single]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := isEmpty_emptyRect_of_lt_two hn
    simp
  · rw [S.sum_juxt (fun c z => Finsupp.single z (G.chainMonomial k c)) x]
    simp only [G.chainMonomial_hAnnulus k hn, G.chainMonomial_vAnnulus k hn,
      Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact Equiv.sum_comp G.O.symm
      (fun i => (Finsupp.single x (MvPolynomial.X i) :
        Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k))

/-- **The differential of the grid complex squares to zero when `2 = 0` in `k`**, for any choice
of signs on the empty rectangles; this covers the field with two elements. -/
theorem differential_comp_differential_of_two_eq_zero (h2 : (2 : k) = 0)
    (S : EmptyRectB n → ℤˣ) : G.differential k S ∘ₗ G.differential k S = 0 := by
  have hM : ∀ m : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k, m + m = 0 := by
    intro m
    have h2' : (2 : MvPolynomial (Fin n) k) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := k)) 2, h2, map_zero]
    rw [← two_smul (MvPolynomial (Fin n) k) m, h2', zero_smul]
  have hu : ∀ (u : ℤˣ) (m : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      ((u : ℤˣ) : ℤ) • m = m := by
    intro u m
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · simpa using neg_eq_of_add_eq_zero_left (hM m)
  apply Finsupp.lhom_ext'
  intro x
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.zero_apply]
  rw [differential_differential_single]
  simp only [hu]
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have := isEmpty_emptyRect_of_lt_two hn
    simp
  · rw [sum_juxt_of_add_self hM (fun c z => Finsupp.single z (G.chainMonomial k c)) x]
    simp only [G.chainMonomial_hAnnulus k hn, G.chainMonomial_vAnnulus k hn,
      Finset.sum_add_distrib]
    rw [Equiv.sum_comp G.O.symm
      (fun i => (Finsupp.single x (MvPolynomial.X i) :
        Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k))]
    exact hM _

end Diagram

end Grid
