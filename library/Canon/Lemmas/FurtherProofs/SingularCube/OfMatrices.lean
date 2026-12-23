/-
Complexes of free groups made of matrices for the pairs of a partial order.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Cocycle
import Canon.Lemmas.FurtherProofs.SingularCube.Total
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Complexes made of matrices

The elements of a partial order have free groups with finitely many generators and a differential,
and the pairs of elements have matrices.  If the boundary of a matrix is the sum of the products
over the elements in between, with suitable signs, then the products of the maps of these groups,
after a change of signs, add up to zero.

## Main definition

* `FurtherProofs.SingularCube.ofMatrix K`: the map of free groups with the matrix `K`.

## Main result

* `FurtherProofs.SingularCube.exists_sum_comp_eq`: the sums of the products.
-/

open Finset

noncomputable section

namespace FurtherProofs.SingularCube

section

variable {G G' G'' : Type*} [Finite G''] [Fintype G']

/-- The map of free groups with the matrix `K`: the generator `s` goes to the sum of the
`K s t • t`. -/
def ofMatrix {G G' : Type*} [Finite G'] (K : G → G' → ℤ) : (G →₀ ℤ) →+ (G' →₀ ℤ) :=
  Finsupp.liftAddHom fun s => zmultiplesHom _ (Finsupp.equivFunOnFinite.symm (K s))

theorem ofMatrix_apply (K : G' → G'' → ℤ) (c : G' →₀ ℤ) (z : G'') :
    ofMatrix K c z = ∑ y, c y * K y z := by
  rw [ofMatrix, Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ fun _ => map_zero _,
    Finsupp.finsetSum_apply]
  rfl

/-- The product of multiples of two matrices. -/
theorem smul_ofMatrix_single (a b : ℤ) (K : G → G' → ℤ) (K' : G' → G'' → ℤ) (x : G) (z : G'') :
    (b • ofMatrix K') ((a • ofMatrix K) (.single x 1)) z = b * a * ∑ y, K x y * K' y z := by
  have h1 : ∑ y, K x y * K' y z = ofMatrix K' (ofMatrix K (.single x 1)) z := by
    rw [ofMatrix_apply]
    simp [ofMatrix]
  rw [h1, mul_assoc]
  show Finsupp.applyAddHom z (b • ofMatrix K' (a • ofMatrix K (.single x 1))) = _
  simp only [map_zsmul, smul_eq_mul, Finsupp.applyAddHom_apply]

end

/-- **The maps of a partial order.**  Let a matrix `K v u` be given for each pair `u < v`, and signs
`c` which satisfy the law of corners.  The matrices with other signs and the differentials `d` are
maps `f`.  If the boundary of `K v u` and a matrix `± D` are the sum, with the signs `c`, of the
products over the elements between `u` and `v`, then the products of the maps from `v` to `u` add up
to `± D`.  The other signs `s` are determined by `c` up to signs of the elements. -/
theorem exists_sum_comp_eq {V : Type*} [Fintype V] [DecidableEq V] [PartialOrder V] [OrderTop V]
    [DecidableLT V] (r : V → ℕ) {G : V → Type*} [∀ v, Fintype (G v)] {d : ∀ v, G v → G v → ℤ}
    (hd : ∀ v x y, ∑ s, d v x s * d v s y = 0) (K : ∀ v u, G v → G u → ℤ) (c : V → V → V → ℤˣ)
    (hc : ∀ ⦃v w w' u⦄, u < w' → w' < w → w < v →
      c v w u * c w w' u = (-1) ^ (r w' + r u) * (c v w' u * c v w w')) :
    ∃ (f : ∀ v u, (G v →₀ ℤ) →+ (G u →₀ ℤ)) (s : V → V → ℤˣ),
      (∀ v, f v v = (-1 : ℤ) ^ r v • ofMatrix (d v)) ∧ (∀ v u, ¬u ≤ v → f v u = 0) ∧
      (∀ v u, u < v → f v u = (s v u : ℤ) • ofMatrix (K v u)) ∧
      (∀ ⦃v w u⦄, u < w → w < v → s v w * s w u * s v u = (-1) ^ r u * c v w u) ∧
      (∀ v, ∑ w, (f w v).comp (f v w) = 0) ∧
      ∀ v u, u < v → ∀ (D : G v → G u → ℤ) (b : ℤˣ),
        (∀ x y, ∑ w with u < w ∧ w < v, (c v w u : ℤ) * ∑ s, K v w x s * K w u s y =
          (-1) ^ (r v + r u + 1) * ∑ s, d v x s * K v u s y - ∑ s, K v u x s * d u s y +
            b * D x y) →
        ∃ s : ℤˣ, ∑ w, (f w u).comp (f v w) = (s : ℤ) • ofMatrix D := by
  classical
  have h0 (a : ℤˣ) : a * a = 1 := Int.units_mul_self a
  obtain ⟨s, hs⟩ := exists_eq_mul_mul (fun v w u => (-1) ^ r u * c v w u)
    fun v w w' u h1 h2 h3 => by
      rw [mul_mul_mul_comm, h0, one_mul, hc h1 h2 h3, pow_add]
      ac_rfl
  let f (v u : V) : (G v →₀ ℤ) →+ (G u →₀ ℤ) :=
    if h : v = u then (-1 : ℤ) ^ r v • ofMatrix fun x y => d v x (h ▸ y)
    else if u < v then (s v u : ℤ) • ofMatrix (K v u) else 0
  have h1 (v : V) : f v v = (-1 : ℤ) ^ r v • ofMatrix (d v) := dif_pos rfl
  have h2 {v u : V} (h : u < v) : f v u = (s v u : ℤ) • ofMatrix (K v u) :=
    (dif_neg h.ne').trans (if_pos h)
  have h3 {v u : V} (h : ¬u ≤ v) : f v u = 0 :=
    (dif_neg fun h' => h h'.ge).trans (if_neg fun h' => h h'.le)
  have h4 {v t u : V} (ht : ¬(u ≤ t ∧ t ≤ v)) : (f t u).comp (f v t) = 0 := by
    by_cases h : t ≤ v
    · rw [h3 fun h' => ht ⟨h', h⟩, AddMonoidHom.zero_comp]
    · rw [h3 h, AddMonoidHom.comp_zero]
  refine ⟨f, s, h1, fun v u => h3, fun v u => h2, fun v w u h h' => (hs h h').symm, fun v => ?_,
    fun v u huv D b hK => ⟨s v u * (-1) ^ r u * b, ?_⟩⟩ <;>
    refine Finsupp.addHom_ext' fun x => AddMonoidHom.ext_int (Finsupp.ext fun y => ?_)
  · rw [sum_eq_single_of_mem v (mem_univ _) fun t _ ht => h4 fun h => ht (h.2.antisymm h.1), h1]
    exact (smul_ofMatrix_single _ _ _ _ x y).trans (by rw [hd, mul_zero]; rfl)
  let P (t : V) : ℤ := f t u (f v t (.single x 1)) y
  have h5 (t : V) : P t = (if t = v then P v else 0) + (if t = u then P u else 0) +
      if u < t ∧ t < v then P t else 0 := by
    by_cases hv' : t = v
    · simp [hv', huv.ne']
    by_cases hu' : t = u
    · simp [hu', huv.ne]
    by_cases h : u < t ∧ t < v
    · simp [hv', hu', h]
    · have h5 : P t = 0 := DFunLike.congr_fun (DFunLike.congr_fun
        (h4 fun h' => h ⟨h'.1.lt_of_ne' hu', h'.2.lt_of_ne hv'⟩) (.single x 1)) y
      simp [hv', hu', h, h5]
  have h5 : ∑ t, P t = P v + P u + ∑ t with u < t ∧ t < v, P t := by
    rw [sum_congr rfl fun t _ => h5 t, sum_add_distrib, sum_add_distrib, sum_filter]
    simp
  have h7 (t : V) (ht : t ∈ univ.filter fun t => u < t ∧ t < v) : P t = s v u * (-1) ^ r u *
      (c v t u * ∑ s, K v t x s * K t u s y) := by
    obtain ⟨h, h'⟩ := (mem_filter.1 ht).2
    have h7 : s t u * s v t = s v u * (-1) ^ r u * c v t u := by
      rw [mul_assoc, hs h h', mul_comm (s v u), mul_assoc, h0, mul_one, mul_comm]
    have h8 : (s t u * s v t : ℤ) = s v u * (-1) ^ r u * c v t u := by
      simpa using congrArg Units.val h7
    simp only [P, h2 h, h2 h', smul_ofMatrix_single]
    rw [h8, mul_assoc]
  have h8 : ((-1 : ℤ) ^ r u) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have h9 : (∑ w, (f w u).comp (f v w)) (.single x 1) y = ∑ t, P t := by
    simp [P, Finsupp.finsetSum_apply]
  have h10 : ofMatrix D (.single x 1) y = D x y := by simp [ofMatrix]
  refine h9.trans (h5.trans ?_)
  rw [sum_congr rfl h7, ← mul_sum, hK x y]
  simp only [P, h1, h2 huv, smul_ofMatrix_single]
  refine Eq.trans ?_ (congrArg (((s v u * (-1) ^ r u * b : ℤˣ) : ℤ) * ·) h10).symm
  push_cast
  rw [pow_succ, pow_add]
  linear_combination (-(s v u : ℤ) * (-1) ^ r v * ∑ t, d v x t * K v u t y) * h8

end FurtherProofs.SingularCube
