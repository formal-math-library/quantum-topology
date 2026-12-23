/-
Products of linear forms in two variables.
-/
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# Products of linear forms in two variables

A vector `(a, b)` of the plane is written as the polynomial `a + b X`.  Over an algebraically closed
field every polynomial of degree at most `d` is a product of `d` such factors, which are unique up
to their order and up to constants.

## Main results

* `Published3.LinearFormProduct.toForm_tuple`: the product may be computed from any vectors on the
  lines.
* `Published3.LinearFormProduct.toForm_injective`, `Published3.LinearFormProduct.toForm_surjective`:
  the factorisation, for points of the projective line.
-/

namespace Published3.LinearFormProduct

open Polynomial
open scoped LinearAlgebra.Projectivization

variable {k : Type*} [Field k]

/-- The polynomial `a + b X` of the vector `(a, b)`. -/
noncomputable def linear (v : k × k) : k[X] := C v.1 + C v.2 * X

/-- The polynomial of a vector is zero only for the vector zero. -/
theorem linear_ne_zero {v : k × k} (hv : v ≠ 0) : linear v ≠ 0 := by
  intro h
  refine hv (Prod.ext ?_ ?_)
  · simpa [linear] using congrArg (fun p => coeff p 0) h
  · simpa [linear] using congrArg (fun p => coeff p 1) h

/-- The polynomial of a vector has degree at most one. -/
theorem natDegree_linear_le (v : k × k) : (linear v).natDegree ≤ 1 := by
  unfold linear
  compute_degree

/-- A multiple of a vector has a multiple as polynomial. -/
theorem linear_smul (a : k) (v : k × k) : linear (a • v) = C a * linear v := by
  simp [linear, mul_add, mul_assoc]

/-- The product of the linear polynomials of the chosen vectors on the lines of a multiset. -/
noncomputable def prod (s : Multiset (ℙ k (k × k))) : k[X] := (s.map fun p => linear p.rep).prod

/-- The product is not zero. -/
theorem prod_ne_zero (s : Multiset (ℙ k (k × k))) : prod s ≠ 0 := by
  refine Multiset.prod_ne_zero fun h => ?_
  obtain ⟨p, -, hp⟩ := Multiset.mem_map.1 h
  exact linear_ne_zero p.rep_nonzero hp

/-- The degree of the product is at most the number of factors. -/
theorem prod_mem_degreeLT {s : Multiset (ℙ k (k × k))} {d : ℕ} (hs : s.card = d) :
    prod s ∈ degreeLT k (d + 1) := by
  rw [mem_degreeLT]
  refine (degree_le_natDegree).trans_lt (Nat.cast_lt.2 (Nat.lt_succ_of_le ?_))
  subst hs
  unfold prod
  induction s using Multiset.induction_on with
  | empty => simp
  | cons p s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact natDegree_mul_le.trans (add_le_add (natDegree_linear_le _) ih)

/-- Vectors on given lines have, up to a constant, the product of the lines. -/
theorem exists_prod_mk (w : Multiset {v : k × k // v ≠ 0}) :
    ∃ a : k, a ≠ 0 ∧
      prod (w.map (Projectivization.mk' k)) = C a * (w.map fun v => linear v.1).prod := by
  induction w using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp [prod]⟩
  | cons v w ih =>
    obtain ⟨a, ha, h⟩ := ih
    obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep k v.1 v.2
    refine ⟨b * a, mul_ne_zero b.ne_zero ha, ?_⟩
    have hb' : linear (Projectivization.mk' k v).rep = C (b : k) * linear v.1 := by
      rw [← linear_smul]
      exact congrArg linear hb.symm
    rw [prod] at h ⊢
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, h, hb', Multiset.map_cons,
      Multiset.prod_cons, C_mul]
    ring

/-- The unordered tuple of the lines of `d` vectors. -/
def tuple {d : ℕ} (v : Fin d → {v : k × k // v ≠ 0}) : Sym (ℙ k (k × k)) d :=
  ⟨Finset.univ.val.map fun i => Projectivization.mk' k (v i), by simp⟩

/-- The vector `(-r, 1)`, whose polynomial is `X - r`. -/
def finiteVector (r : k) : {v : k × k // v ≠ 0} :=
  ⟨(-r, 1), fun h => one_ne_zero (congrArg Prod.snd h)⟩

/-- The vector `(1, 0)`, whose polynomial is constant. -/
def infiniteVector : {v : k × k // v ≠ 0} := ⟨(1, 0), fun h => one_ne_zero (congrArg Prod.fst h)⟩

/-- The lines of a multiset are those of the roots of their product, and the line of `(1, 0)` a
number of times. -/
theorem exists_eq (s : Multiset (ℙ k (k × k))) : ∃ m : ℕ,
    s = (prod s).roots.map (fun r => Projectivization.mk' k (finiteVector r)) +
      Multiset.replicate m (Projectivization.mk' k infiniteVector) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp [prod]⟩
  | cons p s ih =>
    obtain ⟨m, hm⟩ := ih
    have hp : prod (p ::ₘ s) = linear p.rep * prod s := by
      rw [prod, Multiset.map_cons, Multiset.prod_cons, prod]
    have hr : (prod (p ::ₘ s)).roots = (linear p.rep).roots + (prod s).roots := by
      rw [hp, roots_mul (mul_ne_zero (linear_ne_zero p.rep_nonzero) (prod_ne_zero s))]
    rw [hr, Multiset.map_add]
    by_cases hb : p.rep.2 = 0
    · have h0 : (linear p.rep).roots = 0 := by simp [linear, hb]
      have hpi : p = Projectivization.mk' k infiniteVector :=
        p.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff' k _ _ _ _).2
          ⟨p.rep.1, Prod.ext (by simp) (by simp [hb])⟩)
      refine ⟨m + 1, ?_⟩
      rw [h0, Multiset.map_zero, zero_add, Multiset.replicate_succ, ← hpi, Multiset.add_cons, hpi,
        ← hm]
    · have h1 : (linear p.rep).roots = {-(p.rep.2⁻¹ * p.rep.1)} := by
        rw [linear, add_comm, roots_C_mul_X_add_C _ hb]
      have hpf : p = Projectivization.mk' k (finiteVector (-(p.rep.2⁻¹ * p.rep.1))) :=
        p.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff' k _ _ _ _).2
          ⟨p.rep.2, Prod.ext (by simp [hb]) (by simp)⟩)
      refine ⟨m, ?_⟩
      rw [h1, Multiset.map_singleton, ← hpf, add_assoc, ← hm, Multiset.singleton_add]

/-- The class of the product of the lines of an unordered tuple. -/
noncomputable def toForm (k : Type*) [Field k] (d : ℕ) (s : Sym (ℙ k (k × k)) d) :
    ℙ k (degreeLT k (d + 1)) :=
  .mk k ⟨prod s.1, prod_mem_degreeLT s.2⟩ fun h => prod_ne_zero s.1 (congrArg Subtype.val h)

/-- The class of the product may be computed from any vectors on the lines. -/
theorem toForm_tuple {d : ℕ} (v : Fin d → {v : k × k // v ≠ 0}) :
    ∃ (q : degreeLT k (d + 1)) (hq : q ≠ 0), (q : k[X]) = ∏ i, (C (v i).1.1 + C (v i).1.2 * X) ∧
      toForm k d (tuple v) = .mk k q hq := by
  obtain ⟨a, ha, h⟩ := exists_prod_mk (Finset.univ.val.map v)
  rw [Multiset.map_map, Multiset.map_map] at h
  have h' : prod (tuple v).1 = C a * ∏ i, (C (v i).1.1 + C (v i).1.2 * X) := h
  have hq : a⁻¹ • prod (tuple v).1 = ∏ i, (C (v i).1.1 + C (v i).1.2 * X) := by
    rw [h', smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha, C_1, one_mul]
  refine ⟨a⁻¹ • ⟨prod (tuple v).1, prod_mem_degreeLT (tuple v).2⟩, ?_, hq, ?_⟩
  · exact smul_ne_zero (inv_ne_zero ha) fun h => prod_ne_zero (tuple v).1 (congrArg Subtype.val h)
  · refine (Projectivization.mk_eq_mk_iff' k _ _ _ _).2 ⟨a, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul]

/-- An unordered tuple is determined by the class of its product. -/
theorem toForm_injective (d : ℕ) : Function.Injective (toForm k d) := by
  intro s t h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).1 h
  have hr : (prod s.1).roots = (prod t.1).roots := by
    have ha' : (a : k) • prod t.1 = prod s.1 := congrArg Subtype.val ha
    rw [← ha', smul_eq_C_mul, roots_C_mul _ a.ne_zero]
  obtain ⟨m, hm⟩ := exists_eq s.1
  obtain ⟨n, hn⟩ := exists_eq t.1
  have hmn : m = n := by
    have h1 := congrArg Multiset.card hm
    have h2 := congrArg Multiset.card hn
    rw [hr] at h1
    simp only [Multiset.card_add, Multiset.card_replicate] at h1 h2
    have h3 := s.2
    have h4 := t.2
    omega
  exact Subtype.ext (by rw [hm, hn, hr, hmn])

/-- Over an algebraically closed field every polynomial is a product of linear forms. -/
theorem toForm_surjective [IsAlgClosed k] (d : ℕ) : Function.Surjective (toForm k d) := by
  intro q
  induction q using Projectivization.ind with
  | h q hq =>
    obtain ⟨q, hqd⟩ := q
    have hq0 : q ≠ 0 := fun h => hq (Subtype.ext h)
    have hs := IsAlgClosed.splits q
    have hn : q.natDegree ≤ d :=
      Nat.lt_succ_iff.1 ((natDegree_lt_iff_degree_lt hq0).2 (mem_degreeLT.1 hqd))
    have hc : q.roots.card = q.natDegree := hs.natDegree_eq_card_roots.symm
    let w : Multiset {v : k × k // v ≠ 0} :=
      q.roots.map finiteVector + Multiset.replicate (d - q.natDegree) infiniteVector
    have hw : (w.map fun v => linear v.1).prod = (q.roots.map fun r => X - C r).prod := by
      rw [Multiset.map_add, Multiset.map_map, Multiset.map_replicate, Multiset.prod_add,
        Multiset.prod_replicate]
      have h1 : linear (infiniteVector (k := k)).1 = 1 := by simp [linear, infiniteVector]
      have h2 : ((fun v : {v : k × k // v ≠ 0} => linear v.1) ∘ finiteVector) = fun r => X - C r :=
        funext fun r => by simp [linear, finiteVector]; ring
      rw [h1, one_pow, mul_one, h2]
    obtain ⟨a, ha, hp⟩ := exists_prod_mk w
    refine ⟨⟨w.map (Projectivization.mk' k), by simp [w, hc, hn]⟩, ?_⟩
    refine (Projectivization.mk_eq_mk_iff' k _ _ _ _).2 ⟨a * q.leadingCoeff⁻¹, Subtype.ext ?_⟩
    change (a * q.leadingCoeff⁻¹) • q = prod (w.map (Projectivization.mk' k))
    rw [hp, hw, smul_eq_C_mul, C_mul, mul_assoc]
    congr 1
    nth_rewrite 2 [hs.eq_prod_roots]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ (leadingCoeff_ne_zero.2 hq0), C_1, one_mul]

end Published3.LinearFormProduct
