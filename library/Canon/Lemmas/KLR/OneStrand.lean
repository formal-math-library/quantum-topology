import Canon.Lemmas.KLR.TensorProductAlgebra
import Mathlib.RingTheory.AdjoinRoot

/-!
# One red strand and one black strand: truncated polynomials

For one red strand with weight `λ` and one black strand with label `i`, Webster's tensor
product algebra is the truncated polynomial ring `k[X]/(X^n)` with `n = λ^i`: the only triple
that is not violated has the black strand on the right of the red strand, its idempotent is
the unit, and the dot on the black strand is the class of `X`.

* `KLR.TensorProductAlgebra.truncEquiv Q lam i`: the isomorphism
  `TensorProductAlgebra Q lam {i} ≃ₐ[k] AdjoinRoot (X ^ lam 0 i)`.
* `KLR.TensorProductAlgebra.dotBasis Q lam i`: the basis `1, y, …, y^(n-1)` of powers of the
  dot, and `finrank_oneStrand`: the rank is `lam 0 i`.
* `KLR.TensorProductAlgebra.oneDot_pow_mem_grading`: `y^j` is homogeneous of degree
  `2 * d i * j`.
-/

universe u v

open Polynomial

namespace KLR

open KLRAlgebra (Seq)

variable {I : Type u}

namespace StendhalTriple

variable (lam : Fin 1 → I → ℕ) (i : I)

/-- The triple with one red strand and one black strand with label `i` on its right. -/
def oneRight : StendhalTriple lam ({i} : Multiset I) :=
  ⟨⟨fun _ => i, rfl⟩, ⟨fun _ => 0, fun _ _ _ => le_rfl⟩⟩

/-- The triple with one red strand and one black strand with label `i` on its left. -/
def oneLeft : StendhalTriple lam ({i} : Multiset I) :=
  ⟨⟨fun _ => i, rfl⟩, ⟨fun _ => 1, fun _ _ _ => le_rfl⟩⟩

variable {lam i}

/-- For one red strand and one black strand, a triple whose black strand is on the right of the red
strand is `oneRight lam i`. -/
theorem eq_oneRight {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.kappa 0 = 0) :
    s = oneRight lam i := by
  have := Seq.subsingleton_of_forall_eq (KLRAlgebra.forall_eq_singleton i)
  refine ext (Subsingleton.elim _ _) (OrderHom.ext _ _ (funext fun m => ?_))
  rw [Subsingleton.elim m 0, hs]
  rfl

/-- For one red strand and one black strand, a triple with the black strand on the left of the red
strand is violated. -/
theorem isViolated_of_kappa_ne {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.kappa 0 ≠ 0) :
    s.IsViolated := by
  refine ⟨⟨0, by simp⟩, fun m => ?_⟩
  rw [Subsingleton.elim m 0]
  exact Nat.pos_of_ne_zero fun h => hs (Fin.ext h)

/-- The triple with the black strand on the left of the red strand is violated. -/
theorem oneLeft_isViolated : (oneLeft lam i).IsViolated :=
  isViolated_of_kappa_ne fun h => Nat.one_ne_zero (congrArg Fin.val h)

/-- Moving the black strand from the right of the red strand to its left is a step. -/
theorem oneRight_step : (oneRight lam i).Step 0 (oneLeft lam i) :=
  ⟨rfl, rfl, fun m' hm' => absurd (Subsingleton.elim m' 0) hm'⟩

end StendhalTriple

namespace TensorProductAlgebra

section OneStrand

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 1 → I → ℕ)
  (i : I)

/-- With one red and one black strand, the idempotent of the triple with the black strand on
the right is the unit of `T^λ`. -/
theorem idem_oneRight : idem Q lam (StendhalTriple.oneRight lam i) = 1 := by
  rw [← sum_idem Q lam]
  refine (Finset.sum_eq_single _ (fun s _ hs => ?_) fun h => absurd (Finset.mem_univ _) h).symm
  exact idem_eq_zero_of_isViolated Q lam
    (StendhalTriple.isViolated_of_kappa_ne fun h => hs (StendhalTriple.eq_oneRight h))

/-- The dot on the black strand, for one red strand and one black strand with label `i`. -/
noncomputable def oneDot : TensorProductAlgebra Q lam ({i} : Multiset I) :=
  mk Q lam (StendhalAlgebra.dot Q lam (StendhalTriple.oneRight_step (lam := lam) (i := i)).strand
    (StendhalTriple.oneRight lam i))

/-- Every dot on the triple with the black strand on the right is the dot `oneDot`. -/
theorem mk_dot_eq_oneDot (a : Fin (Multiset.card ({i} : Multiset I)))
    {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.kappa 0 = 0) :
    mk Q lam (StendhalAlgebra.dot Q lam a s) = oneDot Q lam i := by
  rw [oneDot, StendhalTriple.eq_oneRight hs]
  congr 2
  exact Fin.ext (by
    have h1 := a.2
    simp only [Multiset.card_singleton] at h1
    rw [StendhalTriple.Step.strand_val]
    show (a : ℕ) = 0
    omega)

/-- The cyclotomic relation: the dot to the power `λ^i` vanishes. -/
theorem oneDot_pow : oneDot Q lam i ^ lam 0 i = 0 := by
  have h := mk_dot_pow_mul_idem_eq_zero Q lam (StendhalTriple.oneRight_step (lam := lam) (i := i))
    StendhalTriple.oneLeft_isViolated
  rw [map_mul, map_pow, mk_idem, idem_oneRight, mul_one] at h
  exact h

/-- The representation of `R(i) = k[x]` on `k[X]/(X^n)` with `x ↦ X`. -/
noncomputable def truncKLR (n : ℕ) :
    KLRAlgebra Q ({i} : Multiset I) →ₐ[k] AdjoinRoot (X ^ n : k[X]) :=
  (Polynomial.aeval (AdjoinRoot.root (X ^ n : k[X]))).comp (KLRAlgebra.toPolynomial Q i)

/-- The homomorphism from `R(i)` to the truncated polynomial ring `k[X]/(X^n)` sends the idempotent
to `1`. -/
theorem truncKLR_idem (n : ℕ) (s : Seq ({i} : Multiset I)) :
    truncKLR Q i n (KLRAlgebra.idem Q s) = 1 := by
  simp [truncKLR, KLRAlgebra.toPolynomial]

/-- The homomorphism from `R(i)` to the truncated polynomial ring `k[X]/(X^n)` sends the dot to the
class of `X`. -/
theorem truncKLR_dot (n : ℕ) (a : Fin (Multiset.card ({i} : Multiset I)))
    (s : Seq ({i} : Multiset I)) :
    truncKLR Q i n (KLRAlgebra.dot Q a s) = AdjoinRoot.root (X ^ n : k[X]) := by
  simp [truncKLR, KLRAlgebra.toPolynomial]

/-- The `n`-th power of the class of `X` in `k[X]/(X^n)` is zero. -/
theorem root_pow (n : ℕ) : AdjoinRoot.root (X ^ n : k[X]) ^ n = 0 := by
  have h := AdjoinRoot.eval₂_root (X ^ n : k[X])
  rwa [eval₂_pow, eval₂_X] at h

/-- For one red strand with weight `λ` and one black strand with label `i`, the homomorphism
from `T^λ` to `k[X]/(X^(λ^i))` that sends the dot to the class of `X`. -/
noncomputable def truncRep :
    TensorProductAlgebra Q lam ({i} : Multiset I) →ₐ[k] AdjoinRoot (X ^ lam 0 i : k[X]) :=
  cycloRep Q lam (truncKLR Q i (lam 0 i)) (fun a s _ => by
    rw [map_mul, map_pow, truncKLR_dot, truncKLR_idem, seq_singleton_apply, mul_one, root_pow])

/-- The representation of `T^λ` on the truncated polynomial ring, for one red strand and one black
strand, sends the idempotent of the triple with the black strand on the right to `1`. -/
theorem truncRep_idem {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.kappa 0 = 0) :
    truncRep Q lam i (idem Q lam s) = 1 := by
  rw [truncRep, cycloRep_idem _ _ _ _ hs, truncKLR_idem]

/-- The representation of `T^λ` on the truncated polynomial ring sends the dot on the black strand
on the right of the red strand to the class of `X`. -/
theorem truncRep_dot (a : Fin (Multiset.card ({i} : Multiset I)))
    {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.kappa 0 = 0) :
    truncRep Q lam i (mk Q lam (StendhalAlgebra.dot Q lam a s)) =
      AdjoinRoot.root (X ^ lam 0 i : k[X]) := by
  rw [truncRep, cycloRep_dot _ _ _ _ _ hs, truncKLR_dot]

/-- The representation of `T^λ` on the truncated polynomial ring sends the element `oneDot` to the
class of `X`. -/
theorem truncRep_oneDot :
    truncRep Q lam i (oneDot Q lam i) = AdjoinRoot.root (X ^ lam 0 i : k[X]) :=
  truncRep_dot Q lam i _ rfl

/-- The homomorphism from `k[X]/(X^(λ^i))` to `T^λ` that sends the class of `X` to the dot. -/
noncomputable def truncInv :
    AdjoinRoot (X ^ lam 0 i : k[X]) →ₐ[k] TensorProductAlgebra Q lam ({i} : Multiset I) :=
  Ideal.Quotient.liftₐ (Ideal.span {(X ^ lam 0 i : k[X])}) (aeval (oneDot Q lam i)) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
    rw [map_mul, map_pow, aeval_X, oneDot_pow, zero_mul])

/-- The homomorphism from the truncated polynomial ring to `T^λ` sends the class of a polynomial `p`
to `p` evaluated at the dot. -/
theorem truncInv_mk (p : k[X]) :
    truncInv Q lam i (AdjoinRoot.mk (X ^ lam 0 i : k[X]) p) = aeval (oneDot Q lam i) p :=
  rfl

/-- The homomorphism from the truncated polynomial ring to `T^λ` sends the class of `X` to the
dot. -/
theorem truncInv_root :
    truncInv Q lam i (AdjoinRoot.root (X ^ lam 0 i : k[X])) = oneDot Q lam i := by
  rw [AdjoinRoot.root, truncInv_mk, aeval_X]

/-- The homomorphism from the truncated polynomial ring to `T^λ` followed by the representation is
the identity. -/
theorem truncRep_comp_truncInv :
    (truncRep Q lam i).comp (truncInv Q lam i) = AlgHom.id k _ :=
  AdjoinRoot.algHom_ext (by
    rw [AlgHom.comp_apply, truncInv_root, truncRep_oneDot, AlgHom.id_apply])

/-- The class of a diagram whose top triple is violated vanishes. -/
theorem mk_eq_zero_of_idem_mul {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.kappa 0 ≠ 0)
    {x : StendhalAlgebra Q lam ({i} : Multiset I)} (hx : StendhalAlgebra.idem Q lam s * x = x) :
    mk Q lam x = 0 := by
  rw [← hx, map_mul, mk_idem,
    idem_eq_zero_of_isViolated Q lam (StendhalTriple.isViolated_of_kappa_ne hs), zero_mul]

/-- The class of a diagram whose bottom triple is violated vanishes. -/
theorem mk_eq_zero_of_mul_idem {s : StendhalTriple lam ({i} : Multiset I)} (hs : s.kappa 0 ≠ 0)
    {x : StendhalAlgebra Q lam ({i} : Multiset I)} (hx : x * StendhalAlgebra.idem Q lam s = x) :
    mk Q lam x = 0 := by
  rw [← hx, map_mul, mk_idem,
    idem_eq_zero_of_isViolated Q lam (StendhalTriple.isViolated_of_kappa_ne hs), mul_zero]

/-- The representation of `T^λ` on the truncated polynomial ring followed by the homomorphism back
is the identity. -/
theorem truncInv_comp_truncRep :
    (truncInv Q lam i).comp (truncRep Q lam i) = AlgHom.id k _ := by
  refine hom_ext Q lam (StendhalAlgebra.hom_ext Q lam (fun s => ?_) (fun a s => ?_)
    (fun a _ _ => (KLRAlgebra.not_fin_singleton i a).elim) (fun m s t h => ?_)
    (fun m s t h => ?_))
  · show truncInv Q lam i (truncRep Q lam i (idem Q lam s)) = idem Q lam s
    by_cases hs : s.kappa 0 = 0
    · rw [truncRep_idem Q lam i hs, map_one, StendhalTriple.eq_oneRight hs, idem_oneRight]
    · rw [truncRep, cycloRep_idem_of_ne _ _ _ _ hs, map_zero,
        idem_eq_zero_of_isViolated Q lam (StendhalTriple.isViolated_of_kappa_ne hs)]
  · show truncInv Q lam i (truncRep Q lam i (mk Q lam (StendhalAlgebra.dot Q lam a s))) =
      mk Q lam (StendhalAlgebra.dot Q lam a s)
    by_cases hs : s.kappa 0 = 0
    · rw [truncRep_dot Q lam i a hs, truncInv_root, mk_dot_eq_oneDot Q lam i a hs]
    · rw [truncRep, cycloRep_dot_of_ne _ _ _ _ _ hs, map_zero,
        mk_eq_zero_of_idem_mul Q lam i hs (StendhalAlgebra.idem_mul_dot Q lam a s)]
  · obtain rfl : m = 0 := Subsingleton.elim m 0
    show truncInv Q lam i (truncRep Q lam i (mk Q lam (StendhalAlgebra.up Q lam h))) =
      mk Q lam (StendhalAlgebra.up Q lam h)
    have ht : t.kappa 0 ≠ 0 := fun h0 => by
      have h1 := h.kappa_eq
      rw [h0] at h1
      exact absurd h1 (Nat.succ_ne_zero _).symm
    rw [truncRep, cycloRep_up, map_zero,
      mk_eq_zero_of_idem_mul Q lam i ht (StendhalAlgebra.idem_mul_up Q lam h)]
  · obtain rfl : m = 0 := Subsingleton.elim m 0
    show truncInv Q lam i (truncRep Q lam i (mk Q lam (StendhalAlgebra.down Q lam h))) =
      mk Q lam (StendhalAlgebra.down Q lam h)
    have ht : t.kappa 0 ≠ 0 := fun h0 => by
      have h1 := h.kappa_eq
      rw [h0] at h1
      exact absurd h1 (Nat.succ_ne_zero _).symm
    rw [truncRep, cycloRep_down, map_zero,
      mk_eq_zero_of_mul_idem Q lam i ht (StendhalAlgebra.down_mul_idem Q lam h)]

/-- For one red strand with weight `λ` and one black strand with label `i`, Webster's algebra
`T^λ` is the truncated polynomial ring `k[X]/(X^(λ^i))`; the dot is the class of `X`. -/
noncomputable def truncEquiv :
    TensorProductAlgebra Q lam ({i} : Multiset I) ≃ₐ[k] AdjoinRoot (X ^ lam 0 i : k[X]) :=
  AlgEquiv.ofAlgHom (truncRep Q lam i) (truncInv Q lam i) (truncRep_comp_truncInv Q lam i)
    (truncInv_comp_truncRep Q lam i)

/-- The isomorphism of `T^λ` with the truncated polynomial ring sends the dot to the class of
`X`. -/
@[simp]
theorem truncEquiv_oneDot :
    truncEquiv Q lam i (oneDot Q lam i) = AdjoinRoot.root (X ^ lam 0 i : k[X]) :=
  truncRep_oneDot Q lam i

/-- The inverse of the isomorphism of `T^λ` with the truncated polynomial ring sends the class of
`X` to the dot. -/
@[simp]
theorem truncEquiv_symm_root :
    (truncEquiv Q lam i).symm (AdjoinRoot.root (X ^ lam 0 i : k[X])) = oneDot Q lam i :=
  truncInv_root Q lam i

/-- The powers `1, y, …, y^(λ^i - 1)` of the dot form a basis of `T^λ`, for one red strand with
weight `λ` and one black strand with label `i`. -/
noncomputable def dotBasis [Nontrivial k] :
    Module.Basis (Fin (lam 0 i)) k (TensorProductAlgebra Q lam ({i} : Multiset I)) :=
  ((AdjoinRoot.powerBasis' (monic_X_pow (lam 0 i))).basis.map
    (truncEquiv Q lam i).symm.toLinearEquiv).reindex (finCongr (natDegree_X_pow (lam 0 i)))

/-- The `j`-th element of the basis of `T^λ`, for one red strand and one black strand, is the `j`-th
power of the dot. -/
theorem dotBasis_apply [Nontrivial k] (j : Fin (lam 0 i)) :
    dotBasis Q lam i j = oneDot Q lam i ^ (j : ℕ) := by
  rw [dotBasis, Module.Basis.reindex_apply, Module.Basis.map_apply, PowerBasis.basis_eq_pow,
    AdjoinRoot.powerBasis'_gen, AlgEquiv.toLinearEquiv_apply, map_pow, truncEquiv_symm_root]
  rfl

/-- For one red strand with weight `λ` and one black strand with label `i`, the algebra `T^λ`
is free of rank `λ^i`. -/
theorem finrank_oneStrand [Nontrivial k] :
    Module.finrank k (TensorProductAlgebra Q lam ({i} : Multiset I)) = lam 0 i := by
  rw [Module.finrank_eq_card_basis (dotBasis Q lam i), Fintype.card_fin]

/-- With one red and one black strand and `λ^i = 0`, the algebra `T^λ` is zero. -/
theorem subsingleton_oneStrand (h : lam 0 i = 0) :
    Subsingleton (TensorProductAlgebra Q lam ({i} : Multiset I)) := by
  refine subsingleton_of_zero_eq_one ?_
  have h1 := oneDot_pow Q lam i
  rw [h, pow_zero] at h1
  exact h1.symm

section Grading

variable (c : I → I → ℤ) (d : I → ℤ)

/-- The `j`-th power of the dot is homogeneous of degree `2 * d i * j`. -/
theorem oneDot_pow_mem_grading (j : ℕ) :
    oneDot Q lam i ^ j ∈ grading c d Q lam ({i} : Multiset I) (2 * d i * j) := by
  induction j with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact one_mem_grading Q lam c d
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    have h : oneDot Q lam i ∈ grading c d Q lam ({i} : Multiset I) (2 * d i) :=
      mk_mem_grading Q lam c d (StendhalAlgebra.dot_mem_grading Q lam c d
        (StendhalTriple.oneRight_step (lam := lam) (i := i)).strand (StendhalTriple.oneRight lam i))
    exact mul_mem_grading Q lam c d ih h

/-- The homogeneous elements of degree `n` of `T^λ`, for one red and one black strand with
label `i`, are the combinations of the powers `y^j` of the dot with `2 * d i * j = n`. -/
theorem grading_oneStrand (n : ℤ) :
    grading c d Q lam ({i} : Multiset I) n =
      Submodule.span k {x | ∃ j : ℕ, 2 * d i * j = n ∧ x = oneDot Q lam i ^ j} := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · have h := map_mem_of_mem_grading Q lam c d (AlgHom.id k _)
      (fun m => Submodule.span k {x | ∃ j : ℕ, 2 * d i * j = m ∧ x = oneDot Q lam i ^ j})
      (Submodule.subset_span ⟨0, by simp, by simp⟩) ?_ ?_ hx
    · exact h
    · intro m m' x y hx hy
      have h : Submodule.span k {x | ∃ j : ℕ, 2 * d i * j = m ∧ x = oneDot Q lam i ^ j} *
          Submodule.span k {x | ∃ j : ℕ, 2 * d i * j = m' ∧ x = oneDot Q lam i ^ j} ≤
          Submodule.span k {x | ∃ j : ℕ, 2 * d i * j = m + m' ∧ x = oneDot Q lam i ^ j} := by
        rw [Submodule.span_mul_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨j, hj, rfl⟩, _, ⟨j', hj', rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨j + j', by rw [Nat.cast_add, mul_add, hj, hj'],
          (pow_add _ _ _).symm⟩
      exact h (Submodule.mul_mem_mul hx hy)
    · rintro (s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩)
      · show idem Q lam s ∈ Submodule.span k {x | ∃ j : ℕ, 2 * d i * j = 0 ∧ _}
        by_cases hs : s.kappa 0 = 0
        · rw [StendhalTriple.eq_oneRight hs, idem_oneRight]
          exact Submodule.subset_span ⟨0, by simp, by simp⟩
        · rw [idem_eq_zero_of_isViolated Q lam (StendhalTriple.isViolated_of_kappa_ne hs)]
          exact Submodule.zero_mem _
      · show mk Q lam (StendhalAlgebra.dot Q lam a s) ∈
          Submodule.span k {x | ∃ j : ℕ, 2 * d i * j = 2 * d (s.seq a) ∧ _}
        rw [seq_singleton_apply]
        by_cases hs : s.kappa 0 = 0
        · exact Submodule.subset_span ⟨1, by simp, by rw [pow_one, mk_dot_eq_oneDot Q lam i a hs]⟩
        · rw [mk_eq_zero_of_idem_mul Q lam i hs (StendhalAlgebra.idem_mul_dot Q lam a s)]
          exact Submodule.zero_mem _
      · exact (KLRAlgebra.not_fin_singleton i a).elim
      · obtain rfl : m = 0 := Subsingleton.elim m 0
        show mk Q lam (StendhalAlgebra.up Q lam h) ∈ _
        have ht : t.kappa 0 ≠ 0 := fun h0 => by
          have h1 := h.kappa_eq
          rw [h0] at h1
          exact absurd h1 (Nat.succ_ne_zero _).symm
        rw [mk_eq_zero_of_idem_mul Q lam i ht (StendhalAlgebra.idem_mul_up Q lam h)]
        exact Submodule.zero_mem _
      · obtain rfl : m = 0 := Subsingleton.elim m 0
        show mk Q lam (StendhalAlgebra.down Q lam h) ∈ _
        have ht : t.kappa 0 ≠ 0 := fun h0 => by
          have h1 := h.kappa_eq
          rw [h0] at h1
          exact absurd h1 (Nat.succ_ne_zero _).symm
        rw [mk_eq_zero_of_mul_idem Q lam i ht (StendhalAlgebra.down_mul_idem Q lam h)]
        exact Submodule.zero_mem _
  · rintro _ ⟨j, rfl, rfl⟩
    exact oneDot_pow_mem_grading Q lam i c d j

end Grading

end OneStrand

end TensorProductAlgebra

end KLR
