import Canon.KLR.Flip
import Canon.Lemmas.KLR.Basic

/-!
# Lemmas on the flip of diagrams about a horizontal axis

`KLRAlgebra.psi` reverses products, fixes the generators `1_i`, `x_{a,i}`, exchanges `τ_{a,i}`
with `τ_{a,s_a(i)}`, is an involution, and preserves degrees for a symmetric form.
-/

universe u v

open MulOpposite

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν : Multiset I}

theorem psi_apply (x : KLRAlgebra Q ν) :
    psi Q ν x = unop (lift Q (flipGen Q ν) (flipGen_rel Q ν) x) := rfl

/-- `ψ` reverses products. -/
theorem psi_mul (x y : KLRAlgebra Q ν) : psi Q ν (x * y) = psi Q ν y * psi Q ν x := by
  rw [psi_apply, psi_apply, psi_apply, map_mul, unop_mul]

@[simp]
theorem psi_one : psi Q ν 1 = 1 := by
  rw [psi_apply, map_one, unop_one]

@[simp]
theorem psi_idem (i : Seq ν) : psi Q ν (idem Q i) = idem Q i := by
  rw [psi_apply, lift_idem]; rfl

@[simp]
theorem psi_dot (a : Fin (Multiset.card ν)) (i : Seq ν) : psi Q ν (dot Q a i) = dot Q a i := by
  rw [psi_apply, lift_dot]; rfl

@[simp]
theorem psi_cross (a : Fin (Multiset.card ν - 1)) (i : Seq ν) :
    psi Q ν (cross Q a i) = cross Q a (i.swap a) := by
  rw [psi_apply, lift_cross]; rfl

theorem psi_algebraMap (r : k) :
    psi Q ν (algebraMap k (KLRAlgebra Q ν) r) = algebraMap k (KLRAlgebra Q ν) r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, psi_one]

/-- `ψ` is an involution. -/
theorem psi_psi (x : KLRAlgebra Q ν) : psi Q ν (psi Q ν x) = x := by
  obtain ⟨p, rfl⟩ := mk_surjective Q x
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, psi_algebraMap, psi_algebraMap]
  | grade1 g =>
    rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
    · exact (congrArg (psi Q ν) (psi_idem Q i)).trans (psi_idem Q i)
    · exact (congrArg (psi Q ν) (psi_dot Q a i)).trans (psi_dot Q a i)
    · refine (congrArg (psi Q ν) (psi_cross Q a i)).trans ?_
      rw [psi_cross, Seq.swap_swap]
      rfl
  | mul p q hp hq => rw [map_mul, psi_mul, psi_mul, hp, hq]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]

/-- `ψ` takes `1_j R(ν) 1_i` to `1_i R(ν) 1_j`. -/
theorem psi_idem_mul_mul_idem (i j : Seq ν) (x : KLRAlgebra Q ν) :
    psi Q ν (idem Q j * x * idem Q i) = idem Q i * psi Q ν x * idem Q j := by
  rw [psi_mul, psi_mul, psi_idem, psi_idem, mul_assoc]

@[simp]
theorem psi_dotSum (a : Fin (Multiset.card ν)) : psi Q ν (dotSum Q a) = dotSum Q a := by
  simp only [dotSum, map_sum, psi_dot]

@[simp]
theorem psi_crossSum (a : Fin (Multiset.card ν - 1)) : psi Q ν (crossSum Q a) = crossSum Q a := by
  simp only [crossSum, map_sum, psi_cross]
  exact Fintype.sum_equiv ⟨Seq.swap a, Seq.swap a, Seq.swap_swap a, Seq.swap_swap a⟩ _ _
    fun i => rfl

theorem psi_gen_mem_grading (c : I → I → ℤ) (hc : ∀ i j, c i j = c j i) (g : Gen ν) :
    psi Q ν (gen Q ν g) ∈ grading c Q ν (genDegree c g) := by
  rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
  · exact (psi_idem Q i).symm ▸ idem_mem_grading c Q ν i
  · exact (psi_dot Q a i).symm ▸ dot_mem_grading c Q ν a i
  · have h := cross_mem_grading c Q ν a (i.swap a)
    rw [Seq.swap_apply_lo, Seq.swap_apply_hi, hc] at h
    exact (psi_cross Q a i).symm ▸ h

/-- `ψ` preserves degrees, for a symmetric form `c`. -/
theorem psi_mem_grading (c : I → I → ℤ) (hc : ∀ i j, c i j = c j i) {d : ℤ}
    {x : KLRAlgebra Q ν} (hx : x ∈ grading c Q ν d) : psi Q ν x ∈ grading c Q ν d := by
  induction hx using Submodule.span_induction with
  | mem y h =>
    obtain ⟨l, rfl, rfl⟩ := h
    induction l with
    | nil => simpa using one_mem_grading c Q ν
    | cons g l ih =>
      rw [List.map_cons, List.map_cons, List.prod_cons, psi_mul, List.sum_cons, add_comm]
      exact mul_mem_grading c Q ν ih (psi_gen_mem_grading Q c hc g)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul r x _ ih => rw [map_smul]; exact Submodule.smul_mem _ r ih

end KLRAlgebra
