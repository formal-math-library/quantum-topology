/-
Weights and nilpotency on a crystal basis of the negative part of a quantum group.
-/
import Canon.Lemmas.Crystal.BasisCrystal
import Canon.Lemmas.Crystal.NegativeCrystalBasis
import Canon.Lemmas.Links3.Crystal.InducedOperator

/-!
# Crystal bases of the negative part: weights and nilpotency

Let `(L, B)` be a crystal basis of the negative part `f` of a quantum group.  Every member of `B`
has a degree `ν`, a sum of simple roots: it is the class of an element of `L` of degree `ν`, for one
`ν` only.  The operator `ẽ_i` lowers the degree by `i`, so a power of it kills the member.

## Main results

* `Published3.BasisCrystal.degree`: the degree of a member of `B`, with
  `Published3.BasisCrystal.degree_eq`.
* `Published3.BasisCrystal.degree_onClasses`: `ẽ_i` lowers the degree.
* `Published3.BasisCrystal.exists_pow_onClasses_eq_zero`: a power of `ẽ_i` kills every class.
* `Published3.BasisCrystal.onClasses_eq_iff`: `f̃_i b = b'` exactly when `ẽ_i b' = b`.
-/

namespace Published3.BasisCrystal

open QuantumGroup QuantumGroup.LusztigAlgebraB
open scoped Pointwise

variable {I : Type*} {C : CartanDatum I} {L : Submodule Crystal.regularAtZero (LusztigAlgebraB C)}
  {B : Set (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L))}

/-- Adding `i` to a tuple of multiplicities adds `α_i` to the combination of the `α_j` which it
gives. -/
theorem sum_add_single {P : Type*} [AddCommGroup P] (α : I → P) (ν : I →₀ ℕ) (i : I) :
    ((ν + Finsupp.single i 1).sum fun j k => k • α j) = (ν.sum fun j k => k • α j) + α i := by
  rw [Finsupp.sum_add_index' (h := fun j k => k • α j) (fun j => zero_smul ℕ (α j))
    (fun j k₁ k₂ => add_smul k₁ k₂ (α j)), Finsupp.sum_single_index (zero_smul ℕ (α i)), one_smul]

/-- Two elements of `L` of degrees `μ` and `ν` with the same class in `B` have `μ = ν`. -/
theorem degree_unique (h : IsCrystalBasis C L B) {μ ν : I →₀ ℕ} {x y : L}
    (hx : (x : LusztigAlgebraB C) ∈ weightSpace C μ)
    (hy : (y : LusztigAlgebraB C) ∈ weightSpace C ν)
    (hxy : (Submodule.Quotient.mk x :
      ↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) = Submodule.Quotient.mk y)
    (hB : Submodule.Quotient.mk x ∈ B) : μ = ν :=
  Crystal.eq_of_mk_eq_of_mem (iSupIndep_weightSpace C) h.weight_sum.le hx hy
    ((Crystal.mk_eq_mk_iff x y).mp hxy) fun h0 =>
      h.zero_notMem ((Crystal.mk_eq_zero_iff x).mpr h0 ▸ hB)

/-- Every member of `B` is the class of an element of `L` of degree `ν` for exactly one `ν`. -/
theorem existsUnique_degree (h : IsCrystalBasis C L B) (b : B) :
    ∃! ν : I →₀ ℕ, ∃ x : L, (x : LusztigAlgebraB C) ∈ weightSpace C ν ∧
      Submodule.Quotient.mk x = b.1 := by
  obtain ⟨ν, x, hx, hxb⟩ := h.basis_mem b b.2
  refine ⟨ν, ⟨x, hx, hxb⟩, ?_⟩
  rintro μ ⟨y, hy, hyb⟩
  exact degree_unique h hy hx (hyb.trans hxb.symm) (hyb ▸ b.2)

/-- The degree of a member `b` of a crystal basis `(L, B)` of the negative part: the tuple `ν` for
which `b` is the class of an element of `L` in the weight space `f_ν`. -/
noncomputable def degree (h : IsCrystalBasis C L B) (b : B) : I →₀ ℕ :=
  Exists.choose (existsUnique_degree h b).exists

/-- A member of `B` is the class of an element of `L` of its degree. -/
theorem exists_mem_degree (h : IsCrystalBasis C L B) (b : B) :
    ∃ x : L, (x : LusztigAlgebraB C) ∈ weightSpace C (degree h b) ∧ Submodule.Quotient.mk x = b.1 :=
  Exists.choose_spec (existsUnique_degree h b).exists

/-- The degree of a member of `B` is that of every homogeneous element which represents it. -/
theorem degree_eq (h : IsCrystalBasis C L B) {b : B} {ν : I →₀ ℕ} {x : L}
    (hx : (x : LusztigAlgebraB C) ∈ weightSpace C ν) (hxb : Submodule.Quotient.mk x = b.1) :
    degree h b = ν :=
  (existsUnique_degree h b).unique (exists_mem_degree h b) ⟨x, hx, hxb⟩

/-- The operator `ẽ_i` lowers the degree by `i`. -/
theorem degree_onClasses (h : IsCrystalBasis C L B) {i : I} {b b' : B}
    (hb : onClasses (kashiwaraE C i) (h.stable_e i) b.1 = b'.1) :
    degree h b = degree h b' + Finsupp.single i 1 := by
  obtain ⟨x, hx, hxb⟩ := exists_mem_degree h b
  rw [← hxb, onClasses_mk] at hb
  have h0 : degree h b i ≠ 0 := fun h0 => by
    refine h.zero_notMem ?_
    have h1 : (⟨kashiwaraE C i x, h.stable_e i x x.2⟩ : L) = 0 :=
      Subtype.ext (kashiwaraE_eq_zero_of_mem_weightSpace C i hx h0)
    rw [h1, Submodule.Quotient.mk_zero] at hb
    exact hb ▸ b'.2
  have hμ := Finsupp.sub_add_single_one_cancel h0
  have h2 : (kashiwaraE C i x : LusztigAlgebraB C) ∈
      weightSpace C (degree h b - Finsupp.single i 1) :=
    kashiwaraE_mem_weightSpace C i (hμ.symm ▸ hx)
  rw [degree_eq h (x := ⟨kashiwaraE C i x, h.stable_e i x x.2⟩) h2 hb, hμ]

/-- A power of `ẽ_i` kills every element of a weight space. -/
theorem kashiwaraE_pow_eq_zero (i : I) {ν : I →₀ ℕ} {x : LusztigAlgebraB C}
    (hx : x ∈ weightSpace C ν) {n : ℕ} (hn : ν i < n) : (kashiwaraE C i ^ n) x = 0 := by
  induction n generalizing ν x with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply]
    by_cases h0 : ν i = 0
    · rw [kashiwaraE_eq_zero_of_mem_weightSpace C i hx h0, map_zero]
    · have hν := Finsupp.sub_add_single_one_cancel h0
      refine ih (kashiwaraE_mem_weightSpace C i (hν.symm ▸ hx)) ?_
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega

/-- A power of the operator induced by `ẽ_i` kills every member of `B`. -/
theorem exists_pow_onClasses_eq_zero (h : IsCrystalBasis C L B) (i : I) (b : B) :
    ∃ n : ℕ, (onClasses (kashiwaraE C i) (h.stable_e i) ^ n) b.1 = 0 := by
  obtain ⟨ν, x, hx, hxb⟩ := h.basis_mem b b.2
  refine ⟨ν i + 1, ?_⟩
  rw [← hxb, onClasses_pow_mk, Submodule.Quotient.mk_eq_zero]
  have h0 : (⟨(kashiwaraE C i ^ (ν i + 1)) x, pow_apply_mem _ (h.stable_e i) _ x x.2⟩ : L) = 0 :=
    Subtype.ext (kashiwaraE_pow_eq_zero i hx (Nat.lt_succ_self _))
  rw [h0]
  exact zero_mem _

/-- The operator `ẽ_i` sends a member of `B` to a member of `B` or to zero. -/
theorem onClasses_stable_e_mem_or (h : IsCrystalBasis C L B) (i : I) (b : B) :
    onClasses (kashiwaraE C i) (h.stable_e i) b.1 ∈ B ∨
      onClasses (kashiwaraE C i) (h.stable_e i) b.1 = 0 := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ b.1
  rw [← hx, onClasses_mk]
  exact h.e_basis i x (hx ▸ b.2)

/-- The operator `f̃_i` sends a member of `B` to a member of `B`. -/
theorem onClasses_stable_f_mem (h : IsCrystalBasis C L B) (i : I) (b : B) :
    onClasses (kashiwaraF C i) (h.stable_f i) b.1 ∈ B := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ b.1
  rw [← hx, onClasses_mk]
  exact h.f_basis i x (hx ▸ b.2)

/-- For members `b`, `b'` of `B` one has `f̃_i b = b'` exactly when `ẽ_i b' = b`. -/
theorem onClasses_eq_iff (h : IsCrystalBasis C L B) (i : I) (b b' : B) :
    onClasses (kashiwaraF C i) (h.stable_f i) b.1 = b'.1 ↔
      onClasses (kashiwaraE C i) (h.stable_e i) b'.1 = b.1 := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ b.1
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ b'.1
  rw [← hx, ← hy, onClasses_mk, onClasses_mk]
  exact h.mk_kashiwaraF_eq_iff i x y (hx ▸ b.2) (hy ▸ b'.2)

end Published3.BasisCrystal
