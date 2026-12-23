/-
Roots of matrix Lie algebras with respect to their diagonal matrices.
-/
import Canon.Lie.Root
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Semisimple.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Roots of matrix Lie algebras with respect to the diagonal matrices

Facts on models in which roots and their square lengths are computed.  The subalgebra `H` is
any Lie subalgebra whose members are the diagonal matrices, so that the facts apply to every
way of writing it down.

* Lie algebras of matrices: the bracket with a diagonal matrix; an ideal contains the parts of
  each weight of its members, and a nonzero diagonal matrix; the trace form identifies the
  diagonal matrices with their dual.
* `gl₂`: the roots of an ideal are the form `h ↦ h 0 0 - h 1 1` and its negative; the matrices
  of trace zero are a simple ideal; a bilinear form identifies the diagonal matrices with their
  dual when its matrix on the two diagonal matrix units is invertible.
* `sp₄`: coordinates `spFour` and the bracket in coordinates; `sp₄` is simple; its roots are the
  eight forms `h ↦ p * h₁ + q * h₂` with `(p, q)` among `(±2, 0)`, `(0, ±2)`, `(±1, ±1)`; in the
  form on the dual induced by the trace form their square lengths are `2` and `1`.
-/

namespace LieSubalgebra

attribute [local instance] LieRing.ofAssociativeRing

section Diagonal

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]

/-- The bracket of a diagonal matrix `h` with a matrix `x`, entry by entry. -/
theorem lie_apply_of_diag {h : Matrix n n K} (hd : ∀ i j, i ≠ j → h i j = 0) (x : Matrix n n K)
    (i j : n) : ⁅h, x⁆ i j = (h i i - h j j) * x i j := by
  rw [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_eq_single i, Finset.sum_eq_single j]
  · ring
  · intro l _ hl
    rw [hd l j hl, mul_zero]
  · simp
  · intro l _ hl
    rw [hd i l (Ne.symm hl), zero_mul]
  · simp

variable [DecidableEq K] (A : LieSubalgebra K (Matrix n n K)) (J : LieIdeal K A)

/-- An ideal of a Lie algebra of matrices contains, with a matrix `x`, the matrices whose
entries are those of `x` multiplied by the values of a product of linear factors on the
differences of the diagonal entries of a diagonal matrix `h` of the Lie algebra. -/
theorem exists_mem_forall_apply_eq_prod (h : A) (hd : ∀ i j, i ≠ j → h.1 i j = 0) {x : A}
    (hx : x ∈ J) (S : Finset K) :
    ∃ y ∈ J, ∀ i j, y.1 i j = (∏ c ∈ S, (h.1 i i - h.1 j j - c)) * x.1 i j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨x, hx, fun i j => by simp⟩
  | insert c S hc ih =>
    obtain ⟨y, hy, hyx⟩ := ih
    refine ⟨⁅h, y⁆ - c • y, J.sub_mem (J.lie_mem hy) (J.smul_mem c hy), fun i j => ?_⟩
    have e : (⁅h, y⁆ - c • y : A).1 i j = ⁅h.1, y.1⁆ i j - c * y.1 i j := rfl
    rw [e, lie_apply_of_diag hd, hyx, Finset.prod_insert hc]
    ring

/-- An ideal of a Lie algebra of matrices contains, with a matrix `x`, its part of any weight
`μ` for a diagonal matrix `h` of the Lie algebra: the entries `x i j` with `h i i - h j j = μ`. -/
theorem exists_mem_forall_apply_eq_ite (h : A) (hd : ∀ i j, i ≠ j → h.1 i j = 0) {x : A}
    (hx : x ∈ J) (μ : K) :
    ∃ y ∈ J, ∀ i j, y.1 i j = if h.1 i i - h.1 j j = μ then x.1 i j else 0 := by
  classical
  obtain ⟨y, hy, hyx⟩ := exists_mem_forall_apply_eq_prod A J h hd hx
    ((Finset.univ.image fun p : n × n => h.1 p.1 p.1 - h.1 p.2 p.2).erase μ)
  have hc : (∏ c ∈ (Finset.univ.image fun p : n × n => h.1 p.1 p.1 - h.1 p.2 p.2).erase μ,
      (μ - c)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun c hcS => sub_ne_zero.2 (Finset.ne_of_mem_erase hcS).symm
  refine ⟨(∏ c ∈ (Finset.univ.image fun p : n × n => h.1 p.1 p.1 - h.1 p.2 p.2).erase μ,
      (μ - c))⁻¹ • y, J.smul_mem _ hy, fun i j => ?_⟩
  change (∏ c ∈ (Finset.univ.image fun p : n × n => h.1 p.1 p.1 - h.1 p.2 p.2).erase μ,
      (μ - c))⁻¹ * y.1 i j = _
  rw [hyx]
  split_ifs with hw
  · rw [hw, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  · have e : ∏ c ∈ (Finset.univ.image fun p : n × n => h.1 p.1 p.1 - h.1 p.2 p.2).erase μ,
        (h.1 i i - h.1 j j - c) = 0 :=
      Finset.prod_eq_zero (i := h.1 i i - h.1 j j)
        (Finset.mem_erase.2 ⟨hw, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩)
        (sub_self _)
    rw [e, zero_mul, mul_zero]

/-- Let a Lie algebra of matrices be closed under transposition and contain a diagonal matrix
whose diagonal entries are distinct and contain no three terms in arithmetic progression.  An
ideal that contains a matrix with a nonzero entry off the diagonal contains a nonzero diagonal
matrix. -/
theorem exists_mem_diag_ne_zero (hA : ∀ x ∈ A, x.transpose ∈ A) (h : A)
    (hd : ∀ i j, i ≠ j → h.1 i j = 0) (hinj : ∀ i j, h.1 i i = h.1 j j → i = j)
    (hap : ∀ i j k, h.1 k k - h.1 i i = h.1 i i - h.1 j j → i = j) {x : A} (hx : x ∈ J)
    {i₀ j₀ : n} (hij : i₀ ≠ j₀) (hx0 : x.1 i₀ j₀ ≠ 0) :
    ∃ t ∈ J, (∀ i j, i ≠ j → t.1 i j = 0) ∧ t ≠ 0 := by
  obtain ⟨y, hy, hyx⟩ := exists_mem_forall_apply_eq_ite A J h hd hx (h.1 i₀ i₀ - h.1 j₀ j₀)
  refine ⟨⁅y, (⟨y.1.transpose, hA _ y.2⟩ : A)⁆, lie_mem_left K A J _ _ hy, ?_, ?_⟩
  · intro i j hne
    change (y.1 * y.1.transpose - y.1.transpose * y.1) i j = 0
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_zero,
      Finset.sum_eq_zero, sub_zero]
    · intro k _
      rw [Matrix.transpose_apply, hyx, hyx]
      split_ifs with h1 h2
      · exact absurd (hinj _ _ (by linear_combination h2 - h1)) hne
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    · intro k _
      rw [Matrix.transpose_apply, hyx, hyx]
      split_ifs with h1 h2
      · exact absurd (hinj _ _ (by linear_combination h1 - h2)) hne
      · rw [mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
  · intro h0
    have e := congrArg (fun z : A => z.1 i₀ i₀) h0
    change (y.1 * y.1.transpose - y.1.transpose * y.1) i₀ i₀ = 0 at e
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single j₀,
      Finset.sum_eq_zero, sub_zero, Matrix.transpose_apply, hyx, if_pos rfl] at e
    · exact hx0 (mul_self_eq_zero.1 e)
    · intro k _
      rw [Matrix.transpose_apply, hyx]
      split_ifs with h1
      · exact absurd (hap _ _ _ h1) hij
      · rw [zero_mul]
    · intro k _ hk
      rw [Matrix.transpose_apply, hyx]
      split_ifs with h1
      · exact absurd (hinj _ _ (by linear_combination h1)) hk.symm
      · rw [zero_mul]
    · simp

end Diagonal

/-- In a Lie algebra of rational matrices the trace form `(x, y) ↦ tr (x y)` identifies a
subalgebra of diagonal matrices with its dual. -/
theorem bijective_compl₁₂_trace_of_diag {n : Type*} [Fintype n] [DecidableEq n]
    (A : LieSubalgebra ℚ (Matrix n n ℚ)) (H : LieSubalgebra ℚ A)
    (hH : ∀ x ∈ H, ∀ i j, i ≠ j → x.1 i j = 0) (B : LinearMap.BilinForm ℚ A)
    (hB : ∀ x y : A, B x y = Matrix.trace (x.1 * y.1)) :
    Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[ℚ] A) (H.incl : H →ₗ[ℚ] A)) := by
  have hinj : Function.Injective (B.compl₁₂ (H.incl : H →ₗ[ℚ] A) (H.incl : H →ₗ[ℚ] A)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have e : B x.1 x.1 = 0 := LinearMap.congr_fun hx x
    have e2 : ∀ i, (x.1.1 * x.1.1) i i = x.1.1 i i * x.1.1 i i := by
      intro i
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro k _ hk
        rw [hH x.1 x.2 i k hk.symm, zero_mul]
      · simp
    rw [hB, Matrix.trace] at e
    simp only [Matrix.diag_apply, e2] at e
    have e3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (x.1.1 i i)).1 e
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    by_cases hij : i = j
    · subst hij
      exact mul_self_eq_zero.1 (e3 i (Finset.mem_univ i))
    · exact hH x.1 x.2 i j hij
  have hfin : Module.Finite ℚ A := Module.Finite.of_injective A.toSubmodule.subtype Subtype.val_injective
  have hfin' : Module.Finite ℚ H :=
    Module.Finite.of_injective H.toSubmodule.subtype Subtype.val_injective
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).1 hinj⟩

section GlTwo

variable {H : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)}

/-- A `2 × 2` matrix whose entries `0 1` and `1 0` vanish is diagonal. -/
theorem apply_eq_zero_of_ne_two {h : Matrix (Fin 2) (Fin 2) ℚ} (hh : h 0 1 = 0 ∧ h 1 0 = 0)
    (i j : Fin 2) (hij : i ≠ j) : h i j = 0 := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hh.1
  · exact hh.2
  · exact absurd rfl hij

/-- A root of an ideal of `gl₂` with respect to the diagonal matrices is the form
`h ↦ h 0 0 - h 1 1` or its negative. -/
theorem eq_or_eq_of_isRootOf_gl2 (hH : ∀ x, x ∈ H ↔ x 0 1 = 0 ∧ x 1 0 = 0)
    (I : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ)) {β : Module.Dual ℚ H} (hβ : H.IsRootOf I β) :
    (∀ h : H, β h = h.1 0 0 - h.1 1 1) ∨ (∀ h : H, β h = h.1 1 1 - h.1 0 0) := by
  obtain ⟨hβ0, x, -, hx0, hr⟩ := hβ
  have key : ∀ i j : Fin 2, x i j ≠ 0 → ∀ h : H, β h = h.1 i i - h.1 j j := by
    intro i j hij h
    have e := congrFun (congrFun (hr h) i) j
    rw [lie_apply_of_diag (apply_eq_zero_of_ne_two ((hH _).1 h.2)), Matrix.smul_apply,
      smul_eq_mul] at e
    exact (mul_right_cancel₀ hij e).symm
  have hdiag : ∀ i, x i i = 0 := by
    intro i
    by_contra hne
    exact hβ0 (LinearMap.ext fun h => by rw [key i i hne h, sub_self, LinearMap.zero_apply])
  by_cases h01 : x 0 1 = 0
  · have h10 : x 1 0 ≠ 0 := by
      intro h10
      apply hx0
      ext i j
      fin_cases i <;> fin_cases j
      · exact hdiag 0
      · exact h01
      · exact h10
      · exact hdiag 1
    exact Or.inr (key 1 0 h10)
  · exact Or.inl (key 0 1 h01)

/-- The form `h ↦ h 0 0 - h 1 1` on the diagonal matrices is a root of every ideal of `gl₂`
that contains the matrix unit `E₀₁`. -/
theorem isRootOf_gl2_of_apply (hH : ∀ x, x ∈ H ↔ x 0 1 = 0 ∧ x 1 0 = 0)
    (I : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (hI : Matrix.single 0 1 (1 : ℚ) ∈ I)
    {β : Module.Dual ℚ H} (hβ : ∀ h : H, β h = h.1 0 0 - h.1 1 1) : H.IsRootOf I β := by
  refine ⟨fun h0 => ?_, Matrix.single 0 1 1, hI, fun h0 => ?_, fun h => ?_⟩
  · have e := hβ ⟨!![1, 0; 0, 0], (hH _).2 ⟨rfl, rfl⟩⟩
    rw [h0] at e
    simp at e
  · have e := congrFun (congrFun h0 0) 1
    simp at e
  · ext i j
    rw [lie_apply_of_diag (apply_eq_zero_of_ne_two ((hH _).1 h.2)), Matrix.smul_apply, smul_eq_mul,
      hβ h]
    fin_cases i <;> fin_cases j <;> simp

/-- The matrices of trace zero are a simple ideal of `gl₂`. -/
theorem isSimple_of_mem_iff_trace_two (I : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ))
    (hI : ∀ x, x ∈ I ↔ Matrix.trace x = 0) : LieAlgebra.IsSimple ℚ I := by
  have he : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) ∈ I :=
    (hI _).2 (by simp [Matrix.trace, Fin.sum_univ_two])
  have hf : (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) ∈ I :=
    (hI _).2 (by simp [Matrix.trace, Fin.sum_univ_two])
  have hh : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ) ∈ I :=
    (hI _).2 (by simp [Matrix.trace, Fin.sum_univ_two])
  have htr : ∀ x : I, x.1 1 1 = -x.1 0 0 := by
    intro x
    have e := (hI _).1 x.2
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply] at e
    linarith
  have hbr : ∀ x y : I, (⁅x, y⁆ : I).1 = x.1 * y.1 - y.1 * x.1 := fun x y => rfl
  constructor
  · intro J
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    right
    obtain ⟨x, hxJ, hx0⟩ : ∃ x : I, x ∈ J ∧ x ≠ 0 := by
      by_contra hcon
      exact hJ ((LieSubmodule.eq_bot_iff J).2 fun m hm => by
        by_contra hm0
        exact hcon ⟨m, hm, hm0⟩)
    have step : ∀ y : I, y ∈ J → ∀ t : ℚ, t ≠ 0 → y.1 = t • !![0, 1; 0, 0] →
        (⟨_, he⟩ : I) ∈ J := by
      intro y hy t ht hyt
      have e : (⟨_, he⟩ : I) = t⁻¹ • y := by
        apply Subtype.ext
        change _ = t⁻¹ • y.1
        rw [hyt, smul_smul, inv_mul_cancel₀ ht, one_smul]
      rw [e]
      exact J.smul_mem _ hy
    have heJ : (⟨_, he⟩ : I) ∈ J := by
      by_cases hb : x.1 1 0 = 0
      · by_cases hc : x.1 0 0 = 0
        · have ha : x.1 0 1 ≠ 0 := by
            intro ha
            apply hx0
            apply Subtype.ext
            ext i j
            fin_cases i <;> fin_cases j
            · exact hc
            · exact ha
            · exact hb
            · change x.1 1 1 = 0
              rw [htr x, hc, neg_zero]
          refine step x hxJ _ ha ?_
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hb, hc, htr x]
        · refine step ⁅(⟨_, he⟩ : I), x⁆ (J.lie_mem hxJ) (-2 * x.1 0 0) (by simpa using hc) ?_
          rw [hbr]
          ext i j
          fin_cases i <;> fin_cases j <;>
            (simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
              smul_eq_mul]; simp [hb, htr x]; try ring)
      · refine step ⁅(⟨_, he⟩ : I), ⁅(⟨_, he⟩ : I), x⁆⁆ (J.lie_mem (J.lie_mem hxJ))
          (-2 * x.1 1 0) (by simpa using hb) ?_
        rw [hbr, hbr]
        ext i j
        fin_cases i <;> fin_cases j <;>
          (simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
            smul_eq_mul]; simp [htr x]; try ring)
    have hhJ : (⟨_, hh⟩ : I) ∈ J := by
      have e : (⟨_, hh⟩ : I) = ⁅(⟨_, he⟩ : I), (⟨_, hf⟩ : I)⁆ := by
        apply Subtype.ext
        rw [hbr]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [e]
      exact lie_mem_left ℚ I J _ _ heJ
    have hfJ : (⟨_, hf⟩ : I) ∈ J := by
      have e : (⟨_, hf⟩ : I) = (2 : ℚ)⁻¹ • ⁅(⟨_, hf⟩ : I), (⟨_, hh⟩ : I)⁆ := by
        apply Subtype.ext
        change _ = (2 : ℚ)⁻¹ • (⁅(⟨_, hf⟩ : I), (⟨_, hh⟩ : I)⁆ : I).1
        rw [hbr]
        ext i j
        fin_cases i <;> fin_cases j <;> (simp; try norm_num)
      rw [e]
      exact J.smul_mem _ (J.lie_mem hhJ)
    refine (LieSubmodule.ext_iff).2 fun y => ⟨fun _ => LieSubmodule.mem_top y, fun _ => ?_⟩
    have e : y = y.1 0 0 • (⟨_, hh⟩ : I) + y.1 0 1 • (⟨_, he⟩ : I) + y.1 1 0 • (⟨_, hf⟩ : I) := by
      apply Subtype.ext
      change y.1 = y.1 0 0 • !![1, 0; 0, -1] + y.1 0 1 • !![0, 1; 0, 0] + y.1 1 0 • !![0, 0; 1, 0]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [htr y]
    rw [e]
    exact J.add_mem (J.add_mem (J.smul_mem _ hhJ) (J.smul_mem _ heJ)) (J.smul_mem _ hfJ)
  · intro hab
    have e := hab.trivial (⟨_, hh⟩ : I) (⟨_, he⟩ : I)
    have e' := congrArg (fun z : I => z.1 0 1) e
    simp only [hbr] at e'
    simp at e'

/-- The Lie algebra `gl₂` has a simple ideal, the matrices of trace zero. -/
theorem exists_isSimple_ideal_gl2 : ∃ I : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ),
    (∀ x, x ∈ I ↔ Matrix.trace x = 0) ∧ LieAlgebra.IsSimple ℚ I := by
  let I : LieIdeal ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    { carrier := {x | Matrix.trace x = 0}
      add_mem' := by
        intro a b ha hb
        change Matrix.trace (a + b) = 0
        rw [Matrix.trace_add, ha, hb, add_zero]
      zero_mem' := Matrix.trace_zero (Fin 2) ℚ
      smul_mem' := by
        intro c a ha
        change Matrix.trace (c • a) = 0
        rw [Matrix.trace_smul, ha, smul_zero]
      lie_mem := by
        intro x m _
        change Matrix.trace ⁅x, m⁆ = 0
        rw [Ring.lie_def, Matrix.trace_sub, Matrix.trace_mul_comm, sub_self] }
  exact ⟨I, fun _ => Iff.rfl, isSimple_of_mem_iff_trace_two I fun _ => Iff.rfl⟩

/-- A diagonal `2 × 2` matrix is the combination of the two diagonal matrix units with its
diagonal entries as coefficients. -/
theorem eq_smul_add_smul_of_diag_two {h : Matrix (Fin 2) (Fin 2) ℚ} (h01 : h 0 1 = 0)
    (h10 : h 1 0 = 0) : h = h 0 0 • !![1, 0; 0, 0] + h 1 1 • !![0, 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h01, h10]

/-- A bilinear form on `gl₂` identifies the diagonal matrices with their dual as soon as its
values `s`, `t`, `u`, `v` on the two diagonal matrix units have a nonzero determinant. -/
theorem bijective_compl₁₂_of_diag_two (hH : ∀ x, x ∈ H ↔ x 0 1 = 0 ∧ x 1 0 = 0)
    (B : LinearMap.BilinForm ℚ (Matrix (Fin 2) (Fin 2) ℚ)) {s t u v : ℚ}
    (hs : B !![1, 0; 0, 0] !![1, 0; 0, 0] = s) (ht : B !![1, 0; 0, 0] !![0, 0; 0, 1] = t)
    (hu : B !![0, 0; 0, 1] !![1, 0; 0, 0] = u) (hv : B !![0, 0; 0, 1] !![0, 0; 0, 1] = v)
    (hdet : s * v - t * u ≠ 0) :
    Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
      (H.incl : H →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)) := by
  have hval : ∀ x h : H, B x.1 h.1 =
      (x.1 0 0 * s + x.1 1 1 * u) * h.1 0 0 + (x.1 0 0 * t + x.1 1 1 * v) * h.1 1 1 := by
    intro x h
    conv_lhs =>
      rw [eq_smul_add_smul_of_diag_two ((hH _).1 x.2).1 ((hH _).1 x.2).2,
        eq_smul_add_smul_of_diag_two ((hH _).1 h.2).1 ((hH _).1 h.2).2]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hs, ht,
      hu, hv]
    ring
  have hmem : ∀ a b : ℚ, (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℚ) ∈ H :=
    fun a b => (hH _).2 ⟨rfl, rfl⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have h0 : B x.1 !![1, 0; 0, 0] = 0 := LinearMap.congr_fun hx ⟨_, hmem 1 0⟩
    have h1 : B x.1 !![0, 0; 0, 1] = 0 := LinearMap.congr_fun hx ⟨_, hmem 0 1⟩
    have e0 := hval x ⟨_, hmem 1 0⟩
    have e1 := hval x ⟨_, hmem 0 1⟩
    rw [h0] at e0
    rw [h1] at e1
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add] at e0 e1
    have ha : x.1 0 0 = 0 := by
      have : x.1 0 0 * (s * v - t * u) = 0 := by linear_combination v * e0.symm - u * e1.symm
      exact (mul_eq_zero.1 this).resolve_right hdet
    have hb : x.1 1 1 = 0 := by
      have : x.1 1 1 * (s * v - t * u) = 0 := by linear_combination s * e1.symm - t * e0.symm
      exact (mul_eq_zero.1 this).resolve_right hdet
    apply Subtype.ext
    rw [eq_smul_add_smul_of_diag_two ((hH _).1 x.2).1 ((hH _).1 x.2).2, ha, hb, zero_smul,
      zero_smul, add_zero]
    rfl
  · intro l
    have hl : ∀ h : H, l h = l ⟨_, hmem 1 0⟩ * h.1 0 0 + l ⟨_, hmem 0 1⟩ * h.1 1 1 := by
      intro h
      have e : h = h.1 0 0 • (⟨_, hmem 1 0⟩ : H) + h.1 1 1 • (⟨_, hmem 0 1⟩ : H) :=
        Subtype.ext (eq_smul_add_smul_of_diag_two ((hH _).1 h.2).1 ((hH _).1 h.2).2)
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have e1 : (l ⟨_, hmem 1 0⟩ * v - l ⟨_, hmem 0 1⟩ * u) / (s * v - t * u) * s +
        (l ⟨_, hmem 0 1⟩ * s - l ⟨_, hmem 1 0⟩ * t) / (s * v - t * u) * u =
        l ⟨_, hmem 1 0⟩ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      ring
    have e2 : (l ⟨_, hmem 1 0⟩ * v - l ⟨_, hmem 0 1⟩ * u) / (s * v - t * u) * t +
        (l ⟨_, hmem 0 1⟩ * s - l ⟨_, hmem 1 0⟩ * t) / (s * v - t * u) * v =
        l ⟨_, hmem 0 1⟩ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hdet]
      ring
    refine ⟨⟨_, hmem ((l ⟨_, hmem 1 0⟩ * v - l ⟨_, hmem 0 1⟩ * u) / (s * v - t * u))
      ((l ⟨_, hmem 0 1⟩ * s - l ⟨_, hmem 1 0⟩ * t) / (s * v - t * u))⟩, ?_⟩
    ext h
    rw [hl h]
    refine (hval ⟨_, hmem _ _⟩ h).trans ?_
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rw [e1, e2]

end GlTwo

/-- A matrix is in the symplectic Lie algebra exactly when its two off-diagonal blocks are
symmetric and its lower right block is minus the transpose of the upper left one. -/
theorem mem_sp_iff {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]
    (x : Matrix (l ⊕ l) (l ⊕ l) R) :
    x ∈ LieAlgebra.Symplectic.sp l R ↔
      (∀ i j, x (Sum.inr i) (Sum.inr j) = -x (Sum.inl j) (Sum.inl i)) ∧
      (∀ i j, x (Sum.inl i) (Sum.inr j) = x (Sum.inl j) (Sum.inr i)) ∧
      (∀ i j, x (Sum.inr i) (Sum.inl j) = x (Sum.inr j) (Sum.inl i)) := by
  rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  unfold Matrix.IsSkewAdjoint Matrix.IsAdjointPair
  rw [← Matrix.ext_iff]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.J, Fintype.sum_sum_type,
    Sum.forall, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply]
  simp only [mul_zero, Finset.sum_const_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, zero_add, mul_neg, zero_mul, neg_zero, neg_mul, ite_mul, one_mul, neg_neg,
    Finset.sum_ite_eq, Finset.sum_neg_distrib, add_zero, neg_inj]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun i j => (h2 j).1 i, fun i j => ((h2 j).2 i), fun i j => (h1 j).1 i⟩
  · rintro ⟨g1, g2, g3⟩
    exact ⟨fun a => ⟨fun a_1 => g3 a_1 a, fun b => (g1 a b).symm⟩,
      fun b => ⟨fun a => g1 a b, fun b_1 => g2 b_1 b⟩⟩


/-- The symplectic Lie algebra is closed under transposition. -/
theorem transpose_mem_sp {l : Type*} [DecidableEq l] [Fintype l] {R : Type*} [CommRing R]
    {x : Matrix (l ⊕ l) (l ⊕ l) R} (hx : x ∈ LieAlgebra.Symplectic.sp l R) :
    x.transpose ∈ LieAlgebra.Symplectic.sp l R := by
  rw [mem_sp_iff] at hx ⊢
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [Matrix.transpose_apply, Matrix.transpose_apply, h1]
  · rw [Matrix.transpose_apply, Matrix.transpose_apply, h3]
  · rw [Matrix.transpose_apply, Matrix.transpose_apply, h2]

/-- The element of the symplectic Lie algebra `sp₄` with diagonal entries `a`, `b`, `-a`, `-b`
and the eight further coordinates `p`, `q`, `r`, `s`, `t`, `u`, `v`, `w`, one for each root. -/
def spFour (a b p q r s t u v w : ℚ) : LieAlgebra.Symplectic.sp (Fin 2) ℚ :=
  ⟨Matrix.fromBlocks !![a, p; q, b] !![r, s; s, t] !![u, v; v, w] !![-a, -q; -p, -b], by
    rw [mem_sp_iff]
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;> fin_cases i <;> fin_cases j <;>
      simp⟩

/-- The matrix of `spFour`. -/
theorem coe_spFour (a b p q r s t u v w : ℚ) :
    (spFour a b p q r s t u v w).1 =
      Matrix.fromBlocks !![a, p; q, b] !![r, s; s, t] !![u, v; v, w] !![-a, -q; -p, -b] :=
  rfl

/-- Every element of `sp₄` is given by its ten coordinates. -/
theorem eq_spFour (x : LieAlgebra.Symplectic.sp (Fin 2) ℚ) :
    x = spFour (x.1 (Sum.inl 0) (Sum.inl 0)) (x.1 (Sum.inl 1) (Sum.inl 1))
      (x.1 (Sum.inl 0) (Sum.inl 1)) (x.1 (Sum.inl 1) (Sum.inl 0)) (x.1 (Sum.inl 0) (Sum.inr 0))
      (x.1 (Sum.inl 0) (Sum.inr 1)) (x.1 (Sum.inl 1) (Sum.inr 1)) (x.1 (Sum.inr 0) (Sum.inl 0))
      (x.1 (Sum.inr 0) (Sum.inl 1)) (x.1 (Sum.inr 1) (Sum.inl 1)) := by
  obtain ⟨h1, h2, h3⟩ := (mem_sp_iff x.1).1 x.2
  apply Subtype.ext
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [coe_spFour, h1, h2 1 0, h3 1 0]

/-- The bracket of two elements of `sp₄` in coordinates. -/
theorem spFour_lie (a b p q r s t u v w a' b' p' q' r' s' t' u' v' w' : ℚ) :
    ⁅spFour a b p q r s t u v w, spFour a' b' p' q' r' s' t' u' v' w'⁆ =
      spFour (p * q' - p' * q + r * u' - r' * u + s * v' - s' * v)
        (-p * q' + p' * q + s * v' - s' * v + t * w' - t' * w)
        (a * p' - a' * p - b * p' + b' * p + r * v' - r' * v + s * w' - s' * w)
        (-a * q' + a' * q + b * q' - b' * q + s * u' - s' * u + t * v' - t' * v)
        (2 * a * r' - 2 * a' * r + 2 * p * s' - 2 * p' * s)
        (a * s' - a' * s + b * s' - b' * s + p * t' - p' * t + q * r' - q' * r)
        (2 * b * t' - 2 * b' * t + 2 * q * s' - 2 * q' * s)
        (-2 * a * u' + 2 * a' * u - 2 * q * v' + 2 * q' * v)
        (-a * v' + a' * v - b * v' + b' * v - p * u' + p' * u - q * w' + q' * w)
        (-2 * b * w' + 2 * b' * w - 2 * p * v' + 2 * p' * v) := by
  apply Subtype.ext
  change (spFour a b p q r s t u v w).1 * (spFour a' b' p' q' r' s' t' u' v' w').1 -
    (spFour a' b' p' q' r' s' t' u' v' w').1 * (spFour a b p q r s t u v w).1 = _
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [coe_spFour, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

/-- A multiple of an element of `sp₄` in coordinates. -/
theorem smul_spFour (c a b p q r s t u v w : ℚ) :
    c • spFour a b p q r s t u v w =
      spFour (c * a) (c * b) (c * p) (c * q) (c * r) (c * s) (c * t) (c * u) (c * v) (c * w) := by
  apply Subtype.ext
  change c • (spFour a b p q r s t u v w).1 = _
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [coe_spFour]

/-- The sum of two elements of `sp₄` in coordinates. -/
theorem spFour_add (a b p q r s t u v w a' b' p' q' r' s' t' u' v' w' : ℚ) :
    spFour a b p q r s t u v w + spFour a' b' p' q' r' s' t' u' v' w' =
      spFour (a + a') (b + b') (p + p') (q + q') (r + r') (s + s') (t + t') (u + u') (v + v')
        (w + w') := by
  apply Subtype.ext
  change (spFour a b p q r s t u v w).1 + (spFour a' b' p' q' r' s' t' u' v' w').1 = _
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [coe_spFour] <;> ring


/-- The element of `sp₄` with all coordinates zero is zero. -/
theorem spFour_zero : spFour 0 0 0 0 0 0 0 0 0 0 = 0 := by
  apply Subtype.ext
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [coe_spFour]

/-- A diagonal element of `sp₄` in coordinates. -/
theorem eq_spFour_of_diag {t : LieAlgebra.Symplectic.sp (Fin 2) ℚ}
    (htd : ∀ i j, i ≠ j → t.1 i j = 0) :
    t = spFour (t.1 (Sum.inl 0) (Sum.inl 0)) (t.1 (Sum.inl 1) (Sum.inl 1)) 0 0 0 0 0 0 0 0 := by
  conv_lhs => rw [eq_spFour t]
  rw [htd (Sum.inl 0) (Sum.inl 1) (by simp), htd (Sum.inl 1) (Sum.inl 0) (by simp),
    htd (Sum.inl 0) (Sum.inr 0) (by simp), htd (Sum.inl 0) (Sum.inr 1) (by simp),
    htd (Sum.inl 1) (Sum.inr 1) (by simp), htd (Sum.inr 0) (Sum.inl 0) (by simp),
    htd (Sum.inr 0) (Sum.inl 1) (by simp), htd (Sum.inr 1) (Sum.inl 1) (by simp)]

/-- The elements of `sp₄` whose eight root coordinates vanish are diagonal. -/
theorem spFour_apply_of_ne (a b : ℚ) (i j : Fin 2 ⊕ Fin 2) (hij : i ≠ j) :
    (spFour a b 0 0 0 0 0 0 0 0).1 i j = 0 := by
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [coe_spFour] at hij ⊢

/-- An element of `sp₄` is zero only if its ten coordinates are. -/
theorem spFour_ne_zero {a b p q r s t u v w : ℚ}
    (h : ¬ (a = 0 ∧ b = 0 ∧ p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0)) :
    spFour a b p q r s t u v w ≠ 0 := by
  intro h0
  apply h
  have e : ∀ i j, (spFour a b p q r s t u v w).1 i j = 0 := fun i j => by rw [h0]; rfl
  exact ⟨by simpa [coe_spFour] using e (Sum.inl 0) (Sum.inl 0),
    by simpa [coe_spFour] using e (Sum.inl 1) (Sum.inl 1),
    by simpa [coe_spFour] using e (Sum.inl 0) (Sum.inl 1),
    by simpa [coe_spFour] using e (Sum.inl 1) (Sum.inl 0),
    by simpa [coe_spFour] using e (Sum.inl 0) (Sum.inr 0),
    by simpa [coe_spFour] using e (Sum.inl 0) (Sum.inr 1),
    by simpa [coe_spFour] using e (Sum.inl 1) (Sum.inr 1),
    by simpa [coe_spFour] using e (Sum.inr 0) (Sum.inl 0),
    by simpa [coe_spFour] using e (Sum.inr 0) (Sum.inl 1),
    by simpa [coe_spFour] using e (Sum.inr 1) (Sum.inl 1)⟩

/-- The symplectic Lie algebra `sp₄` over the rationals is simple. -/
theorem isSimple_sp_four : LieAlgebra.IsSimple ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ) := by
  constructor
  · intro J
    by_cases hJ : J = ⊥
    · exact Or.inl hJ
    right
    have hsm : ∀ {c : ℚ} {y : LieAlgebra.Symplectic.sp (Fin 2) ℚ}, c ≠ 0 → c • y ∈ J → y ∈ J := by
      intro c y hc hy
      have e := J.smul_mem c⁻¹ hy
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at e
    -- the two diagonal generators lie in `J` as soon as one nonzero diagonal element does
    have hdiag : ∀ a b : ℚ, (a ≠ 0 ∨ b ≠ 0) → spFour a b 0 0 0 0 0 0 0 0 ∈ J →
        spFour 1 0 0 0 0 0 0 0 0 0 ∈ J ∧ spFour 0 1 0 0 0 0 0 0 0 0 ∈ J := by
      intro a b hab hD
      by_cases ha : a = 0
      · have hb : b ≠ 0 := hab.resolve_left (not_not.2 ha)
        have h01 : spFour 0 1 0 0 0 0 0 0 0 0 ∈ J := by
          refine hsm (c := 2 * b) (mul_ne_zero two_ne_zero hb) ?_
          have e : ⁅⁅spFour a b 0 0 0 0 0 0 0 0, spFour 0 0 0 0 0 0 1 0 0 0⁆,
              spFour 0 0 0 0 0 0 0 0 0 1⁆ = (2 * b) • spFour 0 1 0 0 0 0 0 0 0 0 := by
            rw [spFour_lie, spFour_lie, smul_spFour]
            congr 1 <;> ring
          rw [← e]
          exact lie_mem_left ℚ _ J _ _ (lie_mem_left ℚ _ J _ _ hD)
        have h1m : spFour 1 (-1) 0 0 0 0 0 0 0 0 ∈ J := by
          refine hsm (c := -1) (by norm_num) ?_
          have e : ⁅⁅spFour 0 1 0 0 0 0 0 0 0 0, spFour 0 0 1 0 0 0 0 0 0 0⁆,
              spFour 0 0 0 1 0 0 0 0 0 0⁆ = (-1 : ℚ) • spFour 1 (-1) 0 0 0 0 0 0 0 0 := by
            rw [spFour_lie, spFour_lie, smul_spFour]
            congr 1 <;> ring
          rw [← e]
          exact lie_mem_left ℚ _ J _ _ (lie_mem_left ℚ _ J _ _ h01)
        refine ⟨?_, h01⟩
        have e : spFour 1 0 0 0 0 0 0 0 0 0 =
            spFour 1 (-1) 0 0 0 0 0 0 0 0 + spFour 0 1 0 0 0 0 0 0 0 0 := by
          rw [spFour_add]
          congr 1 <;> ring
        rw [e]
        exact J.add_mem h1m h01
      · have h10 : spFour 1 0 0 0 0 0 0 0 0 0 ∈ J := by
          refine hsm (c := 2 * a) (mul_ne_zero two_ne_zero ha) ?_
          have e : ⁅⁅spFour a b 0 0 0 0 0 0 0 0, spFour 0 0 0 0 1 0 0 0 0 0⁆,
              spFour 0 0 0 0 0 0 0 1 0 0⁆ = (2 * a) • spFour 1 0 0 0 0 0 0 0 0 0 := by
            rw [spFour_lie, spFour_lie, smul_spFour]
            congr 1 <;> ring
          rw [← e]
          exact lie_mem_left ℚ _ J _ _ (lie_mem_left ℚ _ J _ _ hD)
        have h1m : spFour 1 (-1) 0 0 0 0 0 0 0 0 ∈ J := by
          have e : ⁅⁅spFour 1 0 0 0 0 0 0 0 0 0, spFour 0 0 1 0 0 0 0 0 0 0⁆,
              spFour 0 0 0 1 0 0 0 0 0 0⁆ = spFour 1 (-1) 0 0 0 0 0 0 0 0 := by
            rw [spFour_lie, spFour_lie]
            congr 1 <;> ring
          rw [← e]
          exact lie_mem_left ℚ _ J _ _ (lie_mem_left ℚ _ J _ _ h10)
        refine ⟨h10, ?_⟩
        have e : spFour 0 1 0 0 0 0 0 0 0 0 =
            spFour 1 0 0 0 0 0 0 0 0 0 + (-1 : ℚ) • spFour 1 (-1) 0 0 0 0 0 0 0 0 := by
          rw [smul_spFour, spFour_add]
          congr 1 <;> ring
        rw [e]
        exact J.add_mem h10 (J.smul_mem _ h1m)
    obtain ⟨x, hxJ, hx0⟩ : ∃ x : LieAlgebra.Symplectic.sp (Fin 2) ℚ, x ∈ J ∧ x ≠ 0 := by
      by_contra hcon
      exact hJ ((LieSubmodule.eq_bot_iff J).2 fun m hm => by
        by_contra hm0
        exact hcon ⟨m, hm, hm0⟩)
    obtain ⟨t, htJ, htd, ht0⟩ : ∃ t ∈ J, (∀ i j, i ≠ j → t.1 i j = 0) ∧ t ≠ 0 := by
      by_cases hoff : ∀ i j, i ≠ j → x.1 i j = 0
      · exact ⟨x, hxJ, hoff, hx0⟩
      · push Not at hoff
        obtain ⟨i, j, hij, hne⟩ := hoff
        refine exists_mem_diag_ne_zero _ J (fun y hy => transpose_mem_sp hy)
          (spFour 1 4 0 0 0 0 0 0 0 0) ?_ ?_ ?_ hxJ hij hne
        · exact spFour_apply_of_ne 1 4
        · intro i j hij
          rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
            simp [coe_spFour] at hij ⊢ <;> norm_num at hij
        · intro i j k hijk
          rcases i with i | i <;> rcases j with j | j <;> rcases k with k | k <;>
            fin_cases i <;> fin_cases j <;> fin_cases k <;>
            simp [coe_spFour] at hijk ⊢ <;> norm_num at hijk
    have ht := eq_spFour_of_diag htd
    have hab : t.1 (Sum.inl 0) (Sum.inl 0) ≠ 0 ∨ t.1 (Sum.inl 1) (Sum.inl 1) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply ht0
      rw [ht, hcon.1, hcon.2]
      exact spFour_zero
    rw [ht] at htJ
    obtain ⟨h10, h01⟩ := hdiag _ _ hab htJ
    refine (LieSubmodule.ext_iff).2 fun y => ⟨fun _ => LieSubmodule.mem_top y, fun _ => ?_⟩
    have e : y = y.1 (Sum.inl 0) (Sum.inl 0) • spFour 1 0 0 0 0 0 0 0 0 0 +
        y.1 (Sum.inl 1) (Sum.inl 1) • spFour 0 1 0 0 0 0 0 0 0 0 +
        ⁅spFour 1 0 0 0 0 0 0 0 0 0, spFour 0 0 (y.1 (Sum.inl 0) (Sum.inl 1))
          (-y.1 (Sum.inl 1) (Sum.inl 0)) (y.1 (Sum.inl 0) (Sum.inr 0) / 2)
          (y.1 (Sum.inl 0) (Sum.inr 1)) 0 (-y.1 (Sum.inr 0) (Sum.inl 0) / 2)
          (-y.1 (Sum.inr 0) (Sum.inl 1)) 0⁆ +
        ⁅spFour 0 1 0 0 0 0 0 0 0 0, spFour 0 0 0 0 0 0 (y.1 (Sum.inl 1) (Sum.inr 1) / 2) 0 0
          (-y.1 (Sum.inr 1) (Sum.inl 1) / 2)⁆ := by
      conv_lhs => rw [eq_spFour y]
      rw [spFour_lie, spFour_lie, smul_spFour, smul_spFour, spFour_add, spFour_add, spFour_add]
      congr 1 <;> ring
    rw [e]
    exact J.add_mem (J.add_mem (J.add_mem (J.smul_mem _ h10) (J.smul_mem _ h01))
      (lie_mem_left ℚ _ J _ _ h10)) (lie_mem_left ℚ _ J _ _ h01)
  · intro hab
    have e := hab.trivial (spFour 1 0 0 0 0 0 0 0 0 0) (spFour 0 0 0 0 1 0 0 0 0 0)
    rw [spFour_lie] at e
    have e' := congrArg (fun z : LieAlgebra.Symplectic.sp (Fin 2) ℚ => z.1 (Sum.inl 0) (Sum.inr 0)) e
    simp [coe_spFour] at e'


/-- The whole of `sp₄`, as an ideal of itself, is a simple Lie algebra. -/
theorem isSimple_top_sp_four :
    LieAlgebra.IsSimple ℚ (⊤ : LieIdeal ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)) := by
  have := isSimple_sp_four
  exact LieAlgebra.IsSemisimple.isSimple_of_isAtom ⊤ isAtom_top

section SpFour

variable {H : LieSubalgebra ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)}

/-- An ideal of `sp₄` that has a root is all of `sp₄`. -/
theorem eq_top_of_isRootOf_sp_four {I : LieIdeal ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)}
    {β : Module.Dual ℚ H} (hβ : H.IsRootOf I β) : I = ⊤ := by
  obtain ⟨-, x, hxI, hx0, -⟩ := hβ
  refine (isSimple_sp_four.eq_bot_or_eq_top I).resolve_left fun hI => hx0 ?_
  rw [hI] at hxI
  exact (LieSubmodule.mem_bot x).1 hxI

/-- A root of `sp₄` with respect to the diagonal matrices is one of the eight forms
`h ↦ p * h₁ + q * h₂` with `(p, q)` among `(±2, 0)`, `(0, ±2)`, `(±1, ±1)`, where `h₁`, `h₂`
are the first two diagonal entries of `h`. -/
theorem exists_of_isRootOf_sp_four
    (hH : ∀ x : LieAlgebra.Symplectic.sp (Fin 2) ℚ, x ∈ H ↔ ∀ i j, i ≠ j → x.1 i j = 0)
    (I : LieIdeal ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)) {β : Module.Dual ℚ H}
    (hβ : H.IsRootOf I β) :
    ∃ p q : ℚ, ((p = 2 ∨ p = -2) ∧ q = 0 ∨ p = 0 ∧ (q = 2 ∨ q = -2) ∨
        (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1)) ∧
      ∀ h : H, β h = p * h.1.1 (Sum.inl 0) (Sum.inl 0) + q * h.1.1 (Sum.inl 1) (Sum.inl 1) := by
  obtain ⟨hβ0, x, -, hx0, hr⟩ := hβ
  have key : ∀ i j, x.1 i j ≠ 0 → ∀ h : H, β h = h.1.1 i i - h.1.1 j j := by
    intro i j hij h
    have e := congrFun (congrFun (congrArg Subtype.val (hr h)) i) j
    change ⁅h.1.1, x.1⁆ i j = β h * x.1 i j at e
    rw [lie_apply_of_diag ((hH h.1).1 h.2)] at e
    exact (mul_right_cancel₀ hij e).symm
  have hneg : ∀ (h : H) (k : Fin 2), h.1.1 (Sum.inr k) (Sum.inr k) = -h.1.1 (Sum.inl k) (Sum.inl k) :=
    fun h k => ((mem_sp_iff h.1.1).1 h.1.2).1 k k
  have hd : ∀ i, x.1 i i = 0 := by
    intro i
    by_contra hne
    exact hβ0 (LinearMap.ext fun h => by rw [key i i hne h, sub_self, LinearMap.zero_apply])
  have hcases : x.1 (Sum.inl 0) (Sum.inl 1) ≠ 0 ∨ x.1 (Sum.inl 1) (Sum.inl 0) ≠ 0 ∨
      x.1 (Sum.inl 0) (Sum.inr 0) ≠ 0 ∨ x.1 (Sum.inl 0) (Sum.inr 1) ≠ 0 ∨
      x.1 (Sum.inl 1) (Sum.inr 1) ≠ 0 ∨ x.1 (Sum.inr 0) (Sum.inl 0) ≠ 0 ∨
      x.1 (Sum.inr 0) (Sum.inl 1) ≠ 0 ∨ x.1 (Sum.inr 1) (Sum.inl 1) ≠ 0 := by
    by_contra hcon
    simp only [not_or, not_not] at hcon
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hcon
    apply hx0
    rw [eq_spFour x, hd, hd, c1, c2, c3, c4, c5, c6, c7, c8]
    exact spFour_zero
  rcases hcases with c | c | c | c | c | c | c | c
  · exact ⟨1, -1, by norm_num, fun h => by rw [key _ _ c h]; ring⟩
  · exact ⟨-1, 1, by norm_num, fun h => by rw [key _ _ c h]; ring⟩
  · exact ⟨2, 0, by norm_num, fun h => by rw [key _ _ c h, hneg]; ring⟩
  · exact ⟨1, 1, by norm_num, fun h => by rw [key _ _ c h, hneg]; ring⟩
  · exact ⟨0, 2, by norm_num, fun h => by rw [key _ _ c h, hneg]; ring⟩
  · exact ⟨-2, 0, by norm_num, fun h => by rw [key _ _ c h, hneg]; ring⟩
  · exact ⟨-1, -1, by norm_num, fun h => by rw [key _ _ c h, hneg]; ring⟩
  · exact ⟨0, -2, by norm_num, fun h => by rw [key _ _ c h, hneg]; ring⟩

/-- A linear form `h ↦ p * h₁ + q * h₂` on the diagonal matrices of `sp₄` is a root of an ideal
as soon as the ideal has a nonzero element on which the diagonal matrices act by this form. -/
theorem isRootOf_sp_four_of_lie
    (hH : ∀ x : LieAlgebra.Symplectic.sp (Fin 2) ℚ, x ∈ H ↔ ∀ i j, i ≠ j → x.1 i j = 0)
    (I : LieIdeal ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)) {β : Module.Dual ℚ H} {p q : ℚ}
    (hpq : p ≠ 0 ∨ q ≠ 0)
    (hβ : ∀ h : H, β h = p * h.1.1 (Sum.inl 0) (Sum.inl 0) + q * h.1.1 (Sum.inl 1) (Sum.inl 1))
    {x : LieAlgebra.Symplectic.sp (Fin 2) ℚ} (hxI : x ∈ I) (hx0 : x ≠ 0)
    (hx : ∀ a b : ℚ, ⁅spFour a b 0 0 0 0 0 0 0 0, x⁆ = (p * a + q * b) • x) :
    H.IsRootOf I β := by
  refine ⟨fun h0 => ?_, x, hxI, hx0, fun h => ?_⟩
  · have e := hβ ⟨spFour p q 0 0 0 0 0 0 0 0, (hH _).2 (spFour_apply_of_ne p q)⟩
    rw [h0] at e
    simp only [LinearMap.zero_apply, coe_spFour, Matrix.fromBlocks_apply₁₁, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e
    rcases hpq with hp | hq
    · exact hp (by nlinarith [mul_self_nonneg p, mul_self_nonneg q])
    · exact hq (by nlinarith [mul_self_nonneg p, mul_self_nonneg q])
  · rw [hβ h]
    conv_lhs => rw [eq_spFour_of_diag ((hH h.1).1 h.2)]
    exact hx _ _

/-- The roots of `sp₄` with respect to the diagonal matrices are exactly the eight forms
`h ↦ p * h₁ + q * h₂` with `(p, q)` among `(±2, 0)`, `(0, ±2)`, `(±1, ±1)`. -/
theorem isRootOf_top_sp_four_iff
    (hH : ∀ x : LieAlgebra.Symplectic.sp (Fin 2) ℚ, x ∈ H ↔ ∀ i j, i ≠ j → x.1 i j = 0)
    (β : Module.Dual ℚ H) :
    H.IsRootOf ⊤ β ↔ ∃ p q : ℚ, ((p = 2 ∨ p = -2) ∧ q = 0 ∨ p = 0 ∧ (q = 2 ∨ q = -2) ∨
        (p = 1 ∨ p = -1) ∧ (q = 1 ∨ q = -1)) ∧
      ∀ h : H, β h = p * h.1.1 (Sum.inl 0) (Sum.inl 0) + q * h.1.1 (Sum.inl 1) (Sum.inl 1) := by
  refine ⟨exists_of_isRootOf_sp_four hH ⊤, ?_⟩
  rintro ⟨p, q, hpq, hβ⟩
  rcases hpq with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
  · exact isRootOf_sp_four_of_lie hH ⊤ (by norm_num) hβ (x := spFour 0 0 0 0 1 0 0 0 0 0)
      (LieSubmodule.mem_top _) (spFour_ne_zero (by norm_num)) fun a b => by
        rw [spFour_lie, smul_spFour]
        congr 1 <;> ring
  · exact isRootOf_sp_four_of_lie hH ⊤ (by norm_num) hβ (x := spFour 0 0 0 0 0 0 0 1 0 0)
      (LieSubmodule.mem_top _) (spFour_ne_zero (by norm_num)) fun a b => by
        rw [spFour_lie, smul_spFour]
        congr 1 <;> ring
  · exact isRootOf_sp_four_of_lie hH ⊤ (by norm_num) hβ (x := spFour 0 0 0 0 0 0 1 0 0 0)
      (LieSubmodule.mem_top _) (spFour_ne_zero (by norm_num)) fun a b => by
        rw [spFour_lie, smul_spFour]
        congr 1 <;> ring
  · exact isRootOf_sp_four_of_lie hH ⊤ (by norm_num) hβ (x := spFour 0 0 0 0 0 0 0 0 0 1)
      (LieSubmodule.mem_top _) (spFour_ne_zero (by norm_num)) fun a b => by
        rw [spFour_lie, smul_spFour]
        congr 1 <;> ring
  · exact isRootOf_sp_four_of_lie hH ⊤ (by norm_num) hβ (x := spFour 0 0 0 0 0 1 0 0 0 0)
      (LieSubmodule.mem_top _) (spFour_ne_zero (by norm_num)) fun a b => by
        rw [spFour_lie, smul_spFour]
        congr 1 <;> ring
  · exact isRootOf_sp_four_of_lie hH ⊤ (by norm_num) hβ (x := spFour 0 0 1 0 0 0 0 0 0 0)
      (LieSubmodule.mem_top _) (spFour_ne_zero (by norm_num)) fun a b => by
        rw [spFour_lie, smul_spFour]
        congr 1 <;> ring
  · exact isRootOf_sp_four_of_lie hH ⊤ (by norm_num) hβ (x := spFour 0 0 0 1 0 0 0 0 0 0)
      (LieSubmodule.mem_top _) (spFour_ne_zero (by norm_num)) fun a b => by
        rw [spFour_lie, smul_spFour]
        congr 1 <;> ring
  · exact isRootOf_sp_four_of_lie hH ⊤ (by norm_num) hβ (x := spFour 0 0 0 0 0 0 0 0 1 0)
      (LieSubmodule.mem_top _) (spFour_ne_zero (by norm_num)) fun a b => by
        rw [spFour_lie, smul_spFour]
        congr 1 <;> ring

/-- A bilinear form on the dual of the diagonal matrices of `sp₄` that sends the linear forms
`tr (x ·)`, `tr (y ·)` to `tr (x y)` is half the standard scalar product in the coordinates
`h ↦ h₁`, `h ↦ h₂`. -/
theorem dual_trace_sp_four
    (hH : ∀ x : LieAlgebra.Symplectic.sp (Fin 2) ℚ, x ∈ H ↔ ∀ i j, i ≠ j → x.1 i j = 0)
    (B : LinearMap.BilinForm ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ))
    (hB : ∀ x y : LieAlgebra.Symplectic.sp (Fin 2) ℚ, B x y = Matrix.trace (x.1 * y.1))
    (D : LinearMap.BilinForm ℚ (Module.Dual ℚ H))
    (hD : ∀ x y : H, D (B.compl₁₂ (H.incl : H →ₗ[ℚ] _) (H.incl : H →ₗ[ℚ] _) x)
      (B.compl₁₂ (H.incl : H →ₗ[ℚ] _) (H.incl : H →ₗ[ℚ] _) y) = B x y)
    {l m : Module.Dual ℚ H} {p q p' q' : ℚ}
    (hl : ∀ h : H, l h = p * h.1.1 (Sum.inl 0) (Sum.inl 0) + q * h.1.1 (Sum.inl 1) (Sum.inl 1))
    (hm : ∀ h : H, m h = p' * h.1.1 (Sum.inl 0) (Sum.inl 0) + q' * h.1.1 (Sum.inl 1) (Sum.inl 1)) :
    D l m = (p * p' + q * q') / 2 := by
  have hmem : ∀ a b : ℚ, spFour a b 0 0 0 0 0 0 0 0 ∈ H :=
    fun a b => (hH _).2 (spFour_apply_of_ne a b)
  have hval : ∀ (a b : ℚ) (h : H), B (spFour a b 0 0 0 0 0 0 0 0) h.1 =
      2 * (a * h.1.1 (Sum.inl 0) (Sum.inl 0) + b * h.1.1 (Sum.inl 1) (Sum.inl 1)) := by
    intro a b h
    rw [hB]
    conv_lhs => rw [eq_spFour_of_diag ((hH h.1).1 h.2)]
    simp [coe_spFour, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    ring
  have el : B.compl₁₂ (H.incl : H →ₗ[ℚ] _) (H.incl : H →ₗ[ℚ] _) ⟨_, hmem (p / 2) (q / 2)⟩ = l :=
    LinearMap.ext fun h => by
      rw [hl h]
      exact (hval _ _ h).trans (by ring)
  have em : B.compl₁₂ (H.incl : H →ₗ[ℚ] _) (H.incl : H →ₗ[ℚ] _) ⟨_, hmem (p' / 2) (q' / 2)⟩ =
      m :=
    LinearMap.ext fun h => by
      rw [hm h]
      exact (hval _ _ h).trans (by ring)
  rw [← el, ← em, hD]
  refine (hval _ _ ⟨_, hmem (p' / 2) (q' / 2)⟩).trans ?_
  simp [coe_spFour]
  ring

/-- In a bilinear form on the dual of the diagonal matrices of `sp₄` that sends the linear forms
`tr (x ·)`, `tr (y ·)` to `tr (x y)`, every root has square length `1` or `2`. -/
theorem dual_trace_sp_four_of_isRootOf
    (hH : ∀ x : LieAlgebra.Symplectic.sp (Fin 2) ℚ, x ∈ H ↔ ∀ i j, i ≠ j → x.1 i j = 0)
    (B : LinearMap.BilinForm ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ))
    (hB : ∀ x y : LieAlgebra.Symplectic.sp (Fin 2) ℚ, B x y = Matrix.trace (x.1 * y.1))
    (D : LinearMap.BilinForm ℚ (Module.Dual ℚ H))
    (hD : ∀ x y : H, D (B.compl₁₂ (H.incl : H →ₗ[ℚ] _) (H.incl : H →ₗ[ℚ] _) x)
      (B.compl₁₂ (H.incl : H →ₗ[ℚ] _) (H.incl : H →ₗ[ℚ] _) y) = B x y)
    (I : LieIdeal ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ)) {γ : Module.Dual ℚ H}
    (hγ : H.IsRootOf I γ) : D γ γ = 1 ∨ D γ γ = 2 := by
  obtain ⟨p, q, hpq, hpq'⟩ := exists_of_isRootOf_sp_four hH I hγ
  rw [dual_trace_sp_four hH B hB D hD hpq' hpq']
  rcases hpq with ⟨rfl | rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩ <;> norm_num

/-- In such a form `sp₄` has a root of square length `2` and a root of square length `1`. -/
theorem exists_isRootOf_dual_trace_sp_four
    (hH : ∀ x : LieAlgebra.Symplectic.sp (Fin 2) ℚ, x ∈ H ↔ ∀ i j, i ≠ j → x.1 i j = 0)
    (B : LinearMap.BilinForm ℚ (LieAlgebra.Symplectic.sp (Fin 2) ℚ))
    (hB : ∀ x y : LieAlgebra.Symplectic.sp (Fin 2) ℚ, B x y = Matrix.trace (x.1 * y.1))
    (D : LinearMap.BilinForm ℚ (Module.Dual ℚ H))
    (hD : ∀ x y : H, D (B.compl₁₂ (H.incl : H →ₗ[ℚ] _) (H.incl : H →ₗ[ℚ] _) x)
      (B.compl₁₂ (H.incl : H →ₗ[ℚ] _) (H.incl : H →ₗ[ℚ] _) y) = B x y) :
    (∃ β, H.IsRootOf ⊤ β ∧ D β β = 2) ∧ ∃ β, H.IsRootOf ⊤ β ∧ D β β = 1 := by
  have hmem : ∀ a b : ℚ, spFour a b 0 0 0 0 0 0 0 0 ∈ H :=
    fun a b => (hH _).2 (spFour_apply_of_ne a b)
  have hform : ∀ p q : ℚ, ∃ β : Module.Dual ℚ H, ∀ h : H,
      β h = p * h.1.1 (Sum.inl 0) (Sum.inl 0) + q * h.1.1 (Sum.inl 1) (Sum.inl 1) := by
    intro p q
    refine ⟨(p / 2) • B.compl₁₂ (H.incl : H →ₗ[ℚ] _) (H.incl : H →ₗ[ℚ] _) ⟨_, hmem 1 0⟩ +
      (q / 2) • B.compl₁₂ (H.incl : H →ₗ[ℚ] _) (H.incl : H →ₗ[ℚ] _) ⟨_, hmem 0 1⟩, fun h => ?_⟩
    change p / 2 * B (spFour 1 0 0 0 0 0 0 0 0 0) h.1 +
      q / 2 * B (spFour 0 1 0 0 0 0 0 0 0 0) h.1 = _
    rw [hB, hB]
    conv_lhs => rw [eq_spFour_of_diag ((hH h.1).1 h.2)]
    simp [coe_spFour, Matrix.trace, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two]
    ring
  obtain ⟨β₁, h₁⟩ := hform 2 0
  obtain ⟨β₂, h₂⟩ := hform 1 (-1)
  refine ⟨⟨β₁, (isRootOf_top_sp_four_iff hH β₁).2 ⟨2, 0, by norm_num, h₁⟩, ?_⟩,
    ⟨β₂, (isRootOf_top_sp_four_iff hH β₂).2 ⟨1, -1, by norm_num, h₂⟩, ?_⟩⟩
  · rw [dual_trace_sp_four hH B hB D hD h₁ h₁]
    norm_num
  · rw [dual_trace_sp_four hH B hB D hD h₂ h₂]
    norm_num

end SpFour

end LieSubalgebra
