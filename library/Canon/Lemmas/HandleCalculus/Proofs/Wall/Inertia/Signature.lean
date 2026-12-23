/-
The numbers of squares of an integral form are its positive and negative index.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Inertia.Squares
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# The signature of an integral form

For a symmetric form on a finitely generated abelian group the numbers of positive and of negative
squares are the largest ranks of a positive and of a negative definite subgroup, `sigPos` and
`sigNeg`.

## Main results

* `HandleCalculus.Wall.HasSquares.sigPos_eq`
-/

namespace HandleCalculus.Wall

open Function QuadraticMap

variable {V : Type*} [AddCommGroup V] {Q : LinearMap.BilinForm ℤ V} {n : ℕ}

/-- A positive vector orthogonal to a positive family extends it. -/
theorem IsPositiveFamily.cons (hQ : ∀ x y, Q x y = Q y x) {x : V} (hx : 0 < Q x x) {v : Fin n → V}
    (hv : IsPositiveFamily Q v) (h : ∀ i, Q x (v i) = 0) :
    IsPositiveFamily Q (Fin.cons x v : Fin (n + 1) → V) := by
  intro c hc
  have e : Fintype.linearCombination ℤ (Fin.cons x v : Fin (n + 1) → V) c =
      c 0 • x + Fintype.linearCombination ℤ v (Fin.tail c) := by
    simp [Fintype.linearCombination_apply, Fin.sum_univ_succ, Fin.tail]
  set y := Fintype.linearCombination ℤ v (Fin.tail c) with hy
  have hxy : Q x y = 0 := by
    simp [hy, Fintype.linearCombination_apply, h]
  have e' : Q (c 0 • x + y) (c 0 • x + y) = c 0 * c 0 * Q x x + Q y y := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hQ y x,
      hxy]
    ring
  rw [e, e']
  by_cases hc' : Fin.tail c = 0
  · have h0 : c 0 ≠ 0 := fun h0 => hc (funext fun i => Fin.cases h0 (fun j => congrFun hc' j) i)
    rw [hy, hc', map_zero, map_zero, add_zero]
    exact mul_pos (mul_self_pos.2 h0) hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_self_nonneg _) hx.le) (hv _ hc')

variable [Module.Finite ℤ V]

/-- Positive definite subgroups of rank `n` are spanned by positive families of length `n`. -/
theorem exists_isPositiveFamily_iff : (∃ v : Fin n → V, IsPositiveFamily Q v) ↔
    ∃ U : Submodule ℤ V, Module.finrank ℤ U = n ∧ (Q.toQuadraticMap.restrict U).PosDef := by
  constructor
  · rintro ⟨v, hv⟩
    have hinj : Injective (Fintype.linearCombination ℤ v) := by
      refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
      by_contra h
      have := hv c h
      rw [hc, map_zero] at this
      exact this.ne' rfl
    refine ⟨LinearMap.range (Fintype.linearCombination ℤ v), ?_, ?_⟩
    · rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    · rintro ⟨_, c, rfl⟩ h
      exact hv c fun hc => h (Subtype.ext (by rw [hc]; exact map_zero _))
  · rintro ⟨U, rfl, hU⟩
    have : Module.IsTorsionFree ℤ U := .of_smul_eq_zero fun r x hx => by
      by_contra! h
      have h1 := (Q.toQuadraticMap.restrict U).map_smul r x
      rw [hx, QuadraticMap.map_zero, smul_eq_mul] at h1
      exact mul_ne_zero (mul_self_ne_zero.2 h.1) (hU x h.2).ne' h1.symm
    let b := Module.finBasis ℤ U
    refine ⟨fun i => b i, fun c hc => ?_⟩
    have e : Fintype.linearCombination ℤ (fun i => (b i : V)) c = b.equivFun.symm c := by
      rw [Module.Basis.equivFun_symm_apply, Fintype.linearCombination_apply]
      simp
    rw [e]
    exact hU _ ((LinearEquiv.map_ne_zero_iff _).2 hc)

/-- **The numbers of squares are the largest ranks of a positive and of a negative definite
subgroup.** -/
theorem HasSquares.sigPos_eq {M : Type*} [AddCommGroup M] [i : Module ℤ M] [Module.Finite ℤ M]
    {Q : LinearMap.BilinForm ℤ M} {p q : ℕ} (h : HasSquares Q p q) :
    sigPos Q.toQuadraticMap = p ∧ sigNeg Q.toQuadraticMap = q := by
  obtain rfl := Subsingleton.elim i (AddCommGroup.toIntModule M)
  have h1 := sigPos_isGreatest Q.toQuadraticMap
  have h2 := sigNeg_isGreatest Q.toQuadraticMap
  simp only [← exists_isPositiveFamily_iff] at h1
  have e : -Q.toQuadraticMap = (-Q).toQuadraticMap := by
    ext
    simp
  rw [e] at h2
  simp only [← exists_isPositiveFamily_iff] at h2
  exact ⟨h1.unique h.1, h2.unique h.2⟩

end HandleCalculus.Wall
