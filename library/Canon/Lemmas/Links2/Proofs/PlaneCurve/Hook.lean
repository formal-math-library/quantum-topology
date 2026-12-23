import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.Giambelli
import Canon.Published2.YoungDiagram.Hook

/-!
# Hooks and their determinants

The proofs about the twist of plane curves use signed sums of products of elementary and complete
functions, indexed by the number of cells of content at least zero and the number of cells below.
They are the Schur functions of hooks up to sign. By the formula of Giambelli the determinants of
these sums are the Schur functions of all diagrams, up to sign.

## Main results

* `Published2.Links.PlaneCurve.hookValue_succ`: the values are Schur functions of hooks.
* `Published2.Links.PlaneCurve.hookDet_succ`: the determinants are those of the Schur functions of
  hooks.
* `Published2.Links.PlaneCurve.schur_eq_hookDet`: each Schur function is such a determinant.
-/

open Finset SkeinStructure.PlaneCurve SymmetricFunction Published2.YoungDiagram

noncomputable section

namespace Published2.Links.PlaneCurve

/-- The cells of a hook. -/
theorem mem_hook {a b : ℕ} {c : ℕ × ℕ} : c ∈ hook a b ↔
    (c.1 ≤ b ∧ c.2 ≤ a) ∧ (c.1 = 0 ∨ c.2 = 0) := by
  rw [← YoungDiagram.mem_cells, hook]
  simp

/-- The row of a hook. -/
theorem rowLen_hook (a b : ℕ) : (hook a b).rowLen 0 = a + 1 := eq_of_forall_lt_iff fun j => by
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_hook]
  simp

/-- The column of a hook. -/
theorem colLen_hook (a b : ℕ) : (hook a b).colLen 0 = b + 1 := eq_of_forall_lt_iff fun i => by
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_hook]
  simp

/-- The Schur functions are the determinants of hooks at the lengths of the arms and legs of the
diagonal cells, up to the sign of the legs. -/
theorem schur_eq_hookDet {μ : YoungDiagram} {d : ℕ} (hd : ∀ i, (i, i) ∈ μ ↔ i < d) :
    schur ℤ μ = (∏ i : Fin d, (-1) ^ (μ.colLen i - (i : ℕ) - 1) : ℤ) •
      hookDet (fun i : Fin d => μ.rowLen i - (i : ℕ)) fun i => μ.colLen i - (i : ℕ) - 1 := by
  rw [hookDet_eq_schur hd, schurSign_eq_prod hd, smul_smul, ← prod_mul_distrib]
  simp [← mul_pow]

/-- **The values are the Schur functions of hooks**, up to the sign of the leg. The values without
cells of content at least zero are `1` and `0` by `hookValue_zero`. -/
theorem hookValue_succ (a b : ℕ) : hookValue (a + 1) b = (-1) ^ b * schur ℤ (hook a b) := by
  have hd : ∀ i, (i, i) ∈ hook a b ↔ i < 1 := fun i => by
    rw [mem_hook]
    simp
    omega
  have h := hookDet_eq_schur hd
  rw [schurSign_eq_prod hd] at h
  simpa [hookDet, rowLen_hook, colLen_hook] using h

/-- **The determinants are those of the Schur functions of hooks**, up to the signs of the legs. -/
theorem hookDet_succ {d : ℕ} (a b : Fin d → ℕ) : hookDet (fun i => a i + 1) b =
    (∏ j, (-1) ^ b j) * Matrix.det (Matrix.of fun i j => schur ℤ (hook (a i) (b j))) := by
  rw [hookDet, ← Matrix.det_mul_row]
  simp [hookValue_succ]

end Published2.Links.PlaneCurve

end
