/-
First lemmas: towers over the sphere.
-/
import Canon.KnotFloer.MappingCone
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Towers over the sphere: first lemmas
-/

noncomputable section

namespace KnotFloer.SurgeryFormula

open Finsupp

section Degree

variable {B B' B'' : Type*} {gr : B → ℤ} {gr' : B' → ℤ} {gr'' : B'' → ℤ}

/-- A homogeneous map carries a combination of one degree to one of the shifted degree. -/
theorem apply_mem_supported {c : ℤ} {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (hf : IsHomogeneous gr gr' c f) {e : ℤ} {v : B →₀ ZMod 2}
    (hv : v ∈ supported (ZMod 2) (ZMod 2) {p | gr p = e}) :
    f v ∈ supported (ZMod 2) (ZMod 2) {q | gr' q = e + c} := by
  rw [supported_eq_span_single] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, hp, rfl⟩ := hx
    intro q hq
    exact (hf p q hq).trans (by rw [show gr p = e from hp])
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- A homogeneous map commutes with taking the part of a degree. -/
theorem filter_apply {c : ℤ} {f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
    (hf : IsHomogeneous gr gr' c f) (e : ℤ) (v : B →₀ ZMod 2) :
    (f v).filter (gr' · = e + c) = f (v.filter (gr · = e)) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp [Finsupp.filter_zero]
  | add u w hu hw => simp only [map_add, filter_add, hu, hw]
  | single p a =>
    rw [← smul_single_one p a, map_smul, filter_smul, filter_smul, map_smul]
    refine congrArg (a • ·) ?_
    by_cases h : gr p = e
    · rw [filter_single_of_pos (gr · = e) h, (filter_eq_self_iff _ _).2]
      exact fun q hq => h ▸ hf p q (mem_support_iff.2 hq)
    · rw [filter_single_of_neg (gr · = e) h, map_zero, filter_eq_zero_iff]
      intro q hq
      by_contra hne
      have := hf p q (mem_support_iff.2 hne)
      omega

end Degree

end KnotFloer.SurgeryFormula
