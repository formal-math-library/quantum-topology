import Canon.GradedModule.Basic
import Canon.KLR.Grading
import Mathlib.Data.Real.Basic

/-!
# Components of graded modules

* `KLRAlgebra.seqPart`: the component of degree `n` of `1_s M`.
* `KLRAlgebra.seqPartEquiv`: isomorphic modules have isomorphic components.
-/

open CategoryTheory

noncomputable section

namespace KLRAlgebra

variable {I : Type} {c : I → I → ℤ} {Q : I → I → MvPolynomial (Fin 2) ℝ}
  [Fact (IsHomogeneous c Q)] {N : Multiset I} (M : GradedModuleCatB (grading c Q N))

/-- A graded module as a real vector space. -/
instance : Module ℝ M := Module.compHom M (algebraMap ℝ (KLRAlgebra Q N))

/-- The component of degree `n` of `1_s M`. -/
def seqPart (s : Seq N) (n : ℤ) : Submodule ℝ M where
  carrier := {m | m ∈ M.deg n ∧ idem Q s • m = m}
  add_mem' {m m'} h h' := ⟨add_mem h.1 h'.1, by rw [smul_add, h.2, h'.2]⟩
  zero_mem' := ⟨zero_mem _, smul_zero _⟩
  smul_mem' r m h := by
    change algebraMap ℝ (KLRAlgebra Q N) r • m ∈ _
    have h1 := M.smul_mem (SetLike.algebraMap_mem_graded (grading c Q N) r) h.1
    rw [zero_add] at h1
    exact ⟨h1, by rw [smul_smul, ← Algebra.commutes, ← smul_smul, h.2]⟩

variable {M} in
/-- Isomorphic modules have isomorphic components. -/
def seqPartEquiv {M' : GradedModuleCatB (grading c Q N)} (e : M ≅ M') (s : Seq N) (n : ℤ) :
    seqPart M s n ≃ₗ[ℝ] seqPart M' s n where
  toFun m := ⟨e.hom.1 m, e.hom.2 n _ m.2.1, by rw [← map_smul, m.2.2]⟩
  invFun m := ⟨e.inv.1 m, e.inv.2 n _ m.2.1, by rw [← map_smul, m.2.2]⟩
  map_add' m m' := Subtype.ext (map_add _ _ _)
  map_smul' z m := Subtype.ext (map_smul e.hom.1 (algebraMap ℝ (KLRAlgebra Q N) z) m.1)
  left_inv m := Subtype.ext (LinearMap.congr_fun (congrArg Subtype.val e.hom_inv_id) m.1)
  right_inv m := Subtype.ext (LinearMap.congr_fun (congrArg Subtype.val e.inv_hom_id) m.1)

end KLRAlgebra

end
