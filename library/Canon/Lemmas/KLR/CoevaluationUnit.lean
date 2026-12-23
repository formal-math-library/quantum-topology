/-
The degrees of the coevaluation of the ground field.
-/
import Canon.KLR.CupCap
import Canon.Lemmas.KLR.TensorProductModuleExamples
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The coevaluation of the ground field

The linear maps from the module `L_λ` to the ground field have the degrees opposite to those of
`L_λ`.

## Main results

* `KLR.CupCap.homFunctor_regularZero_deg_ne_bot_iff`
-/

universe u v

open CategoryTheory GradedModuleCatB QuantumGroup KLR.TensorProductAlgebra

namespace KLR.CupCap

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) (w : List I) (lam mu : I → ℕ)
  [Fact (IsParameterPolynomials C Q)]

/-- Some linear map from `L_λ` to the ground field, shifted by `(a)`, has the degree `j` and is not
zero if and only if `L_λ` has a nonzero element of degree `-(j + a)`. -/
theorem homFunctor_regularZero_deg_ne_bot_iff (a j : ℤ) :
    ((homFunctor C Q D w lam mu a).obj
        (regularZero (form C D) (symmetrizer C D) Q Fin.elim0)).obj.deg j ≠ ⊥ ↔
      (pairModule C Q D w lam mu).deg (-(j + a)) ≠ ⊥ := by
  let L := pairModule C Q D w lam mu
  let M := (regularZero (form C D) (symmetrizer C D) Q (Fin.elim0 : Fin 0 → I → ℕ)).obj
  have hmem (f : ((homFunctor C Q D w lam mu a).obj
      (regularZero (form C D) (symmetrizer C D) Q Fin.elim0)).obj) :
      f ∈ ((homFunctor C Q D w lam mu a).obj
        (regularZero (form C D) (symmetrizer C D) Q Fin.elim0)).obj.deg j ↔
        ∀ n, ∀ x ∈ L.deg n, f.1 x ∈ M.deg (n + (j + a)) :=
    forall₃_congr fun n x _ => by rw [sub_neg_eq_add]
  refine not_congr ⟨fun h => (AddSubgroup.eq_bot_iff_forall _).2 fun x hx => ?_, fun h =>
    (AddSubgroup.eq_bot_iff_forall _).2 fun f hf => Subtype.ext (AddMonoidHom.ext fun x => ?_)⟩
  · by_contra hne
    let _ : Module k L := Module.compHom L (algebraMap k (Block C Q w lam mu))
    obtain ⟨g, hg⟩ : ∃ g : Module.Dual k L, g x ≠ 0 := by
      by_contra! h0
      exact hne ((Module.forall_dual_apply_eq_zero_iff k _).1 h0)
    let E := TensorProductAlgebra Q (Fin.elim0 : Fin 0 → I → ℕ) 0
    let f : L →+ M := (algebraMap k E).toAddMonoidHom.comp
      (g.toAddMonoidHom.comp (GradedModule.component L.isInternal (-(j + a))))
    have hf (z : L) : f z = algebraMap k E (g (GradedModule.component L.isInternal (-(j + a)) z)) :=
      rfl
    have hlin : f ∈ linearMaps k (Block C Q w lam mu) E L M := fun r z => by
      refine (hf _).trans ?_
      rw [component_algebraMap_smul]
      exact (congrArg _ (g.map_smul r _)).trans (map_mul (algebraMap k E) _ _)
    have h1 := (AddSubgroup.eq_bot_iff_forall _).1 h ⟨f, hlin⟩ ((hmem _).2 fun n y hy => ?_)
    · have h2 : f x = 0 := congrArg
        (fun e : linearMaps k (Block C Q w lam mu) E L M => e.1 x) h1
      rw [hf, GradedModule.component_of_mem L.isInternal hx] at h2
      exact hg ((algebraMap_zero_bijective Q (Fin.elim0 : Fin 0 → I → ℕ)).1
        (h2.trans (map_zero _).symm))
    · show f y ∈ _
      by_cases hn : n = -(j + a)
      · rw [hn, neg_add_cancel, hf]
        exact (mem_regular_deg (𝒜 := grading (form C D) (symmetrizer C D) Q
          (Fin.elim0 : Fin 0 → I → ℕ) 0)).2 (SetLike.algebraMap_mem_graded _ _)
      · rw [hf, GradedModule.component_of_mem_ne L.isInternal hy hn, map_zero, map_zero]
        exact zero_mem (M.deg _)
  · induction x using GradedModule.induction_of_isInternal L.isInternal with
    | zero => exact map_zero f.1
    | add x y hx hy => exact (map_add f.1 x y).trans (by rw [hx, hy]; exact add_zero _)
    | homogeneous n x hx =>
      have h1 := (hmem f).1 hf n x hx
      by_cases hn : n + (j + a) = 0
      · obtain rfl : n = -(j + a) := by omega
        rw [(AddSubgroup.eq_bot_iff_forall _).1 h x hx]
        exact map_zero f.1
      · rw [regularZero_deg_of_ne _ _ Q _ hn] at h1
        exact h1

end KLR.CupCap
