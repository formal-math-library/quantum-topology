import Canon.KLR.TensorProductK0
import Canon.Lemmas.KLR.TensorProductFlip

/-!
# The projective modules of Webster's algebra as right ideals

The source works with the right ideals `e(s) T^λ_ν`, the library with the left modules
`projModule`. The reflection `a ↦ ȧ` of diagrams about a horizontal axis identifies the two.

## Main results

* `KLR.TensorProductAlgebra.exists_addEquiv_projModule`: the module `projModule` of a triple `s` is
  the right ideal `e(s) T^λ_ν`, with `a` acting as `ȧ`.
-/

universe u v

open MulOpposite

namespace KLR.TensorProductAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The reflection of diagrams exchanges the left ideal and the right ideal of `e(s)`. -/
theorem flip_mem_span_op_iff (s : StendhalTriple lam ν) (x : TensorProductAlgebra Q lam ν) :
    flip Q lam x ∈ Submodule.span (TensorProductAlgebra Q lam ν)ᵐᵒᵖ {idem Q lam s} ↔
      x ∈ Submodule.span (TensorProductAlgebra Q lam ν) {idem Q lam s} := by
  rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨flip Q lam a.unop, ?_⟩
    rw [← flip_flip Q lam x, ← ha, ← op_unop a, op_smul_eq_mul, flip_mul, flip_idem, unop_op,
      smul_eq_mul]
  · rintro ⟨a, rfl⟩
    exact ⟨op (flip Q lam a), by rw [op_smul_eq_mul, smul_eq_mul, flip_mul, flip_idem]⟩

variable [Fact (KLRAlgebra.IsHomogeneous c Q)] [Fact (∀ i, c i i = 2 * d i)]

/-- **The projective modules of the source.** The module `projModule` of a triple `s` is the right
ideal `e(s) T^λ_ν` made a left module by the reflection of diagrams: a bijection that respects the
degrees turns the action of `a` into multiplication by the reflection of `a` on the right. -/
theorem exists_addEquiv_projModule (hc : ∀ i j, c i j = c j i) (s : StendhalTriple lam ν) :
    ∃ e : (projModule c d Q lam s).obj ≃+
        Submodule.span (TensorProductAlgebra Q lam ν)ᵐᵒᵖ {idem Q lam s},
      (∀ (a : TensorProductAlgebra Q lam ν) (x : (projModule c d Q lam s).obj),
        e (a • x) = op (flip Q lam a) • e x) ∧
      ∀ (n : ℤ) (x : (projModule c d Q lam s).obj), x ∈ (projModule c d Q lam s).obj.deg n ↔
        (e x : TensorProductAlgebra Q lam ν) ∈ grading c d Q lam ν n := by
  obtain ⟨φ, hφ⟩ := IdemModule.Datum.exists_linearEquiv_single (idem_mul_idem Q lam s)
    (mk_mem_grading Q lam c d (StendhalAlgebra.idem_mem_grading Q lam c d s)) 0
  let ψ : Submodule.span (TensorProductAlgebra Q lam ν) {idem Q lam s} ≃+
      Submodule.span (TensorProductAlgebra Q lam ν)ᵐᵒᵖ {idem Q lam s} :=
    { toFun x := ⟨flip Q lam x, (flip_mem_span_op_iff Q lam s _).2 x.2⟩
      invFun y := ⟨flip Q lam y, (flip_mem_span_op_iff Q lam s _).1 (by
        rw [flip_flip]
        exact y.2)⟩
      left_inv x := Subtype.ext (flip_flip Q lam _)
      right_inv y := Subtype.ext (flip_flip Q lam _)
      map_add' x y := Subtype.ext (map_add (flip Q lam) _ _) }
  refine ⟨φ.toAddEquiv.trans ψ, fun a x => Subtype.ext ?_, fun n x => ?_⟩
  · exact (congrArg (flip Q lam ∘ Subtype.val) (map_smul φ a x)).trans (flip_mul Q lam _ _)
  · refine (hφ n x).trans ?_
    rw [sub_zero]
    refine ⟨flip_mem_grading Q lam c d hc, fun h => ?_⟩
    exact flip_flip Q lam (φ x).1 ▸ flip_mem_grading Q lam c d hc h

end KLR.TensorProductAlgebra
