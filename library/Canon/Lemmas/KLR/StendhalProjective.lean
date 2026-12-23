import Canon.KLR.StendhalProjective
import Canon.Lemmas.KLR.TensorProductAlgebra
import Mathlib.Algebra.Module.Projective

/-!
# Lemmas on the projective modules `P̃^i_κ` of the algebra of Stendhal diagrams

* `StendhalAlgebra.mem_projTilde_iff`, `mem_projTilde_iff_idem_mul`: the elements of
  `P̃^i_κ = e(i, κ) T̃^λ` are the products `e(i, κ) x`, the elements fixed by left multiplication
  by `e(i, κ)`.
* `StendhalAlgebra.iSup_projTilde`, `iSupIndep_projTilde`: `T̃^λ` is the direct sum of the
  `P̃^i_κ`.
* `StendhalAlgebra.projective_projTilde`: `P̃^i_κ` is projective.
* `StendhalAlgebra.projTilde_hom_apply`: a homomorphism `P̃^i_κ → P̃^j_μ` is the left
  multiplication by the image of `e(i, κ)`.
-/

universe u v

open MulOpposite

namespace KLR

namespace StendhalAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The elements of `P̃^i_κ` are the products `e(i, κ) x`. -/
theorem mem_projTilde_iff (s : StendhalTriple lam ν) (y : StendhalAlgebra Q lam ν) :
    y ∈ projTilde Q lam s ↔ ∃ x, y = idem Q lam s * x := by
  rw [projTilde, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.unop, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨op x, rfl⟩

/-- The elements of `P̃^i_κ` are the elements fixed by left multiplication by `e(i, κ)`. -/
theorem mem_projTilde_iff_idem_mul (s : StendhalTriple lam ν) (y : StendhalAlgebra Q lam ν) :
    y ∈ projTilde Q lam s ↔ idem Q lam s * y = y := by
  rw [mem_projTilde_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [← mul_assoc, idem_mul_idem]
  · intro h
    exact ⟨y, h.symm⟩

/-- The idempotent `e(i, κ)` lies in `P̃^i_κ`. -/
theorem idem_mem_projTilde (s : StendhalTriple lam ν) : idem Q lam s ∈ projTilde Q lam s :=
  Submodule.subset_span rfl

/-- The modules `P̃^i_κ` of the triples of a block span `T̃^λ`. -/
theorem iSup_projTilde : ⨆ s : StendhalTriple lam ν, projTilde Q lam s = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  have h : y = ∑ s : StendhalTriple lam ν, idem Q lam s * y :=
    ((one_mul y).symm.trans (congrArg (· * y) (sum_idem Q lam).symm)).trans
      (Finset.sum_mul _ _ _)
  rw [h]
  exact Submodule.sum_mem _ fun s _ =>
    Submodule.mem_iSup_of_mem s ((mem_projTilde_iff Q lam s _).2 ⟨y, rfl⟩)

/-- The modules `P̃^i_κ` of the triples of a block are independent: `T̃^λ` is their direct
sum. -/
theorem iSupIndep_projTilde :
    iSupIndep fun s : StendhalTriple lam ν => projTilde Q lam s := by
  intro s
  rw [Submodule.disjoint_def]
  intro y hy hy'
  have h0 : ∀ z ∈ ⨆ t, ⨆ (_ : t ≠ s), projTilde Q lam t, idem Q lam s * z = 0 := by
    intro z hz
    refine Submodule.iSup_induction (motive := fun z => idem Q lam s * z = 0) _ hz ?_ ?_ ?_
    · intro t z hz
      refine Submodule.iSup_induction (motive := fun z => idem Q lam s * z = 0) _ hz ?_ ?_ ?_
      · intro ht z hz
        rw [← (mem_projTilde_iff_idem_mul Q lam t z).1 hz, ← mul_assoc,
          idem_mul_idem_of_ne Q lam (Ne.symm ht), zero_mul]
      · exact mul_zero _
      · intro z z' hz hz'
        rw [mul_add, hz, hz', add_zero]
    · exact mul_zero _
    · intro z z' hz hz'
      rw [mul_add, hz, hz', add_zero]
  rw [← (mem_projTilde_iff_idem_mul Q lam s y).1 hy]
  exact h0 y hy'

/-- The module `P̃^i_κ` is projective. -/
theorem projective_projTilde (s : StendhalTriple lam ν) :
    Module.Projective (StendhalAlgebra Q lam ν)ᵐᵒᵖ (projTilde Q lam s) := by
  refine Module.Projective.of_lifting_property'' fun f hf => ?_
  obtain ⟨m, hm⟩ := hf ⟨idem Q lam s, idem_mem_projTilde Q lam s⟩
  refine ⟨{ toFun := fun y => op (y : StendhalAlgebra Q lam ν) • m
            map_add' := fun y y' => by
              rw [Submodule.coe_add, op_add, add_smul]
            map_smul' := fun r y => by
              rw [Submodule.coe_smul, RingHom.id_apply, ← mul_smul]
              congr 1 }, LinearMap.ext fun y => ?_⟩
  have h1 : f (op (y : StendhalAlgebra Q lam ν) • m) =
      op (y : StendhalAlgebra Q lam ν) • f m := map_smul f _ _
  refine h1.trans ?_
  rw [hm]
  exact Subtype.ext ((mem_projTilde_iff_idem_mul Q lam s y).1 y.2)

/-- A homomorphism of right modules from `P̃^i_κ` to `P̃^j_μ` is the left multiplication by the
image of `e(i, κ)`, an element of `e(j, μ) T̃^λ e(i, κ)`. -/
theorem projTilde_hom_apply (s t : StendhalTriple lam ν)
    (f : projTilde Q lam s →ₗ[(StendhalAlgebra Q lam ν)ᵐᵒᵖ] projTilde Q lam t)
    (y : projTilde Q lam s) :
    (f y : StendhalAlgebra Q lam ν) =
      (f ⟨idem Q lam s, idem_mem_projTilde Q lam s⟩ : StendhalAlgebra Q lam ν) * y := by
  have h : y = op (y : StendhalAlgebra Q lam ν) •
      (⟨idem Q lam s, idem_mem_projTilde Q lam s⟩ : projTilde Q lam s) :=
    Subtype.ext ((mem_projTilde_iff_idem_mul Q lam s y).1 y.2).symm
  conv_lhs => rw [h, map_smul]
  rfl

end StendhalAlgebra

end KLR
