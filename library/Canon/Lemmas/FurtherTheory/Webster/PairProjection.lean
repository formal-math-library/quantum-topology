import Canon.KLR.CupCap

/-!
# The projection onto the module of a cap

The module `L_λ` is a quotient of its block, as a left module. This file gives the projection as a
linear map over the ground field, its kernel and the degrees.

## Main definitions

* `FurtherTheory.Webster.pairProj`: the projection.
-/

universe u v

open QuantumGroup KLR KLR.CupCap

namespace FurtherTheory.Webster

variable {I : Type u} (C : CartanDatum I) {k : Type v} [Field k]
  (Q : I → I → MvPolynomial (Fin 2) k) (D : ℕ) (w : List I) (lam mu : I → ℕ)
  [Fact (IsParameterPolynomials C Q)]

/-- The projection of the block onto the module `L_λ`. -/
noncomputable def pairProj : Block C Q w lam mu →ₗ[k]
    RestrictScalars k (Block C Q w lam mu) (pairModule C Q D w lam mu) where
  toFun x := (RestrictScalars.addEquiv k (Block C Q w lam mu) (pairModule C Q D w lam mu)).symm
    ((Submodule.mkQ (Submodule.span (Block C Q w lam mu)
      (killed C Q D w lam mu : Set (Block C Q w lam mu)))) x)
  map_add' _ _ := rfl
  map_smul' r x := by
    show (Submodule.mkQ (Submodule.span (Block C Q w lam mu)
      (killed C Q D w lam mu : Set (Block C Q w lam mu)))) (r • x) =
        algebraMap k (Block C Q w lam mu) r • (Submodule.mkQ (Submodule.span (Block C Q w lam mu)
          (killed C Q D w lam mu : Set (Block C Q w lam mu)))) x
    rw [Algebra.smul_def]
    exact map_smul _ (algebraMap k (Block C Q w lam mu) r) x

/-- The projection is surjective. -/
theorem pairProj_surjective : Function.Surjective (pairProj C Q D w lam mu) := fun z =>
  Submodule.mkQ_surjective _ z

/-- The projection respects the action of the block. -/
theorem pairProj_mul (b x : Block C Q w lam mu) :
    pairProj C Q D w lam mu (b * x) =
      (b • (show pairModule C Q D w lam mu from pairProj C Q D w lam mu x) :
        pairModule C Q D w lam mu) :=
  map_smul (Submodule.mkQ (Submodule.span (Block C Q w lam mu)
    (killed C Q D w lam mu : Set (Block C Q w lam mu)))) b x

/-- The elements that the projection kills. -/
theorem pairProj_eq_zero_iff (x : Block C Q w lam mu) :
    pairProj C Q D w lam mu x = 0 ↔ x ∈ Submodule.span (Block C Q w lam mu)
      (killed C Q D w lam mu : Set (Block C Q w lam mu)) :=
  Submodule.Quotient.mk_eq_zero _

/-- The box stands for the class of `1`. -/
theorem pairProj_mul_boxIdem (x : Block C Q w lam mu) :
    pairProj C Q D w lam mu (x * boxIdem C Q w lam mu) = pairProj C Q D w lam mu x := by
  have h : pairProj C Q D w lam mu (1 - boxIdem C Q w lam mu) = 0 :=
    (pairProj_eq_zero_iff C Q D w lam mu _).2 (Submodule.subset_span (Or.inl rfl))
  rw [map_sub, sub_eq_zero] at h
  refine (pairProj_mul C Q D w lam mu x _).trans ?_
  rw [← h]
  exact (pairProj_mul C Q D w lam mu x 1).symm.trans (congrArg _ (mul_one x))

/-- The triples with a black strand on the right of both red strands act by zero. -/
theorem pairProj_idem_mul {s : StendhalTriple ![lam, mu] (content C w lam)}
    (hs : (s.kappa 1 : ℕ) < Multiset.card (content C w lam)) (x : Block C Q w lam mu) :
    pairProj C Q D w lam mu (TensorProductAlgebra.idem Q _ s * x) = 0 := by
  rw [← pairProj_mul_boxIdem]
  have hx : x ∈ ⨆ n, TensorProductAlgebra.grading (form C D) (symmetrizer C D) Q ![lam, mu]
      (content C w lam) n := by
    rw [TensorProductAlgebra.iSup_grading]
    exact Submodule.mem_top
  induction hx using Submodule.iSup_induction' with
  | mem n x hx =>
    exact (pairProj_eq_zero_iff C Q D w lam mu _).2 (Submodule.subset_span
      (Or.inr ⟨s, hs, n, x, hx, rfl⟩))
  | zero => rw [mul_zero, zero_mul, map_zero]
  | add x y _ _ hx hy => rw [mul_add, add_mul, map_add, hx, hy, add_zero]

/-- The homogeneous elements of `L_λ` are the images of those of the block, with lowered degree. -/
theorem mem_deg_pairModule_iff {n : ℤ} {z : pairModule C Q D w lam mu} :
    z ∈ (pairModule C Q D w lam mu).deg n ↔ ∃ x ∈ TensorProductAlgebra.grading (form C D)
      (symmetrizer C D) Q ![lam, mu] (content C w lam) (n + D * boxShift C w lam),
        pairProj C Q D w lam mu x = z := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [sub_neg_eq_add] at hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [sub_neg_eq_add]
    exact hx

end FurtherTheory.Webster
