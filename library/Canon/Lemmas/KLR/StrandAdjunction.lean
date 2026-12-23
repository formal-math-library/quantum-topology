/-
Induction along a black strand is left adjoint to restriction.
-/
import Canon.KLR.TensorProductAction
import Canon.Lemmas.GradedModule.InduceFinite

/-!
# Adjunction of the strand functors of Webster's tensor product algebras

* `KLR.TensorProductAlgebra.nonempty_induction_adjunction`: induction along a new black strand is
  left adjoint to restriction, up to the shift of the grading in the restriction functor.
-/

universe u v

open CategoryTheory

/-- Shifting a right adjoint down and up again keeps the adjunction. -/
def CategoryTheory.Adjunction.shiftRight {C D : Type*} [Category* C] [Category* D] [HasShift C ℤ]
    {F : C ⥤ D} {G : D ⥤ C} (h : F ⊣ G) (n : ℤ) :
    F ⊣ (G ⋙ shiftFunctor C (-n)) ⋙ shiftFunctor C n :=
  h.ofNatIsoRight ((Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft _
    (shiftFunctorCompIsoId C _ _ (neg_add_cancel n)).symm ≪≫ (Functor.associator _ _ _).symm)

namespace KLR.TensorProductAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ) (d : I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (KLRAlgebra.IsHomogeneous c Q)]
  [Fact (∀ i, c i i = 2 * d i)] {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)

/-- **Induction is left adjoint to restriction.**  The functor `F_j` is left adjoint to the functor
`E_j` shifted up by `⟨μ, α_j⟩ - d_j`, where `μ` is the weight of the block. -/
theorem nonempty_induction_adjunction (j : I) :
    Nonempty (induction c d Q lam ν j ⊣ restriction c d Q lam ν j ⋙
      shiftFunctor (GradedModuleCatB (grading c d Q lam ν))
        (∑ m, d j * (lam m j : ℤ) - (ν.map fun i => c j i).sum - d j)) := by
  delta induction restriction
  exact ⟨(GradedModuleCatB.induceRestrictAdjunction _ _ fun r a => by
    exact map_smul (addStrand Q lam ν j) r a).shiftRight _⟩

end KLR.TensorProductAlgebra
