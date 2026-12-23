import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals
import Canon.HigherCat.MonoidalDuals
import Canon.Lemmas.HigherCat.ConstantSegal

/-!
# Duals up to paths and duals

`HigherCat.Bridge.HasDualCells` asks that every object and every morphism of a symmetric monoidal
n-uple simplicial space is, up to a path, a left adjoint and a right adjoint.  The official
`HigherCat.HasMonoidalDuals` asks it up to invertible morphisms.  In a complete space invertible
morphisms are paths, and there the two notions agree.

## Main results

* `Published2.Links.HigherCat.hasMonoidalDuals_of_hasDualCells`: duals up to paths are duals, for
  spaces with Kan levels.
* `Published2.Links.HigherCat.hasDualCells_iff_hasMonoidalDuals`: the two notions agree for
  symmetric monoidal complete n-fold Segal spaces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace Published2.Links.HigherCat

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A symmetric monoidal n-uple simplicial space with Kan levels that has duals up to paths has
duals in the official sense. -/
theorem hasMonoidalDuals_of_hasDualCells (hA : ∀ m k, SSet.KanComplex ((A.obj m).obj k))
    (h : HasDualCells A) : HasMonoidalDuals (SegalGamma.ofSimplex ⋙ A) :=
  h.hasDuals hA

/-- In the highest dimension the rows of cells are constant, hence complete if the levels are Kan
complexes. -/
theorem isCompleteSegalSpace_cells_top (X : NUpleSimplicialSpace.{u} n)
    (hX : ∀ k, SSet.KanComplex (X.obj k)) (a : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((X.cells n).obj a) := by
  have e : Prod.sectR a.unop SimplexCategory ⋙ cellIndexFunctor n n =
      (Functor.const _).obj ((cellIndexFunctor n n).obj (a.unop, ⦋0⦌)) := by
    refine Functor.pi_ext _ _ fun i => ?_
    rw [cellIndexFunctor, Functor.assoc, Functor.pi'_eval]
    change _ = (Functor.const SimplexCategory).obj ((cellIndexFunctor n n).obj (a.unop, ⦋0⦌) i)
    simp only [cellIndexFunctor, Functor.pi'_obj, i.2.ne, if_false]
    split_ifs <;> rfl
  have h : IsCompleteSegalSpace
      ((Prod.sectR a.unop SimplexCategory ⋙ cellIndexFunctor n n).op ⋙ X) := by
    rw [e]
    let K := X.obj (op ((cellIndexFunctor n n).obj (a.unop, ⦋0⦌)))
    exact .of_iso (X := (Functor.const SimplexCategoryᵒᵖ).obj K)
      (NatIso.ofComponents (fun _ => Iso.refl K) (by simp [K]))
      ((isCompleteSegalSpace_const_iff K).2 (hX _))
  exact h

/-- **The two notions agree**: a symmetric monoidal complete n-fold Segal space has duals up to
paths exactly if it has duals in the official sense. -/
theorem hasDualCells_iff_hasMonoidalDuals (hA : IsSymmetricMonoidalComplete A) :
    HasDualCells A ↔ HasMonoidalDuals (SegalGamma.ofSimplex ⋙ A) := by
  refine ⟨hasMonoidalDuals_of_hasDualCells fun m k => (hA.2 m).2.1 k.unop, fun h => ⟨?_, fun j hj hjn =>
    CobordismGeneral.Values.admitsAdjointCells_of_forall_isAdjointPair
      (CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row hjn ((hA.2 _).2.2 _) _)
      (h.2 j hj hjn)⟩⟩
  refine CobordismGeneral.Values.admitsAdjointCells_of_forall_isAdjointPair ?_ h.1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact isCompleteSegalSpace_cells_top (deloopingSpace A) (fun k => (hA.2 _).2.1 _) _
  · exact CobordismGeneral.DualPart.isCompleteSegalSpace_cells_row (j := 1) (by omega)
      (CobordismGeneral.DualPart.satisfiesCSS_deloopingSpace_succ (i := ⟨0, hn⟩)
        fun m => (hA.2 m).2.2 _) _

end Published2.Links.HigherCat
