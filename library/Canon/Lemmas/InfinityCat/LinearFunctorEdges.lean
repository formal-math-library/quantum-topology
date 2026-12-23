import Canon.InfinityCat.LinearFunctors
import Canon.Lemmas.InfinityCat.PrLDuality.FamilySimplices

/-!
# Simplices of linear functors

A family `F : M ⊗ Δ[n] ⟶ N` of maps between two tensored infinity-categories is a simplex of the
infinity-category of linear functors exactly when it lies over the acting infinity-category and
its members are linear.  So the edges between linear functors are the transformations over the
acting infinity-category.

## Main results

* `InfinityCat.curry_mem_linearFunctors_iff`: the simplices.
* `InfinityCat.IsLinearFunctor.homotopy_mem_iff`: the edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open TwoCells (funSimplex funSimplex_injective)

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A} {n : ℕ}

/-- The simplex of a family lies over a vertex of the simplicial set of maps exactly when the family
lies over the base. -/
theorem funSimplex_mem_fibre_iff (F : M ⊗ Δ[n] ⟶ N) :
    funSimplex F ∈ (fibre ((ihom M).map r') (homVertexEquiv M A r)).obj (op ⦋n⦌) ↔
      F ≫ r' = fst M Δ[n] ≫ r := by
  have h : ((ihom M).map r').app _ (funSimplex F) = funSimplex (F ≫ r') := by
    apply Functor.functorHom_ext
    intro d f
    rfl
  have h' (v : (⦋n⦌ : SimplexCategory) ⟶ ⦋0⦌) :
      ((ihom M).obj A).map v.op (homVertexEquiv M A r) = funSimplex (fst M Δ[n] ≫ r) := by
    apply Functor.functorHom_ext
    intro d f
    rfl
  exact (Subcomplex.mem_ofSimplex_obj_iff _ _).trans
    ⟨fun ⟨v, hv⟩ => funSimplex_injective (h.symm.trans (hv.symm.trans (h' v))),
      fun e => ⟨SimplexCategory.const _ _ 0, (h' _).trans ((congrArg _ e.symm).trans h.symm)⟩⟩

/-- A family is a simplex of linear functors exactly when it lies over `A` and its members are
linear. -/
theorem curry_mem_linearFunctors_iff (F : M ⊗ Δ[n] ⟶ N) :
    SSet.yonedaEquiv (MonoidalClosed.curry F) ∈ (linearFunctors p r r').obj (op ⦋n⦌) ↔
      F ≫ r' = fst M Δ[n] ≫ r ∧ ∀ k, IsLinearFunctor p r r' (memberAt F k) := by
  rw [← funSimplex_eq_transpose]
  exact and_congr (funSimplex_mem_fibre_iff F) (funSimplex_mem_fullSubcomplex_iff _ F)

/-- A transformation between linear functors is an edge of the infinity-category of linear functors
exactly when it lies over `A`. -/
theorem IsLinearFunctor.homotopy_mem_iff {F₀ F₁ : M ⟶ N} (h₀ : IsLinearFunctor p r r' F₀)
    (h₁ : IsLinearFunctor p r r' F₁) {h : M ⊗ Δ[1] ⟶ N} (e₀ : ι₀ ≫ h = F₀) (e₁ : ι₁ ≫ h = F₁) :
    SSet.yonedaEquiv (MonoidalClosed.curry h) ∈ (linearFunctors p r r').obj (op ⦋1⦌) ↔
      h ≫ r' = fst M Δ[1] ≫ r := by
  refine (curry_mem_linearFunctors_iff h).trans (and_iff_left fun k => ?_)
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
  fin_cases i
  · exact (show memberAt h (stdSimplex.obj₀Equiv.symm 0) = F₀ from e₀) ▸ h₀
  · exact (show memberAt h (stdSimplex.obj₀Equiv.symm 1) = F₁ from e₁) ▸ h₁

end InfinityCat
