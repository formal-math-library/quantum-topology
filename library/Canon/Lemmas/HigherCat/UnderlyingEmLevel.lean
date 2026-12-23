import Canon.HigherCat.EnMonoidal
import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.HigherCat.UnderlyingEmInsert

/-!
# The `(∞, k)`-category under an underlying `E_m`-monoidal structure

At the levels `(1, …, 1, •)` the delooped `E_m`-monoidal structure under a functor out of `Γ` is
its value at `⟨1⟩`.

## Main results

* `HigherCat.prependIndexFunctor_one_succ`, `HigherCat.prependIndex_comp_underlyingEm`.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

open InfinityCat

variable (m k : ℕ)

/-- One more `⦋1⦌` in front is one more `⦋1⦌` put after the first entries. -/
theorem prependIndexFunctor_one_succ :
    prependIndexFunctor (fun _ : Fin (m + 1) => ⦋1⦌) k =
      prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k ⋙ insertIndex m k := by
  refine Functor.pi_ext _ _ fun i => ?_
  rw [Functor.assoc, insertIndex, selectIndex_comp_eval]
  unfold prependIndexFunctor
  rw [Functor.pi'_eval]
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.addCases_left]
    induction i using Fin.lastCases with
    | last => simp only [Fin.lastCases_last]; rfl
    | cast i => simp [Functor.pi'_eval]
  | right j => simp [Functor.pi'_eval]

/-- With no entry in front the index functor is the inclusion at `⟨1⟩`. -/
theorem prependIndex_comp_deloopIndex_zero :
    (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k).op ⋙ deloopIndex 0 k =
      Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin k → SimplexCategory)ᵒᵖ := by
  have htail : prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k ⋙ tailIndex 0 k = 𝟭 _ := by
    refine Functor.pi_ext _ _ fun j => ?_
    rw [Functor.assoc, tailIndex, selectIndex_comp_eval]
    exact (Functor.pi'_eval _ _).trans (Fin.addCases_right j)
  show Functor.prod'
      (((prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k ⋙ headIndex 0 k ⋙ DeltaN.lift.{0} 0).op ⋙
        DeltaN.cut.{0} 0) ⋙ FinPtd.toGamma.{0})
      (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k ⋙ tailIndex 0 k).op =
    Functor.prod' ((Functor.const (C := SegalGamma) _).obj (1 : ℕ)) (𝟭 _).op
  rw [htail]
  congr 1
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun a b f => heq_of_eq ?_
  let g := (prependIndexFunctor (fun _ : Fin 0 => ⦋1⦌) k ⋙ headIndex 0 k ⋙
    DeltaN.lift.{0} 0).map f.unop
  have h : ∀ i, (DeltaN.cut.{0} 0).map g.op i = some i := fun i => by
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv _).surjective i
    exact (DeltaN.cut_map_eq_some_iff g c fun j => j.elim0).2 fun j => j.elim0
  exact (congrArg FinPtd.toGamma.{0}.map (funext h)).trans (FinPtd.toGamma.{0}.map_id _)

variable {k}

/-- At the levels `(1, …, 1, •)` the underlying structure is the value at `⟨1⟩`. -/
theorem prependIndex_comp_underlyingEm (C : SegalGamma ⥤ NUpleSimplicialSpace.{u} k) :
    ∀ m, (prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).op ⋙ underlyingEm m C = C.obj (1 : ℕ)
  | 0 => by
    refine (congrArg (· ⋙ Functor.uncurry.obj C) (prependIndex_comp_deloopIndex_zero k)).trans ?_
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun a b f =>
      heq_of_eq (symmMonoidalFun.uncurry_map_sectR C f)
  | m + 1 => by
    rw [prependIndexFunctor_one_succ]
    exact (congrArg ((prependIndexFunctor (fun _ : Fin m => ⦋1⦌) k).op ⋙ ·)
      (insertIndex_comp_underlyingEm m C)).trans (prependIndex_comp_underlyingEm C m)

end HigherCat
