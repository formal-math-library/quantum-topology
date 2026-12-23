import Canon.HigherCat.ArrowSpace
import Canon.HigherCat.Extension
import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.ConstantSegal

/-!
# A fold Segal space with one more, constant, direction

An n-fold Segal space with Kan levels stays fold Segal when a constant last direction is added:
in the new direction the slices are constant, in the old ones nothing changes.

## Main results

* `HigherCat.NUpleSimplicialSpace.isNFoldSegal_extension`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.NUpleSimplicialSpace

variable {n : ℕ}

/-- Adding a constant last direction to an n-fold Segal space with Kan levels gives an
(n+1)-fold Segal space. -/
theorem isNFoldSegal_extension {X : NUpleSimplicialSpace.{u} n}
    (hK : ∀ k : Fin n → SimplexCategory, SSet.KanComplex (X.obj (op k))) (h : IsNFoldSegal X) :
    IsNFoldSegal X.extension := by
  refine ⟨fun i k => ?_, fun i k l => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · have e : sliceFunctor (Fin.last n) k ⋙ initFunctor n =
          (Functor.const SimplexCategory).obj (Fin.init k) :=
        Functor.pi_ext _ _ fun j =>
          (if_neg (Fin.castSucc_lt_last j).ne :
            (if j.castSucc = Fin.last n then 𝟭 SimplexCategory
              else (Functor.const SimplexCategory).obj (k j.castSucc)) = _)
      have := hK (Fin.init k)
      show IsSegalSpace ((sliceFunctor (Fin.last n) k ⋙ initFunctor n).op ⋙ X)
      rw [e]
      have hc : ((Functor.const SimplexCategory).obj (Fin.init k)).op ⋙ X =
          (Functor.const SimplexCategoryᵒᵖ).obj (X.obj (op (Fin.init k))) :=
        CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp
      rw [hc]
      exact isSegalSpace_const _
    · have e : sliceFunctor i.castSucc k ⋙ initFunctor n = sliceFunctor i (Fin.init k) :=
        congrArg Functor.pi' (funext fun j => by
          show (if j.castSucc = i.castSucc then 𝟭 SimplexCategory
              else (Functor.const SimplexCategory).obj (k j.castSucc)) = _
          simp [Fin.castSucc_inj]
          rfl)
      show IsSegalSpace ((sliceFunctor i.castSucc k ⋙ initFunctor n).op ⋙ X)
      rw [e]
      exact h.1 i _
  · show IsWeakEquivalence
      (((freezeFunctor i k ⋙ initFunctor n).op ⋙ X).map (toZero l).op)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · have e : freezeFunctor (Fin.last n) k ⋙ initFunctor n =
          (Functor.const _).obj (Fin.init k) :=
        Functor.pi_ext _ _ fun j =>
          (if_pos (Fin.castSucc_lt_last j) :
            (if j.castSucc < Fin.last n then
              (Functor.const (Fin (n + 1) → SimplexCategory)).obj (k j.castSucc) else _) = _)
      rw [e]
      exact isWeakEquivalence_of_eq_id _ rfl (X.map_id _)
    · have e : freezeFunctor i.castSucc k ⋙ initFunctor n =
          initFunctor n ⋙ freezeFunctor i (Fin.init k) :=
        Functor.pi_ext _ _ (fun j => by
          show (if j.castSucc < i.castSucc then (Functor.const _).obj (k j.castSucc)
              else if j.castSucc = i.castSucc then (Functor.const _).obj ⦋0⦌
              else Pi.eval (fun _ : Fin (n + 1) => SimplexCategory) j.castSucc) =
            initFunctor n ⋙ (if j < i then (Functor.const _).obj (k j.castSucc)
              else if j = i then (Functor.const _).obj ⦋0⦌
              else Pi.eval (fun _ : Fin n => SimplexCategory) j)
          simp only [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
          split_ifs <;> rfl)
      rw [e]
      have := h.2 i (Fin.init k) ((initFunctor n).obj l)
      rwa [hom_zeroIndex_ext (toZero ((initFunctor n).obj l)) ((initFunctor n).map (toZero l))]
        at this

end HigherCat.NUpleSimplicialSpace
