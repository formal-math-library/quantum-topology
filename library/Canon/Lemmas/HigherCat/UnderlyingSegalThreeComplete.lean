import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit

/-!
# Completeness of the underlying 3-fold Segal space

The underlying 3-fold Segal space of a 3-uple simplicial space all of whose slices are complete
Segal spaces, and whose levels have only constant paths, is a complete 3-fold Segal space.

## Main results

* `HigherCat.isCompleteNFoldSegal_underlyingSegal_three`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

open NUpleSimplicialSpace

/-- The underlying fold Segal space joins the underlying fold Segal spaces, with one direction
less, of the levels of the step in the first direction. -/
theorem underlyingSegal_add_two_obj (n : ℕ) (X : NUpleSimplicialSpace.{u} (n + 2)) :
    (underlyingSegal (n + 2)).obj X = (joinFirst (n + 1)).obj
      ((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X) ⋙ underlyingSegal (n + 1)) :=
  underlyingSegal_obj_succ_succ n X

/-- The natural map from the underlying 2-fold Segal space is an isomorphism at the lowest
level when that level has only constant paths. -/
theorem isIso_underlyingSegalCounit_two_app_zeroIndex (X : NUpleSimplicialSpace.{u} (1 + 1))
    (h₀ : HasConstantPaths (X.obj (op (zeroIndex (1 + 1))))) :
    IsIso (((underlyingSegalCounit (1 + 1)).app X).app (op (zeroIndex (1 + 1)))) := by
  have h₁ := isIso_restrictObjectsι_app_app_app_zeroIndex ((splitFirst 1).obj X)
    (show HasConstantPaths (X.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1)))) by
      rw [show (consFunctor 1).obj (⦋0⦌, zeroIndex 1) = zeroIndex 2 from
        funext (Fin.cases rfl fun _ => rfl)]
      exact h₀) (op ⦋0⦌)
  refine underlyingSegalCounit_induction 0
    (P := fun _ η => IsIso ((η.app X).app (op (zeroIndex (1 + 1))))) ?_
  rw [stepCounit_app_app]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _
    (@IsIso.comp_isIso _ _ _ _ _ _ _ (inferInstanceAs (IsIso (𝟙 _))) h₁)
    (Functor.map_isIso X (relabelFirst 1 (zeroIndex 2)).op)

/-- If the natural maps of the levels of the step in the first direction are isomorphisms at
the lowest level and those levels have complete underlying fold Segal spaces, then the underlying
fold Segal space of a uple Segal space that is complete in the first direction is complete. -/
theorem isCompleteNFoldSegal_underlyingSegal_of_step (n : ℕ)
    (X : NUpleSimplicialSpace.{u} (n + 2)) (hX : IsNUpleSegal X)
    (hS₀ : HasConstantPaths
      ((((splitFirst (n + 1)).obj X).obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))))
    (hc : SatisfiesCSS X 0)
    (hi : ∀ a, IsIso (((underlyingSegalCounit (n + 1)).app
      (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj a)).app
        (op (zeroIndex (n + 1)))))
    (hR : ∀ a, IsCompleteNFoldSegal ((underlyingSegal (n + 1)).obj
      (((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X)).obj a))) :
    IsCompleteNFoldSegal ((underlyingSegal (n + 2)).obj X) := by
  have hK : ∀ k, SSet.KanComplex (X.obj k) := fun k => hX.kanComplex_obj 0 k.unop
  have hF := isNFoldSegal_underlyingSegal (n + 2) X hK hX
  refine ⟨hF, fun k => hF.1.kanComplex_obj 0 k, fun i => ?_⟩
  rw [underlyingSegal_add_two_obj]
  induction i using Fin.cases with
  | zero =>
    intro K
    refine isCompleteSegalSpace_slice_zero_joinFirst _ (zeroAfter 0 K) ?_
    have e : (fun j : Fin (n + 1) => zeroAfter 0 K j.succ) = zeroIndex (n + 1) :=
      funext fun j => if_pos (Fin.succ_pos j)
    have hX₀ := hc K
    rw [NUpleSimplicialSpace.slice, sliceFunctor_zero_eq] at hX₀
    rw [e] at hX₀ ⊢
    let f := Functor.whiskerRight (Functor.whiskerLeft
      ((restrictObjects (n + 1)).obj ((splitFirst (n + 1)).obj X))
      (underlyingSegalCounit (n + 1))) ((evaluation _ _).obj (op (zeroIndex (n + 1))))
    have hf : ∀ a, IsIso (f.app a) := hi
    have := NatIso.isIso_of_isIso_app f
    exact (isCompleteSegalSpace_restrictObjects_comp_evaluation_zeroIndex _ hS₀ hX₀).of_iso
      (asIso f).symm
  | succ i =>
    intro K
    refine isCompleteSegalSpace_slice_succ_joinFirst _ i (zeroAfter i.succ K) ?_
    have e : (fun j : Fin (n + 1) => zeroAfter i.succ K j.succ) =
        zeroAfter i fun j => K j.succ :=
      funext fun j => if_congr Fin.succ_lt_succ_iff rfl rfl
    rw [e]
    exact (hR _).2.2 i _

/-- If, in one direction less, the underlying fold Segal space of a uple simplicial space whose
slices are complete Segal spaces and whose lowest level has only constant paths is complete and
maps to it isomorphically at the lowest level, then it is complete when all levels have only
constant paths. -/
theorem isCompleteNFoldSegal_underlyingSegal_of_slices (n : ℕ)
    (hn : ∀ Y : NUpleSimplicialSpace.{u} (n + 1),
      HasConstantPaths (Y.obj (op (zeroIndex (n + 1)))) →
      (∀ i K, IsCompleteSegalSpace (Y.slice i K)) →
        IsIso (((underlyingSegalCounit (n + 1)).app Y).app (op (zeroIndex (n + 1)))) ∧
          IsCompleteNFoldSegal ((underlyingSegal (n + 1)).obj Y))
    (X : NUpleSimplicialSpace.{u} (n + 2)) (h₀ : ∀ K, HasConstantPaths (X.obj K))
    (hc : ∀ i K, IsCompleteSegalSpace (X.slice i K)) :
    IsCompleteNFoldSegal ((underlyingSegal (n + 2)).obj X) := by
  have hX : IsNUpleSegal X := fun i K => (hc i K).1
  have hK : ∀ k, SSet.KanComplex (X.obj k) := fun k => hX.kanComplex_obj 0 k.unop
  let S := (splitFirst (n + 1)).obj X
  let R := (restrictObjects (n + 1)).obj S
  have hS : ∀ (a : SimplexCategory) (i : Fin (n + 1)) (κ : Fin (n + 1) → SimplexCategory),
      IsCompleteSegalSpace ((S.obj (op a)).slice i κ) := fun a i κ => by
    have h : IsCompleteSegalSpace (X.slice i.succ ((consAt (n + 1) a).obj κ)) := hc _ _
    rw [← NUpleSimplicialSpace.slice_curry_obj] at h
    exact h
  have hR : ∀ (a : SimplexCategoryᵒᵖ) (i : Fin (n + 1)) (κ : Fin (n + 1) → SimplexCategory),
      IsCompleteSegalSpace ((R.obj a).slice i κ) := fun a i κ =>
    isCompleteSegalSpace_slice_restrictObjects_obj S a i κ (hK _) (hS a.unop i κ) (hS ⦋0⦌ i κ)
  have hS₀ : HasConstantPaths ((S.obj (op ⦋0⦌)).obj (op (zeroIndex (n + 1)))) :=
    h₀ (op ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1))))
  have hR₀ : ∀ a, HasConstantPaths ((R.obj a).obj (op (zeroIndex (n + 1)))) := fun a => by
    have := isIso_restrictObjectsι_app_app_app_zeroIndex S hS₀ a
    exact HasConstantPaths.of_mono
      ((((restrictObjectsι (n + 1)).app S).app a).app (op (zeroIndex (n + 1))))
      (h₀ (op ((consFunctor (n + 1)).obj (a.unop, zeroIndex (n + 1)))))
  exact isCompleteNFoldSegal_underlyingSegal_of_step n X hX hS₀ (fun K => hc 0 _)
    (fun a => (hn (R.obj a) (hR₀ a) (hR a)).1) fun a => (hn (R.obj a) (hR₀ a) (hR a)).2

/-- The underlying 3-fold Segal space of a 3-uple simplicial space whose slices are all
complete Segal spaces and whose levels have only constant paths is a complete 3-fold Segal
space. -/
theorem isCompleteNFoldSegal_underlyingSegal_three (X : NUpleSimplicialSpace.{u} (1 + 2))
    (h₀ : ∀ K, HasConstantPaths (X.obj K))
    (hc : ∀ i K, IsCompleteSegalSpace (X.slice i K)) :
    IsCompleteNFoldSegal ((underlyingSegal (1 + 2)).obj X) :=
  isCompleteNFoldSegal_underlyingSegal_of_slices 1
    (fun Y hY hYc => ⟨isIso_underlyingSegalCounit_two_app_zeroIndex Y hY,
      isCompleteNFoldSegal_underlyingSegal_two Y (fun i K => (hYc i K).1) hY fun i _ =>
        hYc i _⟩) X h₀ hc

end HigherCat
