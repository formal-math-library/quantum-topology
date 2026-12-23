import Canon.GroupTheory.Coxeter.LongestElement
import Canon.Lemmas.GarsideBaxter.AffineKPiOne.Pieces

/-!
# Parabolic Coxeter elements and spherical types

The parabolic Coxeter element of a set `T` of generators is the product of a word: the letters of
the given word that lie in `T`. The spherical types are the finitary sets of generators.
-/

open GarsideBaxter

namespace Published3.Links.Parabolic

variable {B : Type*} (M : CoxeterMatrix B)

/-- The parabolic Coxeter element is the product of the letters in `T`. -/
theorem parabolicCoxeter_eq_wordProd (l : List B) (T : Set B) [DecidablePred (· ∈ T)] :
    parabolicCoxeter M l T = M.toCoxeterSystem.wordProd (l.filter (· ∈ T)) :=
  congrArg _ (List.filter_congr fun _ _ => decide_eq_decide.2 Iff.rfl)

/-- The product of all letters is a parabolic Coxeter element. -/
theorem parabolicCoxeter_univ (l : List B) :
    parabolicCoxeter M l Set.univ = M.toCoxeterSystem.wordProd l := by
  classical
  rw [parabolicCoxeter_eq_wordProd, List.filter_eq_self.2]
  exact fun b _ => decide_eq_true (Set.mem_univ b)

/-- **The spherical types are the finitary sets.** -/
theorem mem_sphericalTypes_iff (T : Set B) :
    T ∈ sphericalTypes M ↔ M.toCoxeterSystem.IsFinitary T :=
  Iff.rfl

end Published3.Links.Parabolic
