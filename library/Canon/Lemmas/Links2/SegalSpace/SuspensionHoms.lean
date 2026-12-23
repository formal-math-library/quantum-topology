import Canon.HigherCat.ZeroTruncated
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.SuspensionSegal
import Canon.Lemmas.HigherCat.ToComponents

/-!
# The mapping spaces of a suspension

The suspension of a simplicial set `Z` is the simplicial space with two objects whose arrows from
the first to the second form `Z`. All its other mapping spaces are a point or empty.
-/

universe u

open CategoryTheory Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Published2.SegalSpace

/-- The mapping spaces of a suspension are homotopically discrete, except for that from the first
object to the second. -/
theorem isHomotopicallyDiscrete_homSpace_suspension_or (Z : NUpleSimplicialSpace.{u} 0)
    (x y : (suspension.obj Z).Obj) :
    IsHomotopicallyDiscrete (((suspension.obj Z).homSpace x y).obj (op (zeroIndex 0))) ∨
      x = suspensionPt Z 0 ∧ y = suspensionPt Z 1 := by
  have self (i : Fin 2) : IsHomotopicallyDiscrete (((suspension.obj Z).homSpace
      (suspensionPt Z i) (suspensionPt Z i)).obj (op (zeroIndex 0))) := by
    have := isIso_idHomMap_suspension Z i
    exact (isWeakEquivalence_toComponents_iff_of_iso
      ((asIso (idHomMap (suspension.obj Z) (suspensionPt Z i))).app (op (zeroIndex 0)))).1
        isWeakEquivalence_toComponents_point
  obtain ⟨i, rfl⟩ := exists_eq_suspensionPt Z x
  obtain ⟨k, rfl⟩ := exists_eq_suspensionPt Z y
  fin_cases i <;> fin_cases k
  · exact .inl (self 0)
  · exact .inr ⟨rfl, rfl⟩
  · exact .inl (@isWeakEquivalence_toComponents_of_isEmpty _
      (isEmpty_homSpace_suspension_one_zero Z (op (zeroIndex 0))))
  · exact .inl (self 1)

end Published2.SegalSpace
