import Canon.InfinityCat.Rigid
import Canon.Lemmas.InfinityCat.Operators.ExteriorFactor
import Canon.Lemmas.InfinityCat.Operators.Functor
import Canon.Lemmas.InfinityCat.Operators.ProjectionColimit

/-!
# Linearity of the right adjoint of multiplication

If `A` is compactly generated and its compact objects are dualisable, a right adjoint of the
multiplication `A ⊗ A ⟶ A` that preserves small colimits is linear for the actions of `A` from
both sides.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry*, Chapter 1, Lemma 9.3.6.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_invertible_projectionMap_multiplication`: the
  projection maps at the two images of an object are equivalences.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open scoped Cardinal

namespace InfinityCat

namespace SymmetricMonoidalInfinityCategory

variable {A B : SymmetricMonoidalInfinityCategory.{u}}

/-- The projection maps of a cocontinuous right adjoint of multiplication at the images of all
objects are equivalences, if compact objects generate and are dualisable. -/
theorem exists_invertible_projectionMap_multiplication (hA : A.IsPresentablySymmetricMonoidal.{w})
    (hgen : IsCompactlyGenerated.{w} (underlying A.proj : SSet.{u}))
    (hdual : ∀ x : (underlying A.proj : SSet.{u}) _⦋0⦌,
      SSet.IsCardinalCompact.{w} ℵ₀ x → IsDualisable A.proj x)
    {i : Fin 2 → (A.total ⟶ B.total)} (hB : A.IsSelfTensorSquare.{w} B i)
    (h : ∀ k, i k ≫ B.proj = A.proj) {m : B.total ⟶ A.total}
    (hm : IsSymmetricMonoidalFunctor B A m) {R : underlyingQCat A ⟶ underlyingQCat B}
    (adj : Adjunction (underlyingFunctor hm) R) (hR : SSet.PreservesSmallColimits.{w} R.hom)
    (k : Fin 2) (a b : (underlying A.proj : SSet.{u}) _⦋0⦌) :
    ∃ (P : (underlyingQCat B).obj _⦋0⦌) (Q : (underlyingQCat A).obj _⦋0⦌)
      (d : Edge P (R.hom.app _ Q)),
      IsProjectionMap hm adj b ((underlyingMap (i k) (h k)).app _ a) d ∧ IsInvertibleEdge d := by
  obtain ⟨hBP, hi, T, hT, hP⟩ := hB
  obtain ⟨_, hAp⟩ := hA.1
  obtain ⟨_, hBp⟩ := hBP.1.1
  obtain ⟨P, Q, d, hd⟩ := Operators.exists_isProjectionMap hm adj b
    ((underlyingMap (i k) (h k)).app _ a)
  exact ⟨P, Q, d, hd, Operators.isInvertibleEdge_projectionMap_of_compactlyGenerated hm adj
    hBP.1 hA hR hgen _
    (Operators.preservesSmallColimits_underlyingMap_of_exterior hBp.1 hi hT hP.2.2.1 k)
    (fun s hs => Operators.isDualisable_map (hi k) (hdual s hs)) b a hd⟩

end SymmetricMonoidalInfinityCategory

end InfinityCat
