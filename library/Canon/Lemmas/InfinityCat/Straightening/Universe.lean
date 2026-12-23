import Canon.Lemmas.InfinityCat.LeftStraighten.FamilyCategory
import Canon.Lemmas.InfinityCat.Straightening.Basic

/-!
# The universe of coCartesian families

Being coCartesian is stable under restriction and is seen on simplices, so the coCartesian
families over simplices form a universe and the families over `S ⊗ Δ[n]` that it classifies are
exactly the coCartesian ones.

## Main definitions and results

* `InfinityCat.Straightening.coCartesianUniverse`
* `InfinityCat.Straightening.onSimplices_isCoCartesianFamily_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.Straightening

open LeftStraighten

variable {B : SSet.{u}}

/-- A family all whose restrictions to simplices are coCartesian is coCartesian. -/
theorem isCoCartesianFamily_of_forall_simplex (e : Family B)
    (he : ∀ {d : SimplexCategoryᵒᵖ} (x : B.obj d),
      IsCoCartesianFamily (e.pull (SSet.yonedaEquiv.symm x))) :
    IsCoCartesianFamily e :=
  isCoCartesianFibration_of_forall_pullback e.proj fun n x ↦ by
    rw [← (isPullback_pullMap e x).isoPullback_inv_snd]
    have h := he (SSet.yonedaEquiv x)
    rw [Equiv.symm_apply_apply] at h
    exact IsCoCartesianFibration.of_isPullback
      (IsPullback.of_horiz_isIso (fst := (isPullback_pullMap e x).isoPullback.inv) (g := 𝟙 _)
        ⟨(Category.comp_id _).symm⟩) h

/-- Being coCartesian is stable under restriction along maps of simplices. -/
theorem IsCoCartesianFamily.property {m n : SimplexCategory} (f : m ⟶ n)
    (e : Family (SSet.stdSimplex.{u}.obj n)) (he : IsCoCartesianFamily e) :
    IsCoCartesianFamily (e.pull (SSet.stdSimplex.map f)) :=
  he.pull _

/-- The universe of coCartesian families. -/
def coCartesianUniverse : SSet.{u + 1} :=
  Family.universeOf (fun _ e ↦ IsCoCartesianFamily e) IsCoCartesianFamily.property

/-- Having coCartesian restrictions to all simplices is being coCartesian. -/
theorem onSimplices_isCoCartesianFamily_iff (e : Family B) :
    Family.OnSimplices (fun _ e ↦ IsCoCartesianFamily e) e ↔ IsCoCartesianFamily e :=
  ⟨fun h ↦ isCoCartesianFamily_of_forall_simplex e h, fun h _ _ ↦ h.pull _⟩

end InfinityCat.Straightening
