import Canon.Lemmas.HigherCat.KanReplacementFunctor
import Canon.Lemmas.Links2.GrouplikeGamma.Invertible
import Canon.Published2.GrouplikeGamma

/-!
# Grouplike functors and replacement by Kan complexes

A levelwise weak homotopy equivalence between functors with Kan levels preserves and reflects
grouplike functors. So a functor is very special exactly when any one replacement of its levels by
Kan complexes is grouplike.

## Main results

* `Published2.GrouplikeGamma.isGrouplike_iff_of_levelwise`
* `Published2.GrouplikeGamma.isVerySpecial_iff_of_levelwise`
-/

universe u

open CategoryTheory HigherCat

namespace Published2.GrouplikeGamma

variable {n : ℕ} {A B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- A levelwise weak homotopy equivalence between functors with Kan levels preserves and reflects
grouplike functors. -/
theorem isGrouplike_iff_of_levelwise (f : A ⟶ B)
    (kA : ∀ m k, SSet.KanComplex ((A.obj m).obj k)) (kB : ∀ m k, SSet.KanComplex ((B.obj m).obj k))
    (h : ∀ m k, IsWeakEquivalence ((f.app m).app k)) : IsGrouplike A ↔ IsGrouplike B :=
  ⟨fun hA => ⟨(SegalGamma.isSymmetricMonoidalUple_iff_of_levelwise f kA kB h).1 hA.1, kB,
      (SegalGamma.forall_isInvertibleObj_iff_of_levelwise f kA kB h).1 hA.3⟩,
    fun hB => ⟨(SegalGamma.isSymmetricMonoidalUple_iff_of_levelwise f kA kB h).2 hB.1, kA,
      (SegalGamma.forall_isInvertibleObj_iff_of_levelwise f kA kB h).2 hB.3⟩⟩

/-- Every replacement of the levels by Kan complexes decides whether a functor is very special. -/
theorem isVerySpecial_iff_of_levelwise (f : A ⟶ B)
    (kB : ∀ m k, SSet.KanComplex ((B.obj m).obj k))
    (h : ∀ m k, IsWeakEquivalence ((f.app m).app k)) : IsVerySpecial A ↔ IsGrouplike B := by
  refine ⟨fun ⟨C, g, hg, hC⟩ => ?_, fun hB => ⟨B, f, h, hB⟩⟩
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  let T : (HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n) ⥤
      HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
    (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringRight _ _ _).obj R)
  have unit (D : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
      (kD : ∀ m k, SSet.KanComplex ((D.obj m).obj k)) : IsGrouplike D ↔ IsGrouplike (T.obj D) :=
    isGrouplike_iff_of_levelwise
      { app := fun m => { app := fun k => η.app _, naturality := fun _ _ _ => η.naturality _ }
        naturality := fun _ _ _ => NatTrans.ext (funext fun _ => η.naturality _) }
      kD (fun _ _ => hR _) fun _ _ => hη _
  have map {D : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (t : A ⟶ D)
      (ht : ∀ m k, IsWeakEquivalence ((t.app m).app k)) :
      IsGrouplike (T.obj A) ↔ IsGrouplike (T.obj D) :=
    isGrouplike_iff_of_levelwise (T.map t) (fun _ _ => hR _) (fun _ _ => hR _) fun m k =>
      .of_comp_left (hη _) (η.naturality ((t.app m).app k) ▸ (ht m k).comp (hη _))
  exact (unit B kB).2 ((map f h).1 ((map g hg).2 ((unit C hC.2).1 hC)))

end Published2.GrouplikeGamma
