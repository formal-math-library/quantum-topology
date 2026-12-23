import Canon.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.HomotopyClass

/-!
# Basic properties of weak homotopy equivalences of simplicial sets

Lemmas about `HigherCat.IsWeakEquivalence`: isomorphisms, composition, the two-out-of-three
property, retracts, invariance under homotopy, the fact that a homotopy equivalence (with
homotopies taken in the generated equivalence relation) is a weak homotopy equivalence, and
the converse between Kan complexes.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory

namespace HigherCat

variable {X Y Z : SSet.{u}}

/-- The identity is a weak homotopy equivalence. -/
theorem isWeakEquivalence_id (X : SSet.{u}) : IsWeakEquivalence (𝟙 X) := by
  intro W _
  rw [HomotopyClass.precomp_id]
  exact Function.bijective_id

/-- Weak homotopy equivalences are closed under composition. -/
theorem IsWeakEquivalence.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsWeakEquivalence f)
    (hg : IsWeakEquivalence g) : IsWeakEquivalence (f ≫ g) := by
  intro W _
  rw [HomotopyClass.precomp_comp]
  exact (hf W).comp (hg W)

/-- Two-out-of-three: if `f` and `f ≫ g` are weak homotopy equivalences, so is `g`. -/
theorem IsWeakEquivalence.of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsWeakEquivalence f)
    (hfg : IsWeakEquivalence (f ≫ g)) : IsWeakEquivalence g := by
  intro W _
  have h := hfg W
  rw [HomotopyClass.precomp_comp] at h
  exact (Function.Bijective.of_comp_iff' (hf W) _).1 h

/-- Two-out-of-three: if `g` and `f ≫ g` are weak homotopy equivalences, so is `f`. -/
theorem IsWeakEquivalence.of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsWeakEquivalence g)
    (hfg : IsWeakEquivalence (f ≫ g)) : IsWeakEquivalence f := by
  intro W _
  have h := hfg W
  rw [HomotopyClass.precomp_comp] at h
  exact (Function.Bijective.of_comp_iff _ (hg W)).1 h

/-- A map with a two-sided inverse up to homotopy (in the generated equivalence relation) is a
weak homotopy equivalence. -/
theorem isWeakEquivalence_of_homotopyInverse (f : X ⟶ Y) (g : Y ⟶ X)
    (hfg : HomotopyClass.mk (f ≫ g) = HomotopyClass.mk (𝟙 X))
    (hgf : HomotopyClass.mk (g ≫ f) = HomotopyClass.mk (𝟙 Y)) : IsWeakEquivalence f :=
  fun W _ => HomotopyClass.precomp_bijective_of_homotopyInverse f g hfg hgf W

/-- An isomorphism of simplicial sets is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isIso (f : X ⟶ Y) [IsIso f] : IsWeakEquivalence f :=
  isWeakEquivalence_of_homotopyInverse f (inv f) (by simp) (by simp)

/-- Weak homotopy equivalences are invariant under homotopy: a map with the same homotopy class
as a weak homotopy equivalence is one. -/
theorem IsWeakEquivalence.of_homotopyClass_eq {f f' : X ⟶ Y} (hf : IsWeakEquivalence f)
    (h : HomotopyClass.mk f = HomotopyClass.mk f') : IsWeakEquivalence f' := by
  intro W _
  rw [← HomotopyClass.precomp_eq_of_mk_eq h W]
  exact hf W

/-- A retract of a weak homotopy equivalence is a weak homotopy equivalence. -/
theorem IsWeakEquivalence.of_retractArrow {X' Y' : SSet.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (h : RetractArrow f f') (hf' : IsWeakEquivalence f') : IsWeakEquivalence f :=
  fun W _ => HomotopyClass.precomp_bijective_of_retractArrow h W (hf' W)

/-- A weak homotopy equivalence between Kan complexes has a two-sided inverse up to homotopy
(in the generated equivalence relation). -/
theorem IsWeakEquivalence.exists_homotopyInverse [SSet.KanComplex X] [SSet.KanComplex Y]
    {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    ∃ g : Y ⟶ X, HomotopyClass.mk (f ≫ g) = HomotopyClass.mk (𝟙 X) ∧
      HomotopyClass.mk (g ≫ f) = HomotopyClass.mk (𝟙 Y) :=
  HomotopyClass.exists_homotopyInverse f (hf X).2 (hf Y).1

end HigherCat
