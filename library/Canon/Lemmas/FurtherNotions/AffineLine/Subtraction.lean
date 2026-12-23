import Canon.DerivedGeometry.HomotopyAlgebra
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ClassesDetect
import Canon.Lemmas.SSet.Subtraction

/-!
# The elements of an animated algebra have a subtraction

The homotopy classes of maps into the space of elements of an animated algebra form an algebra,
naturally in the source.  The difference of the two projections and their sum make the space a
simplicial set with a subtraction up to homotopy.

## Main results

* `FurtherNotions.hasSubtraction_lineValue`: the subtraction.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat DerivedGeometry HigherCat

noncomputable section

namespace FurtherNotions

/-- Restriction of classes of maps along a map, naturally in the target. -/
def restrictClasses {K L : SSet.{u}} (f : K ⟶ L) :
    homotopyClassesFunctor L ⟶ homotopyClassesFunctor K :=
  Functor.whiskerLeft _ (Functor.whiskerRight ((eHomFunctor SSet SSet).map f.op) π₀Functor)

variable {k : Type u} [CommRing k] {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)
  (i : Fin (m.unop.len + 1))

/-- The space at one variable of a vertex of a simplex of animated algebras. -/
abbrev lineValue : SSet.{u} := (kanObj (simplexValues σ) (i, op ⟨1⟩)).obj

/-- The algebra of classes of maps to the space at one variable. -/
abbrev classesAlgebra (K : SSet.{u}) : CommAlgCat.{u} k :=
  ((invariantAlgebra (isProductInvariant_homotopyClassesFunctor K)).app m σ).obj i

/-- The class of a map, as an element of the algebra. -/
def classElement {K : SSet.{u}} (g : K ⟶ lineValue σ i) : classesAlgebra σ i K := classOf K g

/-- Restriction of classes along a map is a map of algebras. -/
def restrictAlgebra {K L : SSet.{u}} (f : K ⟶ L) :
    classesAlgebra σ i L →ₐ[k] classesAlgebra σ i K :=
  ((invariantAlgebraHom _ _ (restrictClasses f) σ).app i).hom

/-- The restriction of the class of a map. -/
theorem restrictAlgebra_classElement {K L : SSet.{u}} (f : K ⟶ L) (g : L ⟶ lineValue σ i) :
    restrictAlgebra σ i f (classElement σ i g) = classElement σ i (f ≫ g) :=
  congrArg π₀.mk (eHomWhiskerRight_app_homEquiv' f g)

/-- Maps with one class are homotopic. -/
theorem mk_eq_of_classElement_eq {K : SSet.{u}} {g g' : K ⟶ lineValue σ i}
    (h : classElement σ i g = classElement σ i g') : HomotopyClass.mk g = HomotopyClass.mk g' :=
  have : KanComplex (lineValue σ i) := (kanObj (simplexValues σ) (i, op ⟨1⟩)).property
  HomotopyClass.mk_eq_of_homotopy (nonempty_homotopy_of_classOf_eq (X := lineValue σ i) h).some

/-- **The elements of an animated algebra have a subtraction.** -/
theorem hasSubtraction_lineValue : HasSubtraction (lineValue σ i) := by
  let Y := lineValue σ i
  have surj : ∀ {K : SSet.{u}} (c : classesAlgebra σ i K), ∃ g, classElement σ i g = c :=
    fun {K} c => classOf_surjective K c
  obtain ⟨s, hs⟩ := surj (classElement σ i (snd Y Y) - classElement σ i (fst Y Y))
  obtain ⟨a, ha⟩ := surj (classElement σ i (fst Y Y) + classElement σ i (snd Y Y))
  obtain ⟨c, hc⟩ := surj (0 : classesAlgebra σ i Δ[0])
  refine ⟨yonedaEquiv c, s, a, mk_eq_of_classElement_eq σ i ?_, mk_eq_of_classElement_eq σ i ?_⟩
  · have e : (const (yonedaEquiv c) : Y ⟶ Y) = stdSimplex.isTerminalObj₀.from Y ≫ c :=
      (comp_const _ _).symm.trans (congrArg (_ ≫ ·) ((yonedaEquiv_symm_zero _).symm.trans
        (yonedaEquiv.symm_apply_apply c)))
    rw [e, ← restrictAlgebra_classElement, ← restrictAlgebra_classElement, hs, hc, map_sub,
      map_zero, restrictAlgebra_classElement, restrictAlgebra_classElement, lift_fst, lift_snd,
      sub_self]
  · rw [← restrictAlgebra_classElement, ha, map_add, restrictAlgebra_classElement,
      restrictAlgebra_classElement, lift_fst, lift_snd, hs, add_sub_cancel]

end FurtherNotions
