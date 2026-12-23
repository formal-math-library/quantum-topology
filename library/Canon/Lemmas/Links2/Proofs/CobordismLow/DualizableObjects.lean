/-
Dualizable objects of symmetric monoidal two-fold Segal spaces.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualizablePart

/-!
# Objects with dualizable images in the truncation

For a symmetric monoidal complete two-fold Segal space `D`, the proofs call an object over `⟨m⟩`
dualizable when all its images over `⟨1⟩`, taken to the truncation of `D`, have duals.  Over `⟨1⟩`
these are the objects that are dualizable in the truncation, and over `⟨m⟩` those whose `m`
components are.

## Main results

* `Published2.Links.CobordismLow.mem_dualizableObjects_iff`: objects over `⟨m⟩`.
* `Published2.Links.CobordismLow.mem_dualizableObjects_one_iff`: objects over `⟨1⟩`.
-/

open CategoryTheory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismLow (IsDualizable)
open CobordismLow.DimensionTwo.DualPart (dualizableObjects truncObj)
open CobordismLow.Slices (isSymmetricMonoidalComplete_truncation)

namespace Published2.Links.CobordismLow

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hD : IsSymmetricMonoidalComplete D)

/-- **Dualizable objects over `⟨m⟩`**, for every symmetric monoidal complete two-fold Segal space
`D`: the objects in `CobordismLow.DimensionTwo.DualPart.dualizableObjects` are those whose `m`
components are dualizable in the truncation of `D`. -/
theorem mem_dualizableObjects_iff {m : ℕ} (t : (D.obj m).Obj) :
    t ∈ dualizableObjects hD m ↔ ∀ i : Fin m,
      IsDualizable (isSymmetricMonoidalComplete_truncation hD).1
        (objMap ((D ⋙ truncation 1 1).map (SegalGamma.segalMorphism m i)) (truncObj t)) :=
  ⟨fun h _ => h _, _root_.CobordismLow.DualLink.isDualizable_objMap_of_segalMorphism _⟩

/-- **Dualizable objects over `⟨1⟩`**, for every symmetric monoidal complete two-fold Segal space
`D`: the objects in `CobordismLow.DimensionTwo.DualPart.dualizableObjects` are those that are
dualizable in the truncation of `D`. -/
theorem mem_dualizableObjects_one_iff (t : (D.obj (1 : ℕ)).Obj) :
    t ∈ dualizableObjects hD (1 : ℕ) ↔
      IsDualizable (isSymmetricMonoidalComplete_truncation hD).1 (truncObj t) := by
  refine (mem_dualizableObjects_iff hD t).trans ?_
  rw [Fin.forall_fin_one, show SegalGamma.segalMorphism 1 0 = 𝟙 _ from
    SegalGamma.hom_ext (by decide), (D ⋙ truncation 1 1).map_id]
  rfl

end Published2.Links.CobordismLow
