/-
Vertical composites and vacuum sectors of finite sets.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.FiniteSets
import Canon.Lemmas.FurtherNotions.ConformalNets.OperationChoices

/-!
# Vertical composites of finite sets

Finite sets over finite sets give sectors. The vertical composite of two of them is the fibre
product over the set in the middle, and the vacuum sector of a set is the set itself.

## Main definitions

* `FurtherNotions.ConformalNets.middleFibre`: the fibre product.

## Main results

* `FurtherNotions.ConformalNets.nonempty_vertical_iso`: vertical composites.
* `FurtherNotions.ConformalNets.nonempty_vacuum_iso`: vacuum sectors.
-/

open CategoryTheory ConformalNet FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

variable {X Y S S' S'' : Type} [DecidableEq X] [Finite X] [DecidableEq Y] [Finite Y]
  [DecidableEq S] [Finite S] [DecidableEq S'] [Finite S'] [DecidableEq S''] [Finite S'']
  {W W' : Type} [Finite W] [Finite W'] {w : S → X} {k : S → Y} {w' : S' → X} {k' : S' → Y}
  {w'' : S'' → X} {k'' : S'' → Y}

/-- **The vacuum sector of a finite set is the set itself.** -/
theorem nonempty_vacuum_iso (O : Operations) (w : S → X) (k : S → Y) :
    Nonempty ((⟨_, _, _, _, O.vacuum (setDefect w k)⟩ : SectorObj) ≅
      ⟨_, _, setDefect w k, setDefect w k, setSector id id (fun _ => rfl) fun _ => rfl⟩) :=
  ⟨(O.exists_vacuum_iso (isVacuum_pointSector (isPointDefect_setPoint w k))).choose⟩

/-- The two halves act on the functions on a finite set by multiplication. -/
def setCoordinates (p : W → S) (q : W → S') (hw : ∀ i, w (p i) = w' (q i))
    (hk : ∀ i, k (p i) = k' (q i)) :
    BimoduleCoordinates (setSector p q hw hk).sector.toBimodule W :=
  pointCoordinates (fun i => setPoint w k (p i)) (fun i => setPoint w' k' (q i))
    (fun i => congrArg constantPoint (hw i)) fun i => congrArg constantPoint (hk i)

variable (p : W → S) (q : W → S') (hw : ∀ i, w (p i) = w' (q i)) (hk : ∀ i, k (p i) = k' (q i))
  (p' : W' → S') (q' : W' → S'') (hw' : ∀ i, w' (p' i) = w'' (q' i))
  (hk' : ∀ i, k' (p' i) = k'' (q' i))

/-- The fibre product of two sets over the set in the middle. -/
def middleFibre : DefectSector (setDefect w k) (setDefect w'' k'') :=
  setSector (W := Fibre q p') (fun r => p r.1.1) (fun r => q' r.1.2)
    (fun r => (hw r.1.1).trans ((congrArg w' r.2).trans (hw' r.1.2)))
    fun r => (hk r.1.1).trans ((congrArg k' r.2).trans (hk' r.1.2))

/-- **The vertical composite of finite sets is the fibre product.** -/
theorem nonempty_vertical_iso (O : Operations) :
    Nonempty ((⟨_, _, _, _, O.vertical (setSector p q hw hk) (setSector p' q' hw' hk')⟩ :
      SectorObj) ≅ ⟨_, _, _, _, middleFibre p q hw hk p' q' hw' hk'⟩) :=
  ⟨(O.exists_vertical_iso (isVerticalFusion_of_coordinates (isPointDefect_setPoint w' k')
    (setCoordinates p q hw hk) (setCoordinates p' q' hw' hk') (setCoordinates (W := Fibre q p') _ _
      _ _) (isFibreProduct_subtype q p') (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      fun _ => rfl)).choose⟩

end FurtherNotions.ConformalNets
