/-
The paths of the Witt space are the Witt equivalences.
-/
import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.GluedContexts
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Effective
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Paths

/-!
# Paths in the Witt space

The 4-groupoid `Witt(sVect)` has the braided fusion categories with Müger centre `sVect` as objects
and the Witt equivalences between them, with all their higher morphisms, as morphisms.  The Witt
space is the realisation of a simplicial category, and this is shown for it here: the space of paths
between two braided fusion categories is the nerve of the category of Witt equivalences.  The whole
simplicial category is the Čech nerve of the map from the braided fusion categories to the Witt
space.

## Main definitions

* `HigherFusion.WittContext.toPath`: a Witt equivalence as a path;
* `HigherFusion.WittContext.toCech`: a string of Witt equivalences as a family of points.

## Main results

* `HigherFusion.WittContext.isWeakEquivalence_toPath`: all paths are Witt equivalences;
* `HigherFusion.WittContext.isWeakEquivalence_toCech`: the Čech nerve.
-/

universe u

open CategoryTheory HigherCat HigherFusion Limits MonoidalCategory Opposite FurtherProofs

namespace FurtherProofs.MultifusionClassification.Context

variable (k : Type u) [Field k]

/-- The Witt space is the realisation of the contexts. -/
def toWitt : FiniteSets.realisation (contextNerve k) ⟶ (witt k).X where
  app _ := ↾fun x => x
  naturality _ _ _ := rfl

theorem isWeakEquivalence_toWitt : IsWeakEquivalence (toWitt k) :=
  have : ∀ m, IsIso ((toWitt k).app m) := fun m => inferInstanceAs (IsIso (𝟙 ((witt k).X.obj m)))
  have : IsIso (toWitt k) := NatIso.isIso_of_isIso_app _
  isWeakEquivalence_of_isIso _

theorem ofPoint_toWitt : FiniteSets.ofPoint (contextNerve k) ≫ toWitt k = (wittClass k).hom := by
  ext m x
  rfl

end FurtherProofs.MultifusionClassification.Context

namespace HigherFusion.WittContext

open FiniteSets MultifusionClassification MultifusionClassification.Context

variable {k : Type u} [Field k] {B W : SSet.{u + 1}}

variable (w : (witt k).X ⟶ W) in
theorem toPath_condition :
    ofPoint (contextNerve k) ≫ toWitt k ≫ w = (wittClass k).hom ≫ w :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ w) (ofPoint_toWitt k))

/-- A Witt equivalence as a path in the Witt space between the two braided fusion categories that it
joins. -/
noncomputable def toPath (w : (witt k).X ⟶ W) :
    nerve (WittContext.{u, u} k 1) ⟶ hoPullback ((wittClass k).hom ≫ w) ((wittClass k).hom ≫ w) :=
  toPaths (toPath_condition w)

/-- **The paths of the Witt space are the Witt equivalences**, with all their higher morphisms. -/
theorem isWeakEquivalence_toPath [IsAlgClosed k] [CharZero k] [W.KanComplex] {w : (witt k).X ⟶ W}
    (hw : IsWeakEquivalence w) : IsWeakEquivalence
      (toPath w : nerve (WittContext k 1) ⟶ hoPullback ((wittClass k).hom ≫ w) _) :=
  (gluesUpToHomotopy k).isWeakEquivalence_toPaths (toPath_condition w)
    ((isWeakEquivalence_toWitt k).comp hw)

/-- A string of Witt equivalences on `n + 1` objects as `n + 1` points of a completion of the
braided fusion categories that are joined in the Witt space. -/
noncomputable def toCech {v : (wittVertices k).X ⟶ B} {w : (witt k).X ⟶ W} {r : B ⟶ W}
    (h : v ≫ r = (wittClass k).hom ≫ w) (n : ℕ) :
    nerve (WittContext.{u, u} k n) ⟶ pullback ((ihom (points ⟨n⟩)).map r)
      ((MonoidalClosed.pre (constants ⟨n⟩)).app W) :=
  toLifts (A := contextNerve k) v (toWitt k ≫ w) r (h.trans (toPath_condition w).symm) ⟨n⟩

/-- **The strings of Witt equivalences are the Čech nerve** of the map to the Witt space. -/
theorem isWeakEquivalence_toCech [IsAlgClosed k] [CharZero k] [B.KanComplex] [W.KanComplex]
    {v : (wittVertices k).X ⟶ B} {w : (witt k).X ⟶ W} {r : B ⟶ W}
    (h : v ≫ r = (wittClass k).hom ≫ w) (hv : IsWeakEquivalence v) (hw : IsWeakEquivalence w)
    (n : ℕ) : IsWeakEquivalence (toCech h n) :=
  isWeakEquivalence_toLifts (gluesUpToHomotopy k) hv ((isWeakEquivalence_toWitt k).comp hw)
    (h.trans (toPath_condition w).symm) ⟨n⟩

end HigherFusion.WittContext
