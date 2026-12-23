/-
Every object of the purified completion is a retract of a labelled row.
-/
import Canon.Lemmas.CategoryTheory.KaroubiMonoidal
import Canon.Lemmas.Homfly.SUNSkein.LabelledBox
import Canon.Lemmas.Homfly.SUNSkein.Ribbon
import Canon.Lemmas.Homfly.SUNSkein.TangleInclusion
import Canon.Lemmas.TensorCat.QuotientBraided
import Mathlib.CategoryTheory.Retract

/-!
# Labelled rows lose nothing but retracts

The upward point is the labelled box and the downward one its dual, so the class of every word of
signed points is a labelled object; and every object of the completion is a retract of a word.

* `Homfly.SUNSkeinCategory.wordClass`: the classes of tangles in the purified completion.
* `Homfly.SUNSkeinCategory.isLabelled_wordClass`: the words are labelled objects.
* `Homfly.SUNSkeinCategory.exists_retract`: every object is a retract of a labelled object.
-/

open CategoryTheory MonoidalCategory TangleB

universe w

noncomputable section

namespace Homfly.SUNSkeinCategory

attribute [local instance] Idempotents.Karoubi.monoidalCategoryStruct
  Idempotents.Karoubi.monoidalCategory Idempotents.Karoubi.braidedCategory
  Idempotents.Karoubi.rightRigidCategory

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- The class in the purified completion of the completed class of a morphism. -/
def completedClass : completedCouponSkein k N x s ⥤ purifiedCouponSkein k N x s :=
  (sunNegligibleIdeal k N x s).quotientFunctor

/-- The class functor of the completion is monoidal. -/
instance completedClassMonoidal : (completedClass (k := k) (N := N) x s).Monoidal :=
  inferInstanceAs (sunNegligibleIdeal k N x s).quotientFunctor.Monoidal

/-- The classes of tangles in the completion. -/
def completedWord : FT ⥤ completedCouponSkein k N x s :=
  CouponSkeinCategory.inclusion (k := k) (N := N) x s ⋙
    Idempotents.toKaroubi (CouponSkeinCategory k N x s)

/-- The class functor of tangles in the completion is monoidal. -/
instance completedWordMonoidal : (completedWord (k := k) (N := N) x s).Monoidal :=
  inferInstanceAs (CouponSkeinCategory.inclusion (k := k) (N := N) x s ⋙
    Idempotents.toKaroubi (CouponSkeinCategory k N x s)).Monoidal

/-- The classes of tangles in the purified completion. -/
def wordClass : FT ⥤ purifiedCouponSkein k N x s :=
  completedWord x s ⋙ completedClass x s

/-- The class functor of tangles is monoidal. -/
instance wordClassMonoidal : (wordClass (k := k) (N := N) x s).Monoidal :=
  inferInstanceAs (completedWord x s ⋙ completedClass x s).Monoidal

/-- Objects isomorphic to a labelled object are labelled. -/
theorem isLabelled_of_iso {X Y : purifiedCouponSkein k N x s} (h : isLabelled k N x s X)
    (e : X ≅ Y) : isLabelled k N x s Y :=
  h.imp fun _ ⟨f⟩ => ⟨e.symm ≪≫ f⟩

/-- **The words of signed points are labelled objects.** -/
theorem isLabelled_wordClass : ∀ u : List Bool,
    isLabelled k N x s ((wordClass x s).obj (FT.of u))
  | [] => isLabelled_of_iso x s (ObjectProperty.prop_unit _) (Functor.Monoidal.εIso (wordClass x s))
  | b :: u => by
    have hu : isLabelled k N x s ((wordClass x s).obj (FT.of [false])) := by
      obtain ⟨e⟩ := nonempty_boxImage_iso (k := k) (N := N) x s (sunNegligibleIdeal k N x s)
        (μ := (boxLabel s).1)
        (show (YoungDiagram.ofRowLens [1] (by decide)).cells.card = 1 by decide)
        (youngMorphism_comp_self_of_mem x s _ (CouponSkeinCategory.map_crossing x s)
          (boxLabel s).2)
      exact ⟨[(boxLabel s, false)], ⟨e.symm ≪≫ (ρ_ _).symm⟩⟩
    have hb : isLabelled k N x s ((wordClass x s).obj (FT.of [b])) := by
      cases b
      · exact hu
      · let _ : ExactPairing (FT.of [false]) (FT.of [true]) := FT.strandPairing false
        exact isLabelled_of_iso x s (signedRows_rightDual _ hu) (rightDualIso HasRightDual.exact
          (Functor.Monoidal.mapExactPairing (wordClass (k := k) (N := N) x s)
            (FT.of [false]) (FT.of [true])))
    exact isLabelled_of_iso x s (ObjectProperty.prop_tensor hb (isLabelled_wordClass u))
      (Functor.Monoidal.μIso (wordClass x s) (FT.of [b]) (FT.of u))

/-- **Every object of the purified completion is a retract of a labelled object.** -/
theorem exists_retract (P : purifiedCouponSkein k N x s) :
    ∃ X : SUNSkeinCategory k N x s, Nonempty (Retract P X.obj) := by
  obtain ⟨⟨⟨⟨u⟩⟩, p, hp⟩⟩ := P
  let Q : completedCouponSkein k N x s := ⟨⟨⟨u⟩⟩, p, hp⟩
  let r : Retract Q ((Idempotents.toKaroubi (CouponSkeinCategory k N x s)).obj Q.X) :=
    { i := Idempotents.Karoubi.decompId_i Q
      r := Idempotents.Karoubi.decompId_p Q
      retract := (Idempotents.Karoubi.decompId Q).symm }
  exact ⟨(⟨_, isLabelled_wordClass x s _⟩ : (isLabelled k N x s).FullSubcategory),
    ⟨r.map (completedClass x s)⟩⟩

end Homfly.SUNSkeinCategory

end
