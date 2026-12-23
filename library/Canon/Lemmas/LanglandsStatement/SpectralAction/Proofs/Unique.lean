import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.Proofs.AffinePartLocalisation
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColouredDetection
import Canon.Lemmas.LanglandsStatement.SpectralAction.Proofs.Basic
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.FamiliesOfPairs

/-!
# Uniqueness of the values of Hecke functors over the Ran space

Let the objects of a family over any colours beside a module without scalars be the pairs of these
colours and of an object over the module alone.  Then the values `V_J · y` of Hecke functors on an
object `y` and the pullbacks of an object to the Ran space are unique up to natural equivalence.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.2 and 1.4.

## Main results

* `LanglandsStatement.IsPullbackToRan.areNaturallyEquivalent`: the pullbacks are unique.
* `LanglandsStatement.IsHeckeOrbit.areNaturallyEquivalent`: the values of Hecke functors are unique.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry InfinityCat ClassicalLanglands LanglandsSpectral FurtherNotions SSet LanglandsTheory
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {BG : Prestack k}
  {A C : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}} (hq : IsCoCartesianFibration q)
  {colours : A ⟶ representationFamily X BG} {i : C ⟶ fibre q moduleVertex}

include hq

/-- **Pullbacks to the Ran space are unique** up to natural equivalence. -/
theorem IsPullbackToRan.areNaturallyEquivalent {r r' : C ⟶ overRan q} (h : IsPullbackToRan q i r)
    (h' : IsPullbackToRan q i r') : AreNaturallyEquivalent r r' := by
  have := hq.1
  exact MarkedPair.areNaturallyEquivalent_of_sectionFamily
    (h.equivalent hq h' (CatTransfer.areNaturallyEquivalentOver_rfl _))

variable (hcol : colours ≫ representationFamily.proj X BG = q ≫ nerveMap algebraPart)
  (hcc : ∀ e, IsCoCartesianEdge q e →
    IsCoCartesianEdge (representationFamily.proj X BG) (colours.app _ e))
  (hid : ∀ {Y : HeckeActionOperad.{u + 1}} {n : ℕ} (f : Y ⟶ moduleObject n),
    Y.scalars.card = 0 → (∀ a, f.act a = none) → Function.Bijective f.label →
      IdentifiesFibre hcol f)

include hcc hid

/-- **The values of Hecke functors on an object are unique** up to natural equivalence. -/
theorem IsHeckeOrbit.areNaturallyEquivalent {y : C _⦋0⦌}
    {h h' : (Prestack.QCoh (ranSpread X BG) : SSet.{u + 1}) ⟶ overRan q}
    (H : IsHeckeOrbit q colours i y h) (H' : IsHeckeOrbit q colours i y h') :
    AreNaturallyEquivalent h h' := by
  have := hq.1
  have hr := isCoCartesianFibration_representationFamily X BG
  obtain ⟨b, m, hb, hm, hmy, hh⟩ := H
  obtain ⟨b', m', hb', hm', hmy', hh'⟩ := H'
  have hbb := SatakeTheory.CoarseFunctor.areNaturallyEquivalentOver_of_isTransportOf
    (δ := LabelSet.forget) hcol hq hr hcc
    (fun J => hid (LabelSet.forget.app J) rfl (fun _ => rfl) Function.bijective_id) hm hm'
    (CatTransfer.areNaturallyEquivalentOver_trans hr hb
      (CatTransfer.areNaturallyEquivalentOver_symm hr hb'))
    (CatTransfer.areNaturallyEquivalentOver_trans hq hmy
      (CatTransfer.areNaturallyEquivalentOver_symm hq hmy'))
  have hv := hh.equivalent hq hh' hbb
  exact MarkedPair.areNaturallyEquivalent_of_sectionFamily hv

end LanglandsStatement

end
