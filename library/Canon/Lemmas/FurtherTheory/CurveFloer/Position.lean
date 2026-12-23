/-
The classes of admissible pulled tight curves have the expected homology.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Independence
import Canon.Lemmas.FurtherTheory.CurveFloer.ImmersedAnnulus
import Canon.Lemmas.FurtherTheory.CurveFloer.PeriodicClass

/-!
# Classes of admissible curves

The lifts of pulled tight curves are embedded lines.  If two curves with embedded lifts cross
transversely and bound no immersed annulus, a class without common period has the homology of the
linked ends and a class with one has a crossing and twice the kernel of its transport.

## Main statements

* `FurtherTheory.CurveFloer.hasClassHomology_of_injective`: both kinds of classes.
* `FurtherTheory.CurveFloer.nonempty_floerHomology_equiv_of_isImage`: independence of the position.
-/

open BorderedFloer BorderedFloer.CurveFloer
open CurvePosition CurvePairing

noncomputable section

namespace FurtherTheory.CurveFloer

/-- The lifts of pulled tight curves are embedded. -/
theorem injective_lifts_of_isPulledTight {c c' : DecoratedCurve} (hc : c.IsPulledTight)
    (hc' : c'.IsPulledTight) (L : LiftedPair c.curve c'.curve) :
    Function.Injective L.lift₁ ∧ Function.Injective L.lift₂ := by
  obtain ⟨q, hq⟩ := L.exists_proj_lift₁
  obtain ⟨q', hq'⟩ := L.exists_proj_lift₂
  exact ⟨injective_lift_of_minimal hc L.isEquivariantCurve_lift₁ hq,
    injective_lift_of_minimal hc' L.isEquivariantCurve_lift₂ hq'⟩

/-- The classes of two essential curves with embedded lifts in admissible position have the expected
homology. -/
theorem hasClassHomology_of_injective {c c' : DecoratedCurve}
    [Fintype (intersectionParameters c.curve c'.curve)]
    (hc : ∀ x : ℝ × ℝ, ¬ IsFreelyHomotopic c.curve fun _ => x)
    (hc' : ∀ x : ℝ × ℝ, ¬ IsFreelyHomotopic c'.curve fun _ => x)
    (htr : IsTransverse c.curve c'.curve) (hann : ¬ BoundsImmersedAnnulus c.curve c'.curve)
    {L : LiftedPair c.curve c'.curve} (h₁ : Function.Injective L.lift₁)
    (h₂ : Function.Injective L.lift₂) : HasClassHomology L := by
  classical
  refine ⟨fun g hg => ?_, fun g a hg ha₁ ha₂ => ?_⟩
  · rw [LiftedPair.finrank_homology_classMatrix_eq_linkedEnds (L := L) htr h₁ h₂ hg]
    split_ifs <;> simp
  · have hp₁ := LiftedPair.period_ne_one (L := L) hc
    have hp₂ := LiftedPair.period₂_ne_one (L := L) hc'
    have hne : (L.liftCrossings g).Nonempty :=
      LiftedPair.nonempty_liftCrossings_of_fixer L c.isImmersed.2.1 c'.isImmersed.2.1
        c.isImmersed.2.2 c'.isImmersed.2.2 h₁ h₂ hp₁ hp₂ hann (n := a)
        (hg ▸ AddSubgroup.mem_zmultiples a) fun e => ha₂ (by simp [e])
    exact LiftedPair.finrank_homology_classMatrix_of_fixer_eq_zmultiples htr h₁ h₂ ha₁ ha₂ hg hne

/-- The classes of two pulled tight curves in admissible position have the expected homology. -/
theorem hasClassHomology_of_isPulledTight (c c' : DecoratedCurve)
    [Fintype (intersectionParameters c.curve c'.curve)] (hc : c.IsPulledTight)
    (hc' : c'.IsPulledTight) (htr : IsTransverse c.curve c'.curve)
    (hann : ¬ BoundsImmersedAnnulus c.curve c'.curve) (L : LiftedPair c.curve c'.curve) :
    HasClassHomology L :=
  let ⟨h₁, h₂⟩ := injective_lifts_of_isPulledTight hc hc' L
  hasClassHomology_of_injective hc.1 hc'.1 htr hann h₁ h₂

/-- The intersection Floer homology of pulled tight collections in admissible position does not
depend on the position. -/
theorem nonempty_floerHomology_equiv_of_isImage {r r' : ℕ} {C D E : Fin r → DecoratedCurve}
    {C' D' E' : Fin r' → DecoratedCurve} (hD : ∀ c, (C c).IsImage id (D c))
    (hD' : ∀ c, (C' c).IsImage id (D' c)) (hE : ∀ c, (C c).IsImage id (E c))
    (hE' : ∀ c, (C' c).IsImage id (E' c)) (h : IsAdmissiblePair D D') (h' : IsAdmissiblePair E E') :
    Nonempty (bigonHomology D D' h ≃ₗ[ZMod 2] bigonHomology E E' h') :=
  CurvePairing.nonempty_floerHomology_equiv
    (fun c c' _ hc hc' htr hann L => hasClassHomology_of_isPulledTight c c' hc hc' htr hann L)
    hD hD' hE hE' h h'

/-- The intersection Floer homology of pulled tight collections in admissible position is the
homology of the morphisms from a type D structure of the contragredient of the first to one of the
second. -/
theorem finrank_floerHomology_eq_morphisms {r r' : ℕ} {D : Fin r → DecoratedCurve}
    {D' : Fin r' → DecoratedCurve} (hD : ∀ c, (D c).IsPulledTight)
    (hD' : ∀ c, (D' c).IsPulledTight) (h : IsAdmissiblePair D D') {G G' : Type*} [Fintype G]
    [DecidableEq G] [Fintype G'] [DecidableEq G'] {N : TypeD G} {N' : TypeD G'}
    (hN : IsTypeDOfCurves N (fun a => contragredient (D a)) (Homeomorph.refl (ℝ × ℝ)))
    (hN' : IsTypeDOfCurves N' D' (Homeomorph.refl (ℝ × ℝ))) :
    Module.finrank (ZMod 2) (bigonHomology D D' h) =
      Module.finrank (ZMod 2) (homology (morphismDiff N N')) :=
  CurvePairing.finrank_floerHomology_eq_of_isPulledTight
    (fun c c' _ hc hc' htr hann L => hasClassHomology_of_isPulledTight c c' hc hc' htr hann L)
    hD hD' h hN hN'

end FurtherTheory.CurveFloer
