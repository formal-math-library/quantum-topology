import Canon.Lemmas.LanglandsTheory.Tori.AutomorphicFibre.NegationHomotopy
import Canon.Lemmas.LanglandsStatement.HalfTwistedColimits
import Canon.Lemmas.LanglandsStatement.HeckeTwist.ForgottenLoops
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.PointEquivalences
import Canon.Lemmas.SatakeTheory.Tori.Fibres.HalfTwistedProduct

/-!
# Half-twisted D-modules on the product with a trivial factor

Half-twisted D-modules pull back to the product with another prestack.  When the other factor has
one point over every algebra, this is an equivalence: D-modules half-twisted along the first factor
are half-twisted D-modules.

## Main definitions

* `SatakeTheory.ModuleFibre.halfTwistedFst`: the pullback.

## Main results

* `LanglandsStatement.isEquivalence_halfTwistedFst`: it is an equivalence for a trivial factor.
* `LanglandsStatement.isPointEquivalence_base`: the final prestack is a trivial factor.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement
open LanglandsTheory.NegationHomotopy (isNegatedBy_underlyingPullback)

noncomputable section

namespace SatakeTheory.ModuleFibre

/-- Half-twisted D-modules on the first factor of a product, pulled back to the product. -/
def halfTwistedFst {k : Type u} [CommRing k] [Algebra ℚ k]
    {W : ClassicalPrestack k} (L : StackLine W) (T : ClassicalPrestack k) :
    (halfTwisted L : SSet.{u + 1}) ⟶ (halfTwistedProd L T : SSet.{u + 1}) :=
  Subcomplex.lift ((halfTwisted L).ι ≫ dmodPullback
      (fiberProductFst (squareRootGerbe L).toFinal T.toFinal))
    (range_dmodPullback_negatedSheaves_le _ fun _ he => automorphismLoops_image _ (fun _ => rfl) he)

end SatakeTheory.ModuleFibre

namespace LanglandsStatement

open SatakeTheory.ModuleFibre (halfTwistedFst)

variable {k : Type u} [CommRing k]

/-- The final prestack has one point over every algebra. -/
theorem isPointEquivalence_base : SatakeTheory.IsPointEquivalence (base k).toFinal where
  bijective_map _ _ := Function.bijective_id
  reachesPoints R := ⟨R, 𝟙 _, IsHomLift.id rfl⟩

variable [Algebra ℚ k]

/-- Pullback of D-modules to the product with a prestack that has one point over every algebra is
an equivalence. -/
theorem isEquivalence_dmodPullback_fst (X : ClassicalPrestack k) {T : ClassicalPrestack k}
    (hT : SatakeTheory.IsPointEquivalence T.toFinal) :
    IsEquivalence (dmodPullback (fiberProductFst X.toFinal T.toFinal)) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hF := hT.fiberProductFst X.toFinal
  have : (fiberProductFst X.toFinal T.toFinal).toFunctor.Full := ⟨(hF.1 _ _).2⟩
  have : (fiberProductFst X.toFinal T.toFinal).toFunctor.Faithful :=
    ⟨fun {_ _} _ _ e => (hF.1 _ _).1 e⟩
  exact isEquivalence_pullback_deRhamMap _ fun R _ =>
    LanglandsTheory.BunPicard.isEquivalence_fibre_of_fullyFaithful _ hF.2 R

variable {W : ClassicalPrestack k} (L : StackLine W) {T : ClassicalPrestack k}

/-- The gerbe is a section of its product with a trivial factor, compatible with `-1`. -/
theorem exists_section_prod (hT : SatakeTheory.IsPointEquivalence T.toFinal) :
    ∃ s : (squareRootGerbe L).toBasedCategory ⥤ᵇ ((squareRootGerbe L).prod T).toBasedCategory,
      dmodPullback (fiberProductFst (squareRootGerbe L).toFinal T.toFinal) ≫ dmodPullback s = 𝟙 _ ∧
        ∀ P, s.map (negHom P) = prodNeg L T (s.obj P) := by
  obtain ⟨t, -⟩ := hT.exists_lift (BasedFunctor.id (base k).toBasedCategory)
  exact ⟨prodLift (BasedFunctor.id (squareRootGerbe L).toBasedCategory)
      ((squareRootGerbe L).toFinal.comp t),
    (Prestack.underlyingPullback_comp _ _).symm.trans (SatakeTheory.Tori.dmodPullback_id _),
    fun P => FiberProductPoint.Hom.ext rfl ((congrArg t.map (W.p.map_id _)).trans (t.map_id _))⟩

/-- **Half-twisted D-modules on the product with a trivial factor** are those on the other
factor. -/
theorem isEquivalence_halfTwistedFst (hT : SatakeTheory.IsPointEquivalence T.toFinal) :
    IsEquivalence (halfTwistedFst L T) := by
  have hp := isEquivalence_dmodPullback_fst (squareRootGerbe L) hT
  have := hp.2.1
  obtain ⟨s, hs, hν⟩ := exists_section_prod L hT
  refine hp.fullMap (P := {S | ∀ e ∈ negLoops L, Prestack.IsNegatedBy _ S e})
    (Q := {S | ∀ e ∈ automorphismLoops (prodNeg L T), Prestack.IsNegatedBy _ S e})
    (Set.ext fun S => ⟨fun h e he => ?_, fun h e he => ?_⟩) fun a b g hg hb e he => ?_
  · exact (isNegatedBy_underlyingPullback _ S e).2 (h _ (automorphismLoops_image
      (fiberProductFst (squareRootGerbe L).toFinal T.toFinal) (fun _ => rfl) he))
  · have key := (isNegatedBy_underlyingPullback (deRhamMap s) _ e).2
      (h _ (automorphismLoops_image s hν he))
    have hS := ConcreteCategory.congr_hom (NatTrans.congr_app hs _) S
    exact Eq.mp (congrArg (fun F => Prestack.IsNegatedBy _ F e) hS) key
  · obtain ⟨I⟩ := hg.nonempty_invStruct
    exact Prestack.IsNegatedBy.of_isInvertibleEdge I.inv ⟨I.invStructInv.ofEq rfl⟩
      (isInvolutiveLoop_of_mem_automorphismLoops (prodNeg_comp_prodNeg L T) he).target (hb e he)

end LanglandsStatement

end
