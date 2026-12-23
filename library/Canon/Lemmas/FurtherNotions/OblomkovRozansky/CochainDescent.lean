import Canon.Lemmas.FurtherTheory.OblomkovRozansky.DescentQuotient
import Canon.OblomkovRozansky.Descent.Derived
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# The descent by cochains

The descent of complexes is the functor of the torus-invariant Chevalley–Eilenberg cochains.  A
factorization without corrections descends to its regular sections.

## Main definitions

* `FurtherNotions.cochainDescent π`: the functor of the cochains on the homotopy category.
* `FurtherNotions.derivedDescentIso n`: the isomorphism with the descent.
* `FurtherNotions.strictDescentIso n`: the descent of the factorizations without corrections.
-/

noncomputable section

open CategoryTheory FurtherTheory MatrixFactorization MatrixFactorization.BorelSpace
open OblomkovRozansky FurtherNotions.Descent

namespace FurtherNotions

variable {n : ℕ}

/-- The derived invariants of `B`, by cochains, on the homotopy category. -/
def cochainDescent {S : BorelSpace Unit unitFunctions n 1} (π : TripleMap S) :
    LargeHomotopyCategory S (fun _ => 0) (split := false) ⥤ DerivedCategory n :=
  CategoryTheory.Quotient.lift _
    { obj := fun P => (stableQuasiIsos n).Q.obj (descendedComplex π P)
      map := fun f => (stableQuasiIsos n).Q.map (descendedMap π f)
      map_id := fun _ => (congrArg _ (descendedMap_id π)).trans ((stableQuasiIsos n).Q.map_id _)
      map_comp := fun f g => (congrArg _ (descendedMap_comp π f g)).trans
        ((stableQuasiIsos n).Q.map_comp _ _) }
    fun _ _ _ _ => map_descendedMap_of_homotopic π

variable (n)

/-- **The descent of complexes is given by the torus-invariant Chevalley–Eilenberg cochains.** -/
def derivedDescentIso : derivedDescent n ≅ cochainDescent (identityMap n) :=
  CategoryTheory.Quotient.natIsoLift _ <| NatIso.ofComponents
    (fun P => (stableQuasiIsos n).Q.mapIso (quotientIso (P := P) (identityMap n)))
    fun {P Q} f => by
      refine ((stableQuasiIsos n).Q.map_comp _ _).symm.trans
        (Eq.trans (congrArg (stableQuasiIsos n).Q.map ?_) ((stableQuasiIsos n).Q.map_comp _ _))
      exact PeriodicComplex.Hom.ext (LinearMap.ext fun m => Subtype.ext (funext fun V =>
        funext fun y => quotientForm_map f m V y))

variable {n} in
/-- The closed cochains of the regular sections are natural in maps without corrections. -/
theorem equivariantSections_map_toQuotient
    {P Q : StrictFactorization (freeTripleSpace n) fun _ => 0} (f : P ⟶ Q) :
    (equivariantSections n).map f ≫ toQuotient (identityMap n) Q.2 (isStrict_diff Q) =
      toQuotient (identityMap n) P.2 (isStrict_diff P) ≫ descendedMap (identityMap n) f.1 := by
  have hf : (productSnd (freeTripleSpace n)).comap f.1.field =
      Forms.single ∅ fun p => f.1.field ∅ p.2 := by
    have h : f.1.field = Forms.single ∅ (f.1.field ∅) := funext fun T => by
      by_cases hT : T = ∅
      · rw [hT, Forms.single_apply_self]
      · rw [f.2 T hT, Forms.single_apply_ne hT]
    conv_lhs => rw [h]
    exact Forms.comap_single _ _ _
  have hact : ∀ m, operatorAct f.1.field m = fun T p => f.1.field ∅ p.2 (m T p) := fun m =>
    (congrArg (fun k => (productSpace (freeTripleSpace n)).act _ _ k m) hf).trans
      (act_single_empty_of_even P.1.sign_sign
        (fun (p : ProductPoint (freeTripleSpace n)) w => (sign_field_empty f.1 p.2 w).symm) m)
  refine PeriodicComplex.Hom.ext (LinearMap.ext fun u => Subtype.ext (Eq.symm ?_))
  refine (hact _).trans (eq_zeroCochain (fun p => ?_) fun T hT p => ?_)
  · refine (congrArg (f.1.field ∅ p.2) (zeroCochain_empty u.1 p)).trans ?_
    have e := StrictFactorization.hom_smul f (borelIncl Unit n p.1⁻¹) (borelIncl Unit n p.1 • p.2)
      (u.1 (borelIncl Unit n p.1 • p.2))
    rwa [borelIncl_inv_smul] at e
  · exact (congrArg (f.1.field ∅ p.2) (zeroCochain_of_ne u.1 hT p)).trans (map_zero _)

/-- A factorization without corrections descends to its regular sections. -/
def strictDescentIso : strictInclusion (freeTripleSpace n) (fun _ => 0) ⋙ derivedDescent n ≅
    equivariantSections n ⋙ (stableQuasiIsos n).Q :=
  Functor.isoWhiskerLeft _ (derivedDescentIso n) ≪≫ Iso.symm (NatIso.ofComponents
    (fun P => Localization.isoOfHom (stableQuasiIsos n).Q (stableQuasiIsos n)
      (toQuotient (identityMap n) P.2 (isStrict_diff P))
      (stableQuasiIsos_toQuotient (identityMap n) P.2 (isStrict_diff P)))
    fun f => ((stableQuasiIsos n).Q.map_comp _ _).symm.trans
      ((congrArg (stableQuasiIsos n).Q.map (equivariantSections_map_toQuotient f)).trans
        ((stableQuasiIsos n).Q.map_comp _ _)))

end FurtherNotions
