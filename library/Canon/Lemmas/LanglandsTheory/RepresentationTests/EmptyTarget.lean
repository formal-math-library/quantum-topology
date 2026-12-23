import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures

/-!
# Representation families of a prestack without points

A point over a colour of Hecke kind has a value of the target at each marked point.  So for a
target without points the family has one object there, whereas the crystals on tuples alone have
at least two over the one-label colour.

## Main results

* `LanglandsTheory.emptyPrestack`, `isEmpty_emptyPrestack`: a prestack without points.
* `LanglandsTheory.representationFamily_eq_of_isEmpty`: at most one object over a Hecke colour.
* `LanglandsTheory.exists_ne_tupleObjects`: two objects of the family on tuples alone.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite DerivedGeometry InfinityCat
  LanglandsStatement MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k]

variable (k) in
/-- The prestack without points. -/
def emptyPrestack : Prestack k :=
  ⟨nerveElements (animatedAlgebras.reducedPiZero k)
    ((Functor.const (CommAlgCat.{u} k)).obj PEmpty.{u + 2}), leftFibrations_elementsOver _ _⟩

/-- It has no point. -/
theorem isEmpty_emptyPrestack : IsEmpty ((emptyPrestack k).points _⦋0⦌) :=
  ⟨fun x => (((pullback.snd _ (nerveMap _)).app (op ⦋0⦌) x).obj 0).2.elim⟩

/-- **A target without points leaves one object** over each colour of Hecke kind. -/
theorem representationFamily_eq_of_isEmpty (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
    (hW : IsEmpty (W.points _⦋0⦌)) {n : ℕ} (F G : (sheafFamily (representationPoints.toOperation X W)
      (representationPoints.toAlgebras X W)) _⦋0⦌)
    (hF : F.1 = wholeVertex n) (hG : G.1 = wholeVertex n) : F = G := by
  obtain ⟨σ, s, hs⟩ := F
  obtain ⟨σ', s', hs'⟩ := G
  dsimp only at hF hG
  subst hF hG
  refine CorrespondenceSimplex.ext _ _ (moduleFamilyProj k) rfl ?_
  ext d x
  exact hW.elim (W.points.map (SimplexCategory.const ⦋0⦌ d.unop 0).op
    ((markedValue X W n 0).app d x))

open LanglandsStatement.CentralTwistFixtures LanglandsStatement.RepresentationFamilyFixtures in
/-- **The crystals on tuples alone have two objects** over the one-label colour. -/
theorem exists_ne_tupleObjects [CharZero k] :
    ∃ F G : (sheafFamily ((operationTuples (spectrum k)).hom ≫ fst _ _)
        (operationTuples.toAlgebras (spectrum k))) _⦋0⦌,
      F.1 = wholeVertex.{u} 0 ∧ G.1 = wholeVertex.{u} 0 ∧ F ≠ G := by
  let X := spectrum k
  let W := twoPoints k
  let ω : pullback (operationTuples.toAlgebras X) (toAnimated k) ⟶
      nerve FactorisationOperation.{u + 1} :=
    pullback.fst _ _ ≫ (operationTuples X).hom ≫ fst _ _
  have ha : (representationPoints X W).hom ≫ operationTuples.toAlgebras X =
      representationPoints.toAlgebras X W := rfl
  have hω : dgPointsOverMap (representationPoints X W).hom ha ≫ ω =
      pullback.fst _ _ ≫ representationPoints.toOperation X W := by
    simp only [ω, dgPointsOverMap]
    exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)
  let p := partVertex k true ≫ partPoints.map (ω := ω)
    (dgPointsOverMap (representationPoints X W).hom ha) hω (wholeVertex.{u} 0)
  refine ⟨casesObject ω (pullback.snd _ _) (wholeVertex.{u} 0) (SSet.const ⟨true⟩),
    casesObject ω (pullback.snd _ _) (wholeVertex.{u} 0) (SSet.const ⟨false⟩), rfl, rfl,
    fun h => ?_⟩
  have h' := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
  exact Bool.false_ne_true (congrArg ULift.down (casesSection_separates (k := k)
    (congrArg (fun f => f.app (op ⦋0⦌) (SSet.yonedaEquiv p)) h'))).symm

end LanglandsTheory

end
