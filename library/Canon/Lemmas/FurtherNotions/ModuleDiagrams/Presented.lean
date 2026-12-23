import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.FurtherNotions.ModuleDiagrams.ArrowsInto
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# The presented simplices of a diagram of points

The limit of module categories along a diagram `a : K ⟶ Y.points` is formed over the simplices of
`K` with a family of invertible arrows from their image to points that have a dg algebra.  These
data are unique up to contractible choice: they form a trivial fibration over `K`.

## Main definitions and results

* `FurtherNotions.presentedSimplex`: the simplex of the diagram that is presented.
* `FurtherNotions.trivialFibrations_presentedSimplex`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry

namespace FurtherNotions

variable {k : Type u} [CommRing k] (Y : Prestack k) {K : SSet.{u + 1}} (a : K ⟶ Y.points)

/-- The simplex of the diagram that a presented simplex presents. -/
noncomputable abbrev presentedSimplex :
    (diagramPoints (equivalentPoints.map a ≫ Y.proj) : SSet.{u + 1}) ⟶ K :=
  (diagramPoints _).ι ≫ fst _ _ ≫ (equivalentPoints a).ι ≫ fst _ _

/-- The invertible arrow from the image of a presented simplex to its point with a dg algebra. -/
noncomputable abbrev presentedArrow :
    (diagramPoints (equivalentPoints.map a ≫ Y.proj) : SSet.{u + 1}) ⟶
      (invertibleArrows Y.points : SSet.{u + 1}) :=
  (diagramPoints _).ι ≫ fst _ _ ≫ (equivalentPoints a).ι ≫ snd _ _

/-- Presented simplices are pairs of a simplex of the diagram and an invertible arrow from its image
to a point with a dg algebra. -/
theorem isPullback_presentedSimplex :
    ∃ t : (diagramPoints (equivalentPoints.map a ≫ Y.proj) : SSet.{u + 1}) ⟶
        pullback (invertibleArrows.ev Y.points 1) ((Prestack.dgPoints Y).ι ≫ fst _ _),
      IsPullback t (presentedSimplex Y a) (pullback.fst _ _ ≫ invertibleArrows.ev Y.points 0)
        a := by
  let d := (Prestack.dgPoints Y).ι ≫ fst Y.points (DGAlgebra k)
  obtain ⟨t, ht₁, ht₂⟩ : ∃ t : (diagramPoints (equivalentPoints.map a ≫ Y.proj) : SSet.{u + 1}) ⟶
      pullback (invertibleArrows.ev Y.points 1) d,
      t ≫ pullback.fst _ _ = presentedArrow Y a ∧
        t ≫ pullback.snd _ _ = Prestack.diagramPointsMap Y (equivalentPoints.map a) :=
    ⟨pullback.lift (presentedArrow Y a) (Prestack.diagramPointsMap Y (equivalentPoints.map a)) rfl,
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  refine ⟨t, IsPullback.mk' ?_ (fun Z f g h₁ h₂ => ?_) fun Z f g w => ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ht₁).trans ?_)
    ext m x
    exact x.1.1.2.symm
  · have e₁ : f ≫ presentedArrow Y a = g ≫ presentedArrow Y a := by
      rw [← ht₁, ← Category.assoc, ← Category.assoc, h₁]
    have e₂ : f ≫ Prestack.diagramPointsMap Y (equivalentPoints.map a) =
        g ≫ Prestack.diagramPointsMap Y (equivalentPoints.map a) := by
      rw [← ht₂, ← Category.assoc, ← Category.assoc, h₁]
    ext m z
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) ?_)
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ m) z
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app e₁ m) z
    · exact congrArg (fun y => y.1.2) (ConcreteCategory.congr_hom (NatTrans.congr_app e₂ m) z)
  · let c := f ≫ pullback.fst (invertibleArrows.ev Y.points 1) d
    let w' := f ≫ pullback.snd (invertibleArrows.ev Y.points 1) d
    have hcw : c ≫ invertibleArrows.ev Y.points 1 = w' ≫ d := by
      simp only [c, w', Category.assoc, pullback.condition]
    let e : Z ⟶ (equivalentPoints a : SSet.{u + 1}) := Subcomplex.lift (lift g c) (by
      rintro m _ ⟨z, rfl⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app w m) z).symm)
    refine ⟨Subcomplex.lift (lift e (w' ≫ (Prestack.dgPoints Y).ι ≫ snd _ _)) ?_, ?_, ?_⟩
    · rintro m _ ⟨z, rfl⟩
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hcw m) z
      exact (congrArg (Y.proj.app m) h).trans (w'.app m z).2
    · refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ht₁).trans ?_)
        rfl
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ht₂).trans ?_)
        ext m z
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hcw m) z
    · rfl

/-- **Presentations are unique up to contractible choice**: the presented simplices form a trivial
fibration over the diagram, whatever its shape. -/
theorem trivialFibrations_presentedSimplex [Algebra ℚ k] :
    trivialFibrations (presentedSimplex Y a) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory Y.points :=
    have : InnerFibration Y.proj := Y.2.innerFibration
    quasicategory_of_innerFibration Y.proj
  obtain ⟨t, ht⟩ := isPullback_presentedSimplex Y a
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp) ht
    (trivialFibrations_arrowsInto
      (SatakeTheory.AnimatedEquivalence.isEquivalence_dgPoints_fst Y))

end FurtherNotions
