/-
The Khovanov spectra made with the left pair are the Khovanov spectra of the diagram turned over.
-/
import Canon.Khovanov.Spectrum
import Canon.Khovanov.SpectrumLeft
import Canon.Lemmas.Khovanov.TurnOver

/-!
# The left pair and the diagram turned over

The Khovanov functor of an oriented diagram `(D, o)` made with the left pair and the Khovanov
functor, made with the right pair, of the same diagram seen from the other side of the sphere
have the same description: the cube, the generators over its vertices, the differential along
its edges and the signs of the crossings are the same, and the matching of the left pair of a
ladybug configuration of `D` is the matching of the right pair of that configuration of
`D.turnOver`.  So the two kinds of functor on the cube are the same functors, and the Khovanov
spectra of `(D, o)` made with the left pair are the Khovanov spectra of the diagram turned over.

## Main results

* `KhovanovB.isBurnsideFunctorLeft_iff_turnOver`: a functor on the cube is a Khovanov functor of
  `(D, o)` made with the left pair exactly when it is a Khovanov functor of the diagram turned
  over.
* `KhovanovB.isSpectrumLeft_iff_turnOver`: the same for the Khovanov spectra.
-/

namespace KhovanovB

open CategoryTheory Diagram

variable (D : PD) (o : D.Orientation) (J : Set ℤ)

/-- The Khovanov generators over a vertex with quantum grading in `J`, as generators of the
diagram turned over. -/
def turnOverGenerators (s : D.State) :
    {l : D.Circle s → Bool //
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J} ≃
      {l : D.turnOver.Circle s → Bool //
        (EnhancedState.mk (D := D.turnOver) s l).qDegree +
            (Finset.univ.filter fun c => D.turnOver.sign o.turnOver c = 1).card -
          2 * (Finset.univ.filter fun c => D.turnOver.sign o.turnOver c = -1).card ∈ J} :=
  (turnOverLabel D s).subtypeEquiv fun l => by
    have h := EnhancedState.qDegree_turnOver ⟨s, l⟩
    simp only [PD.turnOver_sign]
    rw [← h]
    rfl

/-- **The left pair is the right pair seen from the other side.**  A functor on the cube of an
oriented diagram `(D, o)` is a Khovanov functor made with the left pair exactly when it is a
Khovanov functor of the diagram turned over. -/
theorem isBurnsideFunctorLeft_iff_turnOver
    (F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}) :
    IsBurnsideFunctorLeft D o J F ↔ IsBurnsideFunctor D.turnOver o.turnOver J F := by
  constructor
  · rintro ⟨e, hedge, hface⟩
    refine ⟨fun s => (e s).trans (turnOverGenerators D o J s), fun s c hs f x y => ?_,
      fun s a b hab f₁ f₂ g₁ g₂ p q hpq Z₁ Z₂ hZ => ?_⟩
    · rw [hedge s c hs f x y,
        ← differentialCoeff_turnOver D ⟨Function.update s c true, (e _ x).1⟩ ⟨s, (e s y).1⟩]
      rfl
    · obtain ⟨W₁, rfl⟩ := (D.turnOverCircle _).surjective Z₁
      obtain ⟨W₂, rfl⟩ := (D.turnOverCircle _).surjective Z₂
      have h := hface s a b ((isLadybug_turnOver_iff D s a b).1 hab) f₁ f₂ g₁ g₂ p q hpq W₁ W₂
        ((ladybugMatched_turnOver_iff D s a b W₁ W₂).1 hZ)
      exact (turnOverLabel_turnOverCircle D _ _ W₁).trans
        (h.trans (turnOverLabel_turnOverCircle D _ _ W₂).symm)
  · rintro ⟨e, hedge, hface⟩
    refine ⟨fun s => (e s).trans (turnOverGenerators D o J s).symm, fun s c hs f x y => ?_,
      fun s a b hab f₁ f₂ g₁ g₂ p q hpq Z₁ Z₂ hZ => ?_⟩
    · have key : differentialCoeff D
            ⟨Function.update s c true, ((turnOverGenerators D o J _).symm (e _ x)).1⟩
            ⟨s, ((turnOverGenerators D o J s).symm (e s y)).1⟩ =
          differentialCoeff D.turnOver ⟨Function.update s c true, (e _ x).1⟩ ⟨s, (e s y).1⟩ := by
        rw [← differentialCoeff_turnOver D]
        show differentialCoeff D.turnOver
            ⟨Function.update s c true, turnOverLabel D _ ((turnOverLabel D _).symm (e _ x).1)⟩
            ⟨s, turnOverLabel D s ((turnOverLabel D s).symm (e s y).1)⟩ = _
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [hedge s c hs f x y, ← key]
      rfl
    · have h := hface s a b ((isLadybug_turnOver_iff D s a b).2 hab) f₁ f₂ g₁ g₂ p q hpq _ _
        ((ladybugMatched_turnOver_iff D s a b Z₁ Z₂).2 hZ)
      exact (turnOverLabel_symm_apply D _ _ Z₁).trans
        (h.trans (turnOverLabel_symm_apply D _ _ Z₂).symm)

/-- **The Khovanov spectra made with the left pair** of an oriented diagram `(D, o)` are the
Khovanov spectra of the diagram turned over. -/
theorem isSpectrumLeft_iff_turnOver (X : Topology.FormalSuspension.{0}) :
    IsSpectrumLeft D o J X ↔ IsSpectrum D.turnOver o.turnOver J X := by
  unfold IsSpectrumLeft IsSpectrum
  simp only [PD.turnOver_sign]
  exact exists_congr fun F => and_congr_left fun _ => isBurnsideFunctorLeft_iff_turnOver D o J F

end KhovanovB
