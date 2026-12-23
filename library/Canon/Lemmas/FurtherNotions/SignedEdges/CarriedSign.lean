/-
The signs that a diffeomorphism carries.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FloerApplications.Sutured.RepPushforward
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SectionMaps
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.CarriedSigns

/-!
# The signs that a diffeomorphism carries

A diffeomorphism of manifolds with two pairs of submanifolds carries one coherent system to another
with a sign at each intersection point.  The condition is stated for all stabilisations and for
representatives matched along them.  Without stabilisation it says that the sign of a carried
representative is that of the representative, transported along the paths of structures, times the
product of the signs at its two ends.

## Main results

* `FurtherNotions.SignedEdges.operator_pushRep_of_unit`: the operator of a carried representative.
* `FurtherNotions.SignedEdges.sign_pushRep_of_carriesOrientation`: its sign.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Orientation
open FarFloer.ContactIndependence SingularInstanton
open FarFloer.Sutured (pushRep operator_pushRep)

noncomputable section

namespace FurtherNotions.SignedEdges

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
  {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'} {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} {ε : ↥(Tα ∩ Tβ) → ℤˣ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] in
/-- The operator of a carried representative only depends on the times of the unit interval. -/
theorem operator_pushRep_of_unit {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x v, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x (J s x v) =
      J' s (Φ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x v)) (r : StripRep d X) :
    (pushRep Φ r).operator J' = r.operator J := by
  have h1 : Intertwines Φ (FurtherProofs.ContactClass.carriedPath Φ.symm J') J' :=
    (FurtherProofs.ContactClass.intertwines_carriedPath Φ.symm J').symm
  refine (operator_pushRep h1 r).trans ?_
  funext ξ p
  simp only [StripRep.operator]
  split
  · next hp =>
    have e : ∀ x v, FurtherProofs.ContactClass.carriedPath Φ.symm J' p.1 x v = J p.1 x v :=
      fun x v => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
        ((h1 p.1 x v).trans (h p.1 hp.1 x v).symm)
    exact congrArg (fun w => fderivWithin ℝ ξ strip p (1, 0) + r.coframe p w + r.potential p (ξ p))
      (e _ _)
  · rfl

/-- **The signs that a diffeomorphism carries**, read at a framing that is transported along the
paths. -/
theorem sign_pushRep_of_carriesOrientation (h : CarriesOrientation univ Φ L J' o o' ε)
    {x y : ↥(Tα ∩ Tβ)} {x' y' : ↥(Tα' ∩ Tβ')} (hx : Φ x = x') (hy : Φ y = y')
    {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα' Tβ' (x' : X') y'} {r : StripRep d X}
    (hr : r.IsOver φ) (hr' : (pushRep Φ r).IsOver φ')
    (hi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x v, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x (L 1 s x v) =
      J' s (Φ x) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ x v)) {f b : StripBorder d} {σ : ℤ}
    (hf : f.IsFraming (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d))
    (hσ : TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d)
      (stripForms d) f b σ)
    (hb : b.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d)) :
    o'.sign φ' J' (pushRep Φ r) b = (ε x * ε y : ℤˣ) * (σ * o.sign φ (L 0) r f) := by
  have hop := operator_pushRep_of_unit hi r
  let e := Function.Embedding.refl (Fin d)
  have hid : ∀ v : Fin d → ℂ, extendCoord e v = v := fun v => funext fun i =>
    e.injective.extend_apply v 0 i
  have hcomp : ∀ ξ : ℝ × ℝ → Fin d → ℂ, extendCoord e ∘ ξ = ξ := fun ξ => funext fun p => hid _
  have hext : extendBorder e b = b := by
    obtain ⟨m, n, ψ, Q, M⟩ := b
    show (⟨m, n, fun j => extendCoord e ∘ ψ j, fun ξ => Q (restrictCoord e ∘ ξ), M⟩ :
      StripBorder d) = _
    rw [show (fun j => extendCoord e ∘ ψ j) = ψ from funext fun j => hcomp _]
    rfl
  have hlin : IsLinearMap ℝ fun v : sectionSubmodule d => (pushRep Φ r).operator J' v :=
    isLinearMap_operator _ J'
  have key := h.2.2 x y x' y' hx hy φ φ' e r (pushRep Φ r) f b σ hr hr'
    (fun p _ => ⟨mem_univ _, rfl, fun v => by rw [hid]; rfl⟩)
    ⟨fun ξ _ => by rw [hcomp, hcomp, hop], fun ξ _ => by rw [hop]; rfl, fun ξ _ hz c => by
      have h0 : (pushRep Φ r).operator J' 0 = 0 := hlin.map_zero
      obtain rfl : ξ = 0 := hz
      show (pushRep Φ r).operator J' 0 = stripShift c ((pushRep Φ r).operator J' 0)
      rw [h0]
      rfl⟩ hf hσ (by rwa [hext, hop])
  rwa [hext] at key

end FurtherNotions.SignedEdges

end
