import Canon.Lemmas.FoamCategories.Kirby.CablingRelations.AngleLift
import Canon.Lemmas.FoamCategories.Kirby.TurnedIsotopy.BirthPictures

/-!
# Angles on annuli born and dying between parallels

The annuli born or dying between parallels are turned pictures, so they have angles relative to
their ends, and a framing of such a surface is determined by the framings of the ends up to
twists at the ends.

## Main results

* `FoamCat.KirbyColour.IsPairBirth.hasAngles`, `FoamCat.KirbyColour.IsPairDeath.hasAngles`.
-/

noncomputable section

open scoped Manifold

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
  {m : Fin n → ℕ} {i : Fin n} {j : ℕ}

/-- The surface of a cobordism with the carrier of turned curves has angles relative to its
ends. -/
theorem hasAngles_of_carrier_eq {p q : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) p}
    {K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) q} (S : Knot.LinkCobordism K K') {X : Type}
    [Finite X] (C : RotatedCurves T X) (h : S.carrier = C.carrier) :
    Lasagna.HasAngles S.surface (S.surface ∩ {x | x.2 = 0 ∨ x.2 = 1}) := by
  have e : S.surface ∩ {x | x.2 = 0 ∨ x.2 = 1} = C.carrier ∩ {x | x.2 = 0 ∨ x.2 = 1} := by
    rw [Knot.LinkCobordism.surface, h, Set.inter_assoc]
    congr 1
    refine Set.inter_eq_right.2 fun x hx => ?_
    rcases hx with hx | hx <;> simp [hx]
  rw [e, Knot.LinkCobordism.surface, h]
  exact C.hasAngles

/-- **An annulus born between parallels has angles relative to its ends.** -/
theorem IsPairBirth.hasAngles
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    (hS : IsPairBirth T m i j S) :
    Lasagna.HasAngles S.surface (S.surface ∩ {x | x.2 = 0 ∨ x.2 = 1}) := by
  obtain ⟨-, γ, c, hp, hc⟩ := hS
  exact hasAngles_of_carrier_eq S (pictureCurves T hp)
    (hc.trans (carrier_pictureCurves hp).symm)

/-- **An annulus dying between parallels has angles relative to its ends.** -/
theorem IsPairDeath.hasAngles
    {S : Knot.LinkCobordism (alternatingCable T (addPair m i)) (alternatingCable T m)}
    (hS : IsPairDeath T m i j S) :
    Lasagna.HasAngles S.surface (S.surface ∩ {x | x.2 = 0 ∨ x.2 = 1}) := by
  obtain ⟨-, γ, c, hp, hc⟩ := hS
  exact hasAngles_of_carrier_eq S (pictureCurves T hp).flip
    (hc.trans (by rw [RotatedCurves.carrier_flip, carrier_pictureCurves]))

end FoamCat.KirbyColour

end
