/-
The lasagna machine over a commutative ring: standard carry (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.StandardCarry
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Reading.Natural
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Reading.Standard

/-!
# Over a commutative ring: standard carry

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.StandardCarry`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `BallFrame.IsCarriedTo.frameValue_eq`: **A moved frame has the carried value**, times the Koszul
  sign of the renumbering.
* `standardValue_carries`: **The standard value is natural**: carried classes give the carried
  value, times the Koszul sign of the renumbering of the inner spheres.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)
  {ι ι' : Type} [Fintype ι] [Fintype ι'] [LinearOrder ι] [LinearOrder ι']
  {L : ι → SphereLink} {L' : ι' → SphereLink} {T T' : SphereLink}
  {D : Lasagna.Diagram L T} {D' : Lasagna.Diagram L' T'}
  {f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4} {e : ι ≃ ι'} {g : ι → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  {g₀ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {h' : ι' → ℤ} {m : ℤ}

/-- **A moved frame has the carried value**, times the Koszul sign of the renumbering. -/
theorem BallFrame.IsCarriedTo.frameValue_eq {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : BallFrame P D} {F' : BallFrame P D'} (hR : F.IsCarriedTo f e g₀ F')
    (h : Carries f e g g₀ D D') (p : P) (hp : F.view.output p Pole.pole ∉ T.carrier)
    (hp' : F'.view.output p Pole.pole ∉ T'.carrier)
    (hi : ∀ i, RoundLink.IsImage (mirrorConj (g i)) (mirrorRound (L i)) (mirrorRound (L' (e i))))
    (h₀ : RoundLink.IsImage (mirrorConj g₀) (mirrorRound T) (mirrorRound T'))
    (hm : ∑ j, h' j = m) (hm' : ∑ i, h' (e i) = m)
    (v : ∀ i, B.space (mirrorRound (L i)) (h' (e i)))
    (v' : ∀ j, B.space (mirrorRound (L' j)) (h' j))
    (hv : ∀ i, v' (e i) =
      B.transport (mirrorConj (g i)) (preserves_mirrorConj (h.preserves i)) _ _ (hi i) _ (v i)) :
    BallFrame.frameValue (F := F') B Bp hm p hp' v' = (koszulSign e (fun i => (h' (e i), 0)) : ℤ) •
      B.transport (mirrorConj g₀) (preserves_mirrorConj h.outer_preserves) _ _ h₀ m
        (BallFrame.frameValue (F := F) B Bp hm' p hp v) := by
  have hS' := hR.comap (φ := fun _ : ℝ => p) contDiff_const
  set Tw : ι → Twist ℝ := fun i => F'.fitTwist p (e i)
  have hfit : ∀ i (u : ℝ), (Tw i).Fits u ((F.still p).coneDir i u ⁻¹' (L i).carrier) :=
      fun i u => by
    rw [← hS'.coneDir_preimage h i u]
    exact F'.fits_fitTwist p (e i) u
  obtain ⟨X⟩ := exists_coneSetup (F.still p) Tw
  obtain ⟨X', hX⟩ := X.exists_carried h hS' (Tw' := F'.fitTwist p) fun _ => rfl
  set Ψ := X.toReading hfit fun _ => hp
  set Ψ' := X'.toReading (fun j u => F'.fits_fitTwist p j u) fun _ => hp'
  have e₁ : BallFrame.frameValue (F := F') B Bp hm p hp' = Reading.sphereValue Ψ' B Bp (0 : ℝ) hm :=
    ((BallFrame.sphereValue_toReading B Bp hm X' (fun j u => F'.fits_fitTwist p j u)
      (fun _ => hp') 0).trans (BallFrame.frameValue_comap B Bp hm contDiff_const (0 : ℝ) hp')).symm
  have e₂ : Reading.sphereValue (Ψ'.transfer h) B Bp (0 : ℝ) hm' = BallFrame.frameValue (F := F) B
      Bp hm' p hp := by
    rw [← (BallFrame.sphereValue_toReading B Bp hm' X hfit (fun _ => hp) 0).trans
      (BallFrame.frameValue_comap B Bp hm' contDiff_const (0 : ℝ) hp)]
    refine Reading.sphereValue_congr (Ψ := Ψ) (Ψ' := Ψ'.transfer h) B Bp
      (fun i => (hS'.place_eq i 0).symm) (fun z => ?_)
      (fun z _ _ => Eventually.of_forall fun w => ?_) (fun i => ?_) ?_ hm'
    · show _ ∧ X.coneMap _ ∈ _ ↔ ConeSetup.IsOff _ _ ∧ f.symm (X'.coneMap _) ∈ _
      rw [(hX _).1, (hX _).2, f.symm_apply_apply]
      rfl
    · show f.symm (X'.coneMap _) = X.coneMap _
      rw [(hX _).2, f.symm_apply_apply]
    · have e₃ : ((Ψ'.transfer h).input i 0 : S3 → S3) = Ψ.input i 0 := funext fun x => by
        show (g i).symm ((F'.still p).coneDir (e i) 0 (((F'.fitTwist p (e i)).gamma 0).symm x)) = _
        rw [hS'.coneDir_eq h, (g i).symm_apply_apply]
        rfl
      rw [e₃]
      exact .refl_preimage_carrier _ (L i)
    · have e₃ : ((Ψ'.transfer h).output 0 : S3 → S3) = Ψ.output 0 := funext fun x => by
        show g₀.symm (F'.view.output p x) = _
        rw [hR.output, g₀.symm_apply_apply]
        rfl
      rw [e₃]
      exact .refl_preimage_carrier _ T
  rw [e₁, ← e₂]
  exact Reading.sphereValue_transfer B Bp Ψ' h 0 hi h₀ hm hm' v v' hv

/-- **The standard value is natural**: carried classes give the carried value, times the Koszul
sign of the renumbering of the inner spheres. -/
theorem standardValue_carries (h : Carries f e g g₀ D D')
    (hi : ∀ i, RoundLink.IsImage (mirrorConj (g i)) (mirrorRound (L i)) (mirrorRound (L' (e i))))
    (h₀ : RoundLink.IsImage (mirrorConj g₀) (mirrorRound T) (mirrorRound T'))
    (hm : ∑ j, h' j = m) (hm' : ∑ i, h' (e i) = m)
    (v : ∀ i, B.space (mirrorRound (L i)) (h' (e i)))
    (v' : ∀ j, B.space (mirrorRound (L' j)) (h' j))
    (hv : ∀ i, v' (e i) =
      B.transport (mirrorConj (g i)) (preserves_mirrorConj (h.preserves i)) _ _ (hi i) _ (v i)) :
    standardValue D' B Bp hm v' = (koszulSign e (fun i => (h' (e i), 0)) : ℤ) •
      B.transport (mirrorConj g₀) (preserves_mirrorConj h.outer_preserves) _ _ h₀ m
        (standardValue D B Bp hm' v) := by
  have hR := h.isCarriedTo_frameOf
    (BallChange.rotation (γ := fun _ : ℝ => standardPoint (T := T')) contMDiff_const)
    fun _ => BallChange.still
  have hp' := pole_standardFrame_notMem D' (standardPoint_notMem (T := T'))
  have hp := fun hmem => hp' ((hR.output_mem_carrier_iff h (0 : ℝ) Pole.pole).2 hmem)
  have key := BallFrame.IsCarriedTo.frameValue_eq (hR := hR) B Bp h (0 : ℝ) hp hp' hi h₀ hm hm' v
      v' hv
  rw [frameValue_frameOf D B Bp hm' _ _ (0 : ℝ) hp] at key
  exact key

end KhovanovStudies.RingMachine

end
