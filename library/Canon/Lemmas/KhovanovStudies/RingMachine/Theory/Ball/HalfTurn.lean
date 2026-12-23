/-
The lasagna machine over a commutative ring: half turn (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.HalfTurn
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Ball.Straighten
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.SpaceFunctor
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Split.Union

/-!
# Over a commutative ring: half turn

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Ball.HalfTurn`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SpaceTheory.map_injective_of_halfTurn`: **Two half turns make a full turn**, so the maps of
  their tracks are injective.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

variable {k : Type} [CommRing k] (A : SpaceTheory k)

/-- **Two half turns make a full turn**, so the maps of their tracks are injective. -/
theorem SpaceTheory.map_injective_of_halfTurn {X Y : SpaceLink}
    {R : Knot.LinkCobordism X.2 Y.2} {R' : Knot.LinkCobordism Y.2 X.2}
    (h : IsTurnTrack Real.pi (fun t => Real.pi * ramp t) R)
    (h' : IsTurnTrack Real.pi (fun t => Real.pi * ramp t) R') (n : ℤ) :
    Function.Injective (A.map R n) := by
  have hfull : IsTurnTrack (2 * Real.pi)
      (fun t => Real.pi * ramp (2 * t) + Real.pi * ramp (2 * t - 1)) (R.stack R') := by
    refine ⟨(contDiff_const.mul (contDiff_ramp.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (contDiff_ramp.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const))), ⟨1 / 6, by norm_num, fun t ht => ?_, fun t ht => ?_⟩, fun t x => ?_⟩
    · simp [ramp_of_le (show 2 * t ≤ 1 / 3 by linarith),
        ramp_of_le (show 2 * t - 1 ≤ 1 / 3 by linarith)]
    · simp [ramp_of_ge (show 2 / 3 ≤ 2 * t by linarith),
        ramp_of_ge (show 2 / 3 ≤ 2 * t - 1 by linarith)]
      ring
    show (t ≤ 1 / 2 ∧ (x, 2 * t) ∈ R.carrier ∨ 1 / 2 ≤ t ∧ (x, 2 * t - 1) ∈ R'.carrier) ↔ _
    rw [h.2.2, h'.2.2, h.mem_end, image_image]
    simp only [turn_add]
    have h1 : t ≤ 1 / 2 → ramp (2 * t - 1) = 0 := fun ht => ramp_of_le (by linarith)
    have h2 : 1 / 2 ≤ t → ramp (2 * t) = 1 := fun ht => ramp_of_ge (by linarith)
    constructor
    · rintro (⟨ht, hx⟩ | ⟨ht, hx⟩)
      · simpa [h1 ht] using hx
      · simpa [h2 ht, add_comm] using hx
    · intro hx
      rcases le_total t (1 / 2) with ht | ht
      · exact Or.inl ⟨ht, by simpa [h1 ht] using hx⟩
      · exact Or.inr ⟨ht, by simpa [h2 ht, add_comm] using hx⟩
  intro x y e
  have key := fun z => DFunLike.congr_fun ((A.map_stack' (L := X) (M := Y) (N := X) R R'
      n).symm.trans
    (A.map_turn' _ _ hfull n)) z
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at key
  rw [← key x, e, key y]

end KhovanovStudies.RingMachine

end
