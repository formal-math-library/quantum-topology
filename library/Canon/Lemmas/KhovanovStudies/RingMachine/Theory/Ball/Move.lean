/-
The lasagna machine over a commutative ring: move (theories of links).
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Move
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Ball.Sweep
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Split.Union

/-!
# Over a commutative ring: move

The statements of
`Canon.Lemmas.Lasagna.GlTwo.Ball.Move`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `SphereTheory.exists_carry_track`: **A link at the end of a path of balls has a start, and the
  track between them gives an isomorphism.**
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

variable {o : ℝ → R3} {ρ : ℝ → ℝ}

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)

include B in

/-- **A link at the end of a path of balls has a start, and the track between them gives an
isomorphism.** -/
theorem SphereTheory.exists_carry_track (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ)
    (hpos : ∀ t, 0 < ρ t) (X : SpaceLink) :
    ∃ (X₀ : SpaceLink) (R : Knot.LinkCobordism X₀.2 X.2),
      (∀ x, x ∈ X₀.2.carrier ↔ carryBall o ρ 1 x ∈ X.2.carrier) ∧
      (∀ x t, (x, t) ∈ R.carrier ↔ ∃ y ∈ X₀.2.carrier, x = carryBall o ρ (ramp t) y) ∧
      ∀ n, Function.Bijective (A.map R n) := by
  have hs : 0 < ρ 1 / ρ 0 := div_pos (hpos 1) (hpos 0)
  set σ := similarity (o 0 - (ρ 1 / ρ 0)⁻¹ • o 1) (ρ 1 / ρ 0) hs
  have hσ : ∀ y, σ (Knot.stereoInv y) = Knot.stereoInv (carryBall o ρ 1 y) := fun y => by
    rw [similarity_stereoInv, carryBall, sub_sub_eq_add_sub, smul_sub, smul_add,
      smul_inv_smul₀ hs.ne', smul_sub]
    congr 1
    abel
  have hne : ∀ (i : Fin X.1) (t : ℝ), σ.symm (Knot.stereoInv (X.2 i t)) ≠ Knot.spherePole :=
    fun i t e => Knot.stereoInv_ne_spherePole (X.2 i t) (by
      rw [← σ.apply_symm_apply (Knot.stereoInv (X.2 i t)), e, spherePole_eq_pole, similarity_pole])
  obtain ⟨X₀, hX₀, hback⟩ := exists_image σ.symm X hne
  have hX : RoundLink.IsImage σ X₀.round X.round := hback σ X (by
    have e : σ.symm.trans σ = Diffeomorph.refl (𝓡 3) S3 ∞ := σ.symm_trans_self
    rw [e]
    exact RoundLink.isImage_id _)
  set G := Motion.ofSpaceMotion (carryMotion ho hρ hpos)
  obtain ⟨R, hR⟩ := exists_carried (L := X₀) (M := X₀) (Knot.LinkCobordism.cylinder X₀.2)
    (G := G) contDiff_ramp ⟨1 / 3, by norm_num,
      fun t ht => by rw [ramp_of_le ht.le, ramp_zero],
      fun t ht => by rw [ramp_of_ge (by linarith), ramp_one]⟩
    (fun _ _ _ => mem_univ _) (fun u p _ => spaceDet_carryMotion_pos ho hρ hpos u p.1)
    (g₀ := id) (g₁ := σ) (L' := X₀) (M' := X)
    (fun y _ => by rw [ramp_zero]; exact congrArg Knot.stereoInv (carryBall_zero hpos y))
    (fun y _ => by rw [ramp_one]; exact (hσ y).symm)
    (RoundLink.isImage_id _) hX
  have hmem : ∀ x t, (x, t) ∈ R.carrier ↔ ∃ y ∈ X₀.2.carrier, x = carryBall o ρ (ramp t) y := by
    intro x t
    rw [hR.carrier]
    constructor
    · rintro ⟨⟨y, t'⟩, hy, e⟩
      obtain ⟨e', rfl : t' = t⟩ := Prod.ext_iff.1 e
      exact ⟨y, hy, e'.symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(y, t), hy, rfl⟩
  refine ⟨X₀, R, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, hmem, fun n => ?_⟩
  · obtain ⟨z, hz, e⟩ := hX.exists_image_mem hx
    rw [hσ] at e
    rwa [← Knot.stereoInv_injective e]
  · obtain ⟨y, hy, e⟩ := hX.exists_preimage hx
    rw [hσ] at e
    rwa [(carryMotion ho hρ hpos).injective' 1 (Knot.stereoInv_injective e)]
  · have key : ∀ z, B.act σ (preserves_similarity _ hs) X₀ X hX n z = A.map R n z := fun z => by
      have h := B.transport_motion' σ (preserves_similarity _ hs) (similarity_pole _ _)
        ((carryMotion ho hρ hpos).reparam ramp contDiff_ramp)
        (fun y => by simp [SpaceMotion.reparam, carryMotion, carryBall_zero hpos])
        (fun y => by simp [SpaceMotion.reparam, carryMotion, hσ]) X₀ X hX R
        (fun t _ x => by
          rw [hmem]
          exact ⟨fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩, fun ⟨y, hy, e⟩ => ⟨y, hy, e.symm⟩⟩) n
        ((B.chart X₀ n).symm z)
      simpa [SphereTheory.act] using h
    rw [← funext key]
    exact (B.act σ _ X₀ X hX n).bijective

end KhovanovStudies.RingMachine

end
