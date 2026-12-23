/-
Links carried along with a moving ball.
-/
import Canon.Lemmas.Lasagna.GlTwo.Ball.Natural
import Canon.Lemmas.Lasagna.GlTwo.Ball.Union

/-!
# Carrying a link with a ball

Along a path of balls the similarities from the first ball carry a link.  A link at the end has a
start, the track between them has an isomorphism as its map, and it stays inside the moving ball
if the link is inside the last one.

## Main definitions and results

* `Lasagna.GlTwo.carryBall`: the similarities;
* `SphereTheory.exists_carry_track`: starts and tracks.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

variable {o : ℝ → R3} {ρ : ℝ → ℝ}

/-- The similarity from the ball at time `0` to that at time `u`. -/
def carryBall (o : ℝ → R3) (ρ : ℝ → ℝ) (u : ℝ) (y : R3) : R3 := o u + (ρ u / ρ 0) • (y - o 0)

theorem carryBall_zero (hpos : ∀ t, 0 < ρ t) (y : R3) : carryBall o ρ 0 y = y := by
  simp [carryBall, div_self (hpos 0).ne']

theorem norm_carryBall_sub (hpos : ∀ t, 0 < ρ t) (u : ℝ) (y : R3) :
    ‖carryBall o ρ u y - o u‖ = ρ u / ρ 0 * ‖y - o 0‖ := by
  rw [carryBall, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg (div_nonneg (hpos u).le (hpos 0).le)]

theorem carryBall_mem_ball (hpos : ∀ t, 0 < ρ t) (u : ℝ) (y : R3) :
    carryBall o ρ u y ∈ ball (o u) (ρ u) ↔ y ∈ ball (o 0) (ρ 0) := by
  rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, norm_carryBall_sub hpos, div_mul_eq_mul_div,
    div_lt_iff₀ (hpos 0), mul_lt_mul_iff_right₀ (hpos u)]

/-- The carrying similarities seen from the end. -/
theorem carryBall_eq_end (hpos : ∀ t, 0 < ρ t) (u : ℝ) (y : R3) :
    carryBall o ρ u y = o u + (ρ u / ρ 1) • (carryBall o ρ 1 y - o 1) := by
  simp only [carryBall, add_sub_cancel_left, smul_smul]
  congr 2
  have := (hpos 1).ne'
  field_simp

/-- The motion of space by the carrying similarities. -/
def carryMotion (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ) (hpos : ∀ t, 0 < ρ t) :
    SpaceMotion ℝ where
  toFun := carryBall o ρ
  contDiff' := (ho.comp contDiff_fst).add
    (((hρ.comp contDiff_fst).div_const _).smul (contDiff_snd.sub contDiff_const))
  injective' u := fun x y h => sub_left_injective
    (smul_right_injective _ (div_pos (hpos u) (hpos 0)).ne' (add_left_cancel h))
  fderiv_injective' u x := by
    have h : HasFDerivAt (carryBall o ρ u) ((ρ u / ρ 0) • ContinuousLinearMap.id ℝ R3) x :=
      (((hasFDerivAt_id x).sub_const (o 0)).const_smul (ρ u / ρ 0)).const_add (o u)
    rw [h.fderiv]
    exact fun a b e => smul_right_injective R3 (div_pos (hpos u) (hpos 0)).ne' e

theorem spaceDet_carryMotion_pos (ho : ContDiff ℝ ∞ o) (hρ : ContDiff ℝ ∞ ρ)
    (hpos : ∀ t, 0 < ρ t) (u : ℝ) (y : R3) :
    0 < spaceDet ((Motion.ofSpaceMotion (carryMotion ho hρ hpos)).spaceDeriv (u, y)) := by
  rw [spaceDet_eq_det, Motion.spaceDeriv_eq_fderiv _ (mem_univ _)]
  have h : HasFDerivAt (carryBall o ρ u) ((ρ u / ρ 0) • ContinuousLinearMap.id ℝ R3) y :=
    (((hasFDerivAt_id y).sub_const (o 0)).const_smul (ρ u / ρ 0)).const_add (o u)
  show 0 < LinearMap.det ((fderiv ℝ (carryBall o ρ u) y : R3 →L[ℝ] R3) : R3 →ₗ[ℝ] R3)
  rw [h.fderiv, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id,
    LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_pos (div_pos (hpos u) (hpos 0)) _

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)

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

end Lasagna.GlTwo

end
