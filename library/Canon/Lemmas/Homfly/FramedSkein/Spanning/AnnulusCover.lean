/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Goldman.Diagram.System
import Canon.Lemmas.Skein.ChebyshevFrobenius.TubeTwist
import Canon.Lemmas.Skein.LensSpace.Shell
import Canon.Lemmas.Skein.Shadow.Lift

/-!
# The covering of the thickened annulus by `ℝ³`

The covering `Skein.Lens.solidCover (2 π)`, `x ↦ ((exp (2 π i x₀), x₁), x₂)`, of the thickened
annulus has the integer multiples of the first basis vector as deck group; bands and closed curves
lift to it.

## Main results

* `Homfly.FramedAnnulus.isLatticeCover_solidCover`: the covering is a lattice cover.
* `Homfly.FramedAnnulus.exists_isBandFamilyMod_of_solidCover`: families of bands lift.
* `Homfly.FramedAnnulus.exists_lift`: a closed curve on the annulus lifts.
-/

open Set Function Skein Real
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.FramedAnnulus

open Skein.Lens (solidCover solidCover_apply)
open KCF (axisLattice mem_axisLattice_iff)

/-- The covering of the thickened annulus has the lattice of the axis as deck group. -/
theorem isLatticeCover_solidCover :
    IsLatticeCover (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (solidCover (2 * π)) axisLattice := by
  refine ⟨Lens.contMDiff_solidCover _, fun x =>
    injective_mfderiv_of_preserves (Lens.preserves_solidCover Real.two_pi_pos) x,
    fun _ => BoundarylessManifold.isInteriorPoint, fun x y => ?_⟩
  simp only [solidCover_apply, Prod.mk.injEq, Circle.exp_eq_exp, mem_axisLattice_iff,
    PiLp.sub_apply]
  constructor
  · rintro ⟨⟨⟨m, hm⟩, h1⟩, h2⟩
    refine ⟨m, mul_left_cancel₀ Real.two_pi_pos.ne' ?_, sub_eq_zero.2 h1, sub_eq_zero.2 h2⟩
    linarith
  · rintro ⟨m, hm, h1, h2⟩
    exact ⟨⟨⟨m, by linear_combination (2 * π) * hm⟩, sub_eq_zero.1 h1⟩, sub_eq_zero.1 h2⟩

/-- Two points over one point of the thickened annulus differ by an integer along the axis. -/
theorem exists_int_of_solidCover_eq {x y : EuclideanSpace ℝ (Fin 3)}
    (h : solidCover (2 * π) x = solidCover (2 * π) y) :
    (∃ m : ℤ, x 0 = y 0 + m) ∧ x 1 = y 1 ∧ x 2 = y 2 := by
  obtain ⟨m, hm, h1, h2⟩ := mem_axisLattice_iff.1 ((isLatticeCover_solidCover.2.2.2 x y).1 h)
  simp only [PiLp.sub_apply] at hm h1 h2
  exact ⟨⟨m, by linarith⟩, by linarith, by linarith⟩

/-- Every family of bands of the thickened annulus lifts to a family of bands modulo the axis. -/
theorem exists_isBandFamilyMod_of_solidCover {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    ∃ b' : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsBandFamilyMod axisLattice b' ∧ ∀ i p, solidCover (2 * π) (b' i p) = b i p := by
  choose θ hθ hθ' using fun i => exists_contDiff_circleExp_eq (hb.1 i).fst.fst
  have hcov : ∀ i p, solidCover (2 * π) !₂[θ i p / (2 * π), (b i p).1.2, (b i p).2] = b i p := by
    intro i p
    simp [solidCover_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ']
  refine ⟨_, isLatticeCover_solidCover.isBandFamilyMod_of_isBandFamily
    (b := fun i p => !₂[θ i p / (2 * π), (b i p).1.2, (b i p).2]) (fun i => ?_) ?_, hcov⟩
  · exact Skein.contDiff_vec3 ((hθ i).div_const _) (contMDiff_iff_contDiff.1 (hb.1 i).fst.snd)
      (contMDiff_iff_contDiff.1 (hb.1 i).snd)
  · rwa [funext fun i => funext fun p => hcov i p]

/-- A closed curve on the annulus has a lift, which advances by its winding number `k`. -/
theorem exists_lift {c : ℝ → Circle × ℝ}
    (hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ c) (hper : Periodic c 1) :
    ∃ (k : ℤ) (u : ℝ → ℝ), ContDiff ℝ ∞ u ∧ (∀ t, u (t + 1) = u t + k) ∧
      ∀ t, Circle.exp (2 * π * u t) = (c t).1 := by
  obtain ⟨θ, hθ, hθ'⟩ := exists_contDiff_circleExp_eq
    (f := fun q : ℝ × ℝ => (c q.1).1) ((hc.comp contDiff_fst.contMDiff).fst)
  set L : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => !₂[θ q / (2 * π), 0, 0] with hL
  obtain ⟨g, hg, hgp⟩ := isLatticeCover_solidCover.exists_period (f := L)
    (Skein.contDiff_vec3 (hθ.div_const _) contDiff_const contDiff_const).continuous
    fun s t => (isLatticeCover_solidCover.2.2.2 _ _).1 (by
      simp [hL, solidCover_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ', hper s])
  obtain ⟨k, hk, -, -⟩ := mem_axisLattice_iff.1 hg
  refine ⟨k, fun t => θ (t, 0) / (2 * π),
    (hθ.comp (contDiff_id.prodMk contDiff_const)).div_const _, fun t => ?_, fun t => ?_⟩
  · simpa [hL, hk] using congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) (hgp (t, 0))
  · rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hθ']

/-- An immersed curve with stationary second coordinate has a moving lift. -/
theorem deriv_lift_ne_zero {c : ℝ → Circle × ℝ}
    (hc : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ c) {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hlift : ∀ t, Circle.exp (2 * π * u t) = (c t).1) {t : ℝ}
    (hv : Goldman.pathVelocity ((𝓡 1).prod 𝓘(ℝ, ℝ)) c t ≠ 0) :
    deriv u t ≠ 0 ∨ deriv (fun x => (c x).2) t ≠ 0 := by
  by_contra h
  obtain ⟨h1, h2⟩ := not_or.1 h
  rw [not_not] at h1 h2
  refine hv ?_
  have hd : HasDerivAt (fun x => 2 * π * u x) (0 : ℝ) t := by
    simpa [h1] using ((hu.differentiable (by simp) t).hasDerivAt).const_mul (2 * π)
  have e1 := (Manifold.mdifferentiableAt_circleExp (2 * π * u t)).hasMFDerivAt.comp t
    hd.hasFDerivAt.hasMFDerivAt
  rw [show Circle.exp ∘ (fun x => 2 * π * u x) = fun x => (c x).1 from funext hlift] at e1
  have e2 := (((contMDiff_iff_contDiff.1 hc.snd).differentiable (by simp) t).hasDerivAt
    ).hasFDerivAt.hasMFDerivAt
  rw [h2] at e2
  have e := e1.prodMk e2
  rw [Goldman.pathVelocity, show c = fun x => ((c x).1, (c x).2) from rfl, e.mfderiv]
  refine Prod.ext ?_ ?_
  · show (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (2 * π * u t))
      ((ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) (1 : ℝ)) = 0
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_zero]
    exact map_zero _
  · show (ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ)) (1 : ℝ) = 0
    simp

/-- At a double point of a diagram on the annulus one branch moves across the annulus. -/
theorem deriv_ne_zero_of_double {n : ℕ} {γ : Fin n → ℝ → Circle × ℝ}
    (h : Goldman.IsDiagram ((𝓡 1).prod 𝓘(ℝ, ℝ)) γ) {i j : Fin n} {t t' : ℝ}
    (he : γ i t = γ j t') (hne : ¬ Goldman.SameParam i t j t') :
    deriv (fun x => (γ i x).2) t ≠ 0 ∨ deriv (fun x => (γ j x).2) t' ≠ 0 := by
  have hsnd : ∀ i t, (Goldman.pathVelocity ((𝓡 1).prod 𝓘(ℝ, ℝ)) (γ i) t).2 =
      deriv (fun x => (γ i x).2) t := fun i t => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) (γ i) t :=
      (h.contMDiff i).mdifferentiableAt (by simp)
    rw [Goldman.pathVelocity, ← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv,
      show (fun x => (γ i x).2) = Prod.snd ∘ γ i from rfl,
      mfderiv_comp t mdifferentiableAt_snd hd, mfderiv_snd]
    rfl
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  rw [not_not, ← hsnd] at h1 h2
  have hli := h.transverse i t j t' he hne
  set v := Goldman.pathVelocity ((𝓡 1).prod 𝓘(ℝ, ℝ)) (γ i) t with hv
  set w := Goldman.pathVelocity ((𝓡 1).prod 𝓘(ℝ, ℝ)) (γ j) t' with hw
  obtain ⟨-, h0⟩ := LinearIndependent.pair_iff.1 hli (w.1 0) (-v.1 0)
    (Prod.ext (PiLp.ext fun l => by
      fin_cases l
      simp only [Fin.zero_eta, Prod.fst_add, Prod.smul_fst, Prod.fst_zero, PiLp.add_apply,
        PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      ring) (by simp [h1, h2]))
  exact hli.ne_zero 0 (Prod.ext (PiLp.ext fun l => by
    fin_cases l
    simpa using h0) (by simpa using h1))

end Homfly.FramedAnnulus
