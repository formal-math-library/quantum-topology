/-
The fibre of a map made constant on a side by turning it forwards.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.FibreFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.SwapBand
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Data
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Maps made constant on a side by turning forwards

A map `E` that turns outside a side is made constant on the side by turning it in a band.  If it is
turned forwards, then the map stays regular on the way, so the fibre does not change.

## Main results

* `MonopoleKnot.Sides.IsSwapBand.complexity_neg_one`
-/

open Set Filter Function Topology
open scoped Manifold ContDiff Real
open Canon.Sutured (rateAlong turnRate rateAlong_add rateAlong_const rateAlong_mul
  rateAlong_real_comp)
open Complex (exp I)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {h X : N → ℝ} {E : N → ℂ} {ρ : ℝ → ℝ} {δ η M : ℝ} {Φ : ℝ → N → N}
  {V : (x : N) → TangentSpace (𝓡 3) x}

/-- **A map that is turned forwards keeps its complexity.** -/
theorem IsSwapBand.complexity_neg_one (B : IsSwapBand h X E ρ δ η M Φ V) (H : TurnsOutside h E) :
    complexity (swapped h X E ρ fun _ => -1) = complexity E := by
  let A : ℝ → N → ℝ := fun t x => t * π + -t * (ρ (h x) * (π + X x))
  let F : ℝ → N → ℂ := fun t x => E x * exp (A t x * I)
  have hδ := B.pos
  have hh := H.isCompactSide.contMDiff
  have h0 : F 0 = E := funext fun x => by simp [F, A]
  have h1 : F 1 = swapped h X E ρ fun _ => -1 := funext fun x => by
    by_cases hx : h x ≤ 0
    · simp only [F, A, swapped, if_pos hx]
      rw [show ((1 * π + -1 * (ρ (h x) * (π + X x)) : ℝ) : ℂ) * I =
        π * I + (ρ (h x) * (π * -1 - X x) : ℝ) * I by push_cast; ring, Complex.exp_add,
        Complex.exp_pi_mul_I]
      ring
    · have hx' := not_le.1 hx
      simp only [F, A, swapped, if_neg hx]
      rw [B.eq_one _ hx'.le, (B.apply_eq x
          (neg_le_iff_add_nonneg.2 (add_pos (not_le.1 hx) hδ).le)).2, neg_mul, ← Complex.exp_add,
        ← add_mul, ← Complex.ofReal_add, show X x + (1 * π + -1 * (1 * (π + X x))) = 0 by ring,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (uncurry A) :=
    (contMDiff_fst.mul contMDiff_const).add (contMDiff_fst.neg.mul (((B.contDiff.contMDiff.comp
      hh).comp contMDiff_snd).mul (contMDiff_const.add (B.contMDiff_angle.comp contMDiff_snd))))
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (uncurry F) :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp ((H.contMDiff.comp contMDiff_snd).prodMk_space
      ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp.contMDiff.comp hA))
  have hn : ∀ t x, ‖F t x‖ = 1 := fun t x => by
    rw [norm_mul, H.norm_eq_one, Complex.norm_exp_ofReal_mul_I, one_mul]
  obtain ⟨e⟩ := nonempty_homeomorph_fibre hF hn fun t ht x hx => by
    have hdh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x := hh.mdifferentiableAt (by simp)
    have hdX : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) X x := B.contMDiff_angle.mdifferentiableAt (by simp)
    have hdρ : DifferentiableAt ℝ ρ (h x) := B.contDiff.differentiable (by simp) _
    have hdA : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (A t) x :=
      (hA.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    have hρh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => ρ (h y)) x :=
      hdρ.mdifferentiableAt.comp x hdh
    have hXπ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => π + X y) x :=
      mdifferentiableAt_const.add hdX
    have hrate : ∀ v : EuclideanSpace ℝ (Fin 3), turnRate (fun _ => v) (F t) x =
        turnRate (fun _ => v) E x - t * (ρ (h x) * rateAlong (fun _ => v) X x +
          (π + X x) * (deriv ρ (h x) * rateAlong (fun _ => v) h x)) := fun v => by
      have h2 := turnRate_mul (X := fun _ => v) (H.contMDiff.mdifferentiableAt (x := x) (by simp))
        (F := fun y => exp (A t y * I)) ((Complex.ofRealCLM.contDiff.mul
          contDiff_const).cexp.contMDiff.mdifferentiableAt (n := ∞) (by simp) |>.comp x hdA)
        (H.norm_eq_one x) (Complex.norm_exp_ofReal_mul_I _)
      have h3 := rateAlong_add (fun _ => v) (u := fun _ => t * π)
        (v := fun y => -t * (ρ (h y) * (π + X y))) mdifferentiableAt_const
        (mdifferentiableAt_const.mul (hρh.mul hXπ))
      have h4 := rateAlong_mul (fun _ => v) (u := fun _ => -t) (v := fun y => ρ (h y) * (π + X y))
        mdifferentiableAt_const (hρh.mul hXπ)
      have h5 := rateAlong_add (fun _ => v) (u := fun _ => π) mdifferentiableAt_const hdX
      rw [h2, turnRate_exp hdA, h3, h4, rateAlong_mul _ hρh hXπ, h5, rateAlong_real_comp _ hdρ hdh]
      simp only [rateAlong_const]
      ring
    rcases le_or_gt (h x) (-δ) with h2 | h2
    · -- away from the band the map is turned by a constant
      obtain ⟨v, hv, -⟩ := H.exists_turn x (h2.trans (neg_nonpos.2 hδ.le))
      have h3 : deriv ρ (h x) = 0 := IsLocalMin.deriv_eq_zero (.of_forall fun s => by
        rw [B.eq_zero _ h2]
        exact (B.mem_Icc s).1)
      exact ⟨v, by rw [hrate, h3, B.eq_zero _ h2]; simpa using hv.ne'⟩
    · obtain ⟨hX, hE⟩ := B.apply_eq x h2.le
      obtain ⟨hX1, hX2⟩ := abs_lt.1 hX
      obtain ⟨hρ0, hρ1⟩ := B.mem_Icc (h x)
      have h3 : ∀ s : ℝ, E x * exp (s * I) = -exp ((X x + s : ℝ) * I) := fun s => by
        rw [hE, Complex.ofReal_add, add_mul, Complex.exp_add, neg_mul]
      obtain ⟨θ, hθ⟩ : ∃ θ, θ = X x + A t x := ⟨_, rfl⟩
      have h4 : θ = (1 - t * ρ (h x)) * X x + t * (1 - ρ (h x)) * π := by
        rw [hθ]
        simp only [A]
        ring
      have hα : 0 ≤ 1 - t * ρ (h x) := sub_nonneg.2 ((mul_le_of_le_one_left hρ0 ht.2).trans hρ1)
      have hβ : 0 ≤ t * (1 - ρ (h x)) := mul_nonneg ht.1 (sub_nonneg.2 hρ1)
      have hπ := Real.pi_pos
      have hγ : 0 ≤ t * ρ (h x) := mul_nonneg ht.1 hρ0
      have hpos : ∀ a > 0, 0 < (1 - t * ρ (h x)) * a + t * ρ (h x) * (π / 2) := fun a ha => by
        rcases hα.eq_or_lt with h5 | h5
        · rw [← h5, show t * ρ (h x) = 1 from le_antisymm (sub_nonneg.1 h5.le) (sub_nonpos.1 h5.ge)]
          linarith
        · positivity
      have hθ1 : -(π / 2) < θ := by
        nlinarith [hpos (X x + π / 2) (neg_lt_iff_pos_add.1 hX1), mul_nonneg hβ hπ.le]
      have hθ2 : θ < 3 * π / 2 := by
        nlinarith [hpos (π / 2 - X x) (sub_pos.2 hX2), mul_nonneg hγ hπ.le,
          mul_nonneg (sub_nonneg.2 ht.2) hπ.le]
      have h5 : θ = π := by
        change E x * exp (A t x * I) = 1 ∨ E x * exp (A t x * I) = I at hx
        rw [h3, ← hθ] at hx
        rcases hx with hx | hx
        · have h6 := congrArg Complex.re hx
          rw [Complex.neg_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, ← Real.cos_sub_pi,
            Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)] at h6
          exact sub_eq_zero.1 h6
        · have h6 := congrArg Complex.im hx
          rw [Complex.neg_im, Complex.exp_ofReal_mul_I_im, Complex.I_im, ← Real.cos_add_pi_div_two,
            Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)] at h6
          linarith
      -- the angle is positive in the band, where the map falls towards the side
      have hα' : 0 < 1 - t * ρ (h x) := hα.lt_of_ne' fun h6 => by
        rw [h6, zero_mul, zero_add, h5] at h4
        nlinarith [ht.1, ht.2]
      have hx0 : h x < 0 := by
        by_contra! h6
        rw [B.eq_one _ h6] at h4
        nlinarith [ht.1, ht.2]
      have hX0 : 0 ≤ X x := by
        by_contra! h6
        nlinarith [mul_pos_of_neg_of_neg h6 (neg_neg_of_pos hα'), ht.1, ht.2]
      obtain ⟨v, hv, hv'⟩ := B.exists_turn x (abs_le.2 ⟨h2.le, by linarith⟩)
      have h6 : turnRate (fun _ => v) E x = rateAlong (fun _ => v) X x := by
        have h7 : E =ᶠ[𝓝 x] fun y => -exp (X y * I) := by
          filter_upwards [hh.continuous.continuousAt.eventually_const_lt h2] with y hy
          exact (B.apply_eq y hy.le).2
        rw [turnRate_congr h7, turnRate_neg, turnRate_exp hdX]
      refine ⟨v, ne_of_gt ?_⟩
      rw [hrate, ← h6, hv', hE, Complex.neg_im, Complex.exp_ofReal_mul_I_im]
      have h7 : 0 ≤ t * ((π + X x) * (deriv ρ (h x) * Real.sin (X x))) :=
        mul_nonneg ht.1 (mul_nonneg (by linarith) (mul_nonneg B.monotone.deriv_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi hX0 (by linarith))))
      nlinarith [mul_pos hα' hv]
  rw [complexity, complexity, ← h1, ← h0]
  exact congrArg Neg.neg (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e).symm

end FurtherProofs.MonopoleKnot.Sides
