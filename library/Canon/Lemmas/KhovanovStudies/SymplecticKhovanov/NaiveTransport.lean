/-
No Hamiltonian flow of the plane undoes the contraction of rescaled transport.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Transport
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.FlowExact
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rescaled transport before its Liouville flow

Rescaled transport of a constant plane up to the time one, before its Liouville flow, contracts.
Hamiltonian flows preserve areas, so none carries it to a translation.

## Main results

* `KhovanovStudies.SymplecticKhovanov.not_translation_of_transport_time_one`.
-/

open Set Filter Metric EmbeddedKahler
open scoped Topology

namespace KhovanovStudies.SymplecticKhovanov

/-- The plane is the fibre of the map to a point. -/
theorem isRegularFibre_univ :
    SeidelSmith.IsRegularFibre (fun _ : ℂ => (0 : Fin 0 → ℂ)) univ where
  contDiff := contDiff_const
  differentiable := differentiable_const _
  surjective _ _ _ := ⟨0, Subsingleton.elim _ _⟩
  mem_iff _ := by simp

theorem mem_tangent_univ (y w : ℂ) : w ∈ tangent univ y :=
  (isRegularFibre_univ.mem_tangent_iff (mem_univ y)).2 (Subsingleton.elim _ _)

/-- **Transport of a constant plane, before its Liouville flow, is no translation**: not even after
a Hamiltonian flow. -/
theorem not_translation_of_transport_time_one {H : ℝ → ℂ → ℝ} {Ψ : ℝ → ℂ → ℂ}
    {R c σ : ℝ} {U : ℂ → ℝ → ℂ} (hR : 0 < R) (hc : R ^ 2 / 4 ≤ c)
    (hU : IsRescaledTransport (fun _ => (univ : Set ℂ)) c σ U)
    (hΨ : IsHamiltonianFlow (univ : Set ℂ) H Ψ) (v : ℂ) :
    ¬ ∀ y ∈ univ ∩ closedBall (0 : ℂ) R, Ψ 1 (U y 1) = y + v := by
  intro hy
  have hσ := hU.rescaling_pos
  have he : Real.exp (σ / 2) * Real.exp (-(σ / 2)) = 1 := by rw [← Real.exp_add]; simp
  -- the transport contracts
  have h1 : ∀ y ∈ closedBall (0 : ℂ) R, (Real.exp (σ / 2) : ℂ) * U y 1 = y := by
    intro y hy
    have hyc : ‖y‖ ^ 2 / 4 ≤ c := hc.trans' (by gcongr; exact mem_closedBall_zero_iff.1 hy)
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
        (fun r => (Real.exp (σ / 2 * r) : ℂ) * U y r) 0 (Icc 0 1) s := fun s hs => by
      obtain ⟨-, W, hW, ho⟩ := hU.isTransportLine y (mem_univ y) hyc s hs
      have hW' : W + ((σ / 2 : ℝ) : ℂ) • U y s = 0 :=
        inner_self_eq_zero.1 (ho _ (mem_tangent_univ _ _))
      refine (((hasDerivAt_id s).const_mul (σ / 2)).exp.ofReal_comp.hasDerivWithinAt.mul
        hW).congr_deriv ?_
      rw [eq_neg_of_add_eq_zero_left hW', smul_eq_mul]
      push_cast
      ring
    have h2 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C := 0)
      (fun _ _ => by simp) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    simpa [sub_eq_zero, hU.start y (mem_univ y) hyc] using h2
  -- so the flow expands near the origin
  have h2 : Ψ 1 =ᶠ[𝓝 0] fun a => Real.exp (σ / 2) • a + v := by
    filter_upwards [ball_mem_nhds (0 : ℂ) (mul_pos hR (Real.exp_pos (-(σ / 2))))] with a ha
    have hm : (Real.exp (σ / 2) : ℂ) * a ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      have h3 := mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 ha) (Real.exp_pos (σ / 2))
      linear_combination h3 + R * he
    have h3 : U ((Real.exp (σ / 2) : ℂ) * a) 1 = a :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (h1 _ hm)
    rw [← h3, hy _ ⟨mem_univ _, hm⟩, h3, Complex.real_smul]
  have h3 := (isRegularFibre_univ.isExactSymplectomorphism_flow hΨ.toIsExactHamiltonianIsotopy
    (right_mem_Icc.2 zero_le_one)).symplecticForm_map 0 (mem_univ 0) 1 (mem_tangent_univ _ _)
      Complex.I (mem_tangent_univ _ _)
  have h4 : HasFDerivAt (fun a : ℂ => Real.exp (σ / 2) • a + v)
      (Real.exp (σ / 2) • ContinuousLinearMap.id ℝ ℂ) 0 :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℂ)).fun_const_smul (Real.exp (σ / 2))).add_const v
  rw [fderivWithin_univ, h2.fderiv_eq, h4.fderiv] at h3
  simp [symplecticForm, ← sq, -Complex.ofReal_exp] at h3
  rcases h3 with h3 | h3 <;> linarith [Real.exp_pos (σ / 2)]

end KhovanovStudies.SymplecticKhovanov
