/-
The Hodge decomposition of one-forms on closed framed three-manifolds, with a bound.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.KernelGap
import Canon.Lemmas.Manifold.FrameHodge.Harmonic

/-!
# The Hodge decomposition with a bound

A smooth one-form on a closed three-manifold with a frame is the sum of the differential of a smooth
function, a harmonic form and a smooth form which is bounded in square mean by the exterior
derivative.

## Main results

* `FurtherProofs.MonopoleKnot.exists_hodge_le`: the decomposition.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Manifold.FrameHodge
open SeibergWitten (imQCLM)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)

/-- A form which is a curl is bounded in square mean by its own curl. -/
private theorem exists_frameCurl_le : ∃ C, ∀ c : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c →
    let b : M → Fin 3 → ℝ := fun x k => frameCurl he (fun i y => c y i) k x
    ∫ x, ∑ k, b x k ^ 2 ∂frameVolume e ≤
      C * ∫ x, ∑ k, frameCurl he (fun i y => b y i) k x ^ 2 ∂frameVolume e := by
  have hcs := completeSpace_frameSobolevJets (V := ℍ[ℝ]) he
  obtain ⟨C, -, hC⟩ := FarTopology.InstantonClosed.exists_norm_le_of_orthogonal_ker
    (compactResolvent_signatureLp he)
  refine ⟨C ^ 2, fun c hc => ?_⟩
  intro b
  have hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b := contMDiff_frameCurl_pi he hc
  have hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => imQCLM (b x) := contMDiff_imQCLM hb
  have h := hC (smoothJet he hq) fun v hv => by
    obtain ⟨p, hp, hvp, hSp⟩ := exists_contMDiff_ae_eq_of_weak he
      (h := fun x => (v.1 x).1) (k := fun _ => (0 : ℍ[ℝ]))
      ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℍ[ℝ])).comp_memLp' (Lp.memLp v.1))
      contMDiff_const fun φ hφ => by
        rw [← integral_inner_signatureAt he v hφ]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_signatureLp he v, Lp.coeFn_zero ℍ[ℝ] 2 (frameVolume e)] with x h1 h2
        rw [← h1, hv, h2, Pi.zero_apply]
    have hh := (frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hp hSp).2
    rw [L2.inner_def, ← integral_sum_frameCurl_mul_eq_zero he hc
      (contMDiff_and_signature_eq_zero hh).1 ((mem_harmonicForms he).1 hh).2.1]
    refine integral_congr_ae ?_
    filter_upwards [hvp, SeibergWitten.coeFn_jetValue he v,
      SeibergWitten.coeFn_jetValue he (smoothJet he hq), coeFn_smoothJet he hq] with x h1 h2 h3 h4
    rw [h2, h3, h4, h1, inner_eq_coord]
    simp [b, mul_comm]
  have hL : ‖SeibergWitten.jetValue he ℍ[ℝ] (smoothJet he hq)‖ ^ 2 =
      ∫ x, ∑ k, b x k ^ 2 ∂frameVolume e := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [SeibergWitten.coeFn_jetValue he (smoothJet he hq), coeFn_smoothJet he hq]
      with x h1 h2
    rw [h1, h2, inner_eq_coord]
    simp [sq]
  have hR : ‖signatureLp he (smoothJet he hq)‖ ^ 2 =
      ∫ x, ∑ k, frameCurl he (fun i y => b y i) k x ^ 2 ∂frameVolume e := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [signatureLp_smoothJet he hq] with x h1
    rw [h1, signature_imQCLM he (hb.mdifferentiableAt (by simp)), inner_mk,
      codifferential_frameCurl he hc]
    simp [sq]
  rw [← hL, ← hR, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

/-- **The Hodge decomposition** of one-forms, with a bound. -/
theorem exists_hodge_le : ∃ C, ∀ a : M → Fin 3 → ℝ, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
    ∃ (f : M → ℝ) (h b : M → Fin 3 → ℝ), ContMDiff I 𝓘(ℝ) ∞ f ∧ h ∈ harmonicForms he ∧
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b ∧ (∀ x k, a x k = frameDeriv e k f x + h x k + b x k) ∧
        ∫ x, ∑ k, b x k ^ 2 ∂frameVolume e ≤
          C * ∫ x, ∑ k, frameCurl he (fun i y => a y i) k x ^ 2 ∂frameVolume e := by
  obtain ⟨C, hC⟩ := exists_frameCurl_le he
  refine ⟨C, fun a ha => ?_⟩
  obtain ⟨p, q, hp, hq, hSq, hpq⟩ :=
    exists_signature_decomposition_smooth he (y := fun x => imQCLM (a x)) (contMDiff_imQCLM ha)
  obtain ⟨-, hh⟩ := frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hq hSq
  have hf : ContMDiff I 𝓘(ℝ) ∞ fun y => reCoord (p y) := reCoord.contMDiff.comp hp
  have hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => imCoords (p x) := imCoords.contMDiff.comp hp
  set b : M → Fin 3 → ℝ := fun x k => frameCurl he (fun i y => imCoords (p y) i) k x
  have hb : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ b := contMDiff_frameCurl_pi he hc
  have hsum (x : M) (k : Fin 3) : a x k =
      frameDeriv e k (fun y => reCoord (p y)) x + imCoords (q x) k + b x k := by
    have h1 := congrArg (imCoord k) (hpq x)
    rw [map_add, imCoord_signature he (hp.mdifferentiableAt (by simp)), imCoord_imQCLM] at h1
    rw [← h1]
    exact add_right_comm _ _ _
  refine ⟨_, _, b, hf, hh, hb, hsum, (hC _ hc).trans_eq ?_⟩
  -- the other parts are closed
  have hcurl (k : Fin 3) (x : M) :
      frameCurl he (fun i y => b y i) k x = frameCurl he (fun i y => a y i) k x := by
    have hd := contMDiff_frameDeriv_pi he hf
    have hm {c : M → Fin 3 → ℝ} (hc : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ c) :
        MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQCLM (c y)) x :=
      (contMDiff_imQCLM hc).mdifferentiableAt (by simp)
    have h1 : (fun y => imQCLM (a y)) = ((fun y => imQCLM fun k => frameDeriv e k
        (fun y => reCoord (p y)) y) + fun y => imQCLM (imCoords (q y))) + fun y => imQCLM (b y) :=
      funext fun y => by
        rw [Pi.add_apply, Pi.add_apply, ← map_add, ← map_add]
        exact congrArg _ (funext (hsum y))
    have h2 := congrArg (imCoord k) (signature_add he
      ((hm hd).add (hm (contMDiff_and_signature_eq_zero hh).1)) (hm hb))
    rw [← h1, signature_add he (hm hd) (hm (contMDiff_and_signature_eq_zero hh).1),
      (contMDiff_and_signature_eq_zero hh).2 x,
      signature_imQCLM he (ha.mdifferentiableAt (by simp)),
      signature_imQCLM he (hd.mdifferentiableAt (by simp)),
      signature_imQCLM he (hb.mdifferentiableAt (by simp))] at h2
    simpa [frameCurl_frameDeriv he hf] using h2.symm
  exact congrArg (C * ·) (integral_congr_ae (ae_of_all _ fun x =>
    Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) (hcurl k x)))

end FurtherProofs.MonopoleKnot
