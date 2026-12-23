/-
The pairing of maps to the circle carried from one open subset of a surface to another.
-/
import Canon.Lemmas.Manifold.Integral.Properties
import Canon.Lemmas.Manifold.Integral.TransferEmbedding
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Pairing

/-!
# Transfer of the pairing

Let an injective local diffeomorphism carry a connected open subset of a closed oriented surface to
another one.  The pairings of maps to the circle that correspond to each other, the second of which
is `1` outside a compact part of the subset, agree up to a sign that does not depend on the maps.

## Main results

* `FurtherProofs.PropertyP.exists_sign_circlePairing`
-/

noncomputable section

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {f f' b : S → ℂ} {m : S → S} {s : S}

/-- The value of the angular form. -/
theorem angularForm_apply_eq (v : Fin 1 → TangentSpace (𝓡 2) s)
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ} (hD : mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f s = D) :
    angularForm (𝓡 2) f s v = (2 * Real.pi)⁻¹ * (starRingEnd ℂ (f s) * D (v 0)).im := by
  subst hD
  rfl

/-- The angular form of a composite is the pull-back. -/
theorem angularForm_comp (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f' (m s))
    (hm : MDifferentiableAt (𝓡 2) (𝓡 2) m s) (h : f =ᶠ[𝓝 s] f' ∘ m) :
    angularForm (𝓡 2) f s = pullback (𝓡 2) (𝓡 2) m (angularForm (𝓡 2) f') s := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, angularForm_apply_eq v (h.mfderiv_eq.trans (mfderiv_comp s hf hm)),
    angularForm_apply_eq (s := m s) _ rfl, h.self_of_nhds]
  rfl

/-- The product of the angular forms vanishes where the second map is constant. -/
theorem angularWedge_eq_zero (h : b =ᶠ[𝓝 s] fun _ => 1) : angularWedge f b s = 0 := by
  have h1 : angularForm (𝓡 2) b s = 0 := ContinuousAlternatingMap.ext fun v => by
    rw [angularForm_apply_eq (D := 0) v (h.mfderiv_eq.trans mfderiv_const)]
    show (2 * Real.pi)⁻¹ * (starRingEnd ℂ (b s) * 0).im = 0
    simp
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  change wedgeOne (𝓡 2) _ _ _ s _ = 0
  rw [wedgeOne_apply_one, h1]
  simp

variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- Reversing the orientation changes the sign of the pairing. -/
theorem circlePairing_neg_orientation (o : Manifold.Orientation (𝓡 2) S) :
    circlePairing (-o) f b = -circlePairing o f b := by
  have h : 2 = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  rw [circlePairing, circlePairing, integral, integral, dif_pos h, dif_pos h]
  exact chartSum_neg_orientation _ o _ h _ _ _ id

/-- **Transfer of the pairing.**  An injective local diffeomorphism of a connected open set carries
the pairing of maps to the circle, the second of which is `1` outside a compact part of the set, up
to a sign. -/
theorem exists_sign_circlePairing (o : Manifold.Orientation (𝓡 2) S) {Ω K : Set S}
    (hΩ : IsOpen Ω) (hΩ' : IsPreconnected Ω)
    (hm : ∀ s ∈ Ω, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ m s) (hinj : InjOn m Ω) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ ε : ℝ, |ε| = 1 ∧ ∀ {f f' b b' : S → ℂ},
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f → (∀ s, ‖f s‖ = 1) → ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b →
      (∀ s, ‖b s‖ = 1) → ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f' → (∀ s, ‖f' s‖ = 1) →
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b' → (∀ s, ‖b' s‖ = 1) →
      (∀ s ∈ Ω, f s = f' (m s) ∧ b s = b' (m s)) → (∀ s ∉ K, b =ᶠ[𝓝 s] fun _ => 1) →
      (∀ s ∉ m '' K, b' =ᶠ[𝓝 s] fun _ => 1) → circlePairing o f b = ε * circlePairing o f' b' := by
  have key : ∀ o' : Manifold.Orientation (𝓡 2) S, (∀ s ∈ Ω, o.PreservesAt o' m s) →
      ∀ {f f' b b' : S → ℂ}, ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f → (∀ s, ‖f s‖ = 1) →
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b → (∀ s, ‖b s‖ = 1) → ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f' →
      (∀ s, ‖f' s‖ = 1) → ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b' → (∀ s, ‖b' s‖ = 1) →
      (∀ s ∈ Ω, f s = f' (m s) ∧ b s = b' (m s)) → (∀ s ∉ K, b =ᶠ[𝓝 s] fun _ => 1) →
      (∀ s ∉ m '' K, b' =ᶠ[𝓝 s] fun _ => 1) → circlePairing o f b = circlePairing o' f' b' := by
    intro o' ho f f' b b' hf hf1 hb hb1 hf' hf1' hb' hb1' h hbK hbK'
    refine integral_eq_integral_of_injOn o o' hΩ hK hKΩ
      (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (fun s hs => (hm s hs).contMDiffAt.contMDiffWithinAt) hinj ho
      (isSmoothForm_angularWedge hf' hf1' hb' hb1') (fun s hs => ?_)
      (fun s hs => angularWedge_eq_zero (hbK s hs)) fun s hs => angularWedge_eq_zero (hbK' s hs)
    have h1 : f =ᶠ[𝓝 s] f' ∘ m := eventually_of_mem (hΩ.mem_nhds hs) fun y hy => (h y hy).1
    have h2 : b =ᶠ[𝓝 s] b' ∘ m := eventually_of_mem (hΩ.mem_nhds hs) fun y hy => (h y hy).2
    have hms := (hm s hs).mdifferentiableAt (by simp)
    rw [angularWedge, angularWedge, pullback_wedgeOne]
    exact congrArg₂ (wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ))
      (angularForm_comp (hf'.mdifferentiableAt (by simp)) hms h1)
      (angularForm_comp (hb'.mdifferentiableAt (by simp)) hms h2)
  rcases o.forall_preservesAt_or_forall_neg o (by simp) hΩ' hm with h | h
  · exact ⟨1, abs_one, fun hf hf1 hb hb1 hf' hf1' hb' hb1' h1 h2 h3 =>
      (key o h hf hf1 hb hb1 hf' hf1' hb' hb1' h1 h2 h3).trans (one_mul _).symm⟩
  · exact ⟨-1, by simp, fun hf hf1 hb hb1 hf' hf1' hb' hb1' h1 h2 h3 =>
      (key (-o) h hf hf1 hb hb1 hf' hf1' hb' hb1' h1 h2 h3).trans
        ((circlePairing_neg_orientation o).trans (neg_one_mul _).symm)⟩

end FurtherProofs.PropertyP

end
