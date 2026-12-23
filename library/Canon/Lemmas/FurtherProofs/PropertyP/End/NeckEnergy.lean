/-
The charge of a solution bounds the energy of its gradient line on a neck.
-/
import Canon.Lemmas.TopologicalTheories.InstantonFloer.EnergyIdentity
import Canon.Lemmas.FurtherProofs.PropertyP.End.NeckLine
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Energy

/-!
# The energy of a solution on a neck

On a neck of a framed four-manifold let the perturbation be the gradient of a bounded function of
the connections on the slices.  Then a solution is there a gradient line whose energy is at most the
charge of the solution, up to a constant which depends only on the perturbation.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_energy_le`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed (formVelocity IsSmoothPath)
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N}
  {f : InstantonFloer.Closed.OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {O : Set ℝ}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  {P : InstantonFloer.Closed.PerturbationFamily f} {π : P.Element} {A : Fin 4 → M → ℍ[ℝ]}
  {Q : Perturbation (I := I) e q} {S : SliceTerm f.isFrame q}

/-- The charge off a set is bounded below by the norm of the perturbation. -/
theorem IsSolution.neg_le_setIntegral_chargeDensity (hA : IsSolution he Q A) {s : Set M} {K : ℝ}
    (hK : ∫ x in s, ∑ i, ‖Q.toFun A i x‖ ^ 2 ∂frameVolume e ≤ 2 * K) :
    -K ≤ ∫ x in s, chargeDensity he A x ∂frameVolume e := by
  have h1 : ∀ x, ∑ i, ‖Q.toFun A i x‖ ^ 2 = energyDensity he A x - 2 * chargeDensity he A x :=
    fun x => by
      rw [energyDensity_eq, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add i x), norm_neg]
  simp only [h1] at hK
  rw [integral_sub hA.integrable.integrableOn (hA.integrable_chargeDensity.const_mul 2).integrableOn,
    integral_const_mul] at hK
  have h2 : 0 ≤ ∫ x in s, energyDensity he A x ∂frameVolume e :=
    integral_nonneg fun x => energyDensity_nonneg he A x
  linarith

/-- **The energy on a neck.** -/
theorem IsProductPart.exists_energy_le (h : IsProductPart G f.toFun e O τ R j) (hO : IsOpen O)
    (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (hτ : Measurable τ) (hA : IsSolution he Q A)
    {a b : ℝ} (hab : a ≤ b) (habO : Icc a b ⊆ O)
    (hS : ∀ B, IsConnection (𝓡 3) q B → S.toFun B = P.gradient π B)
    (hQ : ∀ t ∈ Icc a b, ∀ i y, ∑ k, selfDualTurn (R y) i k • Q.toFun A k (j (t, y)) =
      S.toFun (fun i y => productForm R j A i.succ (t, y)) i y) {β K : ℝ}
    (hβ : ∀ B, IsConnection (𝓡 3) q B → |S.function B| ≤ β)
    (hK : ∫ x in (τ ⁻¹' Ioc a b)ᶜ, ∑ i, ‖Q.toFun A i x‖ ^ 2 ∂frameVolume e ≤ 2 * K) :
    ∃ (u : ℝ → N → ℍ[ℝ]) (C : ℝ → Fin 3 → N → ℍ[ℝ]), (∀ t, u t ∈ gaugeGroup (𝓡 3) q) ∧
      IsSmoothPath C ∧ (∀ t, IsConnection (𝓡 3) q (C t)) ∧
      (∀ t ∈ Icc a b, C (-t) =
        gaugeTransform f.toFun (u t) fun i y => productForm R j A i.succ (t, y)) ∧
      (∀ s ∈ Icc (-b) (-a), formVelocity C s = InstantonFloer.Closed.vectorField P π (C s)) ∧
      ∫ s in Icc (-b) (-a), InstantonFloer.Closed.l2Inner f (formVelocity C s) (formVelocity C s) ≤
        2 * Real.pi ^ 2 * charge he A + 2 * β + K := by
  have h0 : ∀ t ∈ Icc a b, ∀ i y,
      ∑ k, selfDualTurn (R y) i k • selfDualCurvature he A k (j (t, y)) +
        S.toFun (fun i y => productForm R j A i.succ (t, y)) i y = 0 := fun t hs i y => by
    rw [← hQ t hs, ← Finset.sum_add_distrib]
    simp only [← smul_add, hA.selfDualCurvature_add, smul_zero, Finset.sum_const_zero]
  have hc : ∀ t ∈ O, IsConnection (𝓡 3) q fun (i : Fin 3) y => productForm R j A i.succ (t, y) :=
    fun t hs => (h.isConnectionPath he ht ht' hA.isConnection (φ := fun _ => t) contDiff_const
      fun _ => hs).isConnection 0
  have hd (k x) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A k) x :=
    (hA.isConnection k).1.mdifferentiable (by simp) _
  obtain ⟨u, C, hu, hC, hC', h1⟩ := h.exists_gradientLine (P := P) (π := π) he ht ht'
    hA.isConnection hO habO fun t hs i y => by
      rw [← hS _ (hc t (habO hs)), h.selfDualCurvature_productForm f.isFrame he (p := (t, y))
        (habO hs) fun k => hd k _]
      exact h0 t hs i y
  refine ⟨u, C, hu, hC, hC', fun t hs => (h1 t hs).1, fun s hs => ?_, ?_⟩
  · have h2 := (h1 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).2.1
    rwa [neg_neg] at h2
  have h2 := h.integral_mixed_le (he := he) S hO ht ht' hτ (ρ := fun _ => 1) contDiff_const
    monotone_const hβ hA.isConnection hab habO zero_le_one fun t hs i y => by
      rw [one_smul]
      exact h0 t hs i y
  have h3 := hA.neg_le_setIntegral_chargeDensity hK
  have h4 : 2 * Real.pi ^ 2 * charge he A = ∫ x, chargeDensity he A x ∂frameVolume e := by
    rw [charge, mul_inv_cancel_left₀ (by positivity)]
  have h5 : ∫ s in Icc (-b) (-a),
      InstantonFloer.Closed.l2Inner f (formVelocity C s) (formVelocity C s) =
        ∫ t in a..b, ∫ y, ∑ i : Fin 3, ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame)
          (productForm R j A) 0 i.succ (t, y)‖ ^ 2 ∂frameVolume f.toFun := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_comp_neg]
    refine intervalIntegral.integral_congr fun t hs => ?_
    rw [uIcc_of_le hab] at hs
    simp only [InstantonFloer.Closed.l2Inner, real_inner_self_eq_norm_sq, (h1 t hs).2.2]
  rw [h5, h4, ← integral_add_compl (hτ measurableSet_Ioc) hA.integrable_chargeDensity]
  linarith

end FurtherProofs.PropertyP
