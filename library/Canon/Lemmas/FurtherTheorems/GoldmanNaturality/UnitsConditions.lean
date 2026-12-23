/-
The conditions of a symplectic structure that the faulty pairings satisfy.
-/
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.UnitsExamples

/-!
# Conditions satisfied by faulty pairings

The pairings `scaledPairing` and `jumpPairing` fail one condition of a symplectic structure each.
They satisfy the others.

## Main results

* `FurtherTheorems.GoldmanNaturality.exists_bilinForm_jumpPairing`,
  `FurtherTheorems.GoldmanNaturality.exists_closed_jumpPairing`: a discontinuous form can be
  nondegenerate, and closed on every smooth family.
* `FurtherTheorems.GoldmanNaturality.exists_bilinForm_scaledPairing`,
  `FurtherTheorems.GoldmanNaturality.exists_contDiffOn_scaledPairing`: a nondegenerate form can be
  smooth on every smooth family without being closed.
-/

open Filter Goldman Goldman.TorusLog groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.GoldmanNaturality

/-- The pairing that jumps is a nondegenerate alternating form on first cohomology. -/
theorem exists_bilinForm_jumpPairing (φ : Z2 × Signs →* ℝˣ) :
    ∃ β : LinearMap.BilinForm ℝ (H1 (unitsCoeff φ)), β.IsAlt ∧ β.Nondegenerate ∧
      ∀ u v : cocycles₁ (unitsCoeff φ), β (H1π _ u) (H1π _ v) = jumpPairing φ u v := by
  classical
  obtain ⟨β, h1, h2, h3⟩ := exists_bilinForm_pairSum φ (ι := Unit)
    (m := fun _ => if ∀ t : Signs, φ (1, t) = 1 then 2 else 1)
    (fun _ => by split_ifs <;> norm_num) (a := fun _ => (genA, 1)) (b := fun _ => (genB, 1))
    (x := fun _ γ => winding 0 γ.1) (y := fun _ γ => winding 1 γ.1)
    (fun _ γ δ => winding_mul 0 γ.1 δ.1) (fun _ γ δ => winding_mul 1 γ.1 δ.1)
    (by simp [winding]) (by simp [winding]) (by simp [winding]) (by simp [winding])
    fun f hf h γ => by
      have hs (t : Signs) : f (1, t) = 0 := by
        have h4 := hf (1, t) (1, t)
        have h5 := hf 1 1
        have h6 : (1, t) * (1, t) = (1 : Z2 × Signs) := Prod.ext (one_mul 1)
          (Multiplicative.toAdd.injective (Finsupp.ext fun n => CharTwo.add_self_eq_zero _))
        rw [h6] at h4
        simp only [mul_one] at h5
        linarith
      have h7 := additive_torus_eq_zero (f := fun γ => f (γ, 1)) (fun γ δ => by
        simpa using hf (γ, 1) (δ, 1)) (h ()).1 (h ()).2 γ.1
      have h8 := hf (γ.1, 1) (1, γ.2)
      rw [hs, h7] at h8
      simpa using h8
  refine ⟨β, h1, h2, fun u v => (h3 u v).trans ((pairSum_apply _ _ _ _ _).trans ?_)⟩
  rw [Fintype.sum_unique]
  simp only [jumpPairing, areaPairing]
  congr

/-- Along a continuous family the signs do not change. -/
theorem eventually_apply_signs_eq {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {V : Set P}
    (hV : IsOpen V) {ψ : P → Z2 × Signs →* ℝˣ}
    (hψ : ∀ γ, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ) ∞ (fun y => ψ y γ) V) {y : P} (hy : y ∈ V) :
    ∀ᶠ z in 𝓝 y, ∀ t : Signs, ψ z (1, t) = ψ y (1, t) := by
  obtain ⟨r, hr, hrV⟩ := Metric.isOpen_iff.1 hV y hy
  filter_upwards [Metric.ball_mem_nhds y hr] with z hz t
  have hsq (w : P) : ((ψ w (1, t) : ℝˣ) : ℝ) ^ 2 = 1 := by
    have h : ((1, t) : Z2 × Signs) ^ 2 = 1 := (sq _).trans (Prod.ext (one_mul 1)
      (Multiplicative.toAdd.injective (Finsupp.ext fun n => CharTwo.add_self_eq_zero _)))
    rw [← Units.val_pow_eq_pow_val, ← map_pow, h, map_one, Units.val_one]
  have hc : ContinuousOn (fun w => ((ψ w (1, t) : ℝˣ) : ℝ)) (Metric.ball y r) :=
    Units.continuous_val.comp_continuousOn ((hψ (1, t)).continuousOn.mono hrV)
  refine Units.ext ?_
  rcases (convex_ball y r).isPreconnected.eq_one_or_eq_neg_one_of_sq_eq hc
    fun w _ => hsq w with h | h
  · exact (h hz).trans (h (Metric.mem_ball_self hr)).symm
  · exact (h hz).trans (h (Metric.mem_ball_self hr)).symm

/-- The pairing that jumps is smooth and closed on every smooth family. -/
theorem exists_closed_jumpPairing {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {V : Set P} (hV : IsOpen V) {ψ : P → Z2 × Signs →* ℝˣ}
    (hψ : ∀ γ, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ) ∞ (fun y => ψ y γ) V) :
    ∃ η : P → P [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ η V ∧ (∀ y ∈ V, extDeriv η y = 0) ∧
      ∀ y ∈ V, ∀ a b, η y ![a, b] =
        jumpPairing (ψ y) (velocity 𝓘(ℝ, ℝ) fun t : ℝ => ψ (y + t • a))
          (velocity 𝓘(ℝ, ℝ) fun t : ℝ => ψ (y + t • b)) := by
  classical
  obtain ⟨η, hη, hd, hv⟩ := exists_closed_pair (a := ((genA, 1) : Z2 × Signs)) (b := (genB, 1))
    (Prod.ext (mul_comm genA genB) rfl) hV hψ
  let m (y : P) : ℝ := if ∀ t : Signs, ψ y (1, t) = 1 then 2 else 1
  have hm (y : P) (hy : y ∈ V) : (fun z => m z • η z) =ᶠ[𝓝 y] m y • η :=
    (eventually_apply_signs_eq hV hψ hy).mono fun z hz => by simp only [m, hz, Pi.smul_apply]
  refine ⟨fun z => m z • η z, fun y hy => ?_, fun y hy => ?_, fun y hy a b => ?_⟩
  · exact (((hη.contDiffAt (hV.mem_nhds hy)).const_smul (m y)).congr_of_eventuallyEq
      (hm y hy)).contDiffWithinAt
  · rw [(hm y hy).extDeriv_eq, extDeriv_smul, hd y hy, smul_zero]
  · exact congrArg (fun z => m y * z) (hv y hy a b)

/-- The pairing of two tori is a nondegenerate alternating form on first cohomology. -/
theorem exists_bilinForm_scaledPairing (φ : Z2 × Z2 →* ℝˣ) :
    ∃ β : LinearMap.BilinForm ℝ (H1 (unitsCoeff φ)), β.IsAlt ∧ β.Nondegenerate ∧
      ∀ u v : cocycles₁ (unitsCoeff φ), β (H1π _ u) (H1π _ v) = scaledPairing φ u v := by
  obtain ⟨β, h1, h2, h3⟩ := exists_bilinForm_pairSum φ (ι := Fin 2)
    (m := ![(φ (1, genA) : ℝ) ^ 2, 1]) (fun i => by fin_cases i <;> simp)
    (a := ![(genA, 1), (1, genA)]) (b := ![(genB, 1), (1, genB)])
    (x := ![fun γ => winding 0 γ.1, fun γ => winding 0 γ.2])
    (y := ![fun γ => winding 1 γ.1, fun γ => winding 1 γ.2])
    (fun i γ δ => by fin_cases i; exacts [winding_mul 0 γ.1 δ.1, winding_mul 0 γ.2 δ.2])
    (fun i γ δ => by fin_cases i; exacts [winding_mul 1 γ.1 δ.1, winding_mul 1 γ.2 δ.2])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [winding])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [winding])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [winding])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [winding])
    fun f hf h γ => by
      have h4 := additive_torus_eq_zero (f := fun γ => f (γ, 1)) (fun γ δ => by
        simpa using hf (γ, 1) (δ, 1)) (h 0).1 (h 0).2 γ.1
      have h5 := additive_torus_eq_zero (f := fun γ => f (1, γ)) (fun γ δ => by
        simpa using hf (1, γ) (1, δ)) (h 1).1 (h 1).2 γ.2
      have h6 := hf (γ.1, 1) (1, γ.2)
      rw [h4, h5] at h6
      simpa using h6
  refine ⟨β, h1, h2, fun u v => (h3 u v).trans ((pairSum_apply _ _ _ _ _).trans ?_)⟩
  rw [Fin.sum_univ_two]
  exact congrArg₂ (· + ·) rfl (one_mul _)

/-- The pairing of two tori is continuous. -/
theorem tendsto_scaledPairing {φ : ℕ → Z2 × Z2 →* ℝˣ} {φ₀ : Z2 × Z2 →* ℝˣ}
    {u v : ℕ → Z2 × Z2 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ} {u₀ v₀ : Z2 × Z2 → GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ}
    (hφ : ∀ γ, Tendsto (fun n => φ n γ) atTop (𝓝 (φ₀ γ)))
    (hu : ∀ γ, Tendsto (fun n => @id ℝ (u n γ)) atTop (𝓝 (u₀ γ)))
    (hv : ∀ γ, Tendsto (fun n => @id ℝ (v n γ)) atTop (𝓝 (v₀ γ))) :
    Tendsto (fun n => scaledPairing (φ n) (u n) (v n)) atTop (𝓝 (scaledPairing φ₀ u₀ v₀)) :=
  ((((Units.continuous_val.tendsto _).comp (hφ (1, genA))).pow 2).mul
    (((hu (genA, 1)).mul (hv (genB, 1))).sub ((hu (genB, 1)).mul (hv (genA, 1))))).add
      (((hu (1, genA)).mul (hv (1, genB))).sub ((hu (1, genB)).mul (hv (1, genA))))

/-- On every smooth family the pairing of two tori is a smooth form. -/
theorem exists_contDiffOn_scaledPairing {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {V : Set P} (hV : IsOpen V) {ψ : P → Z2 × Z2 →* ℝˣ}
    (hψ : ∀ γ, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ) ∞ (fun y => ψ y γ) V) :
    ∃ η : P → P [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ η V ∧ ∀ y ∈ V, ∀ a b, η y ![a, b] =
      scaledPairing (ψ y) (velocity 𝓘(ℝ, ℝ) fun t : ℝ => ψ (y + t • a))
        (velocity 𝓘(ℝ, ℝ) fun t : ℝ => ψ (y + t • b)) := by
  obtain ⟨η, hη, -, hv⟩ := exists_closed_pair (a := ((genA, 1) : Z2 × Z2)) (b := (genB, 1))
    (Prod.ext (mul_comm genA genB) rfl) hV hψ
  obtain ⟨θ, hθ, -, hw⟩ := exists_closed_pair (a := ((1, genA) : Z2 × Z2)) (b := (1, genB))
    (Prod.ext rfl (mul_comm genA genB)) hV hψ
  have hm : ContDiffOn ℝ ∞ (fun y => ((ψ y (1, genA) : ℝˣ) : ℝ)) V :=
    (Units.contMDiff_val.comp_contMDiffOn (hψ (1, genA))).contDiffOn
  exact ⟨fun y => ((ψ y (1, genA) : ℝˣ) : ℝ) ^ 2 • η y + θ y, ((hm.pow 2).smul hη).add hθ,
    fun y hy a b => congrArg₂ (fun s t : ℝ => ((ψ y (1, genA) : ℝˣ) : ℝ) ^ 2 * s + t)
      (hv y hy a b) (hw y hy a b)⟩

end FurtherTheorems.GoldmanNaturality
