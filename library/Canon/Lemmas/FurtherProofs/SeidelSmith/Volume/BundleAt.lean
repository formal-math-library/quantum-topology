import Canon.Lemmas.FurtherProofs.SeidelSmith.Volume.ChartValues

/-!
# Bundles near a double locus

The squared phase of a submanifold that has the tangent space of a bundle over a submanifold of the
smaller fibre is near the double locus nearly a constant multiple of that of the latter.

## Main definitions

* `FurtherProofs.SeidelSmith.IsBundleAt`

## Main results

* `FurtherProofs.SeidelSmith.eventually_exists_phase`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Matrix Module Polynomial SymplecticKhovanov
open scoped Matrix.Norms.Frobenius Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

/-- The determinants with other complements. -/
theorem det_sumElim {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module ℂ V]
    (b : Basis (ι ⊕ Fin 2) ℂ V) (m : ι → V) (v : Fin 2 → V) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    b.det (Sum.elim m fun j => ∑ i, A i j • v i) = A.det * b.det (Sum.elim m v) := by
  have h1 : b.toMatrix (Sum.elim m fun j => ∑ i, A i j • v i) =
      b.toMatrix (Sum.elim m v) * Matrix.fromBlocks 1 0 0 A := by
    ext i (j | j)
    · simp [Matrix.mul_apply, Basis.toMatrix_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Basis.toMatrix_apply, Fintype.sum_sum_type, mul_comm]
  rw [Basis.det_apply, Basis.det_apply, h1, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, one_mul, mul_comm]

/-- The submanifold `S` of a fibre has at the point with the coordinates `z` the tangent space of a
bundle over `A`, and the vertical tangent vectors in the directions `V`. -/
structure IsBundleAt {n : ℕ} (F : Slice n × Matrix (Fin 2) (Fin 2) ℂ → Slice (n + 1))
    (A : Set (Slice n)) (S : Set (Slice (n + 1))) (V : Set (Matrix (Fin 2) (Fin 2) ℂ))
    (z : Slice n × Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  mem : F z ∈ S
  exists_subset : ∃ c : Fin (2 * (n + 1)) → ℂ, Function.Injective c ∧ S ⊆ fibre (n + 1) c
  finrank : finrank ℝ (tangent S (F z)) = 2 * (n + 1)
  horizontal : ∀ v ∈ tangent A z.1, ∃ m, fderiv ℂ F z (v, m) ∈ tangent S (F z)
  vertical : ∀ m ∈ V, fderiv ℂ F z (0, m) ∈ tangent S (F z)

/-- Points of the circle near `1` have small arguments. -/
theorem exists_exp_of_dist_lt {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w : Circle, dist (w : ℂ) 1 < δ →
    ∃ τ : ℝ, |τ| ≤ ε ∧ Circle.exp (2 * Real.pi * τ) = w := by
  have h1 : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg (by simp)
  obtain ⟨δ, hδ, h2⟩ := Metric.continuousAt_iff.1 h1 (2 * Real.pi * ε)
    (mul_pos Real.two_pi_pos hε)
  refine ⟨δ, hδ, fun w hw => ⟨Complex.arg w / (2 * Real.pi), ?_, ?_⟩⟩
  · have h3 := h2 hw
    rw [Complex.arg_one, dist_zero_right, Real.norm_eq_abs] at h3
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀' Real.two_pi_pos]
    exact h3.le
  · rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    exact Circle.exp_arg w

variable {k : ℕ} {P : Type*} [TopologicalSpace P] {p₀ : P} {e : ℂ} {Q₀ : Slice (k + 1)}
  {Ψ : P → Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ → Slice (k + 2)}

/-- **The squared phases of bundles** near a double locus. -/
theorem eventually_exists_phase
    (hD : ContinuousAt (fun x : P × (Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ) =>
      fderiv ℂ (Ψ x.1) x.2) (p₀, Q₀, 0))
    (hΨ : ContinuousAt (fun x : P × (Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ) => Ψ x.1 x.2)
      (p₀, Q₀, 0)) (hd : DifferentiableAt ℂ (Ψ p₀) (Q₀, 0))
    (h0 : ∀ Q, Ψ p₀ (Q, 0) = linearChart e 0 0 0 (Q, 0))
    {c₀ : Fin (2 * (k + 1)) → ℂ} (hc₀ : Function.Injective c₀) (hQ₀ : Q₀ ∈ fibre (k + 1) c₀)
    {g : P → Fin (2 * (k + 1) - 1 + 2) → ℂ} (hg : ContinuousAt g p₀)
    {B : P × (Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ) → Matrix (Fin 2) (Fin 2) ℂ}
    (hB : ContinuousAt B (p₀, Q₀, 0)) {r : ℝ}
    (hr : LinearMap.det ((leval e).mapMatrix ∘ₗ tail ∘ₗ
        (fderiv ℂ (Ψ p₀) (Q₀, 0)).toLinearMap ∘ₗ .inr ℂ _ _) /
      (Pi.basisFun ℂ (Fin 2)).det (doubleRemainder _ e ∘
        ![g p₀, fderiv ℂ (adjointQuotient (k + 2)) (Ψ p₀ (Q₀, 0))
          (fderiv ℂ (Ψ p₀) (Q₀, 0) (0, B (p₀, Q₀, 0)))]) = r) (hr0 : r ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : P × (Slice (k + 1) × Matrix (Fin 2) (Fin 2) ℂ) in 𝓝 (p₀, Q₀, 0),
      ∀ {A S V u} {c : Fin (2 * (k + 1)) → ℂ}, Function.Injective c → A ⊆ fibre (k + 1) c →
        x.2.1 ∈ A → IsBundleAt (Ψ x.1) A S V x.2 →
          HasSquaredPhase (fibreVolume (k + 1) x.2.1) (tangent A x.2.1) u →
            ∀ {m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ} {s t : ℝ},
              (∀ i, m i ∈ V) → s ≠ 0 → matrixBasis.det (Sum.elim m ![M, B x]) = s →
                fderiv ℂ (adjointQuotient (k + 2)) (Ψ x.1 x.2) (fderiv ℂ (Ψ x.1) x.2 (0, M)) =
                  (t : ℂ) • g x.1 → ∃ τ : ℝ, |τ| ≤ ε ∧
                    HasSquaredPhase (fibreVolume (k + 2) (Ψ x.1 x.2)) (tangent S (Ψ x.1 x.2))
                      (productPhase (k + 1) * u * Circle.exp (2 * Real.pi * τ)) := by
  obtain ⟨δ, hδ, h1⟩ := exists_exp_of_dist_lt hε
  have h2 : blockPolynomial (Ψ p₀ (Q₀, 0)) =
      shifted e Q₀ * ((X - C e) • 1 - C.mapMatrix 0) := by
    rw [h0, blockPolynomial_linearChart (Matrix.trace_zero _ _)]
  filter_upwards [eventually_dist_chartRatio_lt hD hΨ (continuousAt_fst.comp continuousAt_snd)
    (ContinuousAt.comp (f := Prod.fst) hg continuousAt_fst) hB
    (mem_tangent_fibre_iff (by omega) hc₀ hQ₀).1 (fderiv_core hd h0) h2 hr hr0 hδ]
    with x ⟨w, κ, hκ0, hκ, hx⟩ A S V u c hc hA hQ h hu m M s t hm hs hdet hM
  obtain ⟨c', hc', hS⟩ := h.exists_subset
  obtain ⟨h3, h4⟩ := mem_tangent_fibre_iff (by omega) hc (hA hQ)
  obtain ⟨h5, h6⟩ := mem_tangent_fibre_iff (by omega) hc' (hS h.mem)
  obtain ⟨z, hz, hz'⟩ := exists_phase_of_chart (Φ := (fderiv ℂ (Ψ x.1) x.2).toLinearMap) h5 h3
    (fun v hv => (h4 v).1 (Submodule.span_mono (tangentConeAt_mono hA) hv)) hu h.finrank
    (fun v hv => (h6 v).1 (Submodule.span_mono (tangentConeAt_mono hS) hv)) h.horizontal
    (fun i => h.vertical _ (hm i)) hs hdet hM (w := w) (hκ ▸ hκ0)
  have h7 : (z : ℂ) = κ ^ 2 / (‖κ‖ : ℂ) ^ 2 * u := by rw [hz', hκ]; rfl
  obtain ⟨τ, hτ, h8⟩ := h1 (z / (productPhase (k + 1) * u)) (by
    have h8 := (productPhase (k + 1)).coe_ne_zero
    have h9 := u.coe_ne_zero
    rw [Circle.coe_div, Circle.coe_mul, h7, mul_div_mul_right _ _ h9, dist_eq_norm,
      div_sub_one h8, norm_div, Circle.norm_coe, div_one, ← dist_eq_norm]
    exact hx)
  refine ⟨τ, hτ, ?_⟩
  rwa [h8, mul_div_cancel]

end FurtherProofs.SeidelSmith
