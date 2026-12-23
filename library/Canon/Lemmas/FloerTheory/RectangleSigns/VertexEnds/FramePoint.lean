/-
A point of the disc where a form grows with the neck, and normalisations by weights.
-/
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexMembers

/-!
# The point of evaluation at an infinite end

A disc that is not constant moves at some interior point of its chart family, so some form there
grows as the disc is moved along the strip read with its far end above.  A normalisation with the
kernel of an integrable weight is bounded by the values of its argument (Ozsváth and Szabó, proof
of Theorem 8.16).

## Main results

* `FloerTheory.RectangleSigns.exists_frame_point`: the point and the form.
* `FloerTheory.RectangleSigns.exists_functional_le_weight`: the bound of the normalisation.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory
open HeegaardFloer (strip IsWhitneyDisk)
open FloerAnalysis FloerAnalysis.Punctured

noncomputable section

namespace FloerTheory.RectangleSigns

/-- **A point where a form grows along the disc** read with its far end above. -/
theorem exists_frame_point {j : Bool} {d : ℕ} {X : Type*} [MetricSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Ta Tb Tc Td : Set X}
    {h ρ R : ℝ} {x y z v w : X} {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ} {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W : Bool → Set ((ℝ × ℝ) × X)} {D : C(closedBall (0 : ℂ) 1, X)}
    (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R)
    (hWD : IsWhitneyDisk Ta (bif j then Tb else Td) (bif j then w else v) (bif j then x else w) D)
    (hne : ∃ a, D a ≠ bif j then w else v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm D) (Ioo (0 : ℝ) 1 ×ˢ univ))
    (hDW : ∀ q : ℝ × ℝ, q.1 ∈ Ioo (0 : ℝ) 1 → (q, stripForm D q) ∈ W !j) :
    ∃ (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (w₀ : ℝ), p₀.1 ∈ Ioo (0 : ℝ) 1 ∧ 0 < w₀ ∧
      HasDerivAt
        (fun s => ℓ (Ψ (!j) (p₀, stripForm D (frameMove j (frameMove j p₀ + (0, s)))))) w₀ 0 := by
  obtain ⟨p₀, hp₀, hk⟩ := GLUA.exists_chartVelocity_ne_zero_of_disc H.disc hWD hne hsm hDW
  obtain ⟨Ω, hΩ, hG, hmem⟩ := GLUB.exists_contDiffOn_chart_along H.disc.isOpen_target
    H.disc.contMDiffOn_inverse hsm
  have hd : HasDerivAt (fun τ => Ψ (!j) (p₀, stripForm D (p₀.1, τ)))
      (GLUB.chartVelocity (Ψ !j) (stripForm D) p₀) p₀.2 :=
    (DifferentiableAt.comp p₀.2 ((hG.differentiableOn (by simp)).differentiableAt
      (hΩ.mem_nhds (hmem (p₀, p₀.2) hp₀ (hDW p₀ hp₀))))
      ((differentiableAt_const p₀).prodMk differentiableAt_id) :).hasDerivAt
  obtain ⟨lam, -, hlam⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.2 hk)
  set c : ℝ := bif j then -1 else 1
  have hc : c * c = 1 := by cases j <;> norm_num [c]
  refine ⟨p₀, c • lam, lam (GLUB.chartVelocity (Ψ !j) (stripForm D) p₀), hp₀, ?_, ?_⟩
  · rw [show lam (GLUB.chartVelocity (Ψ !j) (stripForm D) p₀) =
      ‖GLUB.chartVelocity (Ψ !j) (stripForm D) p₀‖ from hlam]
    exact norm_pos_iff.2 hk
  · have hshift : ∀ s, frameMove j (frameMove j p₀ + (0, s)) = (p₀.1, p₀.2 + c * s) := fun s => by
      cases j <;> ext <;> simp [frameMove, StripTurn.turn_apply, c]
      ring
    have h₁ : HasDerivAt (fun s : ℝ => p₀.2 + c * s) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add p₀.2
    have h₂ := ((c • lam).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (HasDerivAt.scomp (0 : ℝ) (by simpa using hd) h₁))
    simp only [hshift]
    exact h₂.congr_deriv (by
      rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, hc, one_mul])

/-- **A normalisation with the kernel of a weight is bounded by the values.** -/
theorem exists_functional_le_weight {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C₀ : Finset ℝ}
    {hC₀ : IsSpaced C₀} (hp : 2 < p) (hp' : p ≠ ⊤) (hempty : C₀ = ∅) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (F : PuncturedSections d hC₀ p →L[ℝ] G) {ψ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hψ : Integrable ψ (volume.restrict strip))
    (hfun : ∀ ξ, F ξ = 0 ↔ ∫ q in strip, ψ q (rep ξ q) = 0) :
    ∃ L, 0 ≤ L ∧ ∀ ξ : PuncturedSections d hC₀ p, ∀ m : ℝ, (∀ q, ‖rep ξ q‖ ≤ m) →
      ‖F ξ‖ ≤ L * m := by
  subst hempty
  have hmeas : MeasurableSet strip := measurableSet_Icc.prod MeasurableSet.univ
  have hint : ∀ ξ : PuncturedSections d hC₀ p, ∀ m : ℝ, (∀ q, ‖rep ξ q‖ ≤ m) →
      Integrable (fun q => ψ q (rep ξ q)) (volume.restrict strip) := fun ξ m hm => by
    have hs : puncturedStrip (∅ : Finset ℝ) = strip := by simp [puncturedStrip]
    refine (hψ.norm.mul_const m).mono' ?_ (Eventually.of_forall fun q =>
      (ψ q).le_of_opNorm_le_of_le le_rfl (hm q))
    exact (ContinuousLinearMap.id ℝ ((Fin d → ℂ) →L[ℝ] ℝ)).aestronglyMeasurable_comp₂ hψ.1
      ((hs ▸ continuousOn_rep ξ).aestronglyMeasurable hmeas)
  set π : PuncturedSections d hC₀ p → ℝ := fun ξ => ∫ q in strip, ψ q (rep ξ q)
  have hπ : ∀ ξ m, (∀ q, ‖rep ξ q‖ ≤ m) → |π ξ| ≤ (∫ q in strip, ‖ψ q‖) * m := fun ξ m hm => by
    rw [← Real.norm_eq_abs, ← integral_mul_const]
    exact norm_integral_le_of_norm_le (hψ.norm.mul_const m) (Eventually.of_forall fun q =>
      (ψ q).le_of_opNorm_le_of_le le_rfl (hm q))
  by_cases h0 : ∀ ξ, F ξ = 0
  · exact ⟨0, le_rfl, fun ξ m _ => by rw [h0, norm_zero, zero_mul]⟩
  push Not at h0
  obtain ⟨x, hx⟩ := h0
  have hπx : π x ≠ 0 := fun h => hx ((hfun x).2 h)
  refine ⟨(∫ q in strip, ‖ψ q‖) * ‖(π x)⁻¹ • F x‖, mul_nonneg
    (integral_nonneg fun q => norm_nonneg _) (norm_nonneg _), fun ξ m hm => ?_⟩
  obtain ⟨K, -, hK⟩ := Punctured.exists_norm_rep_le (d := d) (hC := hC₀) hp hp'
  obtain ⟨mx, hmx⟩ : ∃ mx, ∀ q, ‖rep x q‖ ≤ mx := ⟨K * ‖x‖, hK x⟩
  have hlin : F ξ = π ξ • (π x)⁻¹ • F x := by
    rw [smul_smul, ← sub_eq_zero, ← map_smul, ← map_sub, hfun]
    have hq : ∀ q, ψ q (rep (ξ - (π ξ * (π x)⁻¹) • x) q) =
        ψ q (rep ξ q) - (π ξ * (π x)⁻¹) * ψ q (rep x q) := fun q => by simp [map_sub, map_smul]
    simp only [hq]
    rw [integral_sub (hint ξ m hm) ((hint x mx hmx).const_mul _), integral_const_mul]
    show π ξ - π ξ * (π x)⁻¹ * π x = 0
    rw [mul_assoc, inv_mul_cancel₀ hπx, mul_one, sub_self]
  rw [hlin, norm_smul, Real.norm_eq_abs, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hπ ξ m hm) (norm_nonneg _)

end FloerTheory.RectangleSigns

end
