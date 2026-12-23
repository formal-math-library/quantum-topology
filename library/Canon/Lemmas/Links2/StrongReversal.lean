import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Published2.StrongReversal

/-!
# Symmetric parameters of a strongly reversible link

A strong reversal carries each component of a link to itself with the opposite direction.  The
component has a parameter, starting at a fixed point, for which the reversal is the change of sign.

## Main result

* `Published2.Links.BranchedCover.exists_symmetric_reparam`
-/

open Diagram Function Manifold
open scoped ContDiff Real

namespace Published2.Links.BranchedCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) 1 M]

/-- **Symmetric parameters.**  After a change of the parameters, a strong reversal of a link changes
the sign of the parameters. -/
theorem exists_symmetric_reparam {n : ℕ} {o : Orientation 𝓘(ℝ, E) M} {L : Knot.Link 𝓘(ℝ, E) M n}
    {τ : M → M} (h : IsStrongReversal o L τ) (i : Fin n) :
    ∃ φ : ℝ → ℝ, IsCircleReparam φ ∧ ∀ t, τ (L i (φ t)) = L i (φ (-t)) := by
  obtain ⟨θ, hθ, hL⟩ := h.reverses i
  have hsm : ContDiff ℝ ∞ fun t => -θ t := by
    refine contMDiff_iff_contDiff.1 ((ContMDiff.iff_comp_isImmersion
      (isImmersion_of_injective_mfderiv (by simp) (L.contMDiff i) fun t => ?_)).2
      ⟨θ.continuous.neg, ?_⟩)
    · exact injective_of_ne_zero_of_finrank_eq_one (V := ℝ) (W := E) (by simp)
        (L.mfderiv_ne_zero i t)
    · exact (funext hL : τ ∘ L i = L i ∘ fun t => -θ t) ▸ h.contMDiff.comp (L.contMDiff i)
  have hθ' : ContDiff ℝ ∞ θ := by simpa using hsm.neg
  have hθd (t : ℝ) : HasDerivAt θ (deriv θ t) t := (hθ'.differentiable (by simp) t).hasDerivAt
  set g : ℝ → ℝ := fun t => (t + θ t) / 2
  have hg : IsCircleReparam g := by
    refine ⟨(contDiff_id.add hθ').div_const 2, fun t => ?_, fun t => ?_⟩
    · simp only [g, hθ]
      ring
    · have h1 : HasDerivAt g ((1 + deriv θ t) / 2) t := ((hasDerivAt_id t).add (hθd t)).div_const 2
      have h2 := θ.monotone.deriv_nonneg (x := t)
      rw [h1.deriv]
      positivity
  -- twice the reversal of the parameter is the identity
  have hσ (t : ℝ) : -θ (-θ t) = t := by
    have h1 (t : ℝ) : ∃ k : ℤ, -θ (-θ t) - t = k * (2 * π) :=
      (L.injective (by rw [← hL, ← hL, h.involutive])).2
    choose k hk using h1
    have hc : Continuous k := by
      refine Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 ?_
      refine (((θ.continuous.comp θ.continuous.neg).neg.sub continuous_id).div_const
        (2 * π)).congr fun t => ?_
      simp [hk, Real.pi_ne_zero]
    obtain ⟨a, ha⟩ := hg.surjective 0
    have ha' : -θ a = a := by linarith [show (a + θ a) / 2 = 0 from ha]
    have h0 : k a = 0 := by
      have := hk a
      rw [ha', ha', sub_self, eq_comm, mul_eq_zero] at this
      exact_mod_cast this.resolve_right Real.two_pi_pos.ne'
    have := hk t
    rw [PreconnectedSpace.constant inferInstance hc (x := t) (y := a), h0, Int.cast_zero,
      zero_mul] at this
    linarith
  refine ⟨invFun g, hg.invFun, fun t => ?_⟩
  rw [hL]
  congr 1
  refine hg.strictMono.injective ?_
  rw [hg.apply_invFun]
  have h1 : (invFun g t + θ (invFun g t)) / 2 = t := hg.apply_invFun t
  have h2 := hσ (invFun g t)
  simp only [g] at h1 ⊢
  linarith

end Published2.Links.BranchedCover
