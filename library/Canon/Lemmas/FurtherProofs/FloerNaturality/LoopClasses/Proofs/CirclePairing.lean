/-
The integral intersection form of a surface.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.IntersectionForm
import Canon.Lemmas.FurtherProofs.GradingAgreement.Proofs.SystemChain

/-!
# The integral intersection form

On a closed surface with a system of attaching circles the classes of maps to the circle carry an
integral alternating form on their functionals, the classes of the closed curves; on two embedded
circles that cross it is their algebraic intersection number.

## Main results

* `FurtherProofs.FloerNaturality.exists_circlePairing`: the integral form.
-/

open Set FloerAnalysis Bruschlinsky
open FloerTheory FloerTheory.AbsoluteGrading FurtherProofs.GradingAgreement
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {d : ℕ}

/-- **The integral intersection form.**  There is an integral alternating form on the classes of the
closed curves of a surface whose value on two crossing circles is their intersection number. -/
theorem exists_circlePairing (hS : _root_.Surface.IsOfType S d 0 0) {b : Fin d → Circle → S} {z : S}
    (hb : IsAttachingFamily b z) :
    ∃ Q : (H1 S →ₗ[ℤ] ℤ) →ₗ[ℤ] (H1 S →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ, (∀ L, Q L L = 0) ∧
      ∀ γ δ (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
        (hδ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ δ),
        (∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) →
          Q (degree (circleMap hγ)) (degree (circleMap hδ)) = algebraicIntersection γ δ := by
  classical
  obtain ⟨c, hc, hbc⟩ := exists_dual_system hS hb
  obtain ⟨P, hP, halt, -, hfin, hrk⟩ := exists_intersectionForm ℚ hS hbc hb hc
  obtain ⟨v, hvb, hvc⟩ := hbc.exists_dual_classes hb hc
  obtain ⟨w, hwc, hwb⟩ := hbc.symm.exists_dual_classes hc hb
  -- a basis of circles with dual classes
  obtain ⟨ι, _, e, he, x, hex, hcard⟩ : ∃ (ι : Type) (_ : Fintype ι) (e : ι → Circle → S)
      (he : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e k)) (x : ι → H1 S),
      (∀ k l, degree (circleMap (he k)) (x l) = if k = l then 1 else 0) ∧
        Fintype.card ι = 2 * d := by
    refine ⟨Fin d ⊕ Fin d, inferInstance, Sum.elim b c, ?_, Sum.elim v w, ?_, ?_⟩
    · rintro (k | k)
      exacts [hb.1 k, hc.1 k]
    · rintro (k | k) (l | l) <;> simp [AbsoluteGrading.circleMap, hvb, hvc, hwb, hwc]
    · rw [Fintype.card_sum, Fintype.card_fin, two_mul]
  choose u hu _ using fun k => exists_isDualClass (he k)
  let r : (H1 S →ₗ[ℤ] ℤ) →ₗ[ℤ] H1 S →ₗ[ℤ] ℚ :=
    (Int.castAddHom ℚ).toIntLinearMap.compRight ℤ
  -- the circles of the two systems are a basis of the rational classes
  have hli : LinearIndependent ℚ fun k => circleClass ℚ (circleMap (he k)) := by
    rw [Fintype.linearIndependent_iff]
    intro n hn l
    have := LinearMap.congr_fun hn (x l)
    simpa [LinearMap.sum_apply, hex] using this
  have hdec : ∀ L : H1 S →ₗ[ℤ] ℚ, L = ∑ k, L (x k) • circleClass ℚ (circleMap (he k)) := by
    intro L
    have hL : L ∈ Submodule.span ℚ (range fun k => circleClass ℚ (circleMap (he k))) := by
      rw [hli.span_eq_top_of_card_eq_finrank' (hcard.trans hrk.symm)]
      trivial
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hL
    simp [LinearMap.sum_apply, hex]
  have hval : ∀ k (M : H1 S →ₗ[ℤ] ℚ), P (circleClass ℚ (circleMap (he k))) M = M (u k) := by
    intro k M
    conv_rhs => rw [hdec M]
    conv_lhs => rw [hdec M]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun l _ => by rw [hP _ _ (he k) (he l) _ (hu k)]; rfl
  let Q : (H1 S →ₗ[ℤ] ℤ) →ₗ[ℤ] (H1 S →ₗ[ℤ] ℤ) →ₗ[ℤ] ℤ := LinearMap.mk₂ ℤ
    (fun L M => ∑ k, L (x k) * M (u k))
    (fun L L' M => by simp [add_mul, Finset.sum_add_distrib])
    (fun n L M => by simp [Finset.mul_sum, mul_assoc])
    (fun L M M' => by simp [mul_add, Finset.sum_add_distrib])
    fun n L M => by simp [Finset.mul_sum, mul_left_comm]
  have hQ : ∀ L M, ((Q L M : ℤ) : ℚ) = P (r L) (r M) := by
    intro L M
    conv_rhs => rw [hdec (r L)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hval]
    simp [Q, r]
  refine ⟨Q, fun L => ?_, fun γ δ hγ hδ h => ?_⟩
  · exact Int.cast_injective (α := ℚ) ((hQ L L).trans ((halt _).trans Int.cast_zero.symm))
  · exact Int.cast_injective (α := ℚ)
      ((hQ _ _).trans (hP.apply_eq_algebraicIntersection hγ hδ h))

end FurtherProofs.FloerNaturality

end
