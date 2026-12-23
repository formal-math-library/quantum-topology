import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.CartanForm

/-!
# The opposite of a quasi-Hamiltonian space

The opposite two-form and the inverse of the moment map satisfy the axioms again.

## Main result

* `FurtherNotions.LoopGroup.isQuasiHamiltonian_opposite`
-/

open LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace FurtherNotions.LoopGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]
  [MulAction G M]

/-- **The opposite space.** If `(M, σ, Φ)` is quasi-Hamiltonian, so is `(M, -σ, Φ⁻¹)`. -/
theorem isQuasiHamiltonian_opposite {m : OrthogonalStructure I G}
    {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ} {Φ : M → G}
    (h : IsQuasiHamiltonian J m σ Φ) : IsQuasiHamiltonian J m (-σ) fun x => (Φ x)⁻¹ := by
  have hΦ : MDifferentiable J I Φ := h.contMDiff_momentMap.mdifferentiable (by simp)
  refine ⟨h.contMDiffSMul, h.isSmoothForm.neg, h.contMDiff_momentMap.inv, fun g x => ?_,
    fun g => ?_, ?_, fun ξ x v => ?_, fun x v => ?_⟩
  · rw [h.momentMap_smul]
    group
  · exact (congrArg Neg.neg (h.pullback_smul g) :)
  · rw [pullback_cartanThreeForm_inv m hΦ, ← h.extDeriv_eq]
    have h1 := Manifold.extDeriv_smul (I := J) (-1 : ℝ) σ
    rwa [neg_one_smul, neg_one_smul] at h1
  · have h1 : ∀ f : M → G,
        Manifold.pullback J I f (leftMaurerCartan I + rightMaurerCartan I) x ![v] =
        Manifold.pullback J I f (leftMaurerCartan I) x ![v] +
          Manifold.pullback J I f (rightMaurerCartan I) x ![v] := fun f => by
      rw [Manifold.pullback_add]; rfl
    have h2 := h.apply_generatingVectorField ξ x v
    rw [h1, pullback_rightMaurerCartan_eq_chartAd] at h2 ⊢
    rw [pullback_leftMaurerCartan_inv (hΦ x), map_neg]
    refine (congrArg Neg.neg h2).trans ?_
    generalize Manifold.pullback J I Φ (leftMaurerCartan I) x ![v] = a
    have h3 : chartAd I (Φ x)⁻¹ (chartAd I (Φ x) a) = a := by
      rw [chartAd_eq_adjointRep, chartAd_eq_adjointRep]
      exact adjointRep_inv_apply (Φ x) (show GroupLieAlgebra I G from a)
    rw [h3]
    refine (mul_neg _ _).symm.trans (congrArg (1 / 2 * ·) ?_)
    rw [← neg_add_rev]
    exact (LinearMap.map_neg₂ m.form (show GroupLieAlgebra I G from a + chartAd I (Φ x) a) ξ).symm
  · refine Iff.trans (forall_congr' fun w => neg_eq_zero) ((h.kernel_eq x v).trans ?_)
    refine exists_congr fun ξ => and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := congrArg (adjointRep I (Φ x)⁻¹) h
      rw [adjointRep_inv_apply, map_neg] at h1
      exact (neg_eq_iff_eq_neg.2 h1).symm
    · have h1 := congrArg (adjointRep I (Φ x)) h
      rw [adjointRep_apply_inv, map_neg] at h1
      exact (neg_eq_iff_eq_neg.2 h1).symm

end FurtherNotions.LoopGroup
