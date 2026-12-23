import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ProductInverse

/-!
# Gradings of sphere bundles

The bundles of small spheres over a graded submanifold have the gradings of the base, moved by a
constant.

## Main results

* `SeidelSmith.eventually_exists_isSumGrading`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Set Topology
open FurtherProofs.SeidelSmith SymplecticKhovanov
open scoped ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {c : Fin (2 * n) → ℂ} {A : Set (Slice n)} {a : Slice n → ℝ} {η α : ℝ}

/-- **Gradings of small sphere bundles** exist. -/
theorem eventually_exists_isSumGrading (hn : 1 ≤ n) (hc : Injective c) (h0 : ∀ k, c k ≠ 0)
    (hA : IsExactPath (2 * n) (fun _ => fibre n c) A fun _ => id)
    (ha : IsGrading (fibreVolume n) A a) (hα : Circle.exp (2 * Real.pi * α) = productPhase n) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ b, IsSumGrading c η A a α b := by
  have hA' : A ⊆ fibre n c := fun Q hQ => hA.mapsTo 0 (left_mem_Icc.2 zero_le_one) hQ
  have h1 : ∀ k, ∀ᶠ η : ℝ in 𝓝[>] 0, c k ^ 2 ≠ (η : ℂ) ^ 2 := fun k => by
    have h2 : Tendsto (fun η : ℝ => (η : ℂ) ^ 2) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    exact (h2.eventually_ne (pow_ne_zero 2 (h0 k)).symm).mono fun η h => h.symm
  filter_upwards [eventually_isPotentialPath_bundlePoint (c := fun _ => c) (ρ := fun _ => 1)
    (φ := fun _ => 0) contDiff_const contDiff_const (fun _ _ => one_ne_zero) hn contDiff_const
      (fun _ _ => ⟨hc, h0⟩) hA, eventually_all.2 h1, self_mem_nhdsWithin] with η
        ⟨Φ, e, _, he, _⟩ h1 hη
  have hη' : η ≠ 0 := ne_of_gt hη
  have hK := he.isSubmanifold
  rw [image_bundlePoint, show (η * pairVector (fun _ => 1) (fun _ => 0) 0 : ℂ) = η by
    simp [pairVector]] at hK
  obtain ⟨Λ, hΛ, h2⟩ := exists_leftInverse_product hn (Complex.ofReal_ne_zero.2 hη') h1 hA'
    hA.isCompact
  refine ⟨fun y => a (Λ y).1 + α, ⟨(ha.1.comp (continuous_fst.comp hΛ.continuous).continuousOn
    ?_).add continuousOn_const, ?_⟩, fun Q hQ N hN ht hN' => ?_⟩
  · rintro _ ⟨Q, hQ, N, hN, ht, hN', rfl⟩
    obtain ⟨v, hv, rfl⟩ := exists_pauli_eq hN ht hN'
    exact (congrArg (fun z => z.1 ∈ A) (h2 Q hQ v hv)).mpr hQ
  · rintro _ ⟨Q, hQ, N, hN, ht, hN', rfl⟩
    obtain ⟨v, hv, rfl⟩ := exists_pauli_eq hN ht hN'
    have h3 : Circle.exp (2 * Real.pi * (a Q + α)) =
        productPhase n * Circle.exp (2 * Real.pi * a Q) := by
      rw [← hα, ← Circle.exp_add, mul_add, add_comm]
    beta_reduce
    rw [h2 Q hQ v hv, h3]
    have h4 := hasSquaredPhase_productSphere hn hc (ρ := η) (w := 1) (by simp)
      (Complex.ofReal_ne_zero.2 hη') h1 hA' hQ hN ht hN' (ha.2 Q hQ) rfl
      (finrank_tangent_of_isSubmanifold hK ⟨Q, hQ, _, hN, ht, hN', rfl⟩)
    rwa [one_pow, mul_one] at h4
  · obtain ⟨v, hv, rfl⟩ := exists_pauli_eq hN ht hN'
    exact congrArg (fun z => a z.1 + α) (h2 Q hQ v hv)

end SeidelSmith
