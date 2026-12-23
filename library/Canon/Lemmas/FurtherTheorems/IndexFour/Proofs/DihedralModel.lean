import Canon.Bridge.Proofs.Subfactor.FiniteDepth.Hyperfinite
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.CrossedProduct
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.Existence
import Canon.Lemmas.FurtherTheorems.IndexFour.Proofs.TracialFactor

/-!
# The subfactors of index four of two involutions

Every root of unity is the obstruction of the product of two involutions `σ` and `τ` of a
hyperfinite factor `P` of type II₁. The crossed product by `τ` is a subfactor of index two of the
`2 × 2` matrices over `P`, so it is a hyperfinite factor.

## Main results

* `FurtherTheorems.IndexFour.exists_isDihedralPair_of_pow_eq_one`
-/

open MatrixAmplification

namespace FurtherTheorems.IndexFour

/-- **Existence.** For `m ≥ 2` every `m`-th root of unity is the obstruction of the product of two
outer involutions `σ` and `τ` of a hyperfinite factor of type II₁ for which there is a subfactor of
index four of a hyperfinite factor. -/
theorem exists_isDihedralPair_of_pow_eq_one {m : ℕ} (hm : 2 ≤ m) {γ : ℂ} (hγ : γ ^ m = 1) :
    ∃ (H K : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (P : VonNeumannAlgebra H) (σ τ : P.toStarSubalgebra ≃⋆ₐ[ℂ] P.toStarSubalgebra)
      (u w : P.toStarSubalgebra) (N M : VonNeumannAlgebra K), P.IsIIOneFactor ∧
        P.IsHyperfiniteB ∧ IsDihedralTwist σ τ m u w γ ∧ σ u * u = 1 ∧ N ≤ M ∧ N.IsIIOneFactor ∧
        M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧ VonNeumannAlgebra.jonesIndex N M = 4 ∧
        IsDihedralPair σ τ N M := by
  obtain ⟨H, _, _, _, P, σ, τ, u, w, S, T, hP, hP', h, hu, hS, hT, hTT⟩ :=
    exists_isDihedralTwist hm hγ
  have hv := isIsometryFamily_summand (Fin 2) H
  obtain ⟨M, hM⟩ := exists_crossedProduct hv hT hTT
  obtain ⟨N, hN⟩ := exists_fixedAlgebra hv hS hM
  have hpair := isDihedralPair_of_entry hv h.tau_tau hM hN
  have hA := hasTrivialCentre_of_isFactorB hP.1
  have hNM : N ≤ M := fun x hx => by
    obtain ⟨a, -, h₁, h₂, h₃, h₄⟩ := (hN x).1 hx
    exact (hM x).2 ⟨a, 0, h₁, h₂, by rw [h₃, map_zero]; rfl, h₄⟩
  have hB := isIIOneFactor_matrices hv hP
  have hle := le_matrices hv hM
  have hind := jonesIndex_crossedProduct hv hP h.tau_tau hM
  have hM₁ := VonNeumannAlgebra.IsIIOneFactor.of_jonesIndex_ne_top
    (hpair.isFactorB_right hA h.isFree_tau) hB hle (by rw [hind]; exact ENNReal.ofNat_ne_top)
  obtain ⟨φ, hφ⟩ := hM₁.2.2
  have hind' := hpair.jonesIndex_eq_four h hNM ⟨φ, hφ.of_le hNM⟩
  exact ⟨H, _, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, P, σ, τ, u, w, N, M, hP, hP', h, hu, hNM,
    VonNeumannAlgebra.IsIIOneFactor.of_jonesIndex_ne_top (hpair.isFactorB_left hA h hNM) hM₁ hNM
      (by rw [hind']; exact ENNReal.ofNat_ne_top), hM₁,
    Subfactor.isHyperfiniteB_of_jonesIndex_lt_four M _ hM₁ hB (isHyperfinite_matrices hv hP') hle
      (by rw [hind]; norm_num), hind', hpair⟩

end FurtherTheorems.IndexFour
