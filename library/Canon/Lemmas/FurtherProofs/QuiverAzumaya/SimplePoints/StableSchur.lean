/-
Endomorphisms of a stable point of the representation space of a quiver.
-/
import Canon.QuantumGroup.QuantumQuiver.Stability
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Endomorphisms of a stable point

* `FurtherProofs.QuiverAzumaya.exists_eq_smul_one`: they are scalar.
-/

noncomputable section

universe u v

open Matrix

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup SourceTargetQuiver

variable {Q : SourceTargetQuiver.{u, v}} [DecidableEq Q.I₀] [Fintype Q.I₀] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ}

/-- **Schur's lemma at a stable point**: a family of matrices that intertwines the arrows of a
stable representation is scalar. -/
theorem exists_eq_smul_one {θ : Q.I₀ → ℤ} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}
    (hx : FramedCoordinateRing.IsStablePoint θ x) {z : ∀ v, Matrix (Fin (d v)) (Fin (d v)) ℂ}
    (hz : ∀ a, z (Q.doubledSource a) * (FramedCoordinateRing.gen ℂ Q d a).map x =
      (FramedCoordinateRing.gen ℂ Q d a).map x * z (Q.doubledTarget a)) :
    ∃ c : ℂ, ∀ v, z v = c • (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ) := by
  obtain ⟨hθ, ⟨v₀, hv₀⟩, hU⟩ := hx
  have : NeZero (d v₀) := ⟨hv₀⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.vecMulLinear (z v₀))
  let T : ∀ v, (Fin (d v) → ℂ) →ₗ[ℂ] (Fin (d v) → ℂ) := fun v =>
    Matrix.vecMulLinear (z v) - c • LinearMap.id
  have hT : ∀ a (u : Fin (d (Q.doubledSource a)) → ℂ),
      T _ (u ᵥ* (FramedCoordinateRing.gen ℂ Q d a).map x) =
        T _ u ᵥ* (FramedCoordinateRing.gen ℂ Q d a).map x := fun a u => by
    simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, Matrix.sub_vecMul, Matrix.smul_vecMul, hz]
  have hker₀ : LinearMap.ker (T v₀) ≠ ⊥ := by
    obtain ⟨u, hu, hu0⟩ := hc.exists_hasEigenvector
    refine fun h => hu0 ((Submodule.eq_bot_iff _).1 h u ?_)
    rw [LinearMap.mem_ker]
    exact sub_eq_zero.2 (Module.End.mem_eigenspace_iff.1 hu)
  refine ⟨c, fun v => ?_⟩
  have hker : LinearMap.ker (T v) = ⊤ := by
    by_contra hv
    have h₁ := hU (fun v => LinearMap.ker (T v)) (fun a u hu => by
      rw [LinearMap.mem_ker] at hu ⊢
      rw [hT, hu, Matrix.zero_vecMul]) ⟨v₀, hker₀⟩ ⟨v, hv⟩
    have h₂ := hU (fun v => LinearMap.range (T v)) (fun a u hu => by
      obtain ⟨w, rfl⟩ := hu
      exact ⟨_, hT a w⟩) ⟨v, fun h => hv (LinearMap.ker_eq_top.2 (LinearMap.range_eq_bot.1 h))⟩
      ⟨v₀, fun h => hker₀ (LinearMap.ker_eq_bot_iff_range_eq_top.2 h)⟩
    have h₃ : ∀ v, (Module.finrank ℂ (LinearMap.range (T v)) : ℤ) +
        Module.finrank ℂ (LinearMap.ker (T v)) = d v := fun v => by
      have := LinearMap.finrank_range_add_finrank_ker (T v)
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
      exact_mod_cast this
    have h₄ := add_neg h₂ h₁
    rw [← Finset.sum_add_distrib] at h₄
    simp only [← mul_add, h₃] at h₄
    exact h₄.ne hθ
  ext i j
  have h := congrFun (LinearMap.congr_fun (LinearMap.ker_eq_top.1 hker) (Pi.single i 1)) j
  simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Matrix.vecMulLinear_apply, Matrix.single_one_vecMul] at h
  rw [Matrix.smul_apply, Matrix.one_eq_pi_single]
  exact sub_eq_zero.1 h

end FurtherProofs.QuiverAzumaya

end
