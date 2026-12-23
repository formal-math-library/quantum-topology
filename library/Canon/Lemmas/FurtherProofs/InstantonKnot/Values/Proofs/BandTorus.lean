/-
The torus over a closed curve in a surface times the circle.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.BandArc
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandLevels
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Bridge.Proofs.Surface.SymmetricBand

/-!
# Tori in a surface times the circle

The map to the circle across a band in a surface, taken on the product with the circle, has the
torus over the core of the band as a regular fibre.

## Main results

* `InstantonKnot.exists_bandTorus`: the torus.
-/

open scoped Manifold ContDiff
open Set Function Metric Topology Surface

noncomputable section

namespace FurtherProofs.InstantonKnot

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)
open PropertyP

variable {M S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [T2Space M] [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- **The torus over the core of a band** in a surface times the circle. -/
theorem exists_bandTorus (Ψ : (S × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ M) {e : ℝ × ℝ → S}
    (he : IsAnnularBand (𝓡 2) e) :
    ∃ τ : M → ℂ, IsCircleMap τ ∧ (∀ s z, τ (Ψ (s, z)) = -dualMap e s) ∧
      (∀ y, τ y = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) τ y ≠ 0) ∧ IsOfType {y | τ y = 1} 1 0 0 := by
  have hd := he.contMDiff_dualMap
  have hΨ : ∀ s z, (Ψ.symm (Ψ (s, z))).1 = s := fun s z => by simp
  have hτ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y : M => -(dualMap e (Ψ.symm y).1 : ℂ) :=
    contDiff_neg.contMDiff.comp (hd.comp (contMDiff_fst.comp Ψ.symm.contMDiff))
  have hτ1 : ∀ s z, -(dualMap e (Ψ.symm (Ψ (s, z))).1 : ℂ) = 1 ↔ ∃ t, e (t, 0) = s := fun s z => by
    rw [hΨ, neg_eq_iff_eq_neg, ← he.dualMap_eq_exp_pi_iff, ← Circle.coe_inj, Circle.coe_exp,
      Complex.exp_pi_mul_I]
  refine ⟨_, ⟨hτ, fun y => by rw [norm_neg, Circle.norm_coe]⟩, fun s z => by rw [hΨ],
    fun y hy h0 => ?_, ?_⟩
  · obtain ⟨⟨s, z⟩, rfl⟩ := Ψ.surjective y
    have h1 : dualMap e s ≠ 1 := fun h1 => by
      have h2 : -(dualMap e (Ψ.symm (Ψ (s, z))).1 : ℂ) = 1 := hy
      rw [hΨ, h1] at h2
      norm_num at h2
    refine mfderiv_dualMap_ne_zero he h1 ?_
    have h2 : MDifferentiableAt (𝓡 2) (𝓡 3) (fun s => Ψ (s, z)) s :=
      (Ψ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have h3 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y : M => -(dualMap e (Ψ.symm y).1 : ℂ)) (Ψ (s, z))
        0 := h0 ▸ (hτ.mdifferentiableAt (by simp)).hasMFDerivAt
    have h4 := ((h3.comp s h2.hasMFDerivAt).neg).congr_of_eventuallyEq
      (f₁ := fun s => (dualMap e s : ℂ)) (.of_forall fun s => by simp)
    rw [ContinuousLinearMap.zero_comp] at h4
    exact h4.mfderiv.trans neg_zero
  · obtain ⟨b, hb, hbe⟩ := he.exists_isOpenEmbedding_circle
    let F : Circle × Circle → M := fun p => Ψ (b (p.1, 0), p.2)
    have hF : Continuous F := Ψ.continuous.comp
      ((hb.continuous.comp (by fun_prop)).prodMk continuous_snd)
    have hFi : Injective F := fun p q h => by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Ψ.injective h)
      exact Prod.ext (Prod.ext_iff.1 (hb.injective h1)).1 h2
    refine isOfType_torus.of_homeomorph
      ((hF.isClosedEmbedding hFi).isEmbedding.toHomeomorph.trans (.setCongr ?_))
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨⟨z, w⟩, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      refine (hτ1 _ _).2 ⟨(2 * Real.pi)⁻¹ * t, ?_⟩
      rw [← hbe, mul_inv_cancel_left₀ Real.two_pi_pos.ne']
    · obtain ⟨⟨s, z⟩, rfl⟩ := Ψ.surjective y
      obtain ⟨t, rfl⟩ := (hτ1 s z).1 hy
      exact ⟨(_, z), congrArg (fun s => Ψ (s, z)) (hbe t 0)⟩

end FurtherProofs.InstantonKnot
