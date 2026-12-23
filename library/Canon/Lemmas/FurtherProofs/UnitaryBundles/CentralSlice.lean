/-
Slices for the conjugation of representations with central centraliser.
-/
import Canon.Lemmas.Goldman.Symplectic.InvariantForm
import Canon.Lemmas.Goldman.Symplectic.QuotientCohomology
import Canon.Lemmas.Goldman.Symplectic.QuotientSection
import Canon.Lemmas.WittenVolume.CentralLocus

/-!
# Slices at representations with central centraliser

Through every representation of a surface group in a compact connected Lie group with finite centre
whose centraliser is the centre runs a smooth family that is transversal to the conjugates of the
representation and has as many parameters as the space of classes has dimensions.

## Main results

* `Goldman.exists_centralSlice`
-/

open Filter LieGroup.ChartCalculus groupCohomology
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [Finite (Subgroup.center G)]
  {π : Type} [Group π] {g : ℕ}

/-- **Slices** for the conjugation of representations with central centraliser. -/
theorem exists_centralSlice (e : π ≃* SurfaceGroup g) {d : ℕ}
    (hd : d = (2 * g - 2) * Module.finrank ℝ E) (φ : centralLocus π G) :
    ∃ s : EuclideanSpace ℝ (Fin d) → centralLocus π G,
      (∀ γ, ContMDiff (𝓡 d) 𝓘(ℝ, E) ∞ fun v => (s v).1 γ) ∧ s 0 = φ ∧
        ∀ v (X : GroupLieAlgebra 𝓘(ℝ, E) G),
          (∀ γ, velocity 𝓘(ℝ, E) (fun t : ℝ => (s (t • v)).1) γ =
            X - LieGroup.adRepresentation 𝓘(ℝ, E) G (φ.1 γ) X) → v = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : SecondCountableTopology G := ChartedSpace.secondCountable_of_sigmaCompact E G
  obtain ⟨B, hB, hsym, hpos⟩ := LieGroup.exists_invariant_posDef (E := E) (G := G)
  have hnd : ∀ a, (∀ b, B a b = 0) → a = 0 := fun a ha => hpos a (ha a)
  obtain ⟨⟨M, _, _, _, _, p, hp⟩, -⟩ := exists_isSmoothQuotient_centralLocus e B hB hsym hnd hd
  have hU := centralLocus_subset_minimal (E := E) (G := G) (π := π)
  obtain ⟨W, κ, s, hW, hφW, hκ, hs, h₀, hps⟩ :=
    hp.exists_coordinate_section φ (hp.exists_localSection e B hB hsym hnd hU (p φ))
  obtain ⟨Θ, hΘ⟩ := hp.exists_linearEquiv_H1 e B hB hsym hnd hU φ
  set c := κ (p φ)
  have hs' (γ) : ContMDiff (𝓡 d) 𝓘(ℝ, E) ∞ fun v => (s (c + v)).1 γ :=
    (hs γ).comp (contDiff_const.add contDiff_id).contMDiff
  have h₀' : s (c + 0) = φ := (congrArg s (add_zero c)).trans h₀
  refine ⟨fun v => s (c + v), hs', h₀', fun v X hX => ?_⟩
  obtain ⟨u, hu, hv⟩ := hΘ (fun v => s (c + v)) 0 (fun γ => (hs' γ).contMDiffAt) h₀' v
  have h1 : H1π _ u = 0 := by
    have h (L : E →L[ℝ] E) (x : E) : x - L x = L (-x) - -x := by rw [map_neg, neg_sub_neg]
    refine (H1π_eq_zero_iff_cocycleValues u).2 ⟨-@id E X, fun γ => ?_⟩
    have h2 : velocity 𝓘(ℝ, E) (fun t : ℝ => (s (c + t • v)).1) γ =
        rightLogDeriv 𝓘(ℝ, E) (fun q => (s (c + q)).1 γ) 0 v := by
      have h3 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have h4 : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (fun q => (s (c + q)).1 γ) ((0 : ℝ) • v) :=
        (hs' γ).contMDiffAt
      rw [velocity_eq_rightLogDeriv (c := fun t : ℝ => (s (c + t • v)).1) γ
        (h4.comp (0 : ℝ) (contMDiff_id.smul contMDiff_const).contMDiffAt),
        rightLogDeriv_comp 𝓘(ℝ, E) (y := fun q => (s (c + q)).1 γ) (f := fun t : ℝ => t • v) h4
          h3.differentiableAt, zero_smul]
      exact congrArg (rightLogDeriv 𝓘(ℝ, E) (fun q => (s (c + q)).1 γ) 0) h3.deriv
    exact ((hu γ).trans (h2.symm.trans (hX γ))).trans ((congrArg (fun z : E => @id E X - z)
      (adRepresentation_apply (φ.1 γ) X)).trans (h _ _))
  rw [h1, map_zero] at hv
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    mfderiv (𝓡 d) (𝓡 d) (fun q => p (s (c + q))) 0
  have h2 : Function.Surjective L.toLinearMap := by
    have h3 : MDifferentiableAt (𝓡 d) (𝓡 d) (fun x => κ x - c) (p φ) :=
      ((hκ.contMDiffAt (hW.mem_nhds hφW)).mdifferentiableAt (by simp)).sub mdifferentiableAt_const
    have h4 := mfderiv_comp (p φ) (((hp.contMDiff_proj e hs').contMDiffAt
      (x := κ (p φ) - c)).mdifferentiableAt (by simp)) h3
    have h5 : (fun q => p (s (c + q))) ∘ (fun x => κ x - c) =ᶠ[𝓝 (p φ)] id := by
      filter_upwards [hW.mem_nhds hφW] with x hx
      rw [Function.comp_apply, add_sub_cancel]
      exact hps x hx
    rw [h5.mfderiv_eq, mfderiv_id, sub_self] at h4
    exact fun w => ⟨_, (congrArg (· w) h4).symm⟩
  exact LinearMap.injective_iff_surjective.2 h2 (hv.trans (map_zero _).symm)

end Goldman
