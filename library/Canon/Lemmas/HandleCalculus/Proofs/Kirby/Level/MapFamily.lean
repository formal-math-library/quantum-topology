/-
Families of embeddings of a chart carried to the manifold.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Tubes
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.SpatialMoves

/-!
# Families of embeddings carried into the manifold

A family of injective immersions of a chart which moves nothing off a compact set is carried to
a family of injective immersions of the manifold, and these carry tubes to tubes.

## Main results

* `HandleCalculus.exists_transplant_family`, `HandleCalculus.isTubes_map`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold)
open Manifold (isOpen_image_of_isLocalDiffeomorphAt isLocalDiffeomorphAt_invFunOn)

namespace HandleCalculus

open Cerf

variable {Y : ClosedOrientedManifold 3}

/-- An injective local diffeomorphism carries tubes to tubes. -/
theorem isTubes_map {m : ℕ} {T : Fin m → ℝ × ℂ → Y.carrier} (hT : IsTubes T)
    {φ : Y.carrier → Y.carrier} (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hi : Injective φ)
    (hd : ∀ y, Bijective (mfderiv (𝓡 3) (𝓡 3) φ y)) : IsTubes fun i => φ ∘ T i where
  contMDiff i := hφ.comp (hT.contMDiff i)
  periodic i t w := congrArg φ (hT.periodic i t w)
  mfderiv_bijective i p := by
    rw [mfderiv_comp p (hφ.mdifferentiableAt (by simp)) ((hT.contMDiff i).mdifferentiableAt (by simp))]
    exact (hd _).comp (hT.mfderiv_bijective i p)
  injective i j s t w w' e := hT.injective i j s t w w' (hi e)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Carrying a family of embeddings into the manifold.** -/
theorem exists_transplant_family {Ψ : P → Y.carrier} {U K : Set P} (hU : IsOpen U)
    (hΨ : ∀ p ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, P) (𝓡 3) ∞ Ψ p) (hΨi : InjOn Ψ U)
    (hK : IsCompact K) (hKU : K ⊆ U) {E : ℝ → P → P} (hE : ContDiff ℝ ∞ (uncurry E))
    (hEi : ∀ u, Injective (E u)) (hEd : ∀ u p, Injective (fderiv ℝ (E u) p))
    (hEK : ∀ u p, p ∉ K → E u p = p) :
    ∃ φ : ℝ → Y.carrier → Y.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun q : ℝ × Y.carrier => φ q.1 q.2) ∧
      (∀ u, Injective (φ u) ∧ ∀ y, Bijective (mfderiv (𝓡 3) (𝓡 3) (φ u) y)) ∧
      (∀ u, ∀ p ∈ U, φ u (Ψ p) = Ψ (E u p)) ∧ ∀ u y, y ∉ Ψ '' K → φ u y = y := by
  classical
  set φ : ℝ → Y.carrier → Y.carrier := fun u y =>
    if y ∈ Ψ '' U then Ψ (E u (invFunOn Ψ U y)) else y
  have hmaps : ∀ u, ∀ p ∈ U, E u p ∈ U := fun u p hp => by
    by_contra hn
    exact hn ((hEi u (hEK u _ fun h => hn (hKU h))).symm ▸ hp)
  have hφΨ : ∀ u, ∀ p ∈ U, φ u (Ψ p) = Ψ (E u p) := fun u p hp => by
    simp only [φ, if_pos (mem_image_of_mem Ψ hp), hΨi.leftInvOn_invFunOn hp]
  have hφK : ∀ u y, y ∉ Ψ '' K → φ u y = y := fun u y hy => by
    by_cases hy' : y ∈ Ψ '' U
    · obtain ⟨p, hp, rfl⟩ := hy'
      rw [hφΨ u p hp, hEK u p fun h => hy (mem_image_of_mem Ψ h)]
    · simp only [φ, if_neg hy']
  have hopen : IsOpen (Ψ '' U) := isOpen_image_of_isLocalDiffeomorphAt hU hΨ
  have hclosed : IsClosed (Ψ '' K) := (hK.image_of_continuousOn fun p hp =>
    (hΨ p (hKU hp)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
  refine ⟨φ, ?_, fun u => ⟨fun y y' e => ?_, fun y => ?_⟩, hφΨ, hφK⟩
  · rintro ⟨u, y⟩
    by_cases hy : y ∈ Ψ '' U
    · obtain ⟨p, hp, rfl⟩ := hy
      have hev : (fun q : ℝ × Y.carrier => φ q.1 q.2) =ᶠ[𝓝 (u, Ψ p)]
          fun q => Ψ (uncurry E (q.1, invFunOn Ψ U q.2)) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          (hopen.mem_nhds (mem_image_of_mem Ψ hp))] with q (hq : q.2 ∈ Ψ '' U)
        simp only [φ, if_pos hq, uncurry_apply_pair]
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      have hinv : ContMDiffAt (𝓡 3) 𝓘(ℝ, P) ∞ (invFunOn Ψ U) (Ψ p) :=
        (isLocalDiffeomorphAt_invFunOn hU hΨi hp (hΨ p hp)).contMDiffAt
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × P) ∞
          (fun q : ℝ × Y.carrier => (q.1, invFunOn Ψ U q.2)) (u, Ψ p) :=
        contMDiffAt_fst.prodMk_space (hinv.comp (u, Ψ p) contMDiffAt_snd)
      refine ((hΨ _ ?_).contMDiffAt).comp (u, Ψ p) (hE.contMDiff.contMDiffAt.comp (u, Ψ p) h1)
      show E u (invFunOn Ψ U (Ψ p)) ∈ U
      rw [hΨi.leftInvOn_invFunOn hp]
      exact hmaps u p hp
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hclosed.isOpen_compl.mem_nhds fun h => hy (image_mono hKU h))] with q hq
      exact hφK q.1 q.2 hq
  · by_cases hy : y ∈ Ψ '' U <;> by_cases hy' : y' ∈ Ψ '' U
    · obtain ⟨p, hp, rfl⟩ := hy
      obtain ⟨q, hq, rfl⟩ := hy'
      rw [hφΨ u p hp, hφΨ u q hq] at e
      rw [hEi u (hΨi (hmaps u p hp) (hmaps u q hq) e)]
    · obtain ⟨p, hp, rfl⟩ := hy
      rw [hφΨ u p hp, hφK u y' fun h => hy' (image_mono hKU h)] at e
      exact absurd ⟨_, hmaps u p hp, e⟩ hy'
    · obtain ⟨q, hq, rfl⟩ := hy'
      rw [hφΨ u q hq, hφK u y fun h => hy (image_mono hKU h)] at e
      exact absurd ⟨_, hmaps u q hq, e.symm⟩ hy
    · rwa [hφK u y fun h => hy (image_mono hKU h), hφK u y' fun h => hy' (image_mono hKU h)] at e
  · by_cases hy : y ∈ Ψ '' U
    · obtain ⟨p, hp, rfl⟩ := hy
      have hev : φ u =ᶠ[𝓝 (Ψ p)] Ψ ∘ E u ∘ invFunOn Ψ U := by
        filter_upwards [hopen.mem_nhds (mem_image_of_mem Ψ hp)] with z hz
        simp only [φ, if_pos hz, comp_apply]
      have hinv := isLocalDiffeomorphAt_invFunOn hU hΨi hp (hΨ p hp)
      have hEu : ContDiff ℝ ∞ (E u) := hE.comp (contDiff_const.prodMk contDiff_id)
      have hback : invFunOn Ψ U (Ψ p) = p := hΨi.leftInvOn_invFunOn hp
      have hd2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, P) (E u ∘ invFunOn Ψ U) (Ψ p) :=
        hEu.contMDiff.contMDiffAt.comp (Ψ p) hinv.contMDiffAt |>.mdifferentiableAt (by simp)
      have hΨ' : IsLocalDiffeomorphAt 𝓘(ℝ, P) (𝓡 3) ∞ Ψ ((E u ∘ invFunOn Ψ U) (Ψ p)) := by
        show IsLocalDiffeomorphAt _ _ _ Ψ (E u (invFunOn Ψ U (Ψ p)))
        rw [hback]
        exact hΨ _ (hmaps u p hp)
      rw [hev.mfderiv_eq, mfderiv_comp _ (hΨ'.mdifferentiableAt (by simp)) hd2,
        mfderiv_comp _ (hEu.contMDiff.mdifferentiableAt (by simp))
          (hinv.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
      have hEb : Bijective (fderiv ℝ (E u) (invFunOn Ψ U (Ψ p))) :=
        ⟨hEd u _, (LinearMap.injective_iff_surjective
          (f := (fderiv ℝ (E u) (invFunOn Ψ U (Ψ p))).toLinearMap)).1 (hEd u _)⟩
      exact (hΨ'.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
        (hEb.comp (hinv.mfderivToContinuousLinearEquiv (by simp)).bijective)
    · have hev : φ u =ᶠ[𝓝 y] id := by
        filter_upwards [hclosed.isOpen_compl.mem_nhds fun h => hy (image_mono hKU h)] with z hz
        exact hφK u z hz
      rw [hev.mfderiv_eq, mfderiv_id]
      exact bijective_id

end HandleCalculus

end
