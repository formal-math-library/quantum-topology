/-
Two charts of an oriented manifold agree near a point after a small isotopy.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherNotions.KirbySlide.SmallBox

/-!
# Charts that agree near a point

Two parametrisations of an oriented manifold that take the same value at a point and both preserve
the orientation there agree near the point after an isotopy with small support.

## Main results

* `FurtherNotions.KirbySlide.exists_isSupportedFamily_germ`: germs of diffeomorphisms of a vector space.
* `FurtherNotions.KirbySlide.exists_isIsotopyEnd_eventuallyEq`: two charts of a manifold.
-/

open Set Function Filter Topology TopologicalSpace Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

open Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {z₀ : F} {O : Set F}

/-- **Germs of diffeomorphisms.**  A germ with positive Jacobian at a fixed point is the end of an
isotopy with small support. -/
theorem exists_isSupportedFamily_germ {B : F → F} (hz₀ : B z₀ = z₀)
    (hB : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ B z) (hdet : 0 < (fderiv ℝ B z₀).det) (hO : IsOpen O)
    (h0 : z₀ ∈ O) : ∃ Θ, IsSupportedFamily O Θ ∧ Θ 1 =ᶠ[𝓝 z₀] B := by
  obtain ⟨W, hWB, hW, hz₀W⟩ := _root_.eventually_nhds_iff.1 hB
  have hBW : ContDiffOn ℝ ∞ B W := fun z hz => (hWB z hz).contDiffWithinAt
  have hd : HasFDerivAt B (fderiv ℝ B z₀) z₀ :=
    (hB.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  set D := fderiv ℝ B z₀
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family D hdet
  let f : ℝ → F → F := fun s z => z₀ + (A (1 - s) (z - z₀) + s • (B z - z₀ - D (z - z₀)))
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × F => p.2 - z₀ := contDiff_snd.sub contDiff_const
    exact contDiffOn_const.add ((hAs.comp ((contDiff_const.sub contDiff_fst).prodMk
      h1)).contDiffOn.add (contDiff_fst.contDiffOn.smul (((hBW.comp contDiff_snd.contDiffOn
        fun _ hz => hz.2).sub contDiffOn_const).sub (D.contDiff.comp h1).contDiffOn)))
  have hfz : ∀ s, f s z₀ = z₀ := fun s => by simp [f, hz₀]
  have hfd : ∀ s, HasFDerivAt (f s) (A (1 - s)) z₀ := fun s => by
    have h1 : HasFDerivAt (fun z : F => z - z₀) (ContinuousLinearMap.id ℝ F) z₀ :=
      (hasFDerivAt_id z₀).sub_const z₀
    have h2 := (((A (1 - s)).hasFDerivAt.comp z₀ h1).add
      (((hd.sub_const z₀).sub (D.hasFDerivAt.comp z₀ h1)).const_smul s)).const_add z₀
    refine h2.congr_fderiv ?_
    ext v
    simp
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending (f := f) (K := {z₀})
    (V := ∅) isCompact_singleton hW (singleton_subset_iff.2 hz₀W) hf (fun z _ => by simp [f, hA1])
    hO isOpen_empty (fun _ _ hz => hz.1.elim) (fun _ _ => subsingleton_singleton.injOn _)
    (fun s _ z hz => by
      rw [mem_singleton_iff.1 hz, (hfd s).fderiv]
      exact ((A (1 - s)).toContinuousLinearEquivOfDetNeZero (hA _).ne').bijective)
    (fun s _ z hz => Or.inl (by
      rw [mem_singleton_iff.1 hz, hfz]
      exact h0))
  refine ⟨Θ, hΘ, ?_⟩
  rw [nhdsSet_singleton] at hev
  filter_upwards [hev] with z hz
  rw [hz, hτ1]
  simp [f, hA0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] {Q Q' : F → M}

/-- **Two charts agree near a point** after an isotopy with small support, if they take the same
value there and preserve the orientation. -/
theorem exists_isIsotopyEnd_eventuallyEq (hQ : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ Q z₀)
    (hQ' : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ Q' z₀) (h : Q' z₀ = Q z₀) {o : Orientation I M}
    {v : _root_.Orientation ℝ F (Fin (Module.finrank ℝ F))}
    (hQo : (Orientation.ofModel 𝓘(ℝ, F) v).PreservesAt o Q z₀)
    (hQo' : (Orientation.ofModel 𝓘(ℝ, F) v).PreservesAt o Q' z₀) {U : Set M} (hU : IsOpen U)
    (hz₀U : Q z₀ ∈ U) : ∃ f, IsIsotopyEnd I U f ∧ f ∘ Q =ᶠ[𝓝 z₀] Q' := by
  obtain ⟨Φ, hΦ₀, hΦ⟩ := id hQ
  have hQs : ∀ z ∈ Φ.source, IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ Q z := fun z hz => ⟨Φ, hz, hΦ⟩
  have hi : InjOn Q Φ.source := fun z hz w hw e => Φ.injOn hz hw (by rwa [← hΦ hz, ← hΦ hw])
  have hO : IsOpen (Φ.source ∩ Q ⁻¹' U) := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hQs z hz).contMDiffAt.continuousAt.continuousWithinAt) Φ.open_source hU
  let B : F → F := invFunOn Q Φ.source ∘ Q'
  have hB₀ : B z₀ = z₀ := by
    show invFunOn Q Φ.source (Q' z₀) = z₀
    rw [h]
    exact hi.leftInvOn_invFunOn hΦ₀
  have hB : IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ B z₀ := by
    refine hQ'.comp 𝓘(ℝ, F) F ?_
    rw [h]
    exact isLocalDiffeomorphAt_invFunOn Φ.open_source hi hΦ₀ hQ
  have hQB : Q ∘ B =ᶠ[𝓝 z₀] Q' := by
    have h1 : ∀ᶠ z in 𝓝 z₀, Q' z ∈ Q '' Φ.source := by
      refine hQ'.contMDiffAt.continuousAt.eventually ?_
      rw [h]
      exact (isOpen_image_of_isLocalDiffeomorphAt Φ.open_source hQs).mem_nhds
        (mem_image_of_mem Q hΦ₀)
    filter_upwards [h1] with z hz
    exact invFunOn_eq hz
  have hdet : 0 < (fderiv ℝ B z₀).det := by
    have h1 : (Orientation.ofModel 𝓘(ℝ, F) v).PreservesAt (Orientation.ofModel 𝓘(ℝ, F) v) B z₀ := by
      refine Orientation.PreservesAt.of_comp_left (g := Q) (o'' := o) (by rwa [hB₀])
        (hQo'.congr_of_eventuallyEq hQB.symm) ?_ (hB.contMDiffAt.mdifferentiableAt (by simp))
      rw [hB₀]
      exact hQ.contMDiffAt.mdifferentiableAt (by simp)
    obtain ⟨A₀, hA, hAo⟩ := h1
    let A : F ≃ₗ[ℝ] F := A₀
    have e : (A : F →ₗ[ℝ] F) = (fderiv ℝ B z₀).toLinearMap := by
      ext v : 1
      exact (hA v).trans (DFunLike.congr_fun (mfderiv_eq_fderiv (𝕜 := ℝ) (f := B) (x := z₀)) v :)
    show 0 < LinearMap.det (fderiv ℝ B z₀).toLinearMap
    rw [← e]
    exact (Orientation.PreservesAt.reindex_map_eq_self_iff A A.finrank_eq v).1 hAo
  obtain ⟨Ψ, hΨ₀, hΨ⟩ := id hB
  obtain ⟨Θ, hΘ, hΘB⟩ := exists_isSupportedFamily_germ hB₀ (by
    filter_upwards [Ψ.open_source.mem_nhds hΨ₀] with z hz
    exact (show IsLocalDiffeomorphAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ B z from ⟨Ψ, hz, hΨ⟩).contMDiffAt.contDiffAt)
    hdet hO ⟨hΦ₀, hz₀U⟩
  obtain ⟨f, hf, hfΘ⟩ := exists_isIsotopyEnd_of_isSupportedFamily hO (fun z hz => hQs z hz.1)
    (hi.mono inter_subset_left) hΘ
  refine ⟨f, hf.mono (image_subset_iff.2 inter_subset_right), ?_⟩
  filter_upwards [hO.mem_nhds ⟨hΦ₀, hz₀U⟩, hΘB, hQB] with z h1 h2 h3
  rw [comp_apply, hfΘ z h1, h2]
  exact h3

end FurtherNotions.KirbySlide

end
