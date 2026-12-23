/-
Extension over one-handlebodies from the criterion for diffeomorphisms of space.
-/
import Canon.HandleCalculus.OneHandlebody
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Main
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Main.Zero
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold.ImmersionFactor

/-!
# One-handlebodies

A one-handlebody with its boundary is the body spun from a round configuration, so every
diffeomorphism of its boundary extends as soon as the criterion for diffeomorphisms of space
holds.

## Main results

* `HandleCalculus.exists_diffeomorph_extending_boundary_of_criterion`
-/

open Set Function Topology Manifold Manifold.SpunDomain
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {k : ℕ}

/-- A one-handlebody is diffeomorphic to the body spun from a round configuration. -/
theorem IsOneHandlebody.exists_diffeomorph_spunBody (hW : IsOneHandlebody k W) :
    ∃ (c : Fin k → Plane) (r : ℝ) (h : IsRound c r),
      Nonempty (W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ SpunBody h.isDefining) := by
  obtain ⟨ι, hι, hr⟩ := hW
  obtain ⟨c, r, hc, hh⟩ := exists_round_eq_height k
  refine ⟨c, r, hc, ?_⟩
  have hiff : ∀ q, q ∈ Trisection.model k ↔ spinFun (roundFun c r) (splitEquiv q) ≤ 0 := fun q =>
    by rw [hh, Model.mem_model_iff]
  let e : W ≃ₜ SpunBody hc.isDefining :=
    (hι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)).trans
      (splitEquiv.toHomeomorph.subtype hiff)
  have he : ∀ x, SpunBody.val hc.isDefining (e x) = splitEquiv (ι x) := fun _ => rfl
  have hv : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Ambient) ∞ fun x => splitEquiv (ι x) :=
    splitEquiv.contDiff.contMDiff.comp hι.contMDiff
  have hvi : ∀ x, Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, Ambient) (fun x => splitEquiv (ι x)) x) := by
    intro x
    rw [show (fun x => splitEquiv (ι x)) = ⇑splitEquiv ∘ ι from rfl,
      mfderiv_comp x (splitEquiv.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
        ((hι.contMDiff x).mdifferentiableAt (by simp))]
    rw [mfderiv_eq_fderiv, splitEquiv.fderiv]
    exact splitEquiv.injective.comp
      ((hι.isImmersion.isImmersionAt x).mfderiv_injective (k := ∞) (by simp))
  exact ⟨⟨e.toEquiv,
    fun x => Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv
      (SpunBody.contMDiff_val _) hv e.continuous he (SpunBody.injective_mfderiv_val _ _),
    fun y => Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv hv
      (SpunBody.contMDiff_val _) e.symm.continuous
      (fun y => (he _).symm.trans (congrArg _ (e.apply_symm_apply y))) (hvi _)⟩⟩

/-- A smooth embedding of a 3-manifold onto the boundary of a manifold diffeomorphic to a spun
body is the inclusion of the boundary of the body. -/
theorem SpunBody.exists_boundary_diffeomorph {f : Plane → ℝ} {hf : IsDefining f}
    (D : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ SpunBody hf) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {j : M → W}
    (hj : IsSmoothEmbedding (𝓡 3) (𝓡∂ 4) ∞ j) (hrange : range j = (𝓡∂ 4).boundary W) :
    ∃ d : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ hf.Carrier, ∀ x, D (j x) = SpunBody.incl hf (d x) := by
  have hb : ∀ x, ∃ y, SpunBody.incl hf y = D (j x) := fun x => by
    rw [← mem_range, (SpunBody.isBoundaryMap_incl hf).range_eq, ← D.image_boundary (by simp),
      ← hrange]
    exact mem_image_of_mem _ (mem_range_self x)
  have hb' : ∀ y, ∃ x, j x = D.symm (SpunBody.incl hf y) := fun y => by
    rw [← mem_range, hrange, ← D.symm.image_boundary (by simp),
      ← (SpunBody.isBoundaryMap_incl hf).range_eq]
    exact mem_image_of_mem _ (mem_range_self y)
  choose e he using hb
  choose e' he' using hb'
  let g : M → Ambient := fun x => SpunBody.val hf (D (j x))
  have hval : ∀ x, hf.val (e x) = g x := fun x => congrArg (SpunBody.val hf) (he x)
  have hgd : ContMDiff (𝓡 3) 𝓘(ℝ, Ambient) ∞ g :=
    (SpunBody.contMDiff_val hf).comp (D.contMDiff.comp hj.contMDiff)
  have hgi : ∀ x, Injective (mfderiv (𝓡 3) 𝓘(ℝ, Ambient) g x) := fun x => by
    have h1 := ((hj.contMDiff x).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
    have h2 := D.mdifferentiable (by simp) (j x)
    rw [show g = SpunBody.val hf ∘ (D ∘ j) from rfl,
      mfderiv_comp x ((SpunBody.contMDiff_val hf _).mdifferentiableAt (by simp)) (h2.comp x h1),
      mfderiv_comp x h2 h1]
    exact (SpunBody.injective_mfderiv_val hf _).comp
      ((Canon.bijective_differential (D.isLocalDiffeomorph _) (by simp)).injective.comp
        ((hj.isImmersion.isImmersionAt x).mfderiv_injective (k := ∞) (by simp)))
  have hec : Continuous e :=
    hf.isEmbedding_val.continuous_iff.2 (hgd.continuous.congr fun x => (hval x).symm)
  have he'c : Continuous e' :=
    hj.isEmbedding.continuous_iff.2
      ((D.symm.continuous.comp (SpunBody.isBoundaryMap_incl hf).contMDiff.continuous).congr
        fun y => (he' y).symm)
  refine ⟨⟨⟨e, e', fun x => hj.isEmbedding.injective ?_,
    fun y => (SpunBody.isBoundaryMap_incl hf).injective ?_⟩,
    fun x => Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv hf.contMDiff_val hgd hec hval
      (hf.injective_mfderiv_val _),
    fun y => Manifold.contMDiffAt_of_comp_eq_of_injective_mfderiv hgd hf.contMDiff_val he'c
      (fun y => ?_) (hgi _)⟩, fun x => (he x).symm⟩
  · rw [he', he, D.symm_apply_apply]
  · rw [he, he', D.apply_symm_apply]
  · change SpunBody.val hf (D (j (e' y))) = hf.val y
    rw [he', D.apply_symm_apply]
    rfl

/-- **Extension over one-handlebodies.** If every orientation-preserving diffeomorphism of space
which keeps the unit ball is equivalent to the identity as a marking, every diffeomorphism of
the boundary of a one-handlebody extends over it. -/
theorem exists_diffeomorph_extending_boundary_of_criterion
    (H : ∀ k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), Gamma4.IsPositive k →
      k '' Gamma4.unitBall = Gamma4.unitBall →
      Gamma4.MarkingEquiv k (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞))
    (hW : IsOneHandlebody k W) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {j : M → W}
    (hj : IsSmoothEmbedding (𝓡 3) (𝓡∂ 4) ∞ j) (hrange : range j = (𝓡∂ 4).boundary W)
    (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    ∃ Φ : W ≃ₘ⟮𝓡∂ 4, 𝓡∂ 4⟯ W, ∀ x, Φ (j x) = j (φ x) := by
  obtain ⟨c, r, hc, ⟨D⟩⟩ := hW.exists_diffeomorph_spunBody
  obtain ⟨d, hd⟩ := SpunBody.exists_boundary_diffeomorph D hj hrange
  obtain ⟨Φ, hΦ⟩ :=
    hc.extends_of_zero (fun h ψ => h.extends_of_criterion H ψ) ((d.symm.trans φ).trans d)
  refine ⟨(D.trans Φ).trans D.symm, fun x => ?_⟩
  change D.symm (Φ (D (j x))) = j (φ x)
  rw [hd, hΦ]
  simp [← hd]

end HandleCalculus
