/-
A balanced diagram drawn on another Riemann surface.
-/
import Canon.Lemmas.FloerApplications.Sutured.Split.OverlapOrientation
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Sutured.DiagramCircles

/-!
# A balanced diagram with another complex structure

An orientation-preserving diffeomorphism of a Riemann surface onto the surface of a balanced diagram
gives a balanced diagram on that Riemann surface, with the circles drawn back.

## Main definition

* `FurtherNotions.reparametrised`: the diagram on the other surface.
-/

open scoped Manifold ContDiff
open Set Function Topology Sutured FarFloer.Sutured

noncomputable section

namespace FurtherNotions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ) {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
  (e : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface)

/-- The differential of the composed inclusion. -/
theorem mfderiv_inclusion_comp (x : X) : mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ e) x =
    (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion (e x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x) :=
  mfderiv_comp x (D.contMDiff.mdifferentiable (by simp) _) (e.mdifferentiable (by simp) x)

/-- The composed inclusion has the same image. -/
theorem range_inclusion_comp : range (D.inclusion ∘ e) = range D.inclusion :=
  e.toHomeomorph.surjective.range_comp _

/-- A circle drawn back has the same image in the manifold. -/
theorem image_inclusion_symm_comp (c : Circle → D.Surface) :
    (D.inclusion ∘ e) '' range (e.symm ∘ c) = D.inclusion '' range c := by
  rw [← range_comp, ← range_comp]
  exact congrArg range (funext fun u => congrArg D.inclusion (e.apply_symm_apply _))

/-- The circles drawn back are the preimage of the circles. -/
theorem circleSet_symm_comp {n : ℕ} (a : Fin n → Circle → D.Surface) :
    Manifold3.circleSet (fun i => e.symm ∘ a i) = e ⁻¹' Manifold3.circleSet a := by
  simp only [Manifold3.circleSet, preimage_iUnion, range_comp]
  refine iUnion_congr fun i => Set.ext fun x => ⟨?_, fun hx => ⟨e x, hx, e.symm_apply_apply x⟩⟩
  rintro ⟨y, hy, rfl⟩
  rwa [mem_preimage, e.apply_symm_apply]

/-- Components of the complement of the circles drawn back reach the boundary if those of the
complement of the circles do. -/
theorem reaches_symm_comp {n : ℕ} {a : Fin n → Circle → D.Surface}
    (h : ∀ p ∉ Manifold3.circleSet a,
      (closure (D.inclusion '' connectedComponentIn (Manifold3.circleSet a)ᶜ p) ∩
        (𝓡∂ 3).boundary M).Nonempty) :
    ∀ q ∉ Manifold3.circleSet (fun i => e.symm ∘ a i),
      (closure ((D.inclusion ∘ e) ''
        connectedComponentIn (Manifold3.circleSet fun i => e.symm ∘ a i)ᶜ q) ∩
          (𝓡∂ 3).boundary M).Nonempty := fun q hq => by
  rw [circleSet_symm_comp] at hq ⊢
  rw [← preimage_compl, image_comp,
    show e '' connectedComponentIn (e ⁻¹' (Manifold3.circleSet a)ᶜ) q =
      connectedComponentIn (Manifold3.circleSet a)ᶜ (e q) from
    (e.toHomeomorph.image_connectedComponentIn hq).trans
      (congrArg (connectedComponentIn · (e q)) (image_preimage_eq _ e.surjective))]
  exact h (e q) hq

variable [RiemannSurface X]

/-- A smooth circle drawn back is a smooth circle. -/
theorem isSmoothEmbedding_symm_comp {c : Circle → D.Surface}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (e.symm ∘ c) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  obtain ⟨hs, hi, hd⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨e.symm.contMDiff.comp hs, e.symm.injective.comp hi, fun u => ?_⟩
  rw [mfderiv_comp u (e.symm.mdifferentiable (by simp) _) (hs.mdifferentiable (by simp) u)]
  exact (e.symm.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (hd u)

/-- **The diagram on another surface**: the balanced diagram with the circles drawn back along an
orientation-preserving diffeomorphism. -/
abbrev reparametrised (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) :
    BalancedDiagram γ where
  size := D.size
  Surface := X
  inclusion := D.inclusion ∘ e
  lower i := e.symm ∘ D.lower i
  upper i := e.symm ∘ D.upper i
  field := D.field
  height := D.height
  lowerZero := D.lowerZero
  upperZero := D.upperZero
  tori_eq_empty := D.tori_eq_empty
  isGradientLike := D.isGradientLike
  isEmbedding := D.isEmbedding.comp e.toHomeomorph.isEmbedding
  contMDiff := D.contMDiff.comp e.contMDiff
  injective_mfderiv x := by
    have : IsManifold 𝓘(ℝ, ℂ) ∞ X := HeegaardFloer.SmoothEmbedding.isManifold_real _
    have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
    rw [mfderiv_inclusion_comp]
    exact (D.injective_mfderiv _).comp (e.mfderivToContinuousLinearEquiv (by simp) x).injective
  range_inclusion := (range_inclusion_comp D e).trans D.range_inclusion
  positive x := by
    set L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x
    set κ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion (e x)
    have hL : ∀ v : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ e) x v :
        EuclideanSpace ℝ (Fin 3)) = κ (L v) := fun v =>
      DFunLike.congr_fun (mfderiv_inclusion_comp D e x) v
    refine (isPositiveFrame_iff_det _ _).2 ?_
    show 0 < o.sign spaceBasis.orientation (D.inclusion (e x)) *
      spaceDet ![D.field (D.inclusion (e x)),
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ e) x (1 : ℂ) : EuclideanSpace ℝ (Fin 3)),
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) (D.inclusion ∘ e) x Complex.I : EuclideanSpace ℝ (Fin 3))]
    rw [hL 1, hL Complex.I]
    exact lt_of_lt_of_eq (mul_pos (he x) ((isPositiveFrame_iff_det _ _).1 (D.positive (e x))))
      ((mul_left_comm _ _ _).trans (congrArg _ (spaceDet_comp_plane _ κ L).symm))
  lower_isSmoothEmbedding i := isSmoothEmbedding_symm_comp D e (D.lower_isSmoothEmbedding i)
  upper_isSmoothEmbedding i := isSmoothEmbedding_symm_comp D e (D.upper_isSmoothEmbedding i)
  range_lower i := by
    rw [image_inclusion_symm_comp, D.range_lower i, range_inclusion_comp]
  range_upper i := by
    rw [image_inclusion_symm_comp, D.range_upper i, range_inclusion_comp]
  transverse := FloerAnalysis.MOV.crosses_comp e.symm
    (fun i => (D.lower_isSmoothEmbedding i).contMDiff)
    (fun i => (D.upper_isSmoothEmbedding i).contMDiff) D.transverse
  lower_reaches := reaches_symm_comp D e D.lower_reaches
  upper_reaches := reaches_symm_comp D e D.upper_reaches

end FurtherNotions

end
