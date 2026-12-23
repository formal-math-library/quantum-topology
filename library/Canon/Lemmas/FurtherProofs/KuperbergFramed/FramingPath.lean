/-
The coordinates of tangent vectors along a path of framings.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CombingTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FanCurve

/-!
# Coordinates along a path of framings

In a continuous family of framings the coordinates of a tangent vector, the normal of a surface and
the direction of a tangent vector against the combing depend continuously on the parameter and the
point.

## Main results

* `FurtherProofs.KuperbergFramed.continuous_symm_family`: the coordinates of a tangent vector.
* `FurtherProofs.KuperbergFramed.continuousAt_frameImage_family`: those of the image of a vector.
* `FurtherProofs.KuperbergFramed.continuousAt_combingTurn_family`: its direction.
-/

open Set Filter Kuperberg Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {K : X → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **The coordinates of a tangent vector** in a continuous family of frames are continuous. -/
theorem continuous_symm_family (hF : IsFraming o F)
    (hK : Continuous fun q : (X × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) :
    Continuous fun q : X × TangentBundle (𝓡 3) M => (K q.1 q.2.1).symm q.2.2 := by
  let R : X × M → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun q =>
    ((K q.1 q.2).trans (F q.2).symm).toContinuousLinearEquiv
  have hR : Continuous R := continuous_clm_apply.2 fun v =>
    hF.continuous_symm.comp (hK.comp (continuous_id.prodMk continuous_const))
  have hRu : ∀ q, IsUnit (R q) := fun q => ContinuousLinearMap.isUnit_iff_bijective.2
    ((K q.1 q.2).trans (F q.2).symm).bijective
  have hinv : Continuous fun q => Ring.inverse (R q) := continuous_iff_continuousAt.2 fun q => by
    obtain ⟨u, hu⟩ := hRu q
    exact ContinuousAt.comp (hu ▸ NormedRing.inverse_continuousAt u) hR.continuousAt
  refine ((hinv.comp (continuous_fst.prodMk ((FiberBundle.continuous_proj _ _).comp
    continuous_snd))).clm_apply (hF.continuous_symm.comp continuous_snd)).congr fun q => ?_
  obtain ⟨v, hv⟩ := (K q.1 q.2.1).surjective q.2.2
  have h1 : (F q.2.1).symm q.2.2 = R (q.1, q.2.1) v := congrArg (F q.2.1).symm hv.symm
  rw [← hv, LinearEquiv.symm_apply_apply]
  change Ring.inverse (R (q.1, q.2.1)) ((F q.2.1).symm q.2.2) = v
  rw [h1]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v)
    (Ring.inverse_mul_cancel _ (hRu (q.1, q.2.1)))

/-- The differential of a function in a continuous family of frames is continuous. -/
theorem continuous_frameGradient_family (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hK : Continuous fun q : (X × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) (i : Fin 3) :
    Continuous fun q : X × M => frameGradient (K q.1) h q.2 i :=
  (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
    ((hh.continuous_tangentMap (by simp)).comp (hK.comp (continuous_id.prodMk continuous_const)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E → M} {z : E}

/-- The coordinates of the image of a vector in a continuous family of frames are continuous. -/
theorem continuousAt_frameImage_family (hF : IsFraming o F)
    (hK : Continuous fun q : (X × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hG : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) 1 G z) (w : E) (t : X) :
    ContinuousAt (fun q : X × E => frameImage (K q.1) G w q.2) (t, z) := by
  have h1 : Continuous fun x : E => (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) E) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp (Continuous.prodMk_left w)
  have h2 : ContinuousAt (fun x : E => tangentMap 𝓘(ℝ, E) (𝓡 3) G ⟨x, w⟩) z :=
    (continuousAt_tangentMap (p := ⟨z, w⟩) hG).comp
      (f := fun x : E => (⟨x, w⟩ : TangentBundle 𝓘(ℝ, E) E)) h1.continuousAt
  exact (continuous_symm_family hF hK).continuousAt.comp
    (f := fun q : X × E => (q.1, tangentMap 𝓘(ℝ, E) (𝓡 3) G ⟨q.2, w⟩))
    (continuousAt_fst.prodMk (ContinuousAt.comp (x := (t, z)) (f := Prod.snd) h2 continuousAt_snd))

/-- **The direction of the image of a vector** against the combing is continuous in a continuous
family of framings. -/
theorem continuousAt_combingTurn_family (hF : IsFraming o F)
    (hK : Continuous fun q : (X × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, K q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M)) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hG : ContMDiffAt 𝓘(ℝ, E) (𝓡 3) 1 G z) (w : E) (t : X) :
    ContinuousAt (fun q : X × E =>
      combingTurn (K q.1) h (G q.2) (frameImage (K q.1) G w q.2)) (t, z) := by
  have h1 : ∀ i : Fin 3, ContinuousAt (fun q : X × E => frameImage (K q.1) G w q.2 i) (t, z) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp
      (continuousAt_frameImage_family hF hK hG w t)
  have h2 : ∀ i : Fin 3, ContinuousAt (fun q : X × E => frameGradient (K q.1) h (G q.2) i) (t, z) :=
    fun i => (continuous_frameGradient_family hh hK i).continuousAt.comp
      (f := fun q : X × E => (q.1, G q.2)) (continuousAt_fst.prodMk
        (ContinuousAt.comp (x := (t, z)) (f := Prod.snd) hG.continuousAt continuousAt_snd))
  have h3 := ((h1 0).mul (ContinuousAt.sqrt (tendsto_finsetSum Finset.univ
    fun i _ => ((h2 i).pow 2).tendsto))).prodMk (((h1 1).mul (h2 2)).sub ((h1 2).mul (h2 1)))
  exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp h3

end FurtherProofs.KuperbergFramed
