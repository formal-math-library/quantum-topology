/-
The Lagrangian of a knot as a submanifold of the resolved conifold.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Conifold
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldStructures
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalEnd
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The Lagrangian of a knot as a submanifold

## Main results

* `FurtherProofs.OoguriVafa.isClosedEmbedding_of_isProperSolidTorus`: a properly embedded solid
  torus as a map of the thickened annulus.
* `FurtherProofs.OoguriVafa.isSmoothEmbedding_of_isKnotLagrangian`: the Lagrangian of a knot is a
  closed submanifold on which the symplectic form vanishes.
-/

open ConifoldTransition Function Homfly Manifold Real Set SkeinCount
open scoped ContDiff

namespace FurtherProofs.OoguriVafa

/-- The coordinates of the solid torus are smooth on the thickened annulus. -/
theorem contMDiffAt_torusCoord (x : ℝ × ℂ) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞
    (fun m : SkeinCount.thickening Annulus.region => torusCoord x.1 m) (torusPoint x) :=
  contMDiffAt_subtype_iff.2 (contDiffAt_torusCoord x).contMDiffAt

/-- The differentials of the coordinates are injective. -/
theorem injective_mfderiv_torusCoord (x : ℝ × ℂ) : Injective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ)
    (fun m : SkeinCount.thickening Annulus.region => torusCoord x.1 m) (torusPoint x)) := by
  have h1 := ((contDiff_coe_torusPoint.differentiable (by simp)
    (torusCoord x.1 (torusPoint x))).hasFDerivAt.hasMFDerivAt).comp (torusPoint x)
    ((contMDiffAt_torusCoord x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : (fun y => (torusPoint y : EuclideanSpace ℝ (Fin 3))) ∘
      (fun m : SkeinCount.thickening Annulus.region => torusCoord x.1 m) = Subtype.val :=
    funext fun m => congrArg Subtype.val (torusPoint_torusCoord x.1 m)
  rw [h2] at h1
  have h3 : Injective (mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : SkeinCount.thickening Annulus.region → _) (torusPoint x)) :=
    (IsSmoothEmbedding.of_opens (I := 𝓡 3) (n := ∞) _).isImmersion.injective_mfderiv (by simp) _
  rw [h1.mfderiv] at h3
  exact Injective.of_comp h3

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : SkeinCount.thickening Annulus.region → V}

/-- A map of the thickened annulus that is smooth in the coordinates of the solid torus, and its
differentials. -/
theorem contMDiffAt_and_mfderiv_eq (hf : ContDiff ℝ ∞ fun x => f (torusPoint x)) (x : ℝ × ℂ) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, V) ∞ f (torusPoint x) ∧ ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, V) f (torusPoint x) v =
      fderiv ℝ (fun y => f (torusPoint y)) x (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ)
        (fun m : SkeinCount.thickening Annulus.region => torusCoord x.1 m) (torusPoint x) v) := by
  have h1 : (fun y => f (torusPoint y)) ∘
      (fun m : SkeinCount.thickening Annulus.region => torusCoord x.1 m) = f :=
    funext fun m => congrArg f (torusPoint_torusCoord x.1 m)
  have h2 := (hf.contMDiff (torusCoord x.1 (torusPoint x))).comp (torusPoint x)
    (contMDiffAt_torusCoord x)
  have h3 := ((hf.differentiable (by simp)
    (torusCoord x.1 (torusPoint x))).hasFDerivAt.hasMFDerivAt).comp (torusPoint x)
    ((contMDiffAt_torusCoord x).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [h1] at h2 h3
  refine ⟨h2, fun v => ?_⟩
  rw [h3.mfderiv, torusCoord_torusPoint]
  rfl

/-- **A properly embedded solid torus** is a closed embedding of the thickened annulus. -/
theorem isClosedEmbedding_of_isProperSolidTorus [ProperSpace V]
    (hf : IsProperSolidTorus fun x => f (torusPoint x)) : Topology.IsClosedEmbedding f := by
  obtain ⟨h1, -, -, h2, h3⟩ := hf
  have hc : Continuous f := continuous_iff_continuousAt.2 fun m => by
    obtain ⟨x, rfl⟩ := torusPoint_surjective m
    exact (contMDiffAt_and_mfderiv_eq h1 x).1.continuousAt
  have hp : Continuous torusPoint := continuous_induced_rng.2 contDiff_coe_torusPoint.continuous
  refine .of_continuous_injective_isClosedMap hc (fun m m' h => ?_)
    (isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩).isClosedMap
  · obtain ⟨x, rfl⟩ := torusPoint_surjective m
    obtain ⟨x', rfl⟩ := torusPoint_surjective m'
    obtain ⟨h4, k, hk⟩ := h2 _ _ h.symm
    exact torusPoint_eq_iff.2 ⟨k, Prod.ext (sub_eq_iff_eq_add'.1 hk) (h4.trans (add_zero _).symm)⟩
  · obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    refine ((h3 r).isCompact_closure.image hp).of_isClosed_subset (hK.isClosed.preimage hc)
      fun m hm => ⟨torusCoord π m, subset_closure ⟨?_, ?_⟩, torusPoint_torusCoord π m⟩
    · have h4 := Complex.arg_mem_Ioc (Homfly.shadow m * Complex.exp (-π * Complex.I))
      constructor <;> simp only [torusCoord] <;> linarith [h4.1, h4.2]
    · simpa [torusPoint_torusCoord] using hr hm

end

/-- **The Lagrangian of a knot** is a closed submanifold, on which the symplectic form vanishes. -/
theorem isSmoothEmbedding_of_isKnotLagrangian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [TopologicalSpace X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X] {η : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ} {e : X → Coord}
    {σ : SymplecticForm 𝓘(ℝ, E) X} (hX : IsResolvedConifold η e σ)
    {γ w : ℝ → EuclideanSpace ℝ (Fin 4)} {i : SkeinCount.thickening Annulus.region → X}
    (hi : IsKnotLagrangian η γ w (e ∘ i)) :
    IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i ∧ IsClosed (range i) ∧
      pullback (𝓡 3) 𝓘(ℝ, E) i σ.toFun = 0 := by
  have h1 := isClosedEmbedding_of_isProperSolidTorus hi.isProperSolidTorus
  have he := hX.isSmoothEmbedding
  have hi0 : Continuous i := he.isEmbedding.continuous_iff.2 h1.continuous
  have h2 := contMDiffAt_and_mfderiv_eq hi.isProperSolidTorus.1
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, Coord) ∞ (e ∘ i) := fun m => by
    obtain ⟨x, rfl⟩ := torusPoint_surjective m
    exact (h2 x).1
  have hi1 : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ i := fun m =>
    contMDiffAt_of_comp_eq_of_injective_mfderiv he.contMDiff hf hi0 (fun _ => rfl)
      (he.isImmersion.injective_mfderiv (by simp) _)
  have h3 : ∀ m v, mfderiv (𝓡 3) 𝓘(ℝ, Coord) (e ∘ i) m v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (i m) (mfderiv (𝓡 3) 𝓘(ℝ, E) i m v) := fun m v =>
    DFunLike.congr_fun (mfderiv_comp m ((he.contMDiff _).mdifferentiableAt (by simp))
      ((hi1 m).mdifferentiableAt (by simp))) v
  refine ⟨⟨isImmersion_of_injective_mfderiv (by simp) hi1 fun m => ?_,
    .of_comp hi0 he.contMDiff.continuous h1.isEmbedding⟩, ?_, funext fun m =>
      ContinuousAlternatingMap.ext fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := torusPoint_surjective m
    refine .of_comp (f := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e (i (torusPoint x))) fun v v' hv =>
      injective_mfderiv_torusCoord x ((hi.isLagrangianImmersion.2 x).1 ?_)
    exact ((h2 x).2 v).symm.trans ((h3 _ v).trans (hv.trans ((h3 _ v').symm.trans ((h2 x).2 v'))))
  · have h4 : range i = e ⁻¹' range (e ∘ i) := by
      rw [range_comp, he.isEmbedding.injective.preimage_image]
    exact h4 ▸ h1.isClosed_range.preimage he.contMDiff.continuous
  · obtain ⟨x, rfl⟩ := torusPoint_surjective m
    have h4 : pullback (𝓡 3) 𝓘(ℝ, E) i σ.toFun (torusPoint x) v = σ.toFun (i (torusPoint x))
        ![mfderiv (𝓡 3) 𝓘(ℝ, E) i (torusPoint x) (v 0),
          mfderiv (𝓡 3) 𝓘(ℝ, E) i (torusPoint x) (v 1)] :=
      congrArg (σ.toFun (i (torusPoint x))) (funext fun k => by fin_cases k <;> rfl)
    refine h4.trans ?_
    rw [hX.form_apply, ← h3, ← h3, (h2 x).2, (h2 x).2]
    exact (((hi.isLagrangianImmersion.2 x).2 _).2 (mem_range_self _)).2 _

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
