import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Lemmas.SharedLemmasB.SkeinTubes
import Canon.Other.Proofs.Skein.Stated.Tangle

/-!
# Tubes about framed loops

The loops of a framed link in the thickening of an oriented surface are the middle lines of disjoint
solid tori, whose ribbons leave the loops in the direction of the framing.

## Main results

* `Published.Links.TangleTubes.exists_isLoopTubes`
-/

noncomputable section

open Set Filter Function Canon Canon.Skein unitInterval
open scoped Manifold ContDiff Topology

namespace Published.Links.TangleTubes

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The midpoint of the unit interval. -/
abbrev half : I := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The maps `f i` are disjoint embedded tubes about the framed loops `B i`, with middle line `B i`,
and their ribbons leave the loops in the direction of the framing. -/
structure IsLoopTubes {n : ℕ} (B : Fin n → ℝ → FramedPoint F)
    (f : Fin n → C(Circle × I × I, F × ℝ)) : Prop where
  injective : Injective fun p : Fin n × (Circle × I × I) => f p.1 p.2
  core : ∀ i t, f i (Circle.exp (2 * Real.pi * t), half, half) = (B i t).proj
  framed : ∀ i t, ∃ L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ,
    HasMFDerivAt 𝓘(ℝ) thickeningModel
      (fun s => f i (Circle.exp (2 * Real.pi * t), projIcc 0 1 zero_le_one (1 / 2 + s), half)) 0 L ∧
    ∃ c > (0 : ℝ), L 1 = c • (B i t).vector

/-- **Tubes about the loops of a tangle** over an oriented surface. -/
theorem exists_isLoopTubes [T2Space F] (o : Canon.ManifoldOrientation (𝓡∂ 2) F)
    (K : Canon.FramedLink thickeningModel (F × ℝ))
    (hK : ∀ i t, (𝓡∂ 2).IsInteriorPoint (K.band i t).proj.1) : ∃ f, IsLoopTubes K.band f := by
  have hint : Skein.OtherBridge.IsInterior K := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    show (K.band i t).proj ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).interior (F × ℝ)
    rw [ModelWithCorners.interior_prod]
    exact ⟨hK i t, BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨b, hb⟩ := Skein.OtherBridge.exists_isGermOf hint
  obtain ⟨w, hw, hfam⟩ := Skein.exists_pos_forall_isBandFamily_thinBand (Φ := fun _ => b)
    (fun i => (hb.1.1 i).comp contDiff_snd.contMDiff) fun _ _ => hb.1
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
  obtain ⟨f, hf, hfb⟩ := SharedLemmasB.exists_tubes
    (Manifold.Orientation.ofOther (o.prod Canon.ManifoldOrientation.real)) hE
    (hfam 0 (by simp) w hw le_rfl)
  have hfb' : ∀ i (t s : ℝ), |s| ≤ 1 / 4 →
      f i (Circle.exp (2 * Real.pi * t), projIcc 0 1 zero_le_one (1 / 2 + s), half) =
        b i (t, 4 * w * s) := by
    intro i t s hs
    obtain ⟨h1, h2⟩ := abs_le.1 hs
    have h := hfb i t ⟨1 / 2 + 2 * s, by linarith, by linarith⟩
    rw [Skein.thinBand_apply] at h
    convert h using 3
    · rw [projIcc_of_mem _ (⟨by linarith, by linarith⟩ : 1 / 2 + s ∈ Icc (0 : ℝ) 1)]
      exact congrArg (·, half) (Subtype.ext (by simp only [FramedLink.band]; ring))
    · ring
  refine ⟨f, hf, fun i t => ?_, fun i t => ?_⟩
  · have h := hfb' i t 0 (by norm_num)
    rw [mul_zero, hb.core] at h
    refine Eq.trans ?_ h
    rw [add_zero, projIcc_of_mem _ (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)]
  · have hg : HasFDerivAt (fun s : ℝ => (t, 4 * w * s))
        ((0 : ℝ →L[ℝ] ℝ).prod ((4 * w) • ContinuousLinearMap.id ℝ ℝ)) 0 :=
      (hasFDerivAt_const t 0).prodMk ((hasFDerivAt_id (0 : ℝ)).const_mul (4 * w))
    have hD : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (b i) (t, 4 * w * 0) :=
      (hb.1.1 i).mdifferentiableAt (by simp)
    refine ⟨_, (HasMFDerivAt.comp (0 : ℝ) hD.hasMFDerivAt hg.hasMFDerivAt).congr_of_eventuallyEq ?_,
      4 * w, by positivity, ?_⟩
    · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
      exact hfb' i t s (by simpa using hs)
    · have h := hb.width i t
      show mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (b i) (t, 4 * w * 0) ((0 : ℝ), 4 * w * (1 : ℝ)) =
        (4 * w) • Skein.OtherBridge.framingVec K i t
      rw [← h, mul_zero, show ((0 : ℝ), 4 * w * (1 : ℝ)) = (4 * w) • ((0 : ℝ), (1 : ℝ)) by simp]
      exact (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (b i) (t, 0)).map_smul (4 * w) ((0 : ℝ), (1 : ℝ))

end Published.Links.TangleTubes
