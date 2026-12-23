/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BoxCoord
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceThick
import Canon.Lemmas.Skein.PreservesLocalDiffeo

/-!
# The boxes over the faces and the thickened faces

The coordinates of the box over a face are those of the thickened face, up to a translation.

## Main results

* `FurtherTheorems.SLnInjective.IsFaceCharts.isBoxCoord`: they are coordinates of a box.
* `FurtherTheorems.SLnInjective.IsFaceCharts.tangentPairMap_boxChart`: framed points above the bottom.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The part of the thickened surface over a part of a face is an image of the coordinates. -/
theorem image_thickChart {S : Type*} (κ : EuclideanSpace ℝ (Fin 2) → S) (ε : Fin 3 → ℝ)
    (B : Set ℝ) : thickChart κ ε '' {p | p 0 ∈ B} = Prod.fst ⁻¹' (κ '' {p | p 0 ∈ B}) := by
  ext ⟨s, z⟩
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨!₂[p 0, p 1], hp, congrArg Prod.fst h⟩
  · rintro ⟨p, hp, h⟩
    refine ⟨!₂[p 0, p 1, z - heightTilt ε (p 1)], hp, Prod.ext ?_ ?_⟩
    · rw [← show κ p = s from h]
      refine congrArg κ ?_
      ext i
      fin_cases i <;> rfl
    · show z - heightTilt ε (p 1) + heightTilt ε (p 1) = z
      ring

/-- The derivative of the distance above the bottom. -/
theorem deriv_boxDistance_of_nonneg {t : ℝ} (ht : 0 ≤ t) : deriv boxDistance t = 1 := by
  have h : EqOn boxDistance (fun t => t + 1 / 8) (Ici 0) := fun t ht => boxDistance_of_nonneg ht
  rw [← (contDiff_boxDistance.differentiable (by simp) t).derivWithin (uniqueDiffOn_Ici _ t ht),
    derivWithin_congr h (h ht), derivWithin_add_const]
  exact derivWithin_id' _ _ (uniqueDiffOn_Ici _ t ht)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}

/-- The coordinates of the box over a face are coordinates of a box. -/
theorem IsFaceCharts.isBoxCoord (hk : IsFaceCharts o lam κ) (f : F) (ε : Fin 3 → ℝ) :
    IsBoxCoord (boxChart (κ f) ε) where
  isLocalDiffeomorph := isLocalDiffeomorph_of_preserves (hk.isOrientedBall_boxChart f ε).1
    (hk.isOrientedBall_boxChart f ε).2.1
  injective := hk.injective_boxChart f ε
  isClosed_image a ha := by
    have h : boxChart (κ f) ε '' {q | a ≤ q 0} =
        thickChart (κ f) ε '' {p | p 0 ∈ Ici (a + 1 / 8)} := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨q, hq, rfl⟩
        have hq' : a ≤ q 0 := hq
        rw [boxChart_of_nonneg _ _ (ha.trans hq')]
        exact ⟨_, by simpa using hq', rfl⟩
      · rintro _ ⟨p, hp, rfl⟩
        have hp' : a + 1 / 8 ≤ p 0 := hp
        refine ⟨!₂[p 0 - 1 / 8, p 1 - 3, p 2], ?_, ?_⟩
        · show a ≤ p 0 - 1 / 8
          linarith
        · rw [boxChart_of_nonneg _ _ (show 0 ≤ p 0 - 1 / 8 by linarith)]
          congr 1
          ext i
          fin_cases i <;> simp
    rw [h, image_thickChart]
    exact (hk.isClosed_image f _ (by linarith)).preimage continuous_fst

/-- **The framed points above the bottom** in the coordinates of the box over a face. -/
theorem IsFaceCharts.tangentPairMap_boxChart (hk : IsFaceCharts o lam κ) (f : F) (ε : Fin 3 → ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : 0 ≤ q 0) (u v : EuclideanSpace ℝ (Fin 3)) :
    tangentPairMap (J := 𝓡 3) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (boxChart (κ f) ε) ⟨q, u, v⟩ =
      tangentPairMap (J := 𝓡 3) (thickChart (κ f) ε) ⟨!₂[q 0 + 1 / 8, q 1 + 3, q 2], u, v⟩ := by
  set s : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[boxDistance (q 0), q 1 + 3, q 2] with hs
  have hsq : s q = !₂[q 0 + 1 / 8, q 1 + 3, q 2] := by rw [hs, ← boxDistance_of_nonneg hq]
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasMFDerivAt (𝓡 3) (𝓡 3) s q (ContinuousLinearMap.id ℝ _) := by
    refine HasFDerivAt.hasMFDerivAt ((hasFDerivWithinAt_univ).1
      (hasFDerivWithinAt_euclidean.2 fun i => ?_))
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · have h := (contDiff_boxDistance.differentiable (by simp) (q 0)).hasDerivAt
      rw [deriv_boxDistance_of_nonneg hq] at h
      have h2 := h.comp_hasFDerivAt q (hp 0)
      rw [one_smul] at h2
      exact h2
    · exact (hp 1).add_const 3
    · exact hp 2
  have h2 : MDifferentiableAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) ε) (s q) :=
    (contMDiffAt_thickChart (hk.contMDiffAt f !₂[s q 0, s q 1]
      (boxDistance_pos (q 0)))).mdifferentiableAt (by simp)
  have h3 : mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (boxChart (κ f) ε) q =
      mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (thickChart (κ f) ε) (s q) :=
    (h2.hasMFDerivAt.comp q h1).mfderiv
  rw [← hsq]
  show (⟨thickChart (κ f) ε (s q), mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (boxChart (κ f) ε) q u,
    mfderiv (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (boxChart (κ f) ε) q v⟩ :
      TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) = _
  rw [h3]
  rfl

end FurtherTheorems.SLnInjective
