/-
Moving a path of almost complex structures towards multiplication by `i`.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Blend
import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform

/-!
# Cut paths

A path `J` of almost complex structures that is tamed by forms which tame `i` is joined to `i`: for
a function `χ` with values in `[0, 1]` on a vector space `W` there are paths that depend smoothly on
the points of `W`.  They are equal to `J` where `χ = 1`, and to `i` where `χ = 0` or `J` is `i`.

## Main definitions

* `SeidelSmith.cutPath χ J w`: the paths.
* `SeidelSmith.IsNearI J`: the condition on `J`.

## Main results

* `SeidelSmith.isNearI_of_pos`: tamed structures satisfy it.
* `SeidelSmith.IsNearI.endAt_cutPath_mul_self`,
  `SeidelSmith.IsNearI.contDiffOn_coefficients_cutPath`: these are smooth families of paths of
  almost complex structures.
* `SeidelSmith.endAt_cutPath_of_eq_zero`, `SeidelSmith.IsNearI.endAt_cutPath_of_eq_one`,
  `SeidelSmith.endAt_cutPath_of_eq`: their values.
-/

open Set HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis FloerAnalysis.Scaling FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {m : ℕ} {Z : Type*} [TopologicalSpace Z] [ChartedSpace (Fin m → ℂ) Z]
  {W : Type*} {χ : W → ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z}

/-- The structures of the path `J` moved towards `i`: they are `J` where `χ = 1` and `i` where
`χ = 0`. -/
def cutPath (χ : W → ℝ) (J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z) (w : W) :
    EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z :=
  blendPath (χ w) (complexStructurePath Z) (complexStructurePath Z) J (complexStructurePath Z)
    (complexStructurePath Z)

/-- The structures of the path `J` are so near to `i` that they can be moved to `i`. -/
def IsNearI (J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) Z) : Prop :=
  ∀ c ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ : Z,
    IsUnit (c • endAt J s ζ + (2 - c) • mulI (Fin m → ℂ))

/-- Structures tamed by forms that tame `i` can be moved to `i`. -/
theorem isNearI_of_pos (h : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ζ : Z, ∃ B : (Fin m → ℂ) → (Fin m → ℂ) →ₗ[ℝ] ℝ,
    ∀ v ≠ 0, 0 < B v (endAt J s ζ v) ∧ 0 < B v (Complex.I • v)) : IsNearI J := by
  intro c hc s hs ζ
  obtain ⟨B, hB⟩ := h s hs ζ
  refine isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  by_contra hv0
  have h1 := congrArg (B v) hv
  have h2 : B v (c • endAt J s ζ v + (2 - c) • Complex.I • v) = 0 := h1.trans (map_zero _)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h2
  obtain ⟨h3, h4⟩ := hB v hv0
  have h5 : 0 < (2 - c) * B v (Complex.I • v) := mul_pos (by linarith [hc.2]) h4
  linarith [mul_nonneg hc.1 h3.le]

theorem IsNearI.isUnit_blendSum (h : IsNearI J) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ζ : Z) :
    IsUnit (endAt (blendSum c (complexStructurePath Z) (complexStructurePath Z) J
      (complexStructurePath Z) (complexStructurePath Z)) s ζ) := by
  convert h c hc s hs ζ using 1
  show (1 - c) • (mulI (Fin m → ℂ) - mulI (Fin m → ℂ)) + c • (endAt J s ζ - mulI (Fin m → ℂ)) +
    (mulI (Fin m → ℂ) + mulI (Fin m → ℂ)) = _
  module

/-- The structures of a cut path square to `-1`. -/
theorem IsNearI.endAt_cutPath_mul_self (h : IsNearI J) (hχ : ∀ w, χ w ∈ Icc (0 : ℝ) 1) (w : W)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ζ : Z) :
    endAt (cutPath χ J w) s ζ * endAt (cutPath χ J w) s ζ = -1 :=
  endAt_blendPath_mul_self (mulI_mul_mulI (E := Fin m → ℂ)) (h.isUnit_blendSum (hχ w) hs ζ)

theorem isUnit_mulI_add_mulI : IsUnit (mulI (Fin m → ℂ) + mulI (Fin m → ℂ)) := by
  refine isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
  have h : Complex.I • v + Complex.I • v = 0 := hv
  rw [← two_smul ℂ, smul_smul] at h
  exact (smul_eq_zero.1 h).resolve_left (by simp)

/-- Where `χ = 0` the cut path is `i`. -/
theorem endAt_cutPath_of_eq_zero {w : W} (hw : χ w = 0) (s : ℝ) (ζ : Z) :
    endAt (cutPath χ J w) s ζ = mulI (Fin m → ℂ) := by
  show blendStructure (χ w) _ _ _ _ _ = _
  rw [hw]
  exact blendStructure_zero (mulI_mul_mulI (E := Fin m → ℂ)) (mulI_mul_mulI (E := Fin m → ℂ))
    isUnit_mulI_add_mulI

/-- Where `χ = 1` the cut path is the given one. -/
theorem IsNearI.endAt_cutPath_of_eq_one (h : IsNearI J) {w : W} (hw : χ w = 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {ζ : Z} (hJ : endAt J s ζ * endAt J s ζ = -1) :
    endAt (cutPath χ J w) s ζ = endAt J s ζ := by
  show blendStructure (χ w) _ _ _ _ _ = _
  rw [hw]
  refine blendStructure_one hJ (mulI_mul_mulI (E := Fin m → ℂ)) ?_
  convert h 1 ⟨zero_le_one, le_rfl⟩ s hs ζ using 1
  rw [one_smul, show (2 - 1 : ℝ) = 1 by norm_num, one_smul]
  rfl

/-- Where the given path is `i`, so is the cut path. -/
theorem endAt_cutPath_of_eq {w : W} {s : ℝ} {ζ : Z} (hJ : endAt J s ζ = mulI (Fin m → ℂ)) :
    endAt (cutPath χ J w) s ζ = mulI (Fin m → ℂ) :=
  blendStructure_of_eq rfl hJ isUnit_mulI_add_mulI

/-- The cut paths depend smoothly on the point. -/
theorem IsNearI.contDiffOn_coefficients_cutPath [NormedAddCommGroup W] [NormedSpace ℝ W]
    [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ Z] (h : IsNearI J)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J)
    (hZ : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) (complexStructurePath Z)) (hχ : ContDiff ℝ ∞ χ)
    (hχ' : ∀ w, χ w ∈ Icc (0 : ℝ) 1) (ζ₀ : Z) :
    ContDiffOn ℝ ∞ (fun b : W × (ℝ × (Fin m → ℂ)) => coefficients (cutPath χ J b.1) ζ₀ b.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin m → ℂ) ζ₀).target)) := by
  have hI := (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hZ).2 ζ₀
  have hJ' := (isAlmostComplexPath_iff_contDiffOn_coefficients.1 hJ).2 ζ₀
  exact contDiffOn_coefficients_blendPath (Λ := univ) hχ.contDiffOn
    (I := fun _ => complexStructurePath Z) hI hI hJ' hI
    (hI.comp contDiff_snd.contDiffOn fun b hb => hb.2)
    fun w _ s hs ζ => h.isUnit_blendSum (hχ' w) hs ζ

end SeidelSmith
