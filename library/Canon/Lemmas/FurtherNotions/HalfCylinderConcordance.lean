/-
Concordance of field theories through half cylinders.
-/
import Canon.Lemmas.Supergeometry.Line.Concordance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Concordance of field theories through half cylinders

Stolz and Teichner call a field theory `Φ` over `X` concordant to a field theory `Ψ` if some field
theory over `X × ℝ` restricts, up to isomorphism, to the pullback of `Φ` on the half cylinder
`X × (1, ∞)` and to the pullback of `Ψ` on the half cylinder `X × (-∞, -1)`.  The library asks
instead for a field theory over `X × ℝ` whose slices at the times `0` and `1` are isomorphic to
`Φ` and `Ψ`.  The two relations are the same, in dimension `1|1` and in dimension `0|1`.

A field theory with given slices is pulled back along `(x, t) ↦ (x, ρ t)`, with `ρ` smooth, one
before the time `-1` and zero after the time `1`.  A field theory with given half cylinders is
pulled back along an affine change of time that takes the times `0` and `1` into the half lines.

## Main results

* `FurtherNotions.HalfCylinder.isConcordant_line_iff`: the comparison for field theories of dimension
  `1|1`.
* `FurtherNotions.HalfCylinder.isConcordant_point_iff`: the comparison for field theories of dimension
  `0|1`.
-/

open CategoryTheory Supermanifold TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherNotions.HalfCylinder

/-- The half line `(1, ∞)`. -/
abbrev upperHalfLine : Opens ℝ :=
  ⟨Set.Ioi 1, isOpen_Ioi⟩

/-- The half line `(-∞, -1)`. -/
abbrev lowerHalfLine : Opens ℝ :=
  ⟨Set.Iio (-1), isOpen_Iio⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

section Maps

open EuclideanFieldTheory (slice)

variable (I : ModelWithCorners ℝ E H) (X : Type u) [TopologicalSpace X] [ChartedSpace H X]

/-- The inclusion in `X × ℝ` of the part `X × U` over an open set `U` of times. -/
def cylinderInclusion (U : Opens ℝ) : C^∞⟮I.prod 𝓘(ℝ), X × U; I.prod 𝓘(ℝ), X × ℝ⟯ :=
  ⟨fun p => (p.1, p.2), contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)⟩

/-- The projection to `X` of the part `X × U` of the cylinder. -/
def cylinderProjection (U : Opens ℝ) : C^∞⟮I.prod 𝓘(ℝ), X × U; I, X⟯ :=
  ⟨Prod.fst, contMDiff_fst⟩

/-- The inclusion of `X` in `X × U` at a time in `U`. -/
def cylinderSlice {U : Opens ℝ} (t : U) : C^∞⟮I, X; I.prod 𝓘(ℝ), X × U⟯ :=
  ⟨fun x => (x, t), contMDiff_id.prodMk contMDiff_const⟩

/-- The map of `X × ℝ` that stops the time: it is the slice at `1` before the time `-1` and the
slice at `0` after the time `1`. -/
def stopTime : C^∞⟮I.prod 𝓘(ℝ), X × ℝ; I.prod 𝓘(ℝ), X × ℝ⟯ :=
  ⟨fun p => (p.1, Real.smoothTransition ((1 - p.2) / 2)), contMDiff_fst.prodMk
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const 2)).contMDiff.comp contMDiff_snd)⟩

/-- The affine change of time that takes `0` to `2` and `1` to `-2`. -/
def affineTime : C^∞⟮I.prod 𝓘(ℝ), X × ℝ; I.prod 𝓘(ℝ), X × ℝ⟯ :=
  ⟨fun p => (p.1, 2 - 4 * p.2), contMDiff_fst.prodMk
    ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_snd)⟩

/-- After the time `1` the map that stops the time is the slice at `0`. -/
theorem stopTime_comp_upper : (stopTime I X).comp (cylinderInclusion I X upperHalfLine) =
    (slice I X 0).comp (cylinderProjection I X upperHalfLine) :=
  ContMDiffMap.ext fun p => Prod.ext rfl <| Real.smoothTransition.zero_of_nonpos <| by
    have h : (1 : ℝ) < p.2 := p.2.2
    change (1 - (p.2 : ℝ)) / 2 ≤ 0
    linarith

/-- Before the time `-1` the map that stops the time is the slice at `1`. -/
theorem stopTime_comp_lower : (stopTime I X).comp (cylinderInclusion I X lowerHalfLine) =
    (slice I X 1).comp (cylinderProjection I X lowerHalfLine) :=
  ContMDiffMap.ext fun p => Prod.ext rfl <| Real.smoothTransition.one_of_one_le <| by
    have h : (p.2 : ℝ) < -1 := p.2.2
    change 1 ≤ (1 - (p.2 : ℝ)) / 2
    linarith

/-- The affine change of time takes the slice at `0` to the slice at `2`, in the upper half
cylinder. -/
theorem affineTime_comp_slice_zero : (affineTime I X).comp (slice I X 0) =
    (cylinderInclusion I X upperHalfLine).comp
      (cylinderSlice I X ⟨2, show (1 : ℝ) < 2 by norm_num⟩) :=
  ContMDiffMap.ext fun _ => Prod.ext rfl (show (2 : ℝ) - 4 * 0 = 2 by norm_num)

/-- The affine change of time takes the slice at `1` to the slice at `-2`, in the lower half
cylinder. -/
theorem affineTime_comp_slice_one : (affineTime I X).comp (slice I X 1) =
    (cylinderInclusion I X lowerHalfLine).comp
      (cylinderSlice I X ⟨-2, show (-2 : ℝ) < -1 by norm_num⟩) :=
  ContMDiffMap.ext fun _ => Prod.ext rfl (show (2 : ℝ) - 4 * 1 = -2 by norm_num)

end Maps

variable {I : ModelWithCorners ℝ E H} {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {n : ℤ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} {Y : Type u} [TopologicalSpace Y] [ChartedSpace G Y]
  [IsManifold J ∞ Y]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] {G' : Type*} [TopologicalSpace G']
  {K : ModelWithCorners ℝ F' G'} {Z : Type u} [TopologicalSpace Z] [ChartedSpace G' Z]
  [IsManifold K ∞ Z]

section Line

variable [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space X] [SecondCountableTopology X]
  {T : LineTwist 𝓘(ℝ, PUnit.{u + 1}) PUnit.{u + 1}} {𝕜 : Type} [RCLike 𝕜]

/-- A field theory of dimension `1|1` over `X` is concordant to another one if and only if some
field theory over `X × ℝ` restricts, up to isomorphism, to the pullback of the first on
`X × (1, ∞)` and to the pullback of the second on `X × (-∞, -1)`. -/
theorem isConcordant_line_iff (Φ Ψ : LineFieldTheory T I X (.const ⟨⟩) 𝕜) :
    Φ.IsConcordant Ψ ↔ ∃ Θ : LineFieldTheory T (I.prod 𝓘(ℝ)) (X × ℝ) (.const ⟨⟩) 𝕜,
      Nonempty (LineFieldTheory.Iso (Θ.pullback (cylinderInclusion I X upperHalfLine))
        (Φ.pullback (cylinderProjection I X upperHalfLine))) ∧
      Nonempty (LineFieldTheory.Iso (Θ.pullback (cylinderInclusion I X lowerHalfLine))
        (Ψ.pullback (cylinderProjection I X lowerHalfLine))) := by
  constructor
  · rintro ⟨Θ, e₀, e₁⟩
    refine ⟨Θ.comap (stopTime I X), ?_, ?_⟩
    · have := LineFieldTheory.nonempty_iso_comap e₀ (cylinderProjection I X upperHalfLine)
      rwa [LineFieldTheory.comap_comap, ← stopTime_comp_upper,
        ← LineFieldTheory.comap_comap] at this
    · have := LineFieldTheory.nonempty_iso_comap e₁ (cylinderProjection I X lowerHalfLine)
      rwa [LineFieldTheory.comap_comap, ← stopTime_comp_lower,
        ← LineFieldTheory.comap_comap] at this
  · rintro ⟨Θ, e₀, e₁⟩
    refine ⟨Θ.comap (affineTime I X), ?_, ?_⟩
    · have := LineFieldTheory.nonempty_iso_comap e₀ (cylinderSlice I X ⟨2, by simp⟩)
      rw [LineFieldTheory.comap_comap, ← affineTime_comp_slice_zero,
        ← LineFieldTheory.comap_comap] at this
      exact this
    · have := LineFieldTheory.nonempty_iso_comap e₁ (cylinderSlice I X ⟨-2, by simp⟩)
      rw [LineFieldTheory.comap_comap, ← affineTime_comp_slice_one,
        ← LineFieldTheory.comap_comap] at this
      exact this

end Line

/-- Pullbacks of field theories of dimension `0|1` compose. -/
theorem pullback_pullback_point (Φ : EuclideanFieldTheory n I X) (g : C^∞⟮J, Y; I, X⟯)
    (h : C^∞⟮K, Z; J, Y⟯) : (Φ.pullback g).pullback h = Φ.pullback (g.comp h) :=
  rfl

/-- Isomorphic field theories of dimension `0|1` have isomorphic pullbacks. -/
theorem nonempty_iso_pullback_point {Φ Ψ : EuclideanFieldTheory n I X} (h : Nonempty (Φ ≅ Ψ))
    (g : C^∞⟮J, Y; I, X⟯) : Nonempty (Φ.pullback g ≅ Ψ.pullback g) :=
  h.map (EuclideanFieldTheory.pullbackFunctor g).mapIso

/-- A field theory of dimension `0|1` over `X` is concordant to another one if and only if some
field theory over `X × ℝ` restricts, up to isomorphism, to the pullback of the first on
`X × (1, ∞)` and to the pullback of the second on `X × (-∞, -1)`. -/
theorem isConcordant_point_iff (Φ Ψ : EuclideanFieldTheory n I X) :
    Φ.IsConcordant Ψ ↔ ∃ Θ : EuclideanFieldTheory n (I.prod 𝓘(ℝ)) (X × ℝ),
      Nonempty (Θ.pullback (cylinderInclusion I X upperHalfLine) ≅
        Φ.pullback (cylinderProjection I X upperHalfLine)) ∧
      Nonempty (Θ.pullback (cylinderInclusion I X lowerHalfLine) ≅
        Ψ.pullback (cylinderProjection I X lowerHalfLine)) := by
  constructor
  · rintro ⟨Θ, e₀, e₁⟩
    refine ⟨Θ.pullback (stopTime I X), ?_, ?_⟩
    · rw [pullback_pullback_point, stopTime_comp_upper, ← pullback_pullback_point]
      exact nonempty_iso_pullback_point e₀ _
    · rw [pullback_pullback_point, stopTime_comp_lower, ← pullback_pullback_point]
      exact nonempty_iso_pullback_point e₁ _
  · rintro ⟨Θ, e₀, e₁⟩
    refine ⟨Θ.pullback (affineTime I X), ?_, ?_⟩
    · rw [pullback_pullback_point, affineTime_comp_slice_zero, ← pullback_pullback_point]
      exact nonempty_iso_pullback_point e₀ _
    · rw [pullback_pullback_point, affineTime_comp_slice_one, ← pullback_pullback_point]
      exact nonempty_iso_pullback_point e₁ _

end FurtherNotions.HalfCylinder

end
