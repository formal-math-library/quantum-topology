/-
Smooth simple closed curves with a parameter and the official notions for subsets.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Other.Proofs.Skein.Curves
import Canon.Surface.PeripheralAround
import Canon.Surface.Primitive
import Canon.Surface.SmoothMulticurve

/-!
# Simple closed curves with a parameter

`Canon.SimpleClosedCurve I F` is a smooth simple closed curve with its parameter, a map of period
one.  The official notions of `Canon.Surface` are predicates on the subset formed by the points of
the curve.

## Main results

* `Published2.Links.Surface.isSimpleClosedCurve_range`: the points of a curve of
  `Canon.SimpleClosedCurve` form a simple closed curve in the official sense.
* `Published2.Links.Surface.isSmoothSimpleClosedCurve_iff`: the point sets of the curves of
  `Canon.SimpleClosedCurve` that run in the interior of a surface are the official smooth simple
  closed curves.
* `Published2.Links.Surface.boundsDisc_iff`: bounding a disc.
* `Published2.Links.Surface.coboundAnnulus_iff`: bounding an annulus together.
* `Published2.Links.Surface.isPeripheralAt_iff`: loops around a puncture.
-/

open scoped Manifold ContDiff Real

namespace Published2.Links.Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The curve as a map of the unit circle, run through once counterclockwise. -/
noncomputable def onCircle (γ : Canon.SimpleClosedCurve I F) : Circle → F :=
  Manifold.circleDescent fun t => γ (t / (2 * π))

/-- Run with period `2π`, the curve is periodic. -/
theorem periodic_div (γ : Canon.SimpleClosedCurve I F) :
    Function.Periodic (fun t => γ (t / (2 * π))) (2 * π) := fun t => by
  beta_reduce
  rw [add_div, div_self (by positivity)]
  exact γ.periodic _

/-- The value of the curve on the circle at the angle `2πt`. -/
theorem onCircle_exp (γ : Canon.SimpleClosedCurve I F) (t : ℝ) :
    onCircle γ (Circle.exp (2 * π * t)) = γ t :=
  (Manifold.circleDescent_exp (periodic_div γ) _).trans
    (congrArg γ (mul_div_cancel_left₀ t (by positivity)))

/-- The curve on the circle has the same points. -/
theorem range_onCircle (γ : Canon.SimpleClosedCurve I F) : Set.range (onCircle γ) = γ.range := by
  rw [onCircle, Manifold.range_circleDescent (periodic_div γ)]
  exact (Equiv.divRight₀ (2 * π) (by positivity)).surjective.range_comp γ

/-- The curve on the circle is smooth. -/
theorem contMDiff_onCircle (γ : Canon.SimpleClosedCurve I F) :
    ContMDiff (𝓡 1) I ∞ (onCircle γ) :=
  Manifold.contMDiff_circleDescent
    (γ.contMDiff_toFun.comp (contDiff_id.div_const (2 * π)).contMDiff) (periodic_div γ)

/-- The curve on the circle is injective. -/
theorem injective_onCircle (γ : Canon.SimpleClosedCurve I F) :
    Function.Injective (onCircle γ) :=
  Manifold.injective_circleDescent fun s t h => by
    obtain ⟨n, hn⟩ := γ.injective_mod _ _ h
    refine ⟨-n, ?_⟩
    field_simp at hn
    push_cast
    linarith

/-- In a Hausdorff manifold the points of a curve of `Canon.SimpleClosedCurve` form a simple closed
curve in the official sense. -/
theorem isSimpleClosedCurve_range [T2Space F] (γ : Canon.SimpleClosedCurve I F) :
    Surface.IsSimpleClosedCurve γ.range :=
  ⟨onCircle γ, ((contMDiff_onCircle γ).continuous.isClosedEmbedding
    (injective_onCircle γ)).isEmbedding, range_onCircle γ⟩

/-- A subset of a surface is a smooth simple closed curve, in the official sense, exactly when it
is the set of points of a curve of `Canon.SimpleClosedCurve` that runs in the interior. -/
theorem isSmoothSimpleClosedCurve_iff {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F] [IsManifold (𝓡∂ 2) ∞ F] {C : Set F} :
    Surface.IsSmoothSimpleClosedCurve C ↔
      ∃ γ : Canon.SimpleClosedCurve (𝓡∂ 2) F, γ.range = C ∧ C ⊆ (𝓡∂ 2).interior F := by
  constructor
  · rintro ⟨γ, hγ, hper, himm, hinj, hint, rfl⟩
    refine ⟨⟨γ, hγ, hper, hinj, fun t h => ?_⟩, rfl, ?_⟩
    · exact one_ne_zero (α := ℝ) (himm t (h.trans (map_zero _).symm))
    · rintro _ ⟨t, rfl⟩
      exact hint t
  · rintro ⟨γ, rfl, hint⟩
    refine ⟨γ, γ.contMDiff_toFun, γ.periodic, fun t => ?_, γ.injective_mod,
      fun t => hint ⟨t, rfl⟩, rfl⟩
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ.toFun t
    refine (injective_iff_map_eq_zero L).2 fun a ha => by_contra fun h => γ.immersion t ?_
    have h1 : L 1 = a⁻¹ • L a := by rw [← map_smul, smul_eq_mul, inv_mul_cancel₀ h]
    exact h1.trans ((congrArg _ ha).trans (smul_zero _))

/-- A curve bounds a disc exactly when its set of points does so in the official sense. -/
theorem boundsDisc_iff (γ : Canon.SimpleClosedCurve I F) :
    γ.BoundsDisc ↔ Surface.BoundsDisk γ.range := Iff.rfl

/-- Two curves bound an annulus together exactly when their sets of points do so in the official
sense. -/
theorem coboundAnnulus_iff (γ δ : Canon.SimpleClosedCurve I F) :
    γ.CoboundAnnulus δ ↔ Surface.CoboundAnnulus γ.range δ.range := Iff.rfl

/-- A curve on an open subset `U` of a space `S` is peripheral at the point `v` exactly when its
set of points, as a subset of `S`, is a loop around the puncture `v` in the official sense, where
the punctures are the points outside `U`. -/
theorem isPeripheralAt_iff {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
    {U : TopologicalSpace.Opens S} (γ : Canon.SimpleClosedCurve I U) (v : S) :
    γ.IsPeripheralAt v ↔
      Surface.IsPeripheralLoopAround (Uᶜ : Set S) v (Subtype.val '' γ.range) := by
  rw [Surface.isPeripheralLoopAround_iff]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  obtain ⟨f, -, -, hf⟩ := h
  have hv : v ∈ Set.range f \ U := hf ▸ Set.mem_singleton v
  rintro ⟨u, -, rfl⟩
  exact hv.2 u.2

end Published2.Links.Surface
