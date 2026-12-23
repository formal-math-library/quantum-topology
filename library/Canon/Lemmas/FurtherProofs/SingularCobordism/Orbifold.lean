/-
The product of the line and the three-sphere with an orbifold metric along a surface, as an orbifold
with a bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Partition
import Canon.Lemmas.FurtherProofs.SingularCobordism.Basic

/-!
# Singular connections over a cobordism as connections over an orbifold

The product `ℝ × S³` with a metric which has cone angle `π` along a surface is an orbifold, and the
bundle of the singular connections is one of quaternion algebras over it.

## Main definition

* `FurtherProofs.Orbifold.IsCobordism`: an orbifold with a bundle is `ℝ × S³`.
-/

open scoped Manifold Quaternion
open SingularInstanton Set MeasureTheory
open FurtherProofs.InstantonKnot (IsCobordismReading IsSmoothOver IsThin component)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 4}

/-- The orbifold `X` is `ℝ × S³`.  Over the open part `{(t, x) | x ∈ W t}` the metric has the Gram
matrices `G`, and the bundle is the trivial one with the connection form `A₀`; compact parts of the
rest are thin. -/
structure IsCobordism (W : ℝ → Set ℍ[ℝ]) (G : Gram4) (A₀ : PairPath) (R : Gram4)
    (F : QuaternionBundle T) (r : X → ℝ × ℍ[ℝ]) : Prop where
  isReading : IsCobordismReading W G A₀ R F.onCover (r ∘ proj)
  injective : Function.Injective r
  mem_range {t : ℝ} {x : ℍ[ℝ]} : x ∈ W t → (t, x) ∈ range r
  isThin {K : Set X} : IsCompact K → IsThin T.cover (proj ⁻¹' (K ∩ {x | (r x).2 ∉ W (r x).1}))
  isSmoothOver (μ : Fin 4) : IsSmoothOver W (component A₀ μ)
  re_eq_zero (μ : Fin 4) {t : ℝ} {x : ℍ[ℝ]} : x ∈ W t → (component A₀ μ t x).re = 0

namespace IsCobordism

variable {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ : PairPath} {F : QuaternionBundle T}
  {r : X → ℝ × ℍ[ℝ]} (h : IsCobordism W G A₀ R F r)
include h

/-- The map to `ℝ × S³` is continuous. -/
theorem continuous : Continuous r :=
  (isOpenQuotientMap_proj I X).isQuotientMap.continuous_iff.2 h.isReading.contMDiff.continuous

/-- The points of the orbifold go to unit quaternions. -/
theorem norm_eq_one (x : X) : ‖(r x).2‖ = 1 := by
  have h1 := h.isReading.norm_eq_one (lift x)
  rwa [Function.comp_apply, proj_lift] at h1

/-- Almost all points lie over the complement of surface and sheet. -/
theorem ae_mem [I.Boundaryless] [MeasurableSpace X] [BorelSpace X] :
    ∀ᵐ x ∂T.volume, (r x).2 ∈ W (r x).1 := by
  refine T.ae_volume_iff.2 (measure_mono_null ?_ (measure_iUnion_null fun n =>
    (h.isThin ((isCompact_compactCovering (Cover I X) n).image continuous_proj)).measure_eq_zero))
  intro y hy
  obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_compactCovering (Cover I X)).ge (mem_univ y))
  exact mem_iUnion.2 ⟨n, mem_image_of_mem _ hn, hy⟩

end IsCobordism

end FurtherProofs.Orbifold
