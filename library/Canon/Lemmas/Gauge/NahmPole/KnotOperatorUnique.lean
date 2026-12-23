/-
The linearisation along a link is the only bounded operator with its values.
-/
import Canon.Lemmas.Gauge.NahmPole.KnotOperator

/-!
# The linearisation between the doubly weighted spaces is unique

An element of the doubly weighted space of values is determined by its components in the charts of
the atlas, so there is at most one linearisation between the doubly weighted spaces, and at fields
with a Nahm pole along a link there is exactly one.

## Main results

* `KapustinWitten.existsUnique_isIteratedLinearisationOn_of_isKnotPole`
-/

open Set MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

universe w

namespace KapustinWitten

section Unique

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [CompleteSpace 𝔸] {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {o : Manifold.Orientation (𝓡∂ 4) W} {k : ℕ} {K : Fin k → Set W} {𝒰 : Atlas P o} {ρ : W → ℝ}
  {hρ : IsKnotDistance K ρ} {mu nu : ℝ}

/-- There is at most one linearisation between the doubly weighted spaces. -/
theorem IsIteratedLinearisationOn.eq
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {F : Fields P}
    {T T' : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1)}
    (h : IsIteratedLinearisationOn g F T) (h' : IsIteratedLinearisationOn g F T') : T = T' := by
  refine ContinuousLinearMap.ext fun f => Subtype.ext (funext fun c => Lp.ext ?_)
  filter_upwards [h f c, h' f c, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hz' hr
  have hpos := hρ.pos_of_mem_interior
    ((param_mem_interior_iff (𝒰.isOrientedChart c).1 hr.1.1).2 hr.2)
  exact smul_right_injective _ (Real.rpow_pos_of_pos hpos _).ne' (hz.trans hz'.symm)

end Unique

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W] [T2Space W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {F : Fields P}
  {t : Fin 3 → Matrix n n ℂ}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {o : Manifold.Orientation (𝓡∂ 4) W} {k : ℕ}
  {K : Fin k → Set W} {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x} {H : Fin k → Matrix n n ℂ}

/-- **The linearisation along a link.**  At fields with a Nahm pole along a link there is exactly
one linearisation between the doubly weighted spaces, for every distance to the link and every pair
of weights. -/
theorem existsUnique_isIteratedLinearisationOn_of_isKnotPole
    (hG : Gauge.IsCompactSimpleUnitaryGroup G) (hpole : IsKnotPole g o t K d H F) (𝒰 : Atlas P o)
    {ρ : W → ℝ} (hρ : IsKnotDistance K ρ) (mu nu : ℝ) :
    ∃! T : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1),
      IsIteratedLinearisationOn g F T :=
  existsUnique_of_exists_of_unique
    (exists_isIteratedLinearisationOn_of_isKnotPole hG hpole 𝒰 hρ mu nu) fun _ _ h h' => h.eq h'

end KapustinWitten
