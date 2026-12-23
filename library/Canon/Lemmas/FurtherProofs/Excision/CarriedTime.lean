/-
The value of an almost complex structure at the direction of time, where the metric is a product.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionProductTop

/-!
# The direction of time over a product metric

On the first piece of a standard excision cobordism the almost complex structure is asked to take
the direction of time to a positive multiple of the field of the slices.  Wherever the metric is the
product of those of the line and of the slice the factor is one, and the condition does not depend on
the charts.

## Main definitions

* `IsProductField.IsProductMetricAt g g₃ body t y`: the metric is a product at `(t, y)`.

## Main results

* `IsProductField.IsCarriedAlong.mfderiv_eq`: there `J(∂/∂t) = ξ`.
* `IsProductField.tfae_isCarriedAlong`: over a product metric the condition says exactly this, in all
  charts or in one chart at each point.
-/

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb
open GaugeAnalysis.ExcisionProductTop (isFree_of_notMem mfderiv_chart_eq fderiv_structure)

noncomputable section

namespace FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField

variable {W Y : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {S₄ : Set W} {K : Set Y}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A} {A₃ : BifoldAtlas 3 (𝓡 3) Y K}
  {g₃ : BifoldMetric A₃} {body : ℝ × Y → W} {T : Set Y} {J : ComplexField g} {ξ : OrbifoldField g₃}

/-- At the point `(t, y)` of the first piece `body` the metric `g` is the product of the metric of the line
and of the metric `g₃` of the slice: the vector `s ∂/∂t + w` has the square length `s² + |w|²`. -/
def IsProductMetricAt (g : BifoldMetric A) (g₃ : BifoldMetric A₃) (body : ℝ × Y → W) (t : ℝ)
    (y : Y) : Prop :=
  ∀ i, ∀ z ∈ A.domain i, ∀ j, ∀ x ∈ A₃.domain j, A₃.chart j x = y → A.chart i z = body (t, y) →
    ∀ (v : Coord 4) (s : ℝ) (w : Coord 3), mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z v =
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) body (t, y)
          (s, (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A₃.chart j) x w : Coord 3)) →
      ⇑v ⬝ᵥ g.gram i z *ᵥ ⇑v = s ^ 2 + ⇑w ⬝ᵥ g₃.gram j x *ᵥ ⇑w

variable (body J ξ) in
/-- In these charts at `(t, y)` the structure `J` takes the direction of time to the field `ξ` itself. -/
def IsFieldOfTime (i : A.Index) (z : Coord 4) (j : A₃.Index) (x : Coord 3) (t : ℝ) (y : Y) : Prop :=
  ∀ v : Coord 4, mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z v =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) body (t, y) ((1 : ℝ), (0 : Coord 3)) →
    mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) (A.chart i) z (WithLp.toLp 2 (J.toFun i z *ᵥ fun μ => v μ)) =
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) body (t, y)
        ((0 : ℝ), (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A₃.chart j) x (ξ.toFun j x) : Coord 3))

/-- **The factor is one where the metric is a product.** -/
theorem IsCarriedAlong.mfderiv_eq (h : IsCarriedAlong body T J ξ) {t : ℝ} {y : Y} (hT : y ∉ T)
    (hK : y ∉ K) (hg : IsProductMetricAt g g₃ body t y) {i : A.Index} {z : Coord 4}
    (hz : z ∈ A.domain i) {j : A₃.Index} {x : Coord 3} (hx : x ∈ A₃.domain j)
    (hy : A₃.chart j x = y) (he : A.chart i z = body (t, y)) :
    IsFieldOfTime body J ξ i z j x t y := by
  subst hy
  intro v hv
  obtain ⟨c, hc, e⟩ := h i z hz j x hx t hT hK he v hv
  have h1 := hg i z hz j x hx rfl he v 1 0 (hv.trans (congrArg _ (Prod.ext rfl (map_zero _).symm)))
  have h2 := hg i z hz j x hx rfl he _ 0 (c • ξ.toFun j x) (e.trans ((map_smul _ c _).symm.trans
    (congrArg _ (Prod.ext (smul_zero c) (map_smul _ c _).symm))))
  have h3 : (J.toFun i z *ᵥ ⇑v) ⬝ᵥ g.gram i z *ᵥ (J.toFun i z *ᵥ ⇑v) = ⇑v ⬝ᵥ g.gram i z *ᵥ ⇑v := by
    nth_rw 2 [← J.orthogonal i z hz]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec ⇑v,
      Matrix.vecMul_transpose]
  have h4 : ⇑(ξ.toFun j x) ⬝ᵥ g₃.gram j x *ᵥ ⇑(ξ.toFun j x) = 1 := by
    rw [← ξ.unit j x hx]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  have h5 : c ^ 2 = 1 := by
    have h6 : (J.toFun i z *ᵥ ⇑v) ⬝ᵥ g.gram i z *ᵥ (J.toFun i z *ᵥ ⇑v) =
        0 ^ 2 + (c • ⇑(ξ.toFun j x)) ⬝ᵥ g₃.gram j x *ᵥ (c • ⇑(ξ.toFun j x)) := h2
    rw [h3, h1, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, h4] at h6
    simp at h6
    rw [sq, ← h6]
  obtain rfl : c = 1 := (pow_eq_one_iff_of_nonneg hc.le two_ne_zero).1 h5
  exact e.trans (one_smul ℝ _)

/-- The field of a bifold is one vector field off the singular set. -/
theorem mfderiv_field_eq (ξ : OrbifoldField g₃) {j j' : A₃.Index} {x x' : Coord 3}
    (hx : x ∈ A₃.domain j) (hx' : x' ∈ A₃.domain j') (e : A₃.chart j x = A₃.chart j' x')
    (hK : A₃.chart j x ∉ K) :
    (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A₃.chart j) x (ξ.toFun j x) : Coord 3) =
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A₃.chart j') x' (ξ.toFun j' x') := by
  obtain ⟨U, ψ, hU, hxU, hsub, rfl, hmaps, hψ, hc⟩ := A₃.exists_lift j j' x hx x' hx' e
  have h1 : A₃.chart j' ∘ ψ =ᶠ[𝓝 x] A₃.chart j :=
    Filter.eventually_of_mem (hU.mem_nhds hxU) fun q hq => hc q hq
  have h := ((A₃.contMDiffAt_chart j' _ hx' (isFree_of_notMem hx' (e ▸ hK))).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp x
      ((hψ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)).hasFDerivAt.hasMFDerivAt
  refine (DFunLike.congr_fun (h.congr_of_eventuallyEq h1.symm).mfderiv (ξ.toFun j x)).trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A₃.chart j') (ψ x))
    (ξ.fderiv_lift j j' U ψ ⟨hU, hsub, hmaps, hψ, hc⟩ x hxU)

/-- **Over a product metric the structure takes the direction of time to the field itself.**  Let the
metric be a product at every point of the first piece off `T` and the singular set.  Then `J` continues
the field `ξ` along the lines there exactly when `J(∂/∂t) = ξ`, and it is the same to ask this in all
charts or in one pair of charts at each point.  Here `T` may be any set, such as a neighbourhood of the
tori. -/
theorem tfae_isCarriedAlong (hg : ∀ t, ∀ y ∉ T, y ∉ K → IsProductMetricAt g g₃ body t y)
    (hS : ∀ t, ∀ y ∉ T, y ∉ K → body (t, y) ∉ S₄) : List.TFAE [IsCarriedAlong body T J ξ,
      ∀ t, ∀ y ∉ T, y ∉ K → ∀ i, ∀ z ∈ A.domain i, ∀ j, ∀ x ∈ A₃.domain j, A₃.chart j x = y →
        A.chart i z = body (t, y) → IsFieldOfTime body J ξ i z j x t y,
      ∀ t, ∀ y ∉ T, y ∉ K → ∃ i, ∃ z ∈ A.domain i, ∃ j, ∃ x ∈ A₃.domain j, A₃.chart j x = y ∧
        A.chart i z = body (t, y) ∧ IsFieldOfTime body J ξ i z j x t y] := by
  tfae_have 1 → 2 := fun h t y hT hK i z hz j x hx hy he =>
    h.mfderiv_eq hT hK (hg t y hT hK) hz hx hy he
  tfae_have 2 → 1 := fun h i z hz j x hx t hT hK he v hv =>
    ⟨1, one_pos, (h t _ hT hK i z hz j x hx rfl he v hv).trans (one_smul ℝ _).symm⟩
  tfae_have 2 → 3 := fun h t y hT hK => by
    obtain ⟨i, z, hz, he⟩ := A.exists_chart (body (t, y))
    obtain ⟨j, x, hx, hy⟩ := A₃.exists_chart y
    exact ⟨i, z, hz, j, x, hx, hy, he, h t y hT hK i z hz j x hx hy he⟩
  tfae_have 3 → 2 := fun h t y hT hK i z hz j x hx hy he v hv => by
    obtain ⟨i', z', hz', j', x', hx', hy', he', h'⟩ := h t y hT hK
    obtain ⟨U, ψ, hU, hzU, hsub, rfl, hmaps, hψ, hc⟩ :=
      A.exists_lift i i' z hz z' hz' (he.trans he'.symm)
    have hl : A.IsLift i i' U ψ := ⟨hU, hsub, hmaps, hψ, hc⟩
    have hs : A.chart i' (ψ z) ∉ S₄ := he' ▸ hS t y hT hK
    have h1 := h' _ ((mfderiv_chart_eq hl hzU hs v).symm.trans hv)
    rw [← fderiv_structure J hl hzU v] at h1
    refine (mfderiv_chart_eq hl hzU hs _).trans (h1.trans (congrArg _ (Prod.ext rfl ?_)))
    exact mfderiv_field_eq ξ hx' hx (hy'.trans hy.symm) (hy' ▸ hK)
  tfae_finish

end FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField
