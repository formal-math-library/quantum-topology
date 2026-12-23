/-
A bifold with a metric and an almost complex structure from its charts.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ComplexOrientation
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Stabiliser
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.Data

/-!
# Bifolds from framed charts

Orbifold charts with matrices of metrics and of almost complex structures that cover a 4-manifold
and of which any two meet at all pairs of points over one point make it a bifold with a metric and
an almost complex structure.

## Main definitions

* `FarTopology.Excision.FramedPiece`: one orbifold chart with its two structures.
* `FarTopology.Excision.FramedPiece.atlas`, `FarTopology.Excision.FramedPiece.metric`,
  `FarTopology.Excision.FramedPiece.complexField`: the bifold of a family of charts.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace FarTopology.Excision

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S : Set W}

variable (S) in
/-- An orbifold chart of the pair `(W, S)` with convex domain, a metric and an orthogonal positive
almost complex structure on it. -/
structure FramedPiece extends FramedChart 4 W where
  /-- The axes of the local group. -/
  axes : Finset (Fin 4)
  /-- The domain. -/
  domain : Set (Coord 4)
  isOpen_domain : IsOpen domain
  convex_domain : Convex ℝ domain
  stable_domain : ∀ s ∈ signGroup axes, MapsTo (signAct s) domain domain
  continuousOn_chart : ContinuousOn chart domain
  isOpen_image : ∀ U, IsOpen U → U ⊆ domain → IsOpen (chart '' U)
  chart_eq_iff : ∀ x ∈ domain, ∀ y ∈ domain,
    chart x = chart y ↔ ∃ s ∈ signGroup axes, y = signAct s x
  chart_mem_iff : ∀ x ∈ domain, chart x ∈ S ↔ ¬ IsFree axes x
  contMDiffAt_chart : ∀ x ∈ domain, IsFree axes x →
    ContMDiffAt 𝓘(ℝ, Coord 4) (𝓡 4) ∞ chart x
  bijective_mfderiv : ∀ x ∈ domain, IsFree axes x →
    Function.Bijective (mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) chart x)
  contDiffOn_gram : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => gram x μ ν) domain
  posDef_gram : ∀ x ∈ domain, (gram x).PosDef
  contDiffOn_field : ∀ μ ν, ContDiffOn ℝ ∞ (fun x => field x μ ν) domain
  square : ∀ x ∈ domain, field x * field x = -1
  orthogonal : ∀ x ∈ domain, (field x)ᵀ * gram x * field x = gram x
  positive : ∀ x ∈ domain, ∀ v u : Fin 4 → ℝ,
    0 ≤ (Matrix.of ![v, (field x).mulVec v, u, (field x).mulVec u]).det

namespace FramedPiece

variable {ι : Type} (c : ι → FramedPiece S)
  (hc : ∀ p, ∃ i, ∃ x ∈ (c i).domain, (c i).chart x = p)
  (hm : ∀ i j, ∀ x ∈ (c i).domain, ∀ y ∈ (c j).domain, (c i).chart x = (c j).chart y →
    (c i).Meets (c j).toFramedChart x y)

/-- The bifold atlas. -/
def atlas : BifoldAtlas 4 (𝓡 4) W S where
  Index := ι
  axes i := (c i).axes
  card_axes i := (Finset.card_le_univ _).trans (by simp)
  domain i := (c i).domain
  isOpen_domain i := (c i).isOpen_domain
  stable_domain i := (c i).stable_domain
  chart i := (c i).chart
  continuousOn_chart i := (c i).continuousOn_chart
  isOpen_image i := (c i).isOpen_image
  chart_eq_iff i := (c i).chart_eq_iff
  chart_mem_iff i := (c i).chart_mem_iff
  exists_chart := hc
  contMDiffAt_chart i := (c i).contMDiffAt_chart
  bijective_mfderiv i := (c i).bijective_mfderiv
  exists_lift i j x hx y hy h := by
    obtain ⟨ψ, rfl, hψ⟩ := hm i j x hx y hy h
    have h1 : ∀ᶠ r in 𝓝 x, r ∈ (c i).domain ∧ ψ r ∈ (c j).domain ∧
        (c i).IsChange (c j).toFramedChart ψ r := by
      filter_upwards [(c i).isOpen_domain.mem_nhds hx,
        hψ.self_of_nhds.contDiffAt.continuousAt.eventually ((c j).isOpen_domain.mem_nhds hy), hψ]
        with r h1 h2 h3 using ⟨h1, h2, h3⟩
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h1
    exact ⟨U, ψ, hUo, hxU, fun r hr => (hU r hr).1, rfl, fun r hr => (hU r hr).2.1,
      fun r hr => (hU r hr).2.2.contDiffAt.contDiffWithinAt, fun r hr => (hU r hr).2.2.chart_eq⟩

variable {c hc hm}

/-- A change of charts keeps the two structures at a free point. -/
theorem isChange_of_isFree {i j : ι} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (h : (atlas c hc hm).IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) (hf : IsFree (c i).axes r) :
    (c i).IsChange (c j).toFramedChart ψ r := by
  obtain ⟨hU, hUd, hmaps, hψ, hover⟩ := h
  obtain ⟨φ, hφr, hφ⟩ := hm i j r (hUd hr) (ψ r) (hmaps hr) (hover r hr).symm
  have h0 := hφ.self_of_nhds
  have hf' : IsFree (c j).axes (ψ r) := by
    by_contra h
    have hS := ((c j).chart_mem_iff _ (hmaps hr)).2 h
    rw [show (c j).chart (ψ r) = (c i).chart r from hover r hr] at hS
    exact ((c i).chart_mem_iff r (hUd hr)).1 hS hf
  have hψr : ContDiffAt ℝ ∞ ψ r := hψ.contDiffAt (hU.mem_nhds hr)
  have hcj := ((c j).contMDiffAt_chart _ (hmaps hr) hf').mdifferentiableAt (by simp)
  have h1 := hcj.hasMFDerivAt.comp r (hψr.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have h2 := (hφr ▸ hcj.hasMFDerivAt).comp r
    (h0.contDiffAt.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  have he : (c j).chart ∘ φ =ᶠ[𝓝 r] (c j).chart ∘ ψ := by
    filter_upwards [hφ, hU.mem_nhds hr] with s hs hs' using hs.chart_eq.trans (hover s hs').symm
  have h3 := hasMFDerivAt_unique h1 (h2.congr_of_eventuallyEq he.symm)
  have hd : fderiv ℝ ψ r = fderiv ℝ φ r := by
    ext1 v
    refine ((c j).bijective_mfderiv _ (hmaps hr) hf').1 ((DFunLike.congr_fun h3 v).trans ?_)
    rw [hφr]
    rfl
  have hj : jacobian ψ r = jacobian φ r := by simp only [jacobian, hd]
  exact ⟨⟨hψr, hover r hr, by rw [hj, ← hφr, h0.field_eq]⟩, by rw [hj, ← hφr, h0.gram_eq]⟩

/-- A change of charts keeps the two structures. -/
theorem isChange_of_isLift {i j : ι} {U : Set (Coord 4)} {ψ : Coord 4 → Coord 4}
    (h : (atlas c hc hm).IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    (c i).IsChange (c j).toFramedChart ψ r := by
  obtain ⟨hU, hUd, hmaps, hψ, hover⟩ := id h
  have hcl : U ⊆ closure (U ∩ {r | IsFree (c i).axes r}) :=
    (BifoldConnection.dense_setOf_isFree _).open_subset_closure_inter hU
  have hm' : ∀ {f : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ} {V : Set (Coord 4)},
      (∀ μ ν, ContDiffOn ℝ ∞ (fun x => f x μ ν) V) → ContinuousOn f V := fun hf =>
    continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν => (hf μ ν).continuousOn
  have hJ := continuousOn_jacobian hU hψ
  have hJ' : ContinuousOn (fun r => (jacobian ψ r)ᵀ) U := fun r hr =>
    (continuous_id.matrix_transpose.continuousAt.comp_continuousWithinAt (hJ r hr))
  have hg := (hm' (c j).contDiffOn_gram).comp hψ.continuousOn hmaps
  have hF := (hm' (c j).contDiffOn_field).comp hψ.continuousOn hmaps
  refine ⟨⟨hψ.contDiffAt (hU.mem_nhds hr), hover r hr, ?_⟩, ?_⟩
  · exact EqOn.of_subset_closure (s := U ∩ {r | IsFree (c i).axes r})
      (f := fun r => jacobian ψ r * (c i).field r) (g := fun r => (c j).field (ψ r) * jacobian ψ r)
      (fun q hq => (isChange_of_isFree h hq.1 hq.2).field_eq)
      (hJ.mul ((hm' (c i).contDiffOn_field).mono hUd)) (hF.mul hJ) inter_subset_left hcl hr
  · exact EqOn.of_subset_closure (s := U ∩ {r | IsFree (c i).axes r})
      (f := fun r => (jacobian ψ r)ᵀ * (c j).gram (ψ r) * jacobian ψ r)
      (fun q hq => (isChange_of_isFree h hq.1 hq.2).gram_eq) ((hJ'.mul hg).mul hJ)
      ((hm' (c i).contDiffOn_gram).mono hUd) inter_subset_left hcl hr

variable (c hc hm)

/-- The metric. -/
def metric : BifoldMetric (atlas c hc hm) where
  gram i := (c i).gram
  contDiffOn_gram i := (c i).contDiffOn_gram
  posDef_gram i := (c i).posDef_gram
  gram_lift _ _ _ _ h _ hr := (isChange_of_isLift h hr).gram_eq

/-- The almost complex structure. -/
def complexField : ComplexField (metric c hc hm) where
  toFun i := (c i).field
  contDiffOn_toFun i := (c i).contDiffOn_field
  square i := (c i).square
  orthogonal i := (c i).orthogonal
  positive i := (c i).positive
  comm_lift _ _ _ _ h _ hr := (isChange_of_isLift h hr).field_eq

theorem isOriented : (atlas c hc hm).IsOriented :=
  ComplexOrientation.isOriented_of_complexField (complexField c hc hm)

end FramedPiece

end FarTopology.Excision
