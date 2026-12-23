/-
Charts of the product of a three-manifold with an interval.
-/
import Canon.Lemmas.FurtherTheory.Gauge.IntervalProduct
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Charts of `X × I` from charts of `X`

* `FurtherTheory.IntervalProduct.prodChart c d`: the chart of `X × I` over the half-space that is
  given by a chart `c` of `X` and a chart `d` of `I = [0, 1]`.
* `FurtherTheory.IntervalProduct.prodChart_mem`: it belongs to the maximal atlas if they do.
-/

open Set Manifold Fact.Manifold KapustinWitten
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.IntervalProduct

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold (𝓡 3) ∞ X]
  {c : OpenPartialHomeomorph X E3}
  {d : OpenPartialHomeomorph (Icc (0 : ℝ) 1) (EuclideanHalfSpace 1)}

/-- The chart of `X × I` given by a chart of `X` and a chart of `I`. -/
def prodChart (c : OpenPartialHomeomorph X E3)
    (d : OpenPartialHomeomorph (Icc (0 : ℝ) 1) (EuclideanHalfSpace 1)) :
    OpenPartialHomeomorph (Space X) (EuclideanHalfSpace 4) :=
  (toProd.toHomeomorph.transOpenPartialHomeomorph (c.prod d)).transHomeomorph
    (euclideanProdHalfSpace split split_zero)

/-- The points of the chart. -/
theorem mem_source_prodChart {q : Space X} :
    q ∈ (prodChart c d).source ↔ proj q ∈ c.source ∧ (toProd q).2 ∈ d.source := Iff.rfl

/-- The chart belongs to the maximal atlas. -/
theorem prodChart_mem (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X)
    (hd : d ∈ IsManifold.maximalAtlas (𝓡∂ 1) ∞ (Icc (0 : ℝ) 1)) :
    prodChart c d ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ (Space X) := by
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn] at hc hd ⊢
  have h1 : ContMDiffOn (M' := ModelProd E3 (EuclideanHalfSpace 1)) ((𝓡 3).prod (𝓡∂ 1))
      ((𝓡 3).prod (𝓡∂ 1)) ∞ (Prod.map c d) (c.source ×ˢ d.source) := by
    have h := hc.1.prodMap hd.1
    rwa [chartedSpaceSelf_prod] at h
  have h2 : ContMDiffOn (M := ModelProd E3 (EuclideanHalfSpace 1)) ((𝓡 3).prod (𝓡∂ 1))
      ((𝓡 3).prod (𝓡∂ 1)) ∞ (Prod.map c.symm d.symm) (c.target ×ˢ d.target) := by
    have h := hc.2.prodMap hd.2
    rwa [chartedSpaceSelf_prod] at h
  constructor
  · exact (contMDiffOn_euclideanProdHalfSpace split split_zero ∞ univ).comp
      (h1.comp toProd.contMDiff.contMDiffOn fun q hq => hq) fun q _ => mem_univ _
  · exact toProd.symm.contMDiff.comp_contMDiffOn (h2.comp
      (contMDiffOn_euclideanProdHalfSpace_symm split split_zero ∞ _) fun q hq => hq)

/-- The coordinates in the chart. -/
theorem coords_prodChart (q : Space X) :
    tangential (coords (prodChart c d) q) = c (proj q) ∧
      coords (prodChart c d) q 3 = (d (toProd q).2).val 0 := by
  have hr : ∀ (z : Coord) (k : Fin 4), reorder z (finRotate 4 k) = z k := fun z k =>
    Equiv.piCongrLeft_apply_apply (fun _ : Fin 4 => ℝ) (finRotate 4) z k
  have hco : ∀ k, coords (prodChart c d) q k = (euclideanProdHalfSpace split split_zero
      (c (proj q), d (toProd q).2)).val (finRotate 4 k) := fun k => by
    rw [← hr (coords (prodChart c d) q) k]
    simp only [coords, ContinuousLinearEquiv.apply_symm_apply]
    rfl
  constructor
  · ext a
    rw [tangential_apply, hco,
      show finRotate 4 a.castSucc = split (Sum.inl a) by fin_cases a <;> rfl,
      euclideanProdHalfSpace_apply_inl]
  · rw [hco, show finRotate 4 3 = split (Sum.inr 0) from rfl, euclideanProdHalfSpace_apply_inr]

end FurtherTheory.IntervalProduct

end
