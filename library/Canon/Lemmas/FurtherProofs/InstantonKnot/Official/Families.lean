/-
Smooth families of one-forms with values in the adjoint bundle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Linear

/-!
# Smooth families of forms

A smooth family of functions with values in the quaternions is a smooth family of sections of the
adjoint bundle of a marked bundle, and so are families of one-forms.  The derivatives in the
parameter are those of the functions.

## Main results

* `FurtherProofs.InstantonKnot.Official.contDiffOn_ofSection_family`: sections.
* `FurtherProofs.InstantonKnot.Official.contDiffOn_ofForm_family`: one-forms.
* `FurtherProofs.InstantonKnot.Official.fderiv_ofForm`: their derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} (hB : P.IsConnection B) {Q : Type*} [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {U : Set Q}

/-- A smooth family of sections in a chart. -/
private theorem contDiffAt_skewOf_family {f : Q → M → ℍ[ℝ]} {i : A.Index} {q : Q} {x : Coord n}
    (hx : x ∈ A.domain i) {k : (frameCover (I := I) g ho hA).Index}
    (hk : A.chart i x ∈ A.chart k.1 '' A.domain k.1)
    (hf : ContMDiffAt (𝓘(ℝ, Q).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun q : Q × M => (quaternionBundle g ho hA hB).read k (f q.1) q.2) (q, A.chart i x)) :
    ContDiffAt ℝ ∞ (fun q : Q × Coord n =>
      skewOf (chartTurn (I := I) g ho hA P i (A.chart i q.2) (f q.1 (A.chart i q.2)))) (q, x) := by
  have hc : ContMDiffAt 𝓘(ℝ, Q × Coord n) I ∞ (fun q : Q × Coord n => A.chart i q.2) (q, x) :=
    (A.contMDiffAt_chart i x hx (isFree_of_mem_domain hx)).comp (q, x)
      contDiffAt_snd.contMDiffAt
  have h1 := (contMDiffAt_change P hA ⟨x, hx, rfl⟩ hk).comp (q, x) hc
  have h2 := skewOf.contMDiff.contMDiffAt.comp (q, x)
    (hf.comp (q, x) (contDiffAt_fst.contMDiffAt.prodMk hc))
  have h3 := (starL' ℝ : End3 ≃L[ℝ] End3).contDiff.contMDiff.contMDiffAt.comp (q, x) h1
  refine (h1.clm_comp (h2.clm_comp h3)).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds univ_mem ((A.isOpen_domain i).mem_nhds hx),
    hc.continuousAt.preimage_mem_nhds
      ((A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk)] with y hy hyk
  have hq := isRotation_change (I := I) P hA ⟨y.2, hy.2, rfl⟩ hyk
  have e := skewOf_quaternionTurn hq
    ((quaternionBundle g ho hA hB).read k (f y.1) (A.chart i y.2))
  show _ = change P hA i k.1 (A.chart i y.2) *
    (skewOf ((quaternionBundle g ho hA hB).read k (f y.1) (A.chart i y.2)) *
      star (change P hA i k.1 (A.chart i y.2)))
  rw [← mul_assoc, ← e, mul_assoc, FrameHolonomy.mul_star_of_isRotation hq, mul_one,
    ← quaternionTurn_chartTurn g ho hA ⟨y.2, hy.2, rfl⟩ hyk, ← turn_eq_chartTurn g ho hA hB hyk]
  rfl

include hB

/-- **A smooth family of functions is a smooth family of sections.** -/
theorem contDiffOn_ofSection_family (hU : IsOpen U) {f : Q → M → ℍ[ℝ]}
    (hf : (quaternionBundle (I := I) g ho hA hB).IsSmoothFamily U f) (i : A.Index) :
    ContDiffOn ℝ ∞ (fun q : Q × Coord n => ofSection (I := I) g ho hA P (f q.1) i q.2)
      (U ×ˢ A.domain i) := by
  rintro ⟨q, x⟩ ⟨hq, hx⟩
  have hk := mem_baseChart (I := I) g ho hA (A.chart i x)
  set k := (frameCover (I := I) g ho hA).first (A.chart i x)
  have hks := (A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk
  refine ((contDiffAt_skewOf_family g ho hA hB hx hk ((hf k).contMDiffAt
    (prod_mem_nhds (hU.mem_nhds hq) hks))).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [prod_mem_nhds univ_mem ((A.isOpen_domain i).mem_nhds hx)] with y hy
    using if_pos hy.2

/-- **A smooth family of functions is a smooth family of one-forms.** -/
theorem contDiffOn_ofForm_family (hU : IsOpen U) {a : Q → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : (quaternionBundle (I := I) g ho hA hB).forms.IsSmoothFamily U a) (i : A.Index)
    (μ : Fin n) :
    ContDiffOn ℝ ∞ (fun q : Q × Coord n => ofForm (I := I) g ho hA P (a q.1) i q.2 μ)
      (U ×ˢ A.domain i) := by
  rintro ⟨q, x⟩ ⟨hq, hx⟩
  have hk := mem_baseChart (I := I) g ho hA (A.chart i x)
  set k := (frameCover (I := I) g ho hA).first (A.chart i x)
  have hks := (A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl).mem_nhds hk
  have hkt : Prod.snd ⁻¹' (A.chart k.1 '' A.domain k.1) ∈ 𝓝 (q, A.chart i x) :=
    continuousAt_snd.preimage_mem_nhds hks
  have h (j : Fin n) : ContMDiffAt (𝓘(ℝ, Q).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : Q × M =>
      ((frameCover (I := I) g ho hA).isLocalFrameOn k).coeff j q.2 (coordField A i μ q.2) •
        (quaternionBundle g ho hA hB).forms.read k (a q.1) q.2 j) (q, A.chart i x) :=
    ((contMDiffAt_coeff ((frameCover (I := I) g ho hA).isLocalFrameOn k)
      (A.isOpen_image k.1 _ (A.isOpen_domain k.1) Subset.rfl) hk
        (contMDiffAt_coordField hA ⟨x, hx, rfl⟩ μ) j).comp (q, A.chart i x) contMDiffAt_snd).smul
      ((PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) j : _ →L[ℝ] ℍ[ℝ]).contMDiff.contMDiffAt.comp _
        ((ha k).contMDiffAt (prod_mem_nhds (hU.mem_nhds hq) hks)))
  have hs := (contMDiffAt_finsetSum fun j (_ : j ∈ Finset.univ) => h j).congr_of_eventuallyEq
    (f₁ := fun q : Q × M => (quaternionBundle g ho hA hB).read k (fun y =>
      vectorValue g ho hA (a q.1 y) y (coordField A i μ y)) q.2) (by
    filter_upwards [hkt] with q hq using turn_vectorValue g ho hA hB (a q.1) hq _)
  refine ((contDiffAt_skewOf_family g ho hA hB (f := fun t y =>
    vectorValue g ho hA (a t y) y (coordField A i μ y)) hx hk hs).congr_of_eventuallyEq
      ?_).contDiffWithinAt
  filter_upwards [prod_mem_nhds univ_mem ((A.isOpen_domain i).mem_nhds hx)] with y hy
    using if_pos hy.2

/-- **The derivatives of a family of one-forms** are those of the functions. -/
theorem fderiv_ofForm (hU : IsOpen U) {a : Q → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (ha : (quaternionBundle (I := I) g ho hA hB).forms.IsSmoothFamily U a) {q : Q} (hq : q ∈ U)
    (v : Q) {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) (μ : Fin n) :
    fderiv ℝ (fun q => ofForm (I := I) g ho hA P (a q) i x μ) q v =
      ofForm (I := I) g ho hA P (fun y => fderiv ℝ (fun q => a q y) q v) i x μ := by
  have h1 : DifferentiableAt ℝ (fun q => ofForm (I := I) g ho hA P (a q) i x μ) q :=
    (((contDiffOn_ofForm_family g ho hA hB hU ha i μ).contDiffAt
      ((hU.prod (A.isOpen_domain i)).mem_nhds ⟨hq, hx⟩)).comp q
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have h2 (y : M) : HasDerivAt (fun t : ℝ => a (q + t • v) y) (fderiv ℝ (fun q => a q y) q v) 0 :=
    (((ha.contDiffOn y).contDiffAt (hU.mem_nhds hq)).differentiableAt
      (by simp)).hasFDerivAt.hasLineDerivAt v
  exact (h1.hasFDerivAt.hasLineDerivAt v).unique (hasDerivAt_ofForm g ho hA h2 i x μ)

end FurtherProofs.InstantonKnot.Official
