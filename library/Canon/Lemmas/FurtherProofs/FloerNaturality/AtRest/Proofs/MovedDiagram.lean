/-
Embedded diagrams whose surface is moved away from the circles.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.Relocation
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.AgreeingDiagram
import Canon.Lemmas.SymmetricProduct.Basic

/-!
# Diagrams moved away from the circles

A diffeomorphism of the surface of an embedded diagram that is at rest on an open set with the
points of all tuples outside the open set of the data gives the embedded diagram another complex
structure, for which the nearly symmetric structures, the discs and the generic paths are the same.

## Main definitions

* `FurtherProofs.FloerNaturality.IsAtRest D O e`: the diffeomorphism is at rest on `O`.
* `FurtherProofs.FloerNaturality.IsAtRest.diagram`: the diagram with the other complex structure.

## Main results

* `FurtherProofs.FloerNaturality.IsAtRest.genericPaths_diagram`: its generic paths.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis SymmetricProductSpace

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation} {O : Set D.Surface}
  {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface}

/-- The diffeomorphism `e` of the surface of `D` preserves the orientation and the basepoint and is
*at rest* on the open set `O`, which contains the points of every tuple outside the open set of the
data. -/
structure IsAtRest (D : AnalyticDiagram X.orientation) (O : Set D.Surface)
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) : Prop where
  isOpen : IsOpen O
  mem_of_notMem : ∀ x ∉ D.nearDiagonal, ∀ p ∈ points x, p ∈ O
  eqOn : ∀ p ∈ O, e p = p
  det_pos : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p : ℂ →L[ℝ] ℂ).det
  apply_basepoint : e D.basepoint = D.basepoint

namespace IsAtRest

variable (h : IsAtRest D O e)
include h

/-- The points of a torus outside the open set of the data lie where the diffeomorphism is at
rest. -/
theorem circle_mem {c : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    (hc : torus (range ∘ c) ⊆ torus (range ∘ D.lower) ∪ torus (range ∘ D.upper))
    (i : Fin (D.genus + 1 - 1)) (t : Circle) : c i t ∈ O :=
  h.mem_of_notMem (SymmetricProductSpace.mk fun k => c k (if k = i then t else 1))
    (fun hV => disjoint_left.1 D.disjoint_closure (subset_closure hV)
      (hc ⟨_, fun k => mem_range_self _, rfl⟩)) _ (mem_points_mk.2 ⟨i, by simp⟩)

/-- The lower circles are fixed. -/
theorem apply_lower (i : Fin (D.genus + 1 - 1)) (t : Circle) : e (D.lower i t) = D.lower i t :=
  h.eqOn _ (h.circle_mem subset_union_left i t)

/-- The upper circles are fixed. -/
theorem apply_upper (i : Fin (D.genus + 1 - 1)) (t : Circle) : e (D.upper i t) = D.upper i t :=
  h.eqOn _ (h.circle_mem subset_union_right i t)

/-- The complement of the circles is kept. -/
theorem image_compl : e '' (⋃ k, range (D.lower k) ∪ range (D.upper k))ᶜ =
    (⋃ k, range (D.lower k) ∪ range (D.upper k))ᶜ := by
  rw [image_compl_eq (f := e) e.bijective, image_iUnion]
  refine congrArg compl (iUnion_congr fun k => ?_)
  rw [image_union, ← range_comp, ← range_comp]
  exact congrArg₂ _ (congrArg range (funext (h.apply_lower k)))
    (congrArg range (funext (h.apply_upper k)))

/-- The metric with the area form of the diagram, read by the diffeomorphism. -/
theorem exists_metric : ∃ g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p,
    (∀ (x : D.Surface) (v w : ℂ), g.inner x (Complex.I * v) (Complex.I * w) = g.inner x v w) ∧
      ∀ (x : D.Surface) (v w : ℂ), g.inner x (Complex.I * v) w =
        D.metric.inner (e x) (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x v))
          (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x w) :=
  Beltrami.exists_hermitianMetric_sameArea e.contMDiff h.det_pos D.metric (metric_mul_I D)

/-- The metric is that of the diagram where the diffeomorphism is at rest. -/
theorem metric_eq {x : D.Surface} (hx : x ∈ O) (v w : ℂ) :
    h.exists_metric.choose.inner x v w = D.metric.inner x v w := by
  have hev : e =ᶠ[𝓝 x] id := by
    filter_upwards [h.isOpen.mem_nhds hx] with p hp using h.eqOn p hp
  have key : ∀ (x' : D.Surface) (_ : x' = x) (p q : ℂ),
      D.metric.inner x' p q = D.metric.inner x p q := by
    rintro x' rfl p q
    rfl
  have h1 := h.exists_metric.choose_spec.2 x (-(Complex.I * v)) w
  rw [hev.mfderiv_eq, mfderiv_id] at h1
  have h2 : Complex.I * -(Complex.I * v) = v := by
    rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]
  rw [h2] at h1
  refine h1.trans ((key _ hev.eq_of_nhds _ _).trans ?_)
  show D.metric.inner x (Complex.I * -(Complex.I * v)) w = _
  rw [h2]

/-- The open set, the circles and the moved marked points are data for nearly symmetric
structures. -/
theorem isData : IsNearlySymmetric.Data SymmetricProductSpace.mk (range ∘ D.lower)
    (range ∘ D.upper) (e ⁻¹' D.marked) D.nearDiagonal h.exists_metric.choose := by
  obtain ⟨J, ⟨hfin, hoff, hVo, hVd, hVB, hVT, -⟩, -⟩ := D.exists_isNearlySymmetric
  refine ⟨hfin.preimage e.injective.injOn, ?_, hVo, hVd, ?_, hVT, h.exists_metric.choose_spec.1⟩
  · refine disjoint_left.2 fun p hp hpc => ?_
    have h1 : e p ∈ (⋃ k, range (D.lower k) ∪ range (D.upper k))ᶜ := disjoint_left.1 hoff hp
    rw [← h.image_compl] at h1
    obtain ⟨q, hq, hqp⟩ := h1
    obtain rfl := e.injective hqp
    exact hq hpc
  · rintro _ ⟨p, ⟨k, hk⟩, rfl⟩
    by_contra hV
    refine hV (hVB ⟨p, ⟨k, ?_⟩, rfl⟩)
    rwa [mem_preimage, h.eqOn _ (h.mem_of_notMem _ hV _ (mem_points_mk.2 ⟨k, rfl⟩))] at hk

/-- The nearly symmetric paths are those of the diagram. -/
theorem isNearlySymmetricPathFor_iff {J : D.StructurePath} :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal h.exists_metric.choose J ↔
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J := by
  refine and_congr_right fun _ => and_congr_right fun _ => forall₄_congr fun r _ p hp =>
    forall₄_congr fun v w _ _ => ?_
  rw [Finset.sum_congr rfl fun k _ => h.metric_eq (h.mem_of_notMem _ hp _
    (mem_points_mk.2 ⟨k, rfl⟩)) (Complex.I * v k) (w k)]

/-- Every region contains a moved marked point. -/
theorem meetsEveryRegion :
    MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) (e ⁻¹' D.marked) := fun q hq => by
  have h1 : e q ∈ (⋃ k, range (D.lower k) ∪ range (D.upper k))ᶜ :=
    h.image_compl.le (mem_image_of_mem e hq)
  obtain ⟨z, hz, hzq⟩ := D.meetsEveryRegion (e q) h1
  obtain ⟨y, hy, rfl⟩ := (BordismB.image_connectedComponentIn_of_isEmbedding (Φ := ⇑e)
    e.toHomeomorph.isEmbedding h.image_compl q).ge hzq
  exact ⟨y, hz, hy⟩

/-- **The diagram with the other complex structure.** -/
@[reducible]
def diagram : AnalyticDiagram X.orientation where
  genus := D.genus
  lowerBody := D.lowerBody
  upperBody := D.upperBody
  Surface := D.Surface
  inclusion := D.inclusion ∘ e
  lower := D.lower
  upper := D.upper
  basepoint := D.basepoint
  isDiagram := FloerTheory.GradingDefect.isComplexHeegaardDiagram_of_range_eq rfl h.det_pos
    (fun i => (AnalyticBridge.pointed D i.pos).lower_isSmoothEmbedding i)
    (fun i => (AnalyticBridge.pointed D i.pos).upper_isSmoothEmbedding i)
    (congrArg range (funext fun i => congrArg range (funext (h.apply_lower i))))
    (congrArg range (funext fun i => congrArg range (funext (h.apply_upper i)))) h.apply_basepoint
  sphere_eq_const := D.sphere_eq_const
  marked := e ⁻¹' D.marked
  nearDiagonal := D.nearDiagonal
  metric := h.exists_metric.choose
  exists_isNearlySymmetric := ⟨_, h.isData,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I h.isData.2.2.2.1 _⟩
  meetsEveryRegion := h.meetsEveryRegion
  basepoint_mem_marked := by
    rw [mem_preimage, h.apply_basepoint]
    exact D.basepoint_mem_marked
  disjoint_closure := D.disjoint_closure

/-- **The generic paths are those of the diagram.** -/
theorem genericPaths_diagram : GenericPaths h.diagram = GenericPaths D := by
  have h1 : {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) (e ⁻¹' D.marked)
      D.nearDiagonal h.exists_metric.choose F} =
      {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
        D.metric F} := by
    ext F
    exact and_congr (iff_of_true h.isData (D.exists_isNearlySymmetric.elim fun _ hJ => hJ.1))
      h.isNearlySymmetricPathFor_iff
  ext J
  refine and_congr h.isNearlySymmetricPathFor_iff (and_congr_left fun _ => exists_congr fun U =>
    and_congr_left fun _ => ?_)
  exact iff_of_eq (congrArg (GenericPaths.IsNeighbourhood SymmetricProductSpace.mk
    (range ∘ D.lower) (range ∘ D.upper) D.basepoint · U) h1)

end IsAtRest

end FurtherProofs.FloerNaturality
