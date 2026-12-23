/-
Three coordinate axes are no vertex of a web.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Tactic
import Canon.InstantonFloer.Webs.Web

/-!
# The vertices of a web are planar up to diffeomorphism

A diffeomorphism which carries three coplanar rays onto the three positive coordinate half-axes
would have a derivative that sends three independent vectors into one plane.  So the coplanarity
asked at the vertices of a web is a condition on the set, not only on the choice of the model.

* `GaugeAnalysis.WebsExamples.not_hasLocalModel_axes`: the two models exclude each other.
* `GaugeAnalysis.WebsExamples.not_hasLocalModel_axes_vertex`: no vertex of a web looks like the axes.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter InstantonWeb

namespace GaugeAnalysis.WebsExamples

/-- The directions of the three coordinate axes. -/
def axesDirections (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- **A set with a coplanar model at a point does not have the three axes as model there.** -/
theorem not_hasLocalModel_axes {K : Set Space} {v : Space} {d : Fin 3 → Space}
    (hd : ¬ LinearIndependent ℝ d) (h : HasLocalModel K v (rays d)) :
    ¬ HasLocalModel K v (rays axesDirections) := by
  obtain ⟨φ, hp, hp0, hφ, hψ, hmem⟩ := h
  rintro ⟨χ, hq, hq0, hχ, hω, hmem'⟩
  have hφd : DifferentiableAt ℝ φ v :=
    (hφ.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hψd : DifferentiableAt ℝ φ.symm (φ v) :=
    (hψ.contDiffAt (φ.open_target.mem_nhds (φ.map_source hp))).differentiableAt (by simp)
  have hχd : DifferentiableAt ℝ χ v :=
    (hχ.contDiffAt (χ.open_source.mem_nhds hq)).differentiableAt (by simp)
  have hωd : DifferentiableAt ℝ χ.symm (χ v) :=
    (hω.contDiffAt (χ.open_target.mem_nhds (χ.map_source hq))).differentiableAt (by simp)
  have hsurjφ : Function.Surjective (fderiv ℝ φ v) := by
    intro u
    have h1 : HasFDerivAt (φ ∘ φ.symm) ((fderiv ℝ φ v).comp (fderiv ℝ φ.symm (φ v))) (φ v) :=
      HasFDerivAt.comp (φ v) (by rw [φ.left_inv hp]; exact hφd.hasFDerivAt) hψd.hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id (φ v)).congr_of_eventuallyEq
      (φ.eventually_right_inverse (φ.map_source hp)))
    exact ⟨fderiv ℝ φ.symm (φ v) u, congrArg (fun T : Space →L[ℝ] Space => T u) h2⟩
  have hsurjω : Function.Surjective (fderiv ℝ χ.symm (χ v)) := by
    intro u
    have h1 : HasFDerivAt (χ.symm ∘ χ) ((fderiv ℝ χ.symm (χ v)).comp (fderiv ℝ χ v)) v :=
      HasFDerivAt.comp v hωd.hasFDerivAt hχd.hasFDerivAt
    have h2 := h1.unique ((hasFDerivAt_id v).congr_of_eventuallyEq (χ.eventually_left_inverse hq))
    exact ⟨fderiv ℝ χ v u, congrArg (fun T : Space →L[ℝ] Space => T u) h2⟩
  have hW : Submodule.span ℝ (range d) ≠ ⊤ := fun htop => hd <|
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge (by simp)
  obtain ⟨ℓ, hℓ, hℓW⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hW)
  have hrays : ∀ x ∈ rays d, ℓ x = 0 := by
    rintro x ⟨i, t, _, rfl⟩
    exact LinearMap.mem_ker.1
      (hℓW (Submodule.smul_mem _ t (Submodule.subset_span (mem_range_self i))))
  set L : Space →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ with hL
  have key : ∀ i, L (fderiv ℝ φ v (fderiv ℝ χ.symm (χ v) (axesDirections i))) = 0 := by
    intro i
    set c : ℝ → Space := fun t => χ v + t • axesDirections i with hc
    have hc0 : c 0 = χ v := by simp [c]
    have hcd : HasDerivAt c (axesDirections i) 0 := by
      simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const (axesDirections i)).const_add (χ v)
    have hF : HasFDerivAt (fun y => L (φ (χ.symm y)))
        (L.comp ((fderiv ℝ φ v).comp (fderiv ℝ χ.symm (χ v)))) (χ v) :=
      L.hasFDerivAt.comp (χ v) (HasFDerivAt.comp (χ v)
        (by rw [χ.left_inv hq]; exact hφd.hasFDerivAt) hωd.hasFDerivAt)
    have hFc : HasDerivAt (fun t => L (φ (χ.symm (c t))))
        (L (fderiv ℝ φ v (fderiv ℝ χ.symm (χ v) (axesDirections i)))) 0 :=
      hF.comp_hasDerivAt_of_eq 0 hcd hc0.symm
    have hev : ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), L (φ (χ.symm (c t))) = 0 := by
      have hT : χ.target ∩ χ.symm ⁻¹' φ.source ∈ 𝓝 (c 0) := hc0 ▸ inter_mem
        (χ.open_target.mem_nhds (χ.map_source hq))
        (hωd.continuousAt.preimage_mem_nhds (by rw [χ.left_inv hq]; exact φ.open_source.mem_nhds hp))
      filter_upwards [nhdsWithin_le_nhds (hcd.continuousAt.preimage_mem_nhds hT),
        self_mem_nhdsWithin] with t ht ht0
      refine hrays _ ((hmem _ ht.2).1 ((hmem' _ (χ.map_target ht.1)).2 ?_))
      rw [χ.right_inv ht.1]
      exact ⟨i, t, ht0, by simp [c, hq0]⟩
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hFc.hasDerivWithinAt
      ((hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin (self_mem_Ici)))
  have hzero : L.comp ((fderiv ℝ φ v).comp (fderiv ℝ χ.symm (χ v))) = 0 := by
    refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext
      fun i => ?_)
    simpa [axesDirections] using key i
  refine hℓ (LinearMap.ext fun u => ?_)
  obtain ⟨y, rfl⟩ := hsurjφ u
  obtain ⟨z, rfl⟩ := hsurjω y
  simpa [hL] using congrArg (fun T : Space →L[ℝ] ℝ => T z) hzero

/-- No vertex of a web looks like the three positive coordinate half-axes. -/
theorem not_hasLocalModel_axes_vertex (K : Web) {v : Space} (hv : v ∈ K.vertices) :
    ¬ HasLocalModel K.carrier v (rays axesDirections) := by
  obtain ⟨d, _, _, hd, h⟩ := K.planar_vertex v hv
  exact not_hasLocalModel_axes hd h

end GaugeAnalysis.WebsExamples
