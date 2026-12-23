/-
Auxiliary data of two unlinked circles with an arc, for scaled metrics.
-/
import Canon.Lemmas.GaugeAnalysis.DefiningFunction
import Canon.Lemmas.InstantonFloer.ConstantPerturbation
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.InstantonFloer.SplitLink.NoFlat

/-!
# Auxiliary data of the split link

## Main results

* `SingularInstanton.IsOrbifoldMetric.smul`: multiples of orbifold metrics of a link.
* `SingularInstanton.exists_auxData_split_smul`: two unlinked circles with an arc have unperturbed
  auxiliary data without critical points, for every multiple of the cone metric.
-/

open scoped ContDiff Quaternion

noncomputable section

namespace SingularInstanton

/-- A positive multiple of an orbifold metric by a smooth function is an orbifold metric. -/
theorem IsOrbifoldMetric.smul {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {G : Gram}
    (h : IsOrbifoldMetric Γ G) {r : ℍ[ℝ] → ℝ} (hr : ContDiff ℝ ∞ r) (h0 : ∀ x, 0 < r x) :
    IsOrbifoldMetric Γ fun x => r x • G x := by
  obtain ⟨ζ, hζ, hs, Q, hQ, h1, h2, h3⟩ := h
  refine ⟨ζ, hζ, fun x hx hz => (hs x hx hz).smul _, fun p => r p.1.1 * Q p,
    (hr.comp contDiff_fst.fst).mul hQ, fun p ξ s => ?_, fun x w hx hw hw0 c => ?_,
    fun x w hx hw c z hz hc => mul_pos (h0 x) (h3 x w hx hw c z hz hc)⟩
  · dsimp only
    rw [h1]
    ring
  · dsimp only
    rw [← h2 x w hx hw hw0 c]
    simp [Finset.mul_sum, mul_assoc]

/-- **Data without critical points** for every multiple of the cone metric of two unlinked circles
with an arc. -/
theorem exists_auxData_split_smul {r : ℍ[ℝ] → ℝ} (hr : ContDiff ℝ ∞ r) (h0 : ∀ x, 0 < r x) {R : ℝ}
    (hR : ∀ x, r x ≤ R) : ∃ a : AuxData splitArcLink splitModel,
      a.metric = (fun x => r x • coneMetric splitFn x) ∧ a.perturbation = (fun _ => 0) ∧
      criticalSet splitArcLink.complement a.metric splitModel a.perturbation = ∅ := by
  have hU := splitArcLink.isClosed_singularSet.isOpen_compl
  have hV := splitArcLink.complement_eq_inter
  have he : criticalSet splitArcLink.complement (fun x => r x • coneMetric splitFn x) splitModel
      (fun _ => 0) = ∅ := Set.eq_empty_of_forall_notMem fun B hB =>
    not_flat_of_mem_configurationSpace_smul h0 hR hB.1 fun a x hx => by
      simpa [variation_const hU hV] using hB.2 a x hx
  have hG := (GaugeAnalysis.isOrbifoldMetric_coneMetric isDefiningFunction_splitFn).smul hr h0
  refine ⟨⟨_, fun _ => 0, splitModel, fun β hβ => ?_, fun α hα => ?_, hG,
    isHolonomyPerturbation_zero_of_isOpen hU hV _ _,
    hasDifferentiableGradient_const hU hV _ _ 0, isSingularModel_splitModel, ?_⟩,
    rfl, rfl, he⟩
  · rw [he] at hβ
    exact hβ.elim
  · rw [he] at hα
    exact hα.elim
  · rw [configurationSpace, Set.mem_ofPred_eq, sub_self]
    exact isOrbifoldSmooth_zero_direction _ _ _

end SingularInstanton
