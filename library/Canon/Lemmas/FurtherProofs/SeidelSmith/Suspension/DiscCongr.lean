/-
Being cut out transversally depends on the structures and the subsets near the disc only.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FloerApplications.Sutured.OpenSubsetReps
import Canon.Lemmas.FloerAnalysis.CPT.StructureFamily
import Canon.Lemmas.FloerAnalysis.Transverse.RegularClass

/-!
# Being cut out is a property along the disc

The linearised equation at a disc uses the values of the path of almost complex structures at the
points of the disc and their first derivatives, and the conditions at the edges use the tangent
vectors of the two subsets.  So a disc that is cut out transversally stays so when the path is
changed away from a subset in which the disc lies, and the subsets away from its boundary.

## Main results

* `SeidelSmith.tangentVectors_congr`: tangent vectors are local.
* `EmbeddedKahler.IsCutOutWithIndex.congr`: being cut out is a property along the disc.
-/

open Set Metric HeegaardFloer EmbeddedKahler FloerAnalysis TopologicalSpace
open scoped Manifold ContDiff Topology

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The tangent vectors of a subset depend only on the subset near the point. -/
theorem tangentVectors_congr {T T' : Set X} {p : X} (h : ∀ᶠ q in 𝓝 p, q ∈ T ↔ q ∈ T') :
    tangentVectors (d := d) T p = tangentVectors (d := d) T' p := by
  obtain ⟨U, hU, hUo, hp⟩ := _root_.eventually_nhds_iff.1 h
  let W : Opens X := ⟨U, hUo⟩
  have e : ((↑) : W → X) ⁻¹' T = ((↑) : W → X) ⁻¹' T' := ext fun a => hU a a.2
  have h₁ := FarFloer.Sutured.tangentVectors_preimage_val (d := d) T (⟨p, hp⟩ : W)
  rw [e, FarFloer.Sutured.tangentVectors_preimage_val] at h₁
  exact h₁.symm

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- Two paths of almost complex structures that agree on a subset agree to the first order on the
closure of its interior. -/
theorem eq_and_fderiv_pathInChart_eq (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J') {A : Set X} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hA : ∀ p ∈ A, J s p = J' s p) {q : X} (hq : q ∈ closure (interior A)) :
    J s q = J' s q ∧
      fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J q (s, z))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) q q) =
        fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J' q (s, z))
          (extChartAt 𝓘(ℝ, Fin d → ℂ) q q) := by
  set e := chartAt (Fin d → ℂ) q
  have hsm {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hK : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) K) :
      ContDiffOn ℝ ∞ (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) K q (s, z)) e.target :=
    (contDiffOn_pathInChart hK q).comp (contDiffOn_const.prodMk contDiffOn_id)
      fun z hz => ⟨hs, hz⟩
  set V : Set (Fin d → ℂ) := e.target ∩ e.symm ⁻¹' interior A
  have hV : IsOpen V := e.symm.isOpen_inter_preimage isOpen_interior
  have heq : EqOn (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J q (s, z))
      (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J' q (s, z)) V := fun z hz => by
    have h : J s (e.symm z) = J' s (e.symm z) := hA _ (interior_subset hz.2)
    show ContinuousLinearMap.comp _ (ContinuousLinearMap.comp (J s (e.symm z)) _) = _
    rw [h]
    rfl
  have hqV : e q ∈ e.target ∩ closure V := by
    refine ⟨mem_chart_target _ q, ContinuousWithinAt.mem_closure
      (e.continuousAt (mem_chart_source _ q)).continuousWithinAt
      (e.open_source.inter_closure ⟨mem_chart_source _ q, hq⟩) fun p hp => ⟨e.map_source hp.1, ?_⟩⟩
    show e.symm (e p) ∈ interior A
    rw [e.left_inv hp.1]
    exact hp.2
  have hVt : V ⊆ e.target ∩ closure V := fun z hz => ⟨hz.1, subset_closure hz⟩
  refine ⟨?_, ?_⟩
  · have h := heq.of_subset_closure ((hsm hJ).continuousOn.mono inter_subset_left)
      ((hsm hJ').continuousOn.mono inter_subset_left) hVt inter_subset_right hqV
    simp only [pathInChart_eq_coefficients] at h
    exact (PathCoefficients.coefficients_self J s q).symm.trans
      (h.trans (PathCoefficients.coefficients_self J' s q))
  · have h : EqOn (fderiv ℝ fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J q (s, z))
        (fderiv ℝ fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J' q (s, z)) V := fun z hz =>
      (heq.eventuallyEq_of_mem (hV.mem_nhds hz)).fderiv_eq
    exact h.of_subset_closure
      (((hsm hJ).continuousOn_fderiv_of_isOpen e.open_target (by simp)).mono inter_subset_left)
      (((hsm hJ').continuousOn_fderiv_of_isOpen e.open_target (by simp)).mono inter_subset_left)
      hVt inter_subset_right hqV

/-- **Being cut out is a property along the disc**: the path matters to the first order, the
subsets near the boundary values only. -/
theorem _root_.EmbeddedKahler.IsCutOutWithIndex.congr {Tα Tβ Tα' Tβ' : Set X} {x y : X}
    {φ : WhitneyClass Tα Tβ x y} {u : C(closedBall (0 : ℂ) 1, X)} {k : ℕ}
    (h : IsCutOutWithIndex J φ u k)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hJ' : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J')
    {A : Set X} (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ A, J s p = J' s p)
    (hu : ∀ z, u z ∈ closure (interior A))
    (hα : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → 0 ≤ (z : ℂ).re →
      ∀ᶠ p in 𝓝 (u z), p ∈ Tα ↔ p ∈ Tα')
    (hβ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      ∀ᶠ p in 𝓝 (u z), p ∈ Tβ ↔ p ∈ Tβ')
    (hw : IsWhitneyDisk Tα' Tβ' x y u) :
    IsCutOutWithIndex J' (Quot.mk _ ⟨u, hw⟩ : WhitneyClass Tα' Tβ' x y) u k := by
  obtain ⟨r, b, ⟨-, hinv, hsm, hpot, hedge, hx, hy⟩, hr, hl, hm, hk, hb⟩ := h
  have hmem (p : ℝ × ℝ) (hp : p ∈ strip) : r.map p ∈ closure (interior A) := by
    rw [hr p hp]
    unfold diskExtension
    split_ifs <;> exact hu _
  have hop : r.operator J' = r.operator J := by
    funext ξ p
    unfold StripRep.operator
    split_ifs with hp
    · rw [(eq_and_fderiv_pathInChart_eq hJ hJ' hp.1 (hA _ hp.1) (hmem p hp)).1]
    · rfl
  have hS : IsWhitneyDisk {p | ∀ᶠ q in 𝓝 p, q ∈ Tα ↔ q ∈ Tα'} {p | ∀ᶠ q in 𝓝 p, q ∈ Tβ ↔ q ∈ Tβ'}
      x y u := ⟨hw.1, hw.2.1, hα, hβ⟩
  refine ⟨r, b, ⟨⟨u, hw, rfl, hr⟩, hinv, hsm, hpot, fun t => ⟨(hedge t).1.trans ?_,
    (hedge t).2.trans ?_⟩, hx, hy⟩, hr, fun ξ hξ p hp => ?_, hm, hk, hop ▸ hb⟩
  · refine tangentVectors_congr ?_
    rw [hr _ ⟨by simp, mem_univ _⟩, Transverse.diskExtension_stripPoint]
    exact StripDisc.stripForm_mem_of_one hS t
  · refine tangentVectors_congr ?_
    rw [hr _ ⟨by simp, mem_univ _⟩, Transverse.diskExtension_stripPoint]
    exact StripDisc.stripForm_mem_of_zero hS t
  · have hs : p.1 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp.1
    obtain ⟨h₁, h₂⟩ := eq_and_fderiv_pathInChart_eq hJ hJ' hs (hA _ hs) (hmem p ⟨hs, hp.2⟩)
    rw [hop, ← h₁, ← h₂]
    exact hl ξ hξ p hp

end SeidelSmith
