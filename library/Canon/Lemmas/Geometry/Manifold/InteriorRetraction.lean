/-
The interior of a compact manifold is a smooth retract.
-/
import Canon.Geometry.Manifold.Bordism.CobordismCategory.Construction.Retract

/-!
# The interior of a compact manifold is a smooth retract

* `Manifold.interiorOpens`: the interior as an open set.
* `Manifold.exists_interior_retraction`: an embedding of it with a smooth retraction.
-/

open scoped ContDiff Topology
open Set TopologicalSpace

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace n) X] [IsManifold (𝓡∂ n) ∞ X]

variable (n X) in
/-- The interior of a manifold with boundary, as an open set. -/
def interiorOpens : Opens X :=
  ⟨(𝓡∂ n).interior X, (𝓡∂ n).isOpen_interior (n := ∞) (by simp)⟩

/-- The interior of a nonempty compact manifold with boundary, when it is nonempty, is a smooth
retract of an open subset of a Euclidean space. -/
theorem exists_interior_retraction [T2Space X] [CompactSpace X] [Nonempty (interiorOpens n X)] :
    ∃ (N : ℕ) (ι : interiorOpens n X → EuclideanSpace ℝ (Fin N))
      (U : Set (EuclideanSpace ℝ (Fin N))) (r : EuclideanSpace ℝ (Fin N) → interiorOpens n X),
      ContMDiff (𝓡∂ n) (𝓡 N) ∞ ι ∧ IsOpen U ∧ ContMDiffOn (𝓡 N) (𝓡∂ n) ∞ r U ∧
        (∀ x, ι x ∈ U) ∧ ∀ x, r (ι x) = x := by
  obtain ⟨p₀⟩ := ‹Nonempty (interiorOpens n X)›
  have : Nonempty X := ⟨p₀.1⟩
  obtain ⟨N, e, he, hemb, hd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ n) (M := X)
  have hmin : ∀ x, ∃ y, ∀ y', ‖x - e y‖ ≤ ‖x - e y'‖ := fun x => by
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (f := fun y => ‖x - e y‖) (continuous_const.sub he.continuous).norm.continuousOn
    exact ⟨y, fun y' => hy (mem_univ y')⟩
  choose r hr using hmin
  have hloc : ∀ y₀ : interiorOpens n X, ∀ᶠ x in 𝓝 (e y₀.1),
      ContMDiffAt (𝓡 N) (𝓡∂ n) ∞ r x ∧ r x ∈ interiorOpens n X := by
    intro y₀
    set c := extChartAt (𝓡∂ n) y₀.1 with hc
    let T : Set (EuclideanSpace ℝ (Fin n)) := interior c.target
    have hT : IsOpen T := isOpen_interior
    have hu₀ : c y₀.1 ∈ T := (𝓡∂ n).isInteriorPoint_iff.1 y₀.2
    have hφ : ContDiffOn ℝ ∞ (e ∘ c.symm) T :=
      (contMDiffOn_iff_contDiffOn.1
        (he.comp_contMDiffOn (contMDiffOn_extChartAt_symm y₀.1))).mono interior_subset
    have hA : Function.Injective (fderiv ℝ (e ∘ c.symm) (c y₀.1)) := by
      have h := hd y₀.1
      rw [(he.mdifferentiableAt (by simp)).mfderiv, fderivWithin_of_mem_nhds
        (range_mem_nhds_isInteriorPoint y₀.2)] at h
      simp [writtenInExtChartAt, chartAt_self_eq] at h
      exact h
    obtain ⟨V, C, hV, hC, hy₀V, hy₀C, hCT, σ, hσ⟩ :=
      BordismConstruction.NearestPoint.analytic _ _ hT _ hu₀ hφ hA
    obtain ⟨δ, hδ, hnear⟩ := BordismConstruction.NearestPoint.near e he.continuous hemb.injective
      y₀.1 _ ((continuousOn_extChartAt y₀.1).isOpen_inter_preimage
        (isOpen_extChartAt_source y₀.1) hC) ⟨mem_extChartAt_source y₀.1, hy₀C⟩
    have hgood : ∀ x ∈ V ∩ Metric.ball (e y₀.1) δ,
        r x = c.symm (σ x) ∧ ContDiffAt ℝ ∞ σ x ∧ σ x ∈ T := by
      intro x hx
      obtain ⟨hs, hC'⟩ := hnear x hx.2 (r x) (hr x)
      obtain ⟨h1, h2⟩ := hσ x hx.1 _ hC'
        (BordismConstruction.NearestPoint.grad_eq_zero _ _ hT x _ (hCT hC')
          ((hφ.contDiffAt (hT.mem_nhds (hCT hC'))).differentiableAt (by simp)) fun v _ => by
            simp only [Function.comp_apply]
            rw [c.left_inv hs]
            exact hr x _)
      rw [h1, c.left_inv hs]
      exact ⟨rfl, h2, hCT hC'⟩
    have hnhds : V ∩ Metric.ball (e y₀.1) δ ∈ 𝓝 (e y₀.1) := by
      refine (hV.inter Metric.isOpen_ball).mem_nhds ⟨?_, Metric.mem_ball_self hδ⟩
      have h : c.symm (c y₀.1) = y₀.1 := c.left_inv (mem_extChartAt_source y₀.1)
      simpa only [Function.comp_apply, h] using hy₀V
    filter_upwards [hnhds] with x hx
    obtain ⟨hrx, hσx, hσT⟩ := hgood x hx
    refine ⟨((((contMDiffOn_extChartAt_symm y₀.1).mono interior_subset).contMDiffAt
      (hT.mem_nhds hσT)).comp x hσx.contMDiffAt).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [(hV.inter Metric.isOpen_ball).mem_nhds hx] with z hz
      exact (hgood z hz).1
    · rw [hrx]
      have hsrc : c.symm (σ x) ∈ c.source := c.map_target (interior_subset hσT)
      refine ((𝓡∂ n).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
        (chart_mem_atlas _ y₀.1) (extChartAt_source (𝓡∂ n) y₀.1 ▸ hsrc)).2 ?_
      show c (c.symm (σ x)) ∈ interior c.target
      rwa [c.right_inv (interior_subset hσT)]
  classical
  refine ⟨N, fun y => e y.1,
    interior {x | ContMDiffAt (𝓡 N) (𝓡∂ n) ∞ r x ∧ r x ∈ interiorOpens n X},
    fun x => if h : r x ∈ interiorOpens n X then ⟨r x, h⟩ else p₀, he.comp contMDiff_subtype_val,
    isOpen_interior, fun x hx => ?_, fun y => mem_interior_iff_mem_nhds.2 (hloc y), fun y => ?_⟩
  · have hx' := interior_subset hx
    refine (ContMDiffWithinAt.subtypeVal_comp_iff _ _ _ _).1
      (hx'.1.contMDiffWithinAt.congr (fun z hz => ?_) ?_)
    · simp only [Function.comp_apply, dif_pos (interior_subset hz).2]
    · simp only [Function.comp_apply, dif_pos hx'.2]
  · have h := hr (e y.1) y.1
    rw [sub_self, norm_zero, norm_le_zero_iff, sub_eq_zero, eq_comm] at h
    have hy : r (e y.1) = y.1 := hemb.injective h
    show (if h : r (e y.1) ∈ interiorOpens n X then ⟨r (e y.1), h⟩ else p₀) = y
    rw [dif_pos (by rw [hy]; exact y.2)]
    exact Subtype.ext hy

end Manifold
