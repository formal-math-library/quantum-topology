/-
A window of monotone height around a parameter of a knot; the level disc and the sides of a
sphere with a framed chart, in the forms used by the odd step.
-/
import Canon.Lemmas.Jordan.Subdivision
import Canon.Lemmas.Knot.SpanningLevelCurve
import Canon.Lemmas.Knot.SumPrinciple.Crossing
import Canon.Lemmas.Knot.SumPrinciple.SidePair

/-!
# Windows of a knot, level discs and side pairs

Three facts for the step that removes one level circle threaded once by the knot.

## Main results

* `Knot.Link.exists_window_of_deriv_ne_zero`: around a parameter where the first coordinate of a
  knot has nonzero derivative there is a closed parameter interval, inside any given open
  interval, on which the first coordinate is strictly monotone, the velocity has nonzero first
  coordinate, and a second knot with the same germ agrees with the first.
* `Knot.isPreconnected_image_cell`: the closed level disc of a Jordan curve of a plane
  `x₀ = a` is connected.
* `Knot.IsPresentedSphere.exists_isSidePair_of_isFramedChart`: the two sides of a presented
  sphere, as a side pair, named by the two half-spaces of a framed chart of a curve and by the
  two arcs of the curve.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Knot

/-- A property that holds near `ta` holds on a closed interval around `ta` inside any given open
interval around `ta`. -/
theorem exists_Icc_forall_of_eventually {P : ℝ → Prop} {ta lo hi : ℝ}
    (h : ∀ᶠ t in 𝓝 ta, P t) (hlo : lo < ta) (hhi : ta < hi) :
    ∃ u v : ℝ, lo < u ∧ u < ta ∧ ta < v ∧ v < hi ∧ ∀ t ∈ Icc u v, P t := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h.and (Ioo_mem_nhds hlo hhi))
  have hmem : ∀ t ∈ Icc (ta - ε / 2) (ta + ε / 2), dist t ta < ε := fun t ht => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hu := (hball (hmem (ta - ε / 2) (left_mem_Icc.2 (by linarith)))).2
  have hv := (hball (hmem (ta + ε / 2) (right_mem_Icc.2 (by linarith)))).2
  exact ⟨ta - ε / 2, ta + ε / 2, hu.1, by linarith, by linarith, hv.2,
    fun t ht => (hball (hmem t ht)).1⟩

/-- **A window of monotone height.**  Let the first coordinate of the knot `j` have nonzero
derivative at the parameter `ta`, and let the knot `j₀` agree with `j` near `ta`.  Inside any
open interval `(lo, hi)` around `ta` there is a closed interval `[u, v]` around `ta` on which
`j₀` agrees with `j`, the velocity of `j` has nonzero first coordinate, and the first coordinate
of `j` is strictly increasing or strictly decreasing according to the sign of its derivative
at `ta`. -/
theorem Link.exists_window_of_deriv_ne_zero
    {j j₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {ta lo hi : ℝ}
    (hd : deriv (fun t => j 0 t 0) ta ≠ 0) (hgerm : ∀ᶠ t in 𝓝 ta, j₀ 0 t = j 0 t)
    (hlo : lo < ta) (hhi : ta < hi) :
    ∃ u v : ℝ, lo < u ∧ u < ta ∧ ta < v ∧ v < hi ∧ (∀ t ∈ Icc u v, j₀ 0 t = j 0 t) ∧
      (∀ t ∈ Icc u v, (deriv (j 0) t) 0 ≠ 0) ∧
      ((0 < deriv (fun t => j 0 t 0) ta ∧ StrictMonoOn (fun t => j 0 t 0) (Icc u v)) ∨
        (deriv (fun t => j 0 t 0) ta < 0 ∧ StrictAntiOn (fun t => j 0 t 0) (Icc u v))) := by
  have hjc : ContDiff ℝ ∞ (j 0) := j.contDiff 0
  have hfd : ∀ t, HasDerivAt (fun t => j 0 t 0) ((deriv (j 0) t) 0) t := fun t =>
    (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (hjc.differentiable (by simp) t).hasDerivAt
  have hderiv : deriv (fun t => j 0 t 0) = fun t => (deriv (j 0) t) 0 :=
    funext fun t => (hfd t).deriv
  have hcont : Continuous (deriv fun t => j 0 t 0) := by
    rw [hderiv]
    exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp (hjc.continuous_deriv (by simp))
  have hfc : Continuous fun t => j 0 t 0 :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp hjc.continuous
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · obtain ⟨u, v, hu, hua, hav, hv, hP⟩ := exists_Icc_forall_of_eventually
      (hgerm.and (hcont.continuousAt.eventually (gt_mem_nhds hneg))) hlo hhi
    refine ⟨u, v, hu, hua, hav, hv, fun t ht => (hP t ht).1, fun t ht => ?_, Or.inr ⟨hneg, ?_⟩⟩
    · rw [← congrFun hderiv t]
      exact (hP t ht).2.ne
    · exact strictAntiOn_of_deriv_neg (convex_Icc u v) hfc.continuousOn
        fun t ht => (hP t (interior_subset ht)).2
  · obtain ⟨u, v, hu, hua, hav, hv, hP⟩ := exists_Icc_forall_of_eventually
      (hgerm.and (hcont.continuousAt.eventually (lt_mem_nhds hpos))) hlo hhi
    refine ⟨u, v, hu, hua, hav, hv, fun t ht => (hP t ht).1, fun t ht => ?_, Or.inl ⟨hpos, ?_⟩⟩
    · rw [← congrFun hderiv t]
      exact (hP t ht).2.ne'
    · exact strictMonoOn_of_deriv_pos (convex_Icc u v) hfc.continuousOn
        fun t ht => (hP t (interior_subset ht)).2

/-- The closed level disc of a Jordan curve of the plane `x₀ = a` of `ℝ³`, the image of the
closed cell of the curve, is connected. -/
theorem isPreconnected_image_cell {γ : Circle → ℂ} (hγ : Continuous γ)
    (hinj : Function.Injective γ) (a : ℝ) :
    IsPreconnected (levelPoint a '' Jordan.cell (range γ)) := by
  have hJ : Jordan.IsJordanCurve (range γ) := ⟨γ, hγ, hinj, rfl⟩
  rw [hJ.cell_eq_closure]
  exact (Jordan.isConnected_inside_range hγ hinj).isPreconnected.closure.image _
    (continuous_levelPoint a).continuousOn

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {j : ℝ → EuclideanSpace ℝ (Fin 3)}
  {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The side pair of a presented sphere along a curve with a framed chart.**  Let `τ` be a
framed chart of the continuous curve `j` at the presented sphere `S`.  Then `S` has a side pair
`A`, `B` in which `A` contains the image of the half-space `x < 0` and the arc `cos t < 0` of
`j`, and `B` contains the image of the half-space `x > 0` and the arc `cos t > 0` of `j`. -/
theorem IsPresentedSphere.exists_isSidePair_of_isFramedChart (hS : IsPresentedSphere S)
    (h : IsFramedChart S j τ) (hj : Continuous j) :
    ∃ A B : Set (EuclideanSpace ℝ (Fin 3)), IsSidePair S A B ∧ τ '' {x | x 0 < 0} ⊆ A ∧
      τ '' {x | 0 < x 0} ⊆ B ∧ (∀ t, Real.cos t < 0 → j t ∈ A) ∧
      ∀ t, 0 < Real.cos t → j t ∈ B := by
  obtain ⟨A, B, hA, hB, hAc, hBc, hAB, hABS, hcA, hcB, h1, h2, h3, h4⟩ :=
    hS.exists_sides_of_isFramedChart h hj
  exact ⟨A, B, ⟨hA, hB, hAc.isPreconnected, hBc.isPreconnected, hAB, hABS,
    hcA ▸ subset_union_right, hcB ▸ subset_union_right⟩, h1, h2, h3, h4⟩

end Knot
