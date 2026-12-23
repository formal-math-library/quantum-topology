/-
The round annulus with the cube of the side parameter.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Knot.TrivalentGraph.SphereCharts

/-!
# A cubed annulus

The round annulus with the side parameter cubed is injective, but squeezes the strip near the
core: `Knot.KTG.not_isBigO_cubed`.
-/

open Set Filter Asymptotics Real
open scoped Topology

namespace Knot.KTG


/-- Along the radius at the turn `0` the cubed annulus moves by the cube of the side only, so it
does not keep distances up to a bounded factor. -/
theorem not_isBigO_cubed (s₀ : 0 ∈ Icc (-1 : ℝ) 1) :
    ¬ (fun q : ℝ × Icc (-1 : ℝ) 1 => (q.1, (q.2 : ℝ)) - (0, (0 : ℝ))) =O[𝓝 (0, ⟨0, s₀⟩)] fun q =>
      (stereoInv !₂[(2 + (q.2 : ℝ) ^ 3) * cos (2 * π * q.1),
          (2 + (q.2 : ℝ) ^ 3) * sin (2 * π * q.1), 0] : EuclideanSpace ℝ (Fin 4)) -
        (stereoInv !₂[(2 + (0 : ℝ) ^ 3) * cos (2 * π * 0),
          (2 + (0 : ℝ) ^ 3) * sin (2 * π * 0), 0] : EuclideanSpace ℝ (Fin 4)) := by
  intro h
  let i : Icc (-1 : ℝ) 1 → ℝ × Icc (-1 : ℝ) 1 := fun s => (0, s)
  have hi : Tendsto i (𝓝 ⟨0, s₀⟩) (𝓝 (0, ⟨0, s₀⟩)) := (Continuous.prodMk_right 0).tendsto _
  have h1 := h.comp_tendsto hi
  set g : ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun u => (stereoInv !₂[(2 : ℝ) + u, 0, 0] : EuclideanSpace ℝ (Fin 4)) with hg
  have hgd : DifferentiableAt ℝ g 0 :=
    (contDiff_stereoInv_triple.differentiable (by simp) _).comp 0
      (f := fun u : ℝ => ((((2 : ℝ) + u, (0 : ℝ)), (0 : ℝ)) : (ℝ × ℝ) × ℝ)) (by fun_prop)
  have hcube : Tendsto (fun s : Icc (-1 : ℝ) 1 => (s : ℝ) ^ 3) (𝓝 ⟨0, s₀⟩) (𝓝 0) := by
    have hc : Continuous fun s : Icc (-1 : ℝ) 1 => (s : ℝ) ^ 3 := by fun_prop
    simpa using hc.tendsto ⟨0, s₀⟩
  have h2 : (fun s : Icc (-1 : ℝ) 1 => g ((s : ℝ) ^ 3) - g 0) =O[𝓝 ⟨0, s₀⟩]
      fun s => (s : ℝ) ^ 3 := by
    simpa [Function.comp_def] using hgd.hasFDerivAt.isBigO_sub.comp_tendsto hcube
  have h3 : (fun s : Icc (-1 : ℝ) 1 => (s : ℝ)) =O[𝓝 ⟨0, s₀⟩] fun s => (s : ℝ) ^ 3 := by
    refine IsBigO.trans (IsBigO.trans ?_ h1) ?_
    · exact IsBigO.of_bound 1 <| .of_forall fun s => by
        simp only [i, Function.comp_apply, Prod.mk_sub_mk, sub_zero, one_mul, Prod.norm_def,
          le_max_iff, le_refl, or_true]
    · simpa [i, g, Function.comp_def] using h2
  have h4 : (fun s : Icc (-1 : ℝ) 1 => (s : ℝ) ^ 3) =o[𝓝 ⟨0, s₀⟩] fun s => (s : ℝ) := by
    simpa [Function.comp_def] using (isLittleO_pow_id (𝕜 := ℝ) (n := 3) (by norm_num)).comp_tendsto
      (continuous_subtype_val.tendsto (⟨0, s₀⟩ : Icc (-1 : ℝ) 1))
  have h5 : (fun s : Icc (-1 : ℝ) 1 => (s : ℝ)) =o[𝓝 ⟨0, s₀⟩] fun s => (s : ℝ) :=
    h3.trans_isLittleO h4
  have hne : ∃ᶠ s : Icc (-1 : ℝ) 1 in 𝓝 ⟨0, s₀⟩, (s : ℝ) ≠ 0 := by
    rw [frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨⟨min (ε / 2) 1, by linarith [le_min (by linarith : (0:ℝ) ≤ ε / 2) zero_le_one],
      min_le_right _ _⟩, hU ?_, (lt_min (by linarith) one_pos).ne'⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_0_eq_abs,
      abs_of_nonneg (le_min (by linarith) zero_le_one)]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact isLittleO_irrefl hne h5

end Knot.KTG
