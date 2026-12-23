/-
Extension of a homotopy of vector fields over a closed subset.
-/
import Canon.Lemmas.Links2.VectorField.Homotopic
import Canon.Published2.VectorField.Homotopic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Extending a homotopy of vector fields over a closed subset

In a normed space, two continuous vector fields that are homotopic on the complement of a closed
subset `Z`, through vector fields without zeros, are homotopic through vector fields on the whole
space whose zeros lie in `Z`: the homotopy is multiplied by a function that tends to zero at `Z`.

## Main results

* `Published2.VectorField.HomotopicOn.homotopicOutside`.
-/

open scoped Manifold
open Set Metric

namespace Published2.VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The linear homotopy between a vector field on a normed space and its product with a function
that is positive outside a subset `Z`. -/
theorem exists_homotopy_smul {Z : Set E} {u : E → E} (hu : Continuous u) (h0 : ∀ x ∉ Z, u x ≠ 0)
    {a : E → ℝ} (ha : Continuous a) (hpos : ∀ x ∉ Z, 0 < a x) :
    ∃ F : ℝ → ∀ x : E, TangentSpace 𝓘(ℝ, E) x,
      ContinuousOn (fun p : ℝ × E => (⟨p.2, F p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) E))
        (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Zᶜ, F t x ≠ 0) ∧
      ∀ x ∈ (univ : Set E), F 0 x = u x ∧ F 1 x = a x • u x := by
  refine ⟨fun t x => ((1 - t) + t * a x) • u x,
    Manifold.continuousOn_tangent_modelSpace_iff.2 ⟨by fun_prop, by fun_prop⟩,
    fun t ht x hx => smul_ne_zero (ne_of_gt ?_) (h0 x hx), fun x _ =>
      ⟨(by simp : ((1 - (0 : ℝ)) + 0 * a x) • u x = u x),
        (by simp : ((1 - (1 : ℝ)) + 1 * a x) • u x = a x • u x)⟩⟩
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    norm_num
  · have := mul_pos h (hpos x hx)
    linarith [ht.2]

/-- **Extension over a closed subset.** In a normed space, two continuous vector fields that are
homotopic on the complement of a closed subset `Z` through vector fields without zeros are homotopic
through vector fields whose zeros lie in `Z`. -/
theorem HomotopicOn.homotopicOutside {Z : Set E} (hZ : IsClosed Z) {u v : E → E}
    (hu : Continuous u) (hv : Continuous v) (h : HomotopicOn 𝓘(ℝ, E) Zᶜ u v) :
    HomotopicOutside 𝓘(ℝ, E) Z u v := by
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨F, h1, h2, h3⟩ := h
    rw [compl_empty] at h1 h2 h3
    exact ⟨F, h1, fun t ht x h0 => absurd h0 (h2 t ht x trivial),
      funext fun x => (h3 x trivial).1, funext fun x => (h3 x trivial).2⟩
  -- the homotopy, as a map to the normed space
  obtain ⟨f, h1, h2, h3⟩ : ∃ f : ℝ → E → E,
      ContinuousOn (fun p : ℝ × E => f p.1 p.2) (Icc 0 1 ×ˢ Zᶜ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Zᶜ, f t x ≠ 0) ∧ ∀ x ∈ Zᶜ, f 0 x = u x ∧ f 1 x = v x := by
    obtain ⟨F, h1, h2, h3⟩ := h
    exact ⟨F, (Manifold.continuousOn_tangent_modelSpace_iff.1 h1).2, h2, h3⟩
  have hd (x : E) (hx : x ∉ Z) : 0 < infDist x Z := (hZ.notMem_iff_infDist_pos hne).1 hx
  have hn (w : E) : 0 < 1 + ‖w‖ := by positivity
  have ha (w : E → E) (hw : Continuous w) : Continuous fun x => infDist x Z / (1 + ‖w x‖) :=
    (continuous_infDist_pt Z).div (by fun_prop) fun x => (hn _).ne'
  have hp (w : E → E) (x : E) (hx : x ∉ Z) : 0 < infDist x Z / (1 + ‖w x‖) :=
    div_pos (hd x hx) (hn _)
  have hu0 (x : E) (hx : x ∉ Z) : u x ≠ 0 := fun h0 =>
    h2 0 ⟨le_rfl, zero_le_one⟩ x hx ((h3 x hx).1.trans h0)
  have hv0 (x : E) (hx : x ∉ Z) : v x ≠ 0 := fun h0 =>
    h2 1 ⟨zero_le_one, le_rfl⟩ x hx ((h3 x hx).2.trans h0)
  -- its product with a function that tends to zero at `Z`
  let g (t : ℝ) (x : E) : E := (infDist x Z / (1 + ‖f t x‖)) • f t x
  have hg (t : ℝ) (x : E) : ‖g t x‖ ≤ infDist x Z := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg infDist_nonneg (hn _).le),
      div_mul_eq_mul_div, div_le_iff₀ (hn _)]
    exact mul_le_mul_of_nonneg_left (by linarith) infDist_nonneg
  have hg0 (t : ℝ) (x : E) (hx : x ∈ Z) : g t x = 0 := by
    simp only [g, infDist_zero_of_mem hx, zero_div, zero_smul]
  have hgc : ContinuousOn (fun p : ℝ × E => g p.1 p.2) (Icc 0 1 ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    by_cases hx : x ∈ Z
    · have h0 : Filter.Tendsto (fun p : ℝ × E => infDist p.2 Z) (nhds (t, x)) (nhds 0) := by
        have := ((continuous_infDist_pt Z).comp continuous_snd).tendsto ((t, x) : ℝ × E)
        rwa [Function.comp_apply, infDist_zero_of_mem hx] at this
      have h := squeeze_zero_norm (fun p : ℝ × E => hg p.1 p.2) h0
      rw [← hg0 t x hx] at h
      exact h.mono_left nhdsWithin_le_nhds
    · have hf : ContinuousWithinAt (fun p : ℝ × E => f p.1 p.2) (Icc 0 1 ×ˢ univ) (t, x) := by
        refine (h1 (t, x) ⟨ht, hx⟩).mono_of_mem_nhdsWithin ?_
        refine Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
          (mem_nhdsWithin_of_mem_nhds ((hZ.isOpen_compl.preimage continuous_snd).mem_nhds
            (show ((t, x) : ℝ × E) ∈ Prod.snd ⁻¹' Zᶜ from hx)))) ?_
        exact fun p hp => ⟨hp.1.1, hp.2⟩
      exact ((((continuous_infDist_pt Z).comp continuous_snd).continuousWithinAt).div
        (continuousWithinAt_const.add hf.norm) (hn _).ne').smul hf
  have hm : ∃ F : ℝ → ∀ x : E, TangentSpace 𝓘(ℝ, E) x,
      ContinuousOn (fun p : ℝ × E => (⟨p.2, F p.1 p.2⟩ : TangentBundle 𝓘(ℝ, E) E))
        (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Zᶜ, F t x ≠ 0) ∧
      ∀ x ∈ (univ : Set E), F 0 x = (infDist x Z / (1 + ‖u x‖)) • u x ∧
        F 1 x = (infDist x Z / (1 + ‖v x‖)) • v x := by
    refine ⟨g, Manifold.continuousOn_tangent_modelSpace_iff.2 ⟨by fun_prop, hgc⟩,
      fun t ht x hx => smul_ne_zero (div_pos (hd x hx) (hn _)).ne' (h2 t ht x hx), fun x _ => ?_⟩
    by_cases hx : x ∈ Z
    · rw [infDist_zero_of_mem hx, zero_div, zero_smul, zero_div, zero_smul]
      exact ⟨hg0 0 x hx, hg0 1 x hx⟩
    · rw [← (h3 x hx).1, ← (h3 x hx).2]
      exact ⟨rfl, rfl⟩
  obtain ⟨K, k1, k2, k3⟩ := exists_homotopy_trans (exists_homotopy_trans
    (exists_homotopy_smul hu hu0 (ha u hu) (hp u)) hm)
    (exists_homotopy_symm (exists_homotopy_smul hv hv0 (ha v hv) (hp v)))
  exact ⟨K, k1, fun t ht x h0 => by_contra fun hx => k2 t ht x hx h0,
    funext fun x => (k3 x trivial).1, funext fun x => (k3 x trivial).2⟩

end Published2.VectorField
