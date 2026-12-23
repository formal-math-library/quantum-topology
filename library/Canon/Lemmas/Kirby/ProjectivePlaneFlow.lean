/-
A flow on the complex projective plane with one saddle, one source and one sink.
-/
import Canon.Lemmas.Kirby.ProjectivePlane

/-!
# A flow on the complex projective plane

The flow `[x : y : z] ↦ [x : e⁻²ᵗ y : e²ᵗ z]` has three fixed points, the vertices of the
coordinate triangle: the saddle `[1 : 0 : 0]`, the source `[0 : 1 : 0]` and the sink `[0 : 0 : 1]`.

## Main definitions

* `Kirby.ProjectivePlane.flow`: the flow.

## Main results

* `Kirby.ProjectivePlane.exists_unique_ne_zero_of_fixed`: its fixed points are the three vertices.
* `Kirby.ProjectivePlane.eq_of_tendsto_flow`: nothing else flows to a vertex whose coordinate is
  stretched least.
-/

open Filter Topology

noncomputable section

namespace Kirby.ProjectivePlane

/-- The factors by which the flow multiplies the homogeneous coordinates. -/
def flowFactor (t : ℝ) : Fin 3 → ℂ :=
  ![1, Real.exp (-2 * t), Real.exp (2 * t)]

/-- The factors are not zero. -/
theorem flowFactor_ne_zero (t : ℝ) (i : Fin 3) : flowFactor t i ≠ 0 := by
  fin_cases i <;> simp [flowFactor, -Complex.ofReal_exp]

/-- The flow `[x : y : z] ↦ [x : e⁻²ᵗ y : e²ᵗ z]`. -/
def flow (t : ℝ) (p : ProjectivePlane) : ProjectivePlane :=
  Projectivization.map (LinearMap.mulLeft ℂ (flowFactor t)) (fun _ _ h => funext fun i =>
    mul_left_cancel₀ (flowFactor_ne_zero t i) (congrFun h i)) p

/-- The flow in homogeneous coordinates. -/
theorem flow_mk (t : ℝ) (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    flow t (mk v) = mk ⟨flowFactor t * v.1, fun h => v.2 (funext fun i =>
      (mul_eq_zero_iff_left (flowFactor_ne_zero t i)).1 (congrFun h i))⟩ :=
  rfl

/-- The flow at time zero. -/
theorem flow_zero (p : ProjectivePlane) : flow 0 p = p := by
  obtain ⟨v, rfl⟩ := surjective_mk p
  rw [flow_mk]
  congr 2
  funext i
  fin_cases i <;> simp [flowFactor]

/-- The flow is an action of the line. -/
theorem flow_add (s t : ℝ) (p : ProjectivePlane) : flow (s + t) p = flow s (flow t p) := by
  obtain ⟨v, rfl⟩ := surjective_mk p
  rw [flow_mk, flow_mk, flow_mk]
  congr 2
  funext i
  fin_cases i <;> simp [flowFactor, mul_add, Complex.exp_add, mul_assoc]

/-- A fixed point has a single nonzero coordinate. -/
theorem exists_unique_ne_zero_of_fixed {v : { v : Fin 3 → ℂ // v ≠ 0 }}
    (h : flow 1 (mk v) = mk v) : ∃! i, v.1 i ≠ 0 := by
  rw [flow_mk, mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  have ha' : ∀ i, v.1 i ≠ 0 → flowFactor 1 i = a := fun i hi =>
    mul_right_cancel₀ hi (congrFun ha i).symm
  obtain ⟨i, hi⟩ := Function.ne_iff.1 v.2
  refine ⟨i, hi, fun k hk => ?_⟩
  by_contra hki
  have e := congrArg Complex.re ((ha' k hk).trans (ha' i hi).symm)
  have e2 : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have e3 : 1 < Real.exp 2 := Real.one_lt_exp_iff.2 (by norm_num)
  fin_cases k <;> fin_cases i <;> simp [flowFactor, -Complex.ofReal_exp] at e hki <;> linarith

/-- A point which flows to a vertex of the coordinate triangle, while the factor of that vertex
is not larger than the two others, is that vertex. -/
theorem eq_of_tendsto_flow {i : Fin 3} {p q : ProjectivePlane} {l : Filter ℝ} [l.NeBot]
    (hl : ∀ᶠ t in l, ∀ k, ‖flowFactor t i‖ ≤ ‖flowFactor t k‖) (hp : p ∈ affine i)
    (h0 : ∀ k, k ≠ i → coord i k p = 0) (h : Tendsto (fun t => flow t q) l (𝓝 p)) :
    q = p := by
  obtain ⟨v, rfl⟩ := surjective_mk q
  obtain ⟨w, rfl⟩ := surjective_mk p
  have hmem : ∀ᶠ t in l, flow t (mk v) ∈ affine i := h ((isOpen_affine i).mem_nhds hp)
  have hv : v.1 i ≠ 0 := by
    obtain ⟨t, ht⟩ := hmem.exists
    exact right_ne_zero_of_mul (mk_mem_affine.1 (flow_mk t v ▸ ht))
  have hw : w.1 i ≠ 0 := mk_mem_affine.1 hp
  have hk : ∀ k, k ≠ i → v.1 k = 0 ∧ w.1 k = 0 := by
    intro k hki
    have hwk : w.1 k / w.1 i = 0 := h0 k hki
    have hc : Tendsto (fun t => ‖coord i k (flow t (mk v))‖) l (𝓝 0) := by
      have := ((continuousOn_coord i k).continuousAt ((isOpen_affine i).mem_nhds hp)).tendsto.comp h
      rw [h0 k hki] at this
      simpa using this.norm
    have hle : ‖v.1 k / v.1 i‖ ≤ 0 := by
      refine ge_of_tendsto hc (hl.mono fun t ht => ?_)
      rw [flow_mk, coord_mk]
      show _ ≤ ‖flowFactor t k * v.1 k / (flowFactor t i * v.1 i)‖
      rw [mul_div_mul_comm, norm_mul]
      refine le_mul_of_one_le_left (norm_nonneg _) ?_
      rw [norm_div]
      exact (one_le_div (norm_pos_iff.2 (flowFactor_ne_zero t i))).2 (ht k)
    exact ⟨(div_eq_zero_iff.1 (norm_le_zero_iff.1 hle)).resolve_right hv,
      (div_eq_zero_iff.1 hwk).resolve_right hw⟩
  refine mk_eq_mk_iff.2 ⟨v.1 i / w.1 i, funext fun k => ?_⟩
  by_cases hki : k = i
  · subst hki
    exact div_mul_cancel₀ _ hw
  · show v.1 i / w.1 i * w.1 k = v.1 k
    rw [(hk k hki).1, (hk k hki).2, mul_zero]

end Kirby.ProjectivePlane

end
