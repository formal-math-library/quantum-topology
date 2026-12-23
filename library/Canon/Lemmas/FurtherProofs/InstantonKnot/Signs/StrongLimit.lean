/-
Compact operators turn strong convergence into convergence in norm.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Approximable

/-!
# Strong limits and limits of operators of finite rank

Bounded operators that converge at every point converge in norm after composition with a limit of
operators of finite rank; on the other side the same holds if they converge on every bounded linear
form.

## Main results

* `FurtherProofs.InstantonKnot.exists_eq_sum_smulRight`: operators of finite rank.
* `FurtherProofs.InstantonKnot.tendsto_comp_of_mem_approximable`: operators on the target.
* `FurtherProofs.InstantonKnot.tendsto_of_mem_approximable_comp`: operators on the source.
-/

open Filter Topology

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*} {l : Filter ι} {C : ℝ}

/-- An operator of finite rank is a finite sum of operators of rank one. -/
theorem exists_eq_sum_smulRight {K : E →L[ℝ] F} (hK : K ∈ finiteRank E F) :
    ∃ (n : ℕ) (φ : Fin n → E →L[ℝ] ℝ) (v : Fin n → F), K = ∑ i, (φ i).smulRight (v i) := by
  have := mem_finiteRank_iff.1 hK
  let b := Module.finBasis ℝ K.range
  refine ⟨_, fun i => (b.coord i).toContinuousLinearMap ∘L K.codRestrict K.range fun x => ⟨x, rfl⟩,
    fun i => b i, ?_⟩
  ext x
  have h : K x = ((∑ i, b.repr ⟨K x, x, rfl⟩ i • b i : K.range) : F) := by rw [b.sum_repr]
  rw [h, AddSubmonoidClass.coe_finsetSum, sum_apply]
  rfl

private theorem tendsto_of_mem_closure {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Submodule ℝ X} {K : X}
    (hK : K ∈ s.topologicalClosure) {T : ι → X →L[ℝ] Y} {T₀ : X →L[ℝ] Y}
    (hT : ∀ᶠ i in l, ‖T i‖ ≤ C) (hs : ∀ A ∈ s, Tendsto (fun i => T i A) l (𝓝 (T₀ A))) :
    Tendsto (fun i => T i K) l (𝓝 (T₀ K)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨A, hA, hAK⟩ := Metric.mem_closure_iff.1 hK (ε / (2 * (|C| + ‖T₀‖ + 1))) (by positivity)
  filter_upwards [hT, Metric.tendsto_nhds.1 (hs A hA) (ε / 2) (by positivity)] with i h1 h2
  rw [dist_eq_norm] at hAK h2 ⊢
  have h3 : T i K - T₀ K = T i (K - A) + (T i A - T₀ A) - T₀ (K - A) := by
    rw [map_sub, map_sub]
    abel
  have h4 := (T i).le_of_opNorm_le (h1.trans (le_abs_self C)) (K - A)
  have h5 := (lt_div_iff₀ (by positivity)).1 hAK
  have h6 := norm_sub_le (T i (K - A) + (T i A - T₀ A)) (T₀ (K - A))
  have h7 := norm_add_le (T i (K - A)) (T i A - T₀ A)
  have h8 := T₀.le_opNorm (K - A)
  rw [h3]
  nlinarith [norm_nonneg (K - A)]

/-- Operators on the target that converge at every point. -/
theorem tendsto_comp_of_mem_approximable {K : E →L[ℝ] F} (hK : K ∈ approximable E F)
    {A : ι → F →L[ℝ] G} {A₀ : F →L[ℝ] G} (hC : ∀ᶠ i in l, ‖A i‖ ≤ C)
    (hA : ∀ w, Tendsto (fun i => A i w) l (𝓝 (A₀ w))) :
    Tendsto (fun i => A i ∘L K) l (𝓝 (A₀ ∘L K)) := by
  refine tendsto_of_mem_closure hK (T := fun i => ContinuousLinearMap.compL ℝ E F G (A i))
    (T₀ := ContinuousLinearMap.compL ℝ E F G A₀) (C := C) (hC.mono fun i hi => ?_) fun B hB => ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hi) fun B =>
      ((A i).opNorm_comp_le B).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg B))
  · obtain ⟨n, φ, v, rfl⟩ := exists_eq_sum_smulRight hB
    simp only [map_sum]
    refine tendsto_finsetSum _ fun j _ => ?_
    have h := ((ContinuousLinearMap.smulRightL ℝ E G (φ j)).continuous.tendsto (A₀ (v j))).comp
      (hA (v j))
    have h1 : ∀ A : F →L[ℝ] G, ContinuousLinearMap.smulRightL ℝ E G (φ j) (A (v j)) =
        ContinuousLinearMap.compL ℝ E F G A ((φ j).smulRight (v j)) := fun A => by
      ext x
      simp
    rw [← h1]
    exact h.congr fun i => h1 _

/-- Operators on the source that converge on every linear form. -/
theorem tendsto_of_mem_approximable_comp {K : F →L[ℝ] G} (hK : K ∈ approximable F G)
    {A : ι → E →L[ℝ] F} {A₀ : E →L[ℝ] F} (hC : ∀ᶠ i in l, ‖A i‖ ≤ C)
    (hA : ∀ φ : F →L[ℝ] ℝ, Tendsto (fun i => φ ∘L A i) l (𝓝 (φ ∘L A₀))) :
    Tendsto (fun i => K ∘L A i) l (𝓝 (K ∘L A₀)) := by
  refine tendsto_of_mem_closure hK (T := fun i => (ContinuousLinearMap.compL ℝ E F G).flip (A i))
    (T₀ := (ContinuousLinearMap.compL ℝ E F G).flip A₀) (C := C) (hC.mono fun i hi => ?_)
    fun B hB => ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hi) fun B => ?_
    rw [mul_comm]
    exact (B.opNorm_comp_le (A i)).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg B))
  · obtain ⟨n, φ, v, rfl⟩ := exists_eq_sum_smulRight hB
    simp only [map_sum]
    refine tendsto_finsetSum _ fun j _ => ?_
    have h := (((ContinuousLinearMap.smulRightL ℝ E G).flip (v j)).continuous.tendsto
      (φ j ∘L A₀)).comp (hA (φ j))
    have h1 : ∀ A : E →L[ℝ] F, (ContinuousLinearMap.smulRightL ℝ E G).flip (v j) (φ j ∘L A) =
        (ContinuousLinearMap.compL ℝ E F G).flip A ((φ j).smulRight (v j)) := fun A => by
      ext x
      simp
    rw [← h1]
    exact h.congr fun i => h1 _

end FurtherProofs.InstantonKnot
