/-
The perturbations over the families of metrics of a cube split where the metrics break.
-/
import Canon.Lemmas.InstantonFloer.PerturbationSpace
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyFunctions
import Canon.Lemmas.FurtherProofs.SingularCube.VariationSum

/-!
# Compatible perturbations over the families of a cube

The gradients of the functions of a cube, which are the sums of the perturbations of its vertices
and of its pairs of vertices, are the perturbations of the equations over its families of metrics.
They are compatible with each other, and along the edges they are those of the cobordisms.

## Main results

* `FurtherProofs.SingularCube.movesWithPieces`, `FurtherProofs.SingularCube.splitsAlong`: the
  functions move with the pieces and split where the metrics break.
* `FurtherProofs.SingularCube.staticPerturbation_eq_endPerturbation`: the perturbations along the
  edges.
* `FurtherProofs.SingularCube.hasCollarForm`: the functions on the slices over one vertex.
-/

open SingularInstanton Finset
open scoped ContDiff Quaternion

noncomputable section

namespace FurtherProofs.SingularCube

variable {N : ℕ} {v m s u : Fin N → Fin 2} {τ : Fin N → ℝ} {t T R : ℝ}
  {V : (Fin N → Fin 2) → Set ℍ[ℝ]} {g : (Fin N → Fin 2) → Gram}
  {f₀ : (Fin N → Fin 2) → Form → ℝ} {F : (Fin N → Fin 2) → ℕ → Form → ℝ}
  {C : (Fin N → Fin 2) → ℕ → ℝ}
  {p : (Fin N → Fin 2) → (Fin N → Fin 2) → (Fin N → ℝ) × ℝ → lp (fun _ : ℕ => ℝ) 1}

/-- **The functions move** with the pieces. -/
theorem movesWithPieces (hp : ∀ s r, IsCollarTerm R s r (p s r)) (h : u ≤ v) :
    MovesWithPieces (differing v u) (familyFunction T f₀ F C p v u) :=
  fun _ _ _ _ hτ => familyFunction_congr hp h hτ

/-- **The functions split** where the metrics break. -/
theorem splitsAlong (hp : ∀ s r, IsCollarTerm R s r (p s r)) (hT : 2 ≤ T) (hR : T ≤ R) (hs : s ≤ v)
    (hu : u ≤ s) : SplitsAlong (R + 1) (differing v s) (differing s u) (f₀ s)
      (familyFunction T f₀ F C p v u) (familyFunction T f₀ F C p v s)
      (familyFunction T f₀ F C p s u) := fun τ h t => by
  have h' (i) (hi : i ∈ differing v s) (j) (hj : j ∈ differing s u) : τ i + R + 1 ≤ τ j := by
    linarith [h i hi j hj]
  have hT' : 1 ≤ T := by linarith
  by_cases h1 : ∃ i ∈ differing v s, t < τ i + 2
  · obtain ⟨i, hi, h2⟩ := h1
    have h3 (j) (hj : j ∈ differing s u) : t + 1 ≤ τ j := by linarith [h i hi j hj]
    rw [if_pos ⟨i, hi, h2⟩, if_neg fun ⟨j, hj, h4⟩ => h4.not_ge (h3 j hj),
      familyFunction_eq_left hp hT' hR hs hu h' h3, add_zero, add_sub_cancel]
  · have h2 (i) (hi : i ∈ differing v s) : τ i + 2 ≤ t := not_lt.1 fun h2 => h1 ⟨i, hi, h2⟩
    rw [if_neg h1, add_zero, familyFunction_eq_right hp hT' hR hs hu h' h2]
    split_ifs with h3
    · rw [add_sub_cancel]
    · rw [add_zero]
      exact (familyFunction_eq_left hp hT' hR le_rfl hu (fun _ hi => (mem_differing.1 hi rfl).elim)
        fun j hj => not_lt.1 fun h4 => h3 ⟨j, hj, h4⟩).trans (familyFunction_self hp)

/-! ### The edges -/

section Edge

variable {i : Fin N}

/-- Along an edge there are no further vertices. -/
private theorem eq_or_eq (hi : differing v u = {i}) (hs : s ∈ Finset.Icc u v) : s = u ∨ s = v := by
  have key : ∀ a b c : Fin 2, c ≤ b → b ≤ a → b = c ∨ b = a := by decide
  obtain ⟨h1, h2⟩ := mem_Icc.1 hs
  have h3 (j) (hj : j ≠ i) : v j = u j := not_not.1 fun h => hj (by
    rw [← mem_singleton, ← hi, mem_differing]; exact h)
  refine (key (v i) (s i) (u i) (h1 i) (h2 i)).imp (fun h => ?_) fun h => ?_ <;>
    refine funext fun j => ?_ <;> by_cases hj : j = i
  · rw [hj, h]
  · exact le_antisymm ((h2 j).trans_eq (h3 j hj)) (h1 j)
  · rw [hj, h]
  · exact le_antisymm (h2 j) ((h3 j hj).trans_le (h1 j))

private theorem differing_self (s : Fin N → Fin 2) : differing s s = ∅ := by simp [differing]

private theorem IsCollarTerm.eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : (Fin N → ℝ) × ℝ → E} (hp : IsCollarTerm R s s p) (z : (Fin N → ℝ) × ℝ) : p z = 0 := by
  by_contra h
  obtain ⟨i, hi, -⟩ := hp.exists_lt h
  exact notMem_empty i (differing_self s ▸ hi)

private theorem sliceVertex_edge_of_le (hi : differing v u = {i}) (ht : t ≤ τ i) :
    sliceVertex v u τ t = v := sliceVertex_of_le fun j hj => by
  rw [hi, mem_singleton] at hj
  rwa [hj]

private theorem sliceVertex_edge_of_lt (hi : differing v u = {i}) (ht : τ i < t) :
    sliceVertex v u τ t = u := sliceVertex_of_lt fun j hj => by
  rw [hi, mem_singleton] at hj
  rwa [hj]

variable (hp : ∀ s r, IsCollarTerm R s r (p s r)) (h : u ≤ v) (hi : differing v u = {i})
include hp h hi

/-- The function along an edge before the piece. -/
private theorem familyFunction_eq_of_le (ht : t ≤ τ i) :
    familyFunction T f₀ F C p v u τ t = fun B =>
      endCutoff (τ i - t) * f₀ v B + ∑' k, p v u (τ, t) k / C v k * F v k B := by
  have h2 : collarSum T (p v) v v u (τ, t) = p v u (τ, t) := by
    refine (sum_eq_single u (fun r hr hr' => ?_) fun h' => (h' (left_mem_Icc.2 h)).elim).trans ?_
    · rw [(eq_or_eq hi hr).resolve_left hr', (hp v v).eq_zero, smul_zero]
    · rw [cylinderWeight_self_left, cylinderWeight_self_right, mul_one, one_smul]
  have h3 : vertexFactor T v v u (τ, t) = endCutoff (τ i - t) := by
    rw [vertexFactor, cylinderWeight_self_left, differing_self, switch_empty, hi, switch_singleton,
      one_mul, one_mul, Pi.neg_apply]
    congr 1
    ring
  funext B
  rw [familyFunction, sliceVertex_edge_of_le hi ht, h2, h3]

/-- The function along an edge after the piece. -/
private theorem familyFunction_eq_of_lt (ht : τ i < t) :
    familyFunction T f₀ F C p v u τ t = fun B =>
      endCutoff (t - τ i - 1) * f₀ u B + ∑' k, p u v (τ, t) k / C u k * F u k B := by
  have h2 : collarSum T (p u) v u u (τ, t) = p u v (τ, t) := by
    refine (sum_eq_single v (fun r hr hr' => ?_) fun h' => (h' (right_mem_Icc.2 h)).elim).trans ?_
    · rw [(eq_or_eq hi hr).resolve_right hr', (hp u u).eq_zero, smul_zero]
    · rw [cylinderWeight_self_left, cylinderWeight_self_right, mul_one, one_smul]
  have h3 : vertexFactor T v u u (τ, t) = endCutoff (t - τ i - 1) := by
    rw [vertexFactor, cylinderWeight_self_right, differing_self, switch_empty, hi, switch_singleton,
      one_mul, mul_one]
  funext B
  rw [familyFunction, sliceVertex_edge_of_lt hi ht, h2, h3]

/-- **The perturbations along the edges** are those of the cobordisms, if their functions have the
same derivatives. -/
theorem staticPerturbation_eq_endPerturbation {U : (Fin N → Fin 2) → Set ℍ[ℝ]}
    {M : (Fin N → Fin 2) → Form} (hU : ∀ s, IsOpen (U s)) (hV : ∀ s, V s = U s ∩ Metric.sphere 0 1)
    {f₁ f₁' f₂ f₂' : Form → ℝ}
    (h₁ : ∀ t B, ∑' k, p v u (τ, t) k / C v k * F v k B = endBump (τ i - t) * f₁' B)
    (h₂ : ∀ t B, ∑' k, p u v (τ, t) k / C u k * F u k B = endBump (t - τ i - 1) * f₂' B)
    (hf : ∀ s, ∀ B ∈ configurationSpace (V s) (g s) (M s), ∃ ν, IsVariation (V s) (f₀ s) B ν)
    (hf₁ : ∀ B ∈ configurationSpace (V v) (g v) (M v), ∃ ν, IsVariation (V v) f₁ B ν ∧
      IsVariation (V v) f₁' B ν)
    (hf₂ : ∀ B ∈ configurationSpace (V u) (g u) (M u), ∃ ν, IsVariation (V u) f₂ B ν ∧
      IsVariation (V u) f₂' B ν)
    {B : Form} (hB : B ∈ sliceConnections V g M v u τ t) :
    staticPerturbation V g v u (familyFunction T f₀ F C p v u) τ t B =
      endPerturbation (V v) (V u) (g v) (g u) (f₀ v) f₁ (f₀ u) f₂
        (t - ∑ i ∈ differing v u, τ i) B := by
  have h3 : IsStatic (differing v u) τ t ↔ t ≤ τ i ∨ τ i + 1 ≤ t := by
    rw [IsStatic, hi]
    simp
  rw [endPerturbation, hi, sum_singleton, staticPerturbation]
  by_cases h4 : t ≤ τ i
  · have h5 := hB (h3.2 (.inl h4))
    rw [sliceVertex_edge_of_le hi h4] at h5
    rw [if_pos (h3.2 (.inl h4)), if_pos (sub_nonpos.2 h4), sliceVertex_edge_of_le hi h4,
      familyFunction_eq_of_le hp h hi h4, neg_sub]
    simp only [h₁]
    obtain ⟨ν, h6, h7⟩ := hf₁ B h5
    rw [variation_smul_add_smul (hU v) (hV v) (hf v B h5) ⟨ν, h7⟩, h6.variation_eq (hU v) (hV v),
      h7.variation_eq (hU v) (hV v)]
  by_cases h5 : τ i + 1 ≤ t
  · have h6 := hB (h3.2 (.inr h5))
    rw [sliceVertex_edge_of_lt hi (not_le.1 h4)] at h6
    rw [if_pos (h3.2 (.inr h5)), if_neg (fun h => h4 (sub_nonpos.1 h)),
      if_pos (le_sub_iff_add_le'.2 h5), sliceVertex_edge_of_lt hi (not_le.1 h4),
      familyFunction_eq_of_lt hp h hi (not_le.1 h4)]
    simp only [h₂]
    obtain ⟨ν, h7, h8⟩ := hf₂ B h6
    rw [variation_smul_add_smul (hU u) (hV u) (hf u B h6) ⟨ν, h8⟩, h7.variation_eq (hU u) (hV u),
      h8.variation_eq (hU u) (hV u)]
  · rw [if_neg fun h => (h3.1 h).elim h4 h5, if_neg (fun h => h4 (sub_nonpos.1 h)),
      if_neg fun h => h5 (le_sub_iff_add_le'.1 h)]

end Edge

/-! ### The slices -/

/-- **The functions on the slices** over one vertex are the perturbation of this vertex with a factor
and a secondary perturbation near the pieces. -/
theorem hasCollarForm {G : Gram} {M : Form} {U : Set ℍ[ℝ]}
    (hF : IsPerturbationSpace U G M (F s) (C s)) (hp : ∀ s r, IsCollarTerm R s r (p s r))
    (hT : 2 ≤ T) (h : u ≤ v) :
    HasCollarForm U G M (f₀ s) v u s (familyFunction T f₀ F C p v u) := by
  by_cases hs : s ∈ Finset.Icc u v
  swap
  · exact ⟨F s, C s, hF, 0, 0, ⟨contDiff_const, contDiff_const⟩, fun τ t => ⟨fun _ => ⟨rfl, rfl⟩,
      fun _ => rfl, fun _ hs' => (hs (hs' ▸ sliceVertex_mem_Icc h)).elim⟩⟩
  obtain ⟨hu, hv⟩ := mem_Icc.1 hs
  refine ⟨F s, C s, hF, vertexFactor T v s u, collarSum T (p s) v s u,
    ⟨contDiff_vertexFactor, contDiff_collarSum (hp s)⟩, fun τ t => ⟨fun ht =>
      ⟨vertexFactor_eq_zero_of_not_isStatic hv hu ht,
        collarSum_eq_zero_of_not_isStatic (hp s) hT hv hu ht⟩,
      fun ht => collarSum_eq_zero_of_le (hp s) hv hu fun i hi => le_max_iff.2
        ((ht i hi).imp (fun h => by linarith) fun h => by linarith), fun _ hs' B hB => ?_⟩⟩
  simp only [familyFunction, hs', add_sub_cancel_left]
  refine ((hF.summable_mul ?_ hB).of_abs).hasSum
  refine (lp.memℓp (collarSum T (p s) v s u (τ, t))).summable_of_one.norm.congr fun k => ?_
  rw [abs_div, abs_of_pos (hF.1 k), mul_div_cancel₀ _ (hF.1 k).ne', Real.norm_eq_abs]

end FurtherProofs.SingularCube
