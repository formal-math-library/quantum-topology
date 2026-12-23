/-
The boundary of the standard simplex is cofibred.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Realisation.Slant
import Canon.Lemmas.Topology.Cofibred

/-!
# The boundary of the standard simplex

The boundary of the standard simplex, where some coordinate vanishes, is cofibred in the simplex:
the least coordinate is subtracted from all of them, and the result is rescaled.

## Main definitions

* `FurtherNotions.WeightFiltration.boundary E s`: the part `E × ∂Δ^s` of `E × Δ^s`.

## Main results

* `FurtherNotions.WeightFiltration.cofibred_boundary`: it is cofibred.
-/

open Topology unitInterval Set

universe u

namespace FurtherNotions.WeightFiltration

noncomputable section

variable {s : ℕ}

/-- The least coordinate of a point of the standard simplex. -/
def minCoord (t : stdSimplex ℝ (Fin (s + 1))) : ℝ :=
  Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ fun j => t j

/-- The coordinates are continuous. -/
theorem continuous_coord (j : Fin (s + 1)) : Continuous fun t : stdSimplex ℝ (Fin (s + 1)) => t j :=
  (continuous_apply j).comp continuous_subtype_val

/-- The least coordinate is continuous. -/
theorem continuous_minCoord : Continuous (minCoord (s := s)) :=
  Continuous.finset_inf'_apply _ fun j _ => continuous_coord j

/-- The least coordinate is at most each coordinate. -/
theorem minCoord_le (t : stdSimplex ℝ (Fin (s + 1))) (j : Fin (s + 1)) : minCoord t ≤ t j :=
  Finset.inf'_le _ (Finset.mem_univ j)

/-- The least coordinate is one of the coordinates. -/
theorem exists_eq_minCoord (t : stdSimplex ℝ (Fin (s + 1))) : ∃ j, t j = minCoord t := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' (⟨0, Finset.mem_univ 0⟩ : Finset.univ.Nonempty)
    fun j => t j
  exact ⟨j, hj.symm⟩

/-- The least coordinate is not negative. -/
theorem minCoord_nonneg (t : stdSimplex ℝ (Fin (s + 1))) : 0 ≤ minCoord t := by
  obtain ⟨j, hj⟩ := exists_eq_minCoord t
  exact hj ▸ stdSimplex.zero_le t j

/-- The least coordinate vanishes on the boundary. -/
theorem minCoord_eq_zero_iff (t : stdSimplex ℝ (Fin (s + 1))) : minCoord t = 0 ↔ ∃ j, t j = 0 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := exists_eq_minCoord t
    exact ⟨j, hj.trans h⟩
  · rintro ⟨j, hj⟩
    exact le_antisymm (hj ▸ minCoord_le t j) (minCoord_nonneg t)

/-- The amount that is subtracted from all coordinates at time `τ`. -/
def depth (p : stdSimplex ℝ (Fin (s + 1)) × I) : ℝ := min (minCoord p.1) (p.2 / (s + 2))

/-- The sum of the coordinates stays positive. -/
theorem depth_lt (p : stdSimplex ℝ (Fin (s + 1)) × I) : 0 < 1 - (s + 1) * depth p := by
  have h1 : depth p ≤ 1 / (s + 2) :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right p.2.2.2 (by positivity))
  have h2 : (s + 1 : ℝ) * depth p ≤ (s + 1) * (1 / (s + 2)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (s + 1 : ℝ) * (1 / (s + 2)) < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  linarith

/-- The deformation of the simplex that moves the points near the boundary into it. -/
def pushOut : C(stdSimplex ℝ (Fin (s + 1)) × I, stdSimplex ℝ (Fin (s + 1))) where
  toFun p := ⟨fun j => (p.1 j - depth p) / (1 - (s + 1) * depth p), by
    refine ⟨fun j => div_nonneg (sub_nonneg.2 ((min_le_left _ _).trans (minCoord_le _ j)))
      (depth_lt p).le, ?_⟩
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, stdSimplex.sum_eq_one, nsmul_eq_mul]
    push_cast
    exact div_self (depth_lt p).ne'⟩
  continuous_toFun := by
    have hd : Continuous (depth (s := s)) :=
      (continuous_minCoord.comp continuous_fst).min (by fun_prop)
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    exact (((continuous_coord j).comp continuous_fst).sub hd).div
      (continuous_const.sub (continuous_const.mul hd)) fun p => (depth_lt p).ne'

/-- The coordinates after the deformation. -/
theorem pushOut_apply (p : stdSimplex ℝ (Fin (s + 1)) × I) (j : Fin (s + 1)) :
    pushOut p j = (p.1 j - depth p) / (1 - (s + 1) * depth p) :=
  rfl

/-- The deformation fixes the points from which nothing is subtracted. -/
theorem pushOut_of_depth_eq_zero {p : stdSimplex ℝ (Fin (s + 1)) × I} (h : depth p = 0) :
    pushOut p = p.1 := by
  refine Subtype.ext (funext fun j => ?_)
  change pushOut p j = p.1 j
  rw [pushOut_apply, h]
  simp

/-- The boundary of the standard simplex is cofibred. -/
theorem cofibred_simplexBoundary : Cofibred {t : stdSimplex ℝ (Fin (s + 1)) | ∃ j, t j = 0} := by
  refine ⟨⟨fun t => clampI ((s + 2) * minCoord t),
    continuous_clampI.comp (continuous_const.mul continuous_minCoord)⟩, pushOut, ?_, ?_, ?_, ?_⟩
  · intro t
    refine pushOut_of_depth_eq_zero ?_
    rw [depth]
    simpa using minCoord_nonneg t
  · intro t ht τ
    refine pushOut_of_depth_eq_zero ?_
    rw [depth, (minCoord_eq_zero_iff t).2 ht]
    exact min_eq_left (div_nonneg τ.2.1 (by positivity))
  · intro t
    rw [mem_ofPred_eq, ← minCoord_eq_zero_iff]
    change clampI _ = 0 ↔ _
    rw [clampI_eq_zero_iff]
    have := minCoord_nonneg t
    constructor
    · intro h
      nlinarith
    · intro h
      rw [h, mul_zero]
  · intro t τ h
    have h1 : ((s + 2) * minCoord t : ℝ) < τ := by
      have h2 : (clampI ((s + 2) * minCoord t) : ℝ) < τ := h
      rw [coe_clampI] at h2
      have h3 := (le_max_right _ _).trans_lt h2
      rcases min_lt_iff.1 h3 with h4 | h4
      · exact absurd h4 (not_lt.2 τ.2.2)
      · exact h4
    have h2 : depth (t, τ) = minCoord t := by
      refine min_eq_left (le_of_lt ?_)
      rw [lt_div_iff₀ (by positivity), mul_comm]
      exact h1
    obtain ⟨j, hj⟩ := exists_eq_minCoord t
    exact ⟨j, by rw [pushOut_apply, h2, hj, sub_self, zero_div]⟩

/-- The coordinates of the image under an injective map of the vertices. -/
theorem simplexMap_apply {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)} (hf : Function.Injective f)
    (t : stdSimplex ℝ (Fin (m + 1))) (i : Fin (m + 1)) : simplexMap f t (f i) = t i := by
  classical
  change (stdSimplex.map f t : Fin (n + 1) → ℝ) (f i) = t i
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [hf.eq_iff, Finset.filter_eq']

/-- The other coordinates of the image vanish. -/
theorem simplexMap_apply_of_ne {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)} {j : Fin (n + 1)}
    (hj : ∀ i, f i ≠ j) (t : stdSimplex ℝ (Fin (m + 1))) : simplexMap f t j = 0 := by
  classical
  change (stdSimplex.map f t : Fin (n + 1) → ℝ) j = 0
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp [hj]

/-- A point with a vanishing coordinate lies on a face. -/
theorem exists_simplexMap_succAbove {j : Fin (s + 2)} {t : stdSimplex ℝ (Fin (s + 2))}
    (h : t j = 0) : ∃ t', simplexMap j.succAbove t' = t := by
  have hsum : ∑ i, t (j.succAbove i) = 1 := by
    have h1 := stdSimplex.sum_eq_one t
    rw [Fin.sum_univ_succAbove _ j, h, zero_add] at h1
    exact h1
  let t' : stdSimplex ℝ (Fin (s + 1)) :=
    ⟨fun i => t (j.succAbove i), fun i => stdSimplex.zero_le t _, hsum⟩
  refine ⟨t', Subtype.ext (funext fun k => ?_)⟩
  change simplexMap j.succAbove t' k = t k
  rcases eq_or_ne k j with rfl | hk
  · rw [simplexMap_apply_of_ne (fun i => Fin.succAbove_ne k i), h]
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [simplexMap_apply Fin.succAbove_right_injective]
    rfl

/-- An injective map of the vertices gives an injective map of simplices. -/
theorem simplexMap_injective {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)} (hf : Function.Injective f) :
    Function.Injective (simplexMap f) := fun t t' h => Subtype.ext <| funext fun i => by
  change t i = t' i
  rw [← simplexMap_apply hf, h, simplexMap_apply hf]

/-- An injective map of the vertices gives a closed embedding. -/
theorem isClosedEmbedding_simplexMap {m n : ℕ} {f : Fin (m + 1) → Fin (n + 1)}
    (hf : Function.Injective f) : IsClosedEmbedding (simplexMap f) :=
  (simplexMap f).continuous.isClosedEmbedding (simplexMap_injective hf)

variable (E : Type u) [TopologicalSpace E]

/-- The part `E × ∂Δ^s` of `E × Δ^s`. -/
def boundary (s : ℕ) : Set (E × stdSimplex ℝ (Fin (s + 1))) := {x | ∃ j, x.2 j = 0}

variable {E}

omit [TopologicalSpace E] in
/-- The boundary of a point is empty. -/
theorem boundary_zero : boundary E 0 = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro x ⟨j, hj⟩
  have h1 := stdSimplex.sum_eq_one x.2
  rw [Fin.sum_univ_one, ← Fin.fin_one_eq_zero j, hj] at h1
  exact zero_ne_one h1

/-- The part `E × ∂Δ^s` is cofibred in `E × Δ^s`. -/
theorem cofibred_boundary (s : ℕ) : Cofibred (boundary E s) := by
  obtain ⟨u, h, h0, hfix, hu, hmem⟩ := cofibred_simplexBoundary (s := s)
  exact ⟨⟨fun x => u x.2, by fun_prop⟩, ⟨fun x => (x.1.1, h (x.1.2, x.2)), by fun_prop⟩,
    fun x => Prod.ext rfl (h0 x.2), fun x hx t => Prod.ext rfl (hfix x.2 hx t), fun x => hu x.2,
    fun x t hx => hmem x.2 t hx⟩

end

end FurtherNotions.WeightFiltration
