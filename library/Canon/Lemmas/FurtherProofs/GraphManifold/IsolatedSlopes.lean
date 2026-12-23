/-
Isolated slopes of trees of pairs of pants times the circle and solid tori.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeSlopeSets
import Mathlib.Topology.DerivedSet

/-!
# Isolated slopes of codes

The rational longitude belongs to the slopes of a rooted tree, and it is the only one that can be an
isolated point of them.

## Main results

* `Code.longitude_mem_slopes`: the longitude is a slope along which the boundary torus can be
  filled.
* `Code.accPt_slopes`: the other slopes are accumulation points of slopes.
-/

open Filter Set Topology
open scoped OnePoint

namespace FurtherProofs.GraphManifold

variable {F : Set (Fin 3)} {D E : Set (OnePoint ℝ)}

/-- Two slopes and the negative of their sum fit together. -/
theorem isCoherent_neg_add (F : Set (Fin 3)) (x y : OnePoint ℝ) :
    IsCoherent F ![Option.map₂ (fun x y : ℝ => -(x + y)) x y, x, y] := by
  rcases x with _ | x
  · exact Or.inl ⟨0, 1, by decide, rfl, rfl⟩
  rcases y with _ | y
  · exact Or.inl ⟨0, 2, by decide, rfl, rfl⟩
  have h : ∑ j, ![-(x + y), x, y] j = 0 := by
    rw [Fin.sum_univ_three]
    exact (by ring : -(x + y) + x + y = 0)
  exact Or.inr ⟨![-(x + y), x, y], fun j => by fin_cases j <;> rfl, fun h' => (h'.ne' h).elim,
    fun h' => (h'.ne h).elim⟩

/-- The longitude is a slope along which the boundary torus can be filled. -/
theorem Code.longitude_mem_slopes : ∀ (c : Code) (p : Prop), c.longitude ∈ c.slopes p
  | .solid, _ => rfl
  | .node A s B t, p => ⟨A.toGL⁻¹ • s.longitude, B.toGL⁻¹ • t.longitude, by
      rw [smul_inv_smul]
      exact s.longitude_mem_slopes False, by
      rw [smul_inv_smul]
      exact t.longitude_mem_slopes False, isCoherent_neg_add _ _ _⟩

/-- Accumulation points of slopes are carried to such points when a real slope is added and the
sign is changed. -/
theorem accPt_neg_add {x : OnePoint ℝ} (h : AccPt x (𝓟 D)) (z : ℝ)
    (hE : ∀ y ∈ D, OnePoint.map (fun y => -(y + z)) y ∈ E) :
    AccPt (OnePoint.map (fun y => -(y + z)) x) (𝓟 E) := by
  have h' := h.map (f := ((Homeomorph.addRight z).trans (Homeomorph.neg ℝ)).onePointCongr)
    (Homeomorph.continuous _).continuousAt (Homeomorph.injective _)
  rw [map_principal] at h'
  exact h'.mono (principal_mono.2 (image_subset_iff.2 hE))

/-- A real slope is an accumulation point of a set that contains the slopes on one side. -/
theorem accPt_coe {r : ℝ} {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] r)
    (h : ∀ᶠ x : ℝ in l, (x : OnePoint ℝ) ∈ E) : AccPt (r : OnePoint ℝ) (𝓟 E) := by
  rw [accPt_iff_frequently_nhdsNE, OnePoint.nhdsWithin_coe, frequently_map]
  refine (h.frequently.filter_mono hl).filter_mono (le_of_eq ?_)
  congr 1
  ext x
  simp

/-- If the points of two sets of slopes other than `l₁` and `l₂` are accumulation points, then the
slopes that fit together with them are accumulation points, but for the negative of the sum. -/
theorem accPt_fittingSlopes {D₁ D₂ : Set (OnePoint ℝ)} {l₁ l₂ r : OnePoint ℝ}
    (h₁ : ∀ x ∈ D₁, x ≠ l₁ → AccPt x (𝓟 D₁)) (h₂ : ∀ x ∈ D₂, x ≠ l₂ → AccPt x (𝓟 D₂))
    (hr : r ∈ fittingSlopes F D₁ D₂) (hne : r ≠ Option.map₂ (fun x y : ℝ => -(x + y)) l₁ l₂) :
    AccPt r (𝓟 (fittingSlopes F D₁ D₂)) := by
  obtain ⟨x, hx, y, hy, h⟩ := hr
  have key₁ : ∀ z : ℝ, (z : OnePoint ℝ) ∈ D₂ → ∀ u ∈ D₁, u ≠ l₁ →
      AccPt (OnePoint.map (fun u => -(u + z)) u) (𝓟 (fittingSlopes F D₁ D₂)) := by
    refine fun z hz u hu h => accPt_neg_add (h₁ u hu h) z fun v hv => ⟨v, hv, z, hz, ?_⟩
    have h' := isCoherent_neg_add F v z
    cases v <;> exact h'
  have key₂ : ∀ z : ℝ, (z : OnePoint ℝ) ∈ D₁ → ∀ u ∈ D₂, u ≠ l₂ →
      AccPt (OnePoint.map (fun u => -(u + z)) u) (𝓟 (fittingSlopes F D₁ D₂)) := by
    refine fun z hz u hu h => accPt_neg_add (h₂ u hu h) z fun v hv => ⟨z, hz, v, hv, ?_⟩
    have h' := isCoherent_neg_add F z v
    cases v with
    | infty => exact h'
    | coe v =>
      rw [OnePoint.map_some, add_comm]
      exact h'
  rcases h with ⟨i, j, hij, hi, hj⟩ | ⟨t, ht, hp, hn⟩
  · have hxy : x = ∞ ∧ y = ∞ ∨ r = ∞ ∧ (x = ∞ ∨ y = ∞) := by
      fin_cases i <;> fin_cases j <;> simp_all
    by_cases hxy' : x = ∞ ∧ y = ∞
    · exact accPt_iff_frequently_nhdsNE.2 (Eventually.of_forall fun u =>
        ⟨x, hx, y, hy, Or.inl ⟨1, 2, by decide, hxy'⟩⟩).frequently
    obtain ⟨rfl, rfl | rfl⟩ := hxy.resolve_left hxy'
    · obtain ⟨y, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hxy' ⟨rfl, h⟩
      exact key₁ y hy ∞ hx (by rintro rfl; exact hne rfl)
    · obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.1 fun h => hxy' ⟨h, rfl⟩
      exact key₂ x hx ∞ hy (by rintro rfl; cases l₁ <;> exact hne rfl)
  obtain rfl : r = t 0 := ht 0
  obtain rfl : x = t 1 := ht 1
  obtain rfl : y = t 2 := ht 2
  rw [Fin.sum_univ_three] at hp hn
  have hsum : ContinuousAt (fun z : ℝ => z + t 1 + t 2) (t 0) := by fun_prop
  rcases lt_trichotomy (t 0 + t 1 + t 2) 0 with hs | hs | hs
  · refine accPt_coe (l := 𝓝[>] t 0) (nhdsWithin_mono _ fun z hz => ne_of_gt hz) ?_
    filter_upwards [self_mem_nhdsWithin, (hsum.eventually_lt_const hs).filter_mono
      nhdsWithin_le_nhds] with z hz hz'
    refine coe_mem_fittingSlopes hx hy (fun h => (hz'.not_gt h).elim) fun _ =>
      (hn hs).mono subset_rfl fun j => ?_
    fin_cases j
    · exact neg_le_neg (le_of_lt hz)
    · exact le_rfl
    · exact le_rfl
  · by_cases h : (t 1 : OnePoint ℝ) = l₁
    · by_cases h' : (t 2 : OnePoint ℝ) = l₂
      · subst h h'
        exact (hne (congrArg ((↑) : ℝ → OnePoint ℝ) (by linarith))).elim
      · convert key₂ _ hx _ hy h' using 1
        exact congrArg ((↑) : ℝ → OnePoint ℝ) (by linarith)
    · convert key₁ _ hy _ hx h using 1
      exact congrArg ((↑) : ℝ → OnePoint ℝ) (by linarith)
  · refine accPt_coe (l := 𝓝[<] t 0) (nhdsWithin_mono _ fun z hz => ne_of_lt hz) ?_
    filter_upwards [self_mem_nhdsWithin, (hsum.eventually_const_lt hs).filter_mono
      nhdsWithin_le_nhds] with z hz hz'
    refine coe_mem_fittingSlopes hx hy (fun _ => (hp hs).mono subset_rfl fun j => ?_)
      fun h => (hz'.not_gt h).elim
    fin_cases j
    · exact le_of_lt hz
    · exact le_rfl
    · exact le_rfl

/-- Accumulation points are carried back by a change of basis. -/
theorem accPt_preimage_smul (g : Matrix.GeneralLinearGroup (Fin 2) ℝ) {x : OnePoint ℝ}
    (h : AccPt (g • x) (𝓟 D)) : AccPt x (𝓟 {y | g • y ∈ D}) := by
  have h' := h.map (continuous_smul_slope g⁻¹).continuousAt (MulAction.injective g⁻¹)
  rw [inv_smul_smul, map_principal] at h'
  refine h'.mono (principal_mono.2 (image_subset_iff.2 fun y hy => ?_))
  rwa [mem_preimage, mem_ofPred_eq, smul_inv_smul]

/-- The slopes of a tree other than its longitude are accumulation points of its slopes. -/
theorem Code.accPt_slopes : ∀ (c : Code) {x : OnePoint ℝ}, x ∈ c.slopes False →
    x ≠ c.longitude → AccPt x (𝓟 (c.slopes False))
  | .solid, _, hx, hx' => (hx' hx).elim
  | .node A s B t, _, hx, hx' => by
    rw [Code.slopes_node] at hx ⊢
    exact accPt_fittingSlopes
      (fun y hy hy' => accPt_preimage_smul _ (s.accPt_slopes hy fun h => hy' (by
        rw [← h, inv_smul_smul])))
      (fun y hy hy' => accPt_preimage_smul _ (t.accPt_slopes hy fun h => hy' (by
        rw [← h, inv_smul_smul]))) hx hx'

end FurtherProofs.GraphManifold
