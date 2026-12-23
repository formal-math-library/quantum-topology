/-
Two continua meeting in two points separate the plane.
-/
import Canon.Lemmas.Jordan.Eilenberg
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Two continua meeting in two points separate the plane

If compact connected sets `A` and `B` of the plane meet in exactly two points `p` and `q`, then
their union separates the plane.  Otherwise `(z - p) / (z - q)` would have a continuous logarithm
on a small circle about `p`: it has one on each compact set that misses `A` or misses `B`, and the
two parts of the circle can be thickened by a connected compact set in the complement of `A ∪ B`.

## Main statements

* `Jordan.exists_isCompact_isPreconnected_superset`: a compact subset of a connected open set lies
  in a connected compact subset of it.
* `Jordan.not_isPreconnected_compl_union_pair`: the separation.
-/

open Set Metric ContinuousLog

namespace Jordan

/-- A compact subset of a preconnected open subset of a normed space lies in a preconnected
compact subset of that open set. -/
theorem exists_isCompact_isPreconnected_superset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {U K : Set E} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L, IsCompact L ∧ IsPreconnected L ∧ K ⊆ L ∧ L ⊆ U := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, isCompact_empty, isPreconnected_empty, subset_rfl, empty_subset U⟩
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨t, htK, htfin, hcov⟩ := hK.finite_cover_balls hδ
  have hball : ∀ x ∈ K, closedBall x δ ⊆ U := fun x hx =>
    (closedBall_subset_cthickening hx δ).trans hδU
  have hpath : ∀ x ∈ K, JoinedIn U x₀ x := fun x hx =>
    (hU.isConnected_iff_isPathConnected.1 ⟨⟨x₀, hKU hx₀⟩, hUc⟩).joinedIn _ (hKU hx₀) _ (hKU hx)
  choose γ hγ using hpath
  have : Finite t := htfin.to_subtype
  let S : t → Set E := fun c => range (γ c (htK c.2)) ∪ closedBall (c : E) δ
  refine ⟨{x₀} ∪ ⋃ c, S c, ?_, ?_, fun x hx => ?_, ?_⟩
  · exact isCompact_singleton.union (isCompact_iUnion fun c =>
      (isCompact_range (γ c (htK c.2)).continuous).union (isCompact_closedBall _ _))
  · refine isPreconnected_of_forall x₀ fun y hy => ?_
    rcases hy with hy | hy
    · exact ⟨{x₀}, subset_union_left, rfl, hy, isPreconnected_singleton⟩
    obtain ⟨c, hc⟩ := mem_iUnion.1 hy
    refine ⟨S c, (subset_iUnion S c).trans subset_union_right,
      Or.inl ⟨0, (γ c (htK c.2)).source⟩, hc, ?_⟩
    exact (isPreconnected_range (γ c (htK c.2)).continuous).union (c : E)
      ⟨1, (γ c (htK c.2)).target⟩ (mem_closedBall_self hδ.le) (convex_closedBall _ _).isPreconnected
  · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov hx)
    exact Or.inr (mem_iUnion.2 ⟨⟨c, hc⟩, Or.inr (ball_subset_closedBall hxc)⟩)
  · refine union_subset (singleton_subset_iff.2 (hKU hx₀)) (iUnion_subset fun c =>
      union_subset (range_subset_iff.2 (hγ c (htK c.2))) (hball c (htK c.2)))

/-- **Separation by two continua.** Two compact connected sets of the plane which meet in exactly
two points separate it. -/
theorem not_isPreconnected_compl_union_pair {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (hAc : IsPreconnected A) (hBc : IsPreconnected B) {p q : ℂ} (hpq : p ≠ q)
    (hI : A ∩ B = {p, q}) : ¬ IsPreconnected (A ∪ B)ᶜ := fun hU => by
  have hpI : p ∈ A ∩ B := hI ▸ mem_insert p {q}
  have hqI : q ∈ A ∩ B := hI ▸ mem_insert_of_mem p rfl
  set r := dist p q / 2 with hr
  have hr0 : 0 < r := half_pos (dist_pos.2 hpq)
  have hoff : ∀ z ∈ sphere p r, z ∈ A → z ∉ B := fun z hz hzA hzB => by
    rcases (hI ▸ ⟨hzA, hzB⟩ : z ∈ ({p, q} : Set ℂ)) with rfl | hzq
    · simp [hr0.ne] at hz
    · rw [mem_singleton_iff.1 hzq, mem_sphere, dist_comm, hr] at hz
      linarith [dist_pos.2 hpq]
  -- the part of the circle nearer to `B` misses `A`, the other part misses `B`
  set C₁ := sphere p r ∩ {z | infDist z B ≤ infDist z A}
  set C₂ := sphere p r ∩ {z | infDist z A ≤ infDist z B}
  have hC₁ : IsCompact C₁ := (isCompact_sphere p r).inter_right
    (isClosed_le (continuous_infDist_pt B) (continuous_infDist_pt A))
  have hC₂ : IsCompact C₂ := (isCompact_sphere p r).inter_right
    (isClosed_le (continuous_infDist_pt A) (continuous_infDist_pt B))
  have h₁ : ∀ z ∈ C₁, z ∉ A := fun z ⟨hz, hle⟩ hzA => hoff z hz hzA
    ((hB.isClosed.mem_iff_infDist_zero ⟨p, hpI.2⟩).2
      (le_antisymm (hle.trans (infDist_zero_of_mem hzA).le) infDist_nonneg))
  have h₂ : ∀ z ∈ C₂, z ∉ B := fun z ⟨hz, hle⟩ hzB => hoff z hz
    ((hA.isClosed.mem_iff_infDist_zero ⟨p, hpI.1⟩).2
      (le_antisymm (hle.trans (infDist_zero_of_mem hzB).le) infDist_nonneg)) hzB
  obtain ⟨L, hLc, hLp, hsub, hLU⟩ := exists_isCompact_isPreconnected_superset
    (hA.union hB).isClosed.isOpen_compl hU (hC₁.inter hC₂)
    (fun z hz h => h.elim (h₁ z hz.1) (h₂ z hz.2))
  have hlog : ∀ {M K : Set ℂ}, IsPreconnected M → IsCompact K → (∀ z ∈ K, z ∉ M) → p ∈ M →
      q ∈ M → HasLogOn (fun z => (z - p) / (z - q)) K := fun {M K} hM hK hd hp hq =>
    hasLogOn_div_of_mem_connectedComponentIn hK.isClosed
      (hM.subset_connectedComponentIn hp (fun z hz hzK => hd z hzK hz) hq)
  have hinter : (C₁ ∪ L) ∩ (C₂ ∪ L) = L := by
    rw [← union_comm L, ← union_comm L, ← union_inter_distrib_left, union_eq_left]
    exact hsub
  have hall : HasLogOn (fun z => (z - p) / (z - q)) ((C₁ ∪ L) ∪ (C₂ ∪ L)) :=
    HasLogOn.union (hC₁.union hLc).isClosed (hC₂.union hLc).isClosed (by rw [hinter]; exact hLp)
      (hlog hAc (hC₁.union hLc)
        (fun z hz hzA => hz.elim (fun h => h₁ z h hzA) fun h => hLU h (Or.inl hzA)) hpI.1 hqI.1)
      (hlog hBc (hC₂.union hLc)
        (fun z hz hzB => hz.elim (fun h => h₂ z h hzB) fun h => hLU h (Or.inr hzB)) hpI.2 hqI.2)
  have hq' : ∀ z ∈ closedBall p r, z - q ≠ 0 := fun z hz h => by
    rw [sub_eq_zero.1 h, mem_closedBall, dist_comm, hr] at hz
    linarith [dist_pos.2 hpq]
  have hz : HasLogOn (fun z => (z - p) ^ (1 : ℤ)) (sphere p r) := by
    refine ((hall.mono fun z hz => ?_).mul ((hasLogOn_of_isCompact_convex (isCompact_closedBall p r)
      (convex_closedBall p r) (f := fun z => z - q) (by fun_prop) hq').mono
        sphere_subset_closedBall)).congr fun z hz => ?_
    · rcases le_total (infDist z B) (infDist z A) with h | h
      · exact Or.inl (Or.inl ⟨hz, h⟩)
      · exact Or.inr (Or.inl ⟨hz, h⟩)
    · rw [zpow_one, div_mul_cancel₀ _ (hq' z (sphere_subset_closedBall hz))]
  exact one_ne_zero (eq_zero_of_hasLogOn_zpow_sphere hr0 hz)

end Jordan
