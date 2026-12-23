import Canon.Lemmas.Greene.IntersectionGraph.Graph
import Canon.Lemmas.Links3.Proofs.Changemaker.Intervals
import Canon.Published3.Changemaker.IntersectionGraph

/-!
# The intersection graph of a standard basis

Some proofs identify the orthogonal complement of a changemaker with a sum of linear lattices that
is presented on the positions `0, …, N`, some of which are gaps. A numbering of the generators of
the sum turns this into an official identification, with the same intersection graph of the standard
basis.

## Main definition and results

* `Published3.Links.IntersectionGraph.toOfficial`: the official identification.
* `Published3.Links.IntersectionGraph.interval_toOfficial`: the intervals of the standard basis.
* `Published3.Links.IntersectionGraph.intersectionGraph_toOfficial`: the intersection graph.
-/

namespace Published3.Links.IntersectionGraph

open Greene LinearIntervals

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} (M : Greene.LinearModel σ) {m : ℕ} {r : Fin m → ℕ}
  {p : (Σ k, Fin (r k)) → ℕ}

/-- **The identification.** The generators of the sum are numbered by the positions between gaps; by
`LinearIntervals.exists_isNumbering` there is such a numbering. -/
noncomputable def toOfficial (hp : IsNumbering M.data p) : Published3.LinearModel (perp σ) where
  summands := m
  rank := r
  weight k i := M.data.excess (p ⟨k, i⟩) + 2
  two_le_weight _ _ := le_add_of_nonneg_left (Int.natCast_nonneg _)
  toLinearEquiv :=
    M.equiv.trans (LinearLattice.coordEquiv M.data hp.injective hp.mem_range_iff).symm
  inner_eq x y := by
    have h := LinearLattice.form_coordEquiv (a := fun k i => (M.data.excess (p ⟨k, i⟩) : ℤ) + 2)
      hp.injective hp.mem_range_iff (fun _ => rfl) hp.succ_eq_iff
      ((LinearLattice.coordEquiv M.data hp.injective hp.mem_range_iff).symm (M.equiv x))
      ((LinearLattice.coordEquiv M.data hp.injective hp.mem_range_iff).symm (M.equiv y))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, M.form_eq] at h
    exact h.symm

/-- The generators that occur in a multiple of the class of a set. -/
theorem smul_vertexSum_ne_zero_iff {ι : Type*} [DecidableEq ι] {T : Finset ι} {c : ℤ} (hc : c ≠ 0)
    {s : ι} : (c • vertexSum T) s ≠ 0 ↔ s ∈ T := by
  simp [vertexSum, Pi.single_apply, hc]

variable (hp : IsNumbering M.data p) (h : Greene.IsChangemaker σ)

/-- **The intervals of the standard basis** are the same, as sets of generators. -/
theorem interval_toOfficial (j : Idx n) :
    (toOfficial M hp).interval (h.standard j.2) = generators p (M.interval h j) := by
  have h1 : (toOfficial M hp).toLinearEquiv (h.standard j.2) =
      M.sign h j • vertexSum (generators p (M.interval h j)) := by
    change (LinearLattice.coordEquiv M.data hp.injective hp.mem_range_iff).symm
      (M.equiv (h.standard j.2)) = _
    rw [M.equiv_standard, ← coordEquiv_vertexSum hp, map_smul, LinearEquiv.symm_apply_apply]
  have h2 : M.sign h j ≠ 0 := fun h0 => by
    have := M.sign_mul_self h j
    simp [h0] at this
  ext s
  rw [Published3.LinearModel.interval, Finset.mem_filter_univ, h1]
  exact smul_vertexSum_ne_zero_iff h2

/-- **The intersection graph** of the standard basis is the official one. -/
theorem intersectionGraph_toOfficial :
    (toOfficial M hp).intersectionGraph (fun j : Idx n => h.standard j.2) = M.graph h := by
  have h1 (i j : Idx n) : AbuttingIntervals ((toOfficial M hp).interval (h.standard i.2))
      ((toOfficial M hp).interval (h.standard j.2)) ↔ (M.graph h).Adj i j := by
    rw [interval_toOfficial, interval_toOfficial]
    exact (abuts_iff hp _ _).symm
  ext i j
  rw [Published3.LinearModel.intersectionGraph, abuttingGraph, SimpleGraph.fromRel_adj, h1, h1]
  exact ⟨fun h' => h'.2.elim id SimpleGraph.Adj.symm, fun h' => ⟨h'.ne, Or.inl h'⟩⟩

end Published3.Links.IntersectionGraph
