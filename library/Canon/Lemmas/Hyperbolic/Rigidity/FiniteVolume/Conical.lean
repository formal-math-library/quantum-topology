/-
The points of the boundary of hyperbolic space that are not cusps of a lattice are conical.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceModelProper
import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryMap
import Canon.Lemmas.Hyperbolic.Rigidity.FiniteVolume.Lattice

/-!
# The points that are not cusps are conical

Points of one of the horoballs of a system of cusps and of another horoball are far apart. Hence a
vertical line whose low end avoids the neighbourhood of the orbit stays in one horoball, and its
foot is the cusp of that horoball.

* `Hyperbolic.HalfSpaceModel.cuspFeet`: the finite boundary points that are translates of cusps.
* `Hyperbolic.HalfSpaceModel.IsCuspSystem.exists_dist_vertical_le`: every other point is conical.
-/

open OnePoint Real Filter Topology

noncomputable section

namespace Hyperbolic.HalfSpaceModel

variable {n k : ℕ} {Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)}
  {a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)} {p0 : HalfSpaceModel n} {R : ℝ}

/-- The finite boundary points that are translates of cusp points. -/
def cuspFeet (Γ : Subgroup (HalfSpaceModel n ≃ᵢ HalfSpaceModel n))
    (a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∃ i, ∃ g ∈ Γ, boundaryMap g (cuspPoint (a i)) = (u : OnePoint _)}

/-- A group with finitely many elements moving a point by a bounded amount has countably many
translates of finitely many cusps. -/
theorem countable_cuspFeet
    (hfin : ∀ (x : HalfSpaceModel n) (R : ℝ), {g | g ∈ Γ ∧ dist (g x) x ≤ R}.Finite)
    (a : Fin k → (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)) : (cuspFeet Γ a).Countable := by
  set x : HalfSpaceModel n := mk' 0 1 one_pos
  have hΓ : (Γ : Set (HalfSpaceModel n ≃ᵢ HalfSpaceModel n)).Countable := by
    refine (Set.countable_iUnion fun N : ℕ => (hfin x N).countable).mono fun g hg => ?_
    exact Set.mem_iUnion.2 ⟨⌈dist (g x) x⌉₊, hg, Nat.le_ceil _⟩
  refine ((Set.countable_iUnion fun i => hΓ.image fun g => boundaryMap g (cuspPoint (a i))).preimage
    OnePoint.coe_injective).mono ?_
  rintro u ⟨i, g, hg, hu⟩
  exact Set.mem_iUnion.2 ⟨i, g, hg, hu⟩

/-- Two points at distance at most one lie in the same horoball if they lie in horoballs. -/
theorem IsCuspSystem.one_le_height_of_dist_le (hc : IsCuspSystem Γ a p0 R) {i j : Fin k}
    {g h : HalfSpaceModel n ≃ᵢ HalfSpaceModel n} (hg : g ∈ Γ) (hh : h ∈ Γ)
    {x y : HalfSpaceModel n} (hxy : dist x y ≤ 1) (hx : 1 ≤ (a i (g x)).height)
    (hy : 1 ≤ (a j (h y)).height) : 1 ≤ (a i (g y)).height := by
  have h1 : Real.exp (-3) ≤ (a i (g x)).height :=
    le_trans (Real.exp_le_one_iff.2 (by norm_num)) hx
  have h2 : Real.exp (-3) ≤ (a j ((h * g⁻¹) (g x))).height := by
    rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
    have h3 := height_mul_exp_neg_dist_le (a j (h y)) (a j (h x))
    rw [(a j).dist_eq, h.dist_eq, dist_comm y x] at h3
    refine le_trans ?_ h3
    calc Real.exp (-3) ≤ 1 * Real.exp (-dist x y) := by
          rw [one_mul]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
  obtain ⟨rfl, hs⟩ := hc.separated i j _ (Γ.mul_mem hh (Γ.inv_mem hg)) (g x) h1 h2
  have h4 := hc.height_eq i _ hs (g y)
  rw [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self] at h4
  rwa [← h4]

/-- Every boundary point that is not a translate of a cusp is conical. -/
theorem IsCuspSystem.exists_dist_vertical_le (hc : IsCuspSystem Γ a p0 R)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∉ cuspFeet Γ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ s, ∃ hs : 0 < s, s < ε ∧ ∃ g ∈ Γ, dist (mk' u s hs) (g p0) ≤ R := by
  by_contra hcon
  push Not at hcon
  set x : ℕ → HalfSpaceModel n := fun m => mk' u (ε / 2 * Real.exp (-(m : ℝ))) (by positivity)
  have hball : ∀ m, ∃ i, ∃ g ∈ Γ, 1 ≤ (a i (g (x m))).height := fun m => by
    refine (hc.cover (x m)).resolve_left ?_
    rintro ⟨g, hg, hd⟩
    refine (hcon (ε / 2 * Real.exp (-(m : ℝ))) (by positivity) ?_ g hg).not_ge hd
    nlinarith [Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg (α := ℝ) m)),
      Real.exp_pos (-(m : ℝ))]
  have hstep : ∀ m, dist (x m) (x (m + 1)) ≤ 1 := fun m => by
    rw [dist_vertical, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_exp,
      Nat.cast_succ, abs_le]
    constructor <;> linarith
  obtain ⟨i, g, hg, h0⟩ := hball 0
  have hall : ∀ m, 1 ≤ (a i (g (x m))).height := fun m => by
    induction m with
    | zero => exact h0
    | succ m ih =>
      obtain ⟨j, h, hh, hj⟩ := hball (m + 1)
      exact hc.one_le_height_of_dist_le hg hh (hstep m) ih hj
  have hx : Tendsto x atTop (boundaryNhds (u : OnePoint _)) := by
    refine tendsto_boundaryNhds_coe.2 ⟨by simp [x], ?_⟩
    simp only [x, height_mk']
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)).const_mul (ε / 2)
  have hlim := (tendsto_boundaryMap (g.trans (a i)) (u : OnePoint _)).comp hx
  rw [boundaryMap_trans] at hlim
  have hne : boundaryMap (a i) (boundaryMap g u) ≠ ∞ := fun h => hu ⟨i, g.symm, Γ.inv_mem hg, by
    rw [← boundaryMap_cuspPoint (a i)] at h
    rw [← (boundaryMap_bijective (a i)).1 h, boundaryMap_symm_apply]⟩
  obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hne
  rw [← hv] at hlim
  have h1 := ge_of_tendsto (tendsto_boundaryNhds_coe.1 hlim).2
    (.of_forall fun m => by simpa using hall m)
  linarith

end Hyperbolic.HalfSpaceModel

end
