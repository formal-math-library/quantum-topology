/-
Families of subsets with contracting projections and groups rotating about them.
-/
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Rotation families

A group `G` acts by isometries on a space `X` and permutes a family of subsets `Y i`, each with a
nearest-point projection `π i` that contracts: two points with projections further apart than `C`
are joined through both projections, up to `C`.  Different members have projections of diameter at
most `C` on each other.  To each member a subgroup `N i` is attached that preserves it and moves
every point of it at least `L`, equivariantly in `i`.

The cosets of an almost malnormal family of quasiconvex subgroups of a hyperbolic group, with deep
finite-index normal subgroups, are the example that Dehn filling uses.

## Main results

* `DehnFilling.IsRotationFamily.dist_proj_le_of_behrstock`: of two members, one sees the other
  next to a given point.
* `DehnFilling.IsRotationFamily.dist_proj_le_dist_smul_add`: a point that cannot be moved nearer
  to the base point projects into a Dirichlet cell of each rotation group.
-/

open Pointwise

namespace DehnFilling

variable {G X ι : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X] [MulAction G ι]

/-- Contracting nearest-point projections to a family of subsets with bounded mutual projections,
and rotation subgroups with translation at least `L`. -/
structure IsRotationFamily (Y : ι → Set X) (π : ι → X → X) (N : ι → Subgroup G) (C L : ℝ) :
    Prop where
  one_le : 1 ≤ C
  smul_eq : ∀ (g : G) i, Y (g • i) = g • Y i
  proj_mem : ∀ i x, π i x ∈ Y i
  dist_proj_le : ∀ i x, ∀ y ∈ Y i, dist x (π i x) ≤ dist x y
  contracting : ∀ i x y, dist (π i x) (π i y) ≤ C ∨
    dist x (π i x) + dist (π i x) (π i y) + dist (π i y) y ≤ dist x y + C
  proj_bounded : ∀ i j, i ≠ j → ∀ y ∈ Y j, ∀ z ∈ Y j, dist (π i y) (π i z) ≤ C
  conj_mem : ∀ (g : G) i, ∀ h ∈ N i, g * h * g⁻¹ ∈ N (g • i)
  smul_eq_self : ∀ i, ∀ h ∈ N i, h • i = i
  le_dist_smul : ∀ i, ∀ h ∈ N i, h ≠ 1 → ∀ y ∈ Y i, L ≤ dist y (h • y)

namespace IsRotationFamily

variable {Y : ι → Set X} {π : ι → X → X} {N : ι → Subgroup G} {C L : ℝ}

/-- A point that is nearest up to `e` lies within `C + e` of the projection. -/
theorem dist_proj_le_add (hF : IsRotationFamily Y π N C L) {i : ι} {x y : X} {e : ℝ}
    (hy : y ∈ Y i) (he : dist x y ≤ dist x (π i x) + e) (h0 : 0 ≤ e) :
    dist (π i x) y ≤ C + e := by
  have h1 : dist y (π i y) ≤ 0 := (hF.dist_proj_le i y y hy).trans (dist_self y).le
  have h2 := dist_triangle (π i x) (π i y) y
  have h3 := dist_comm y (π i y)
  rcases hF.contracting i x y with h | h <;> linarith

/-- Points that are no further apart than the first is from a member have close projections. -/
theorem dist_proj_proj_le_of_dist_le (hF : IsRotationFamily Y π N C L) {i : ι} {x z : X} {e : ℝ}
    (he : dist x z ≤ dist x (π i x) + e) (h0 : 0 ≤ e) : dist (π i x) (π i z) ≤ C + e := by
  have h3 := dist_nonneg (x := π i z) (y := z)
  rcases hF.contracting i x z with h | h <;> linarith

/-- Of two members, if the first has `x` far from the second then the second has `x` near the
first. -/
theorem dist_proj_le_of_behrstock (hF : IsRotationFamily Y π N C L) {i j : ι} (hij : i ≠ j)
    {x y z : X} (hy : y ∈ Y i) (hz : z ∈ Y j) (h : 2 * C < dist (π i x) (π i z)) :
    dist (π j x) (π j y) ≤ 3 * C := by
  have hC := hF.one_le
  set w := π j x
  set y₀ := π i x
  have hw : w ∈ Y j := hF.proj_mem j x
  have h1 := hF.proj_bounded i j hij w hw z hz
  have h2 := dist_triangle y₀ (π i w) (π i z)
  have h3 := (hF.contracting i x w).resolve_left (by linarith)
  have h4 := dist_triangle y₀ (π i w) w
  have h5 := hF.dist_proj_le j x _ (hF.proj_mem j y₀)
  have h6 := dist_triangle x y₀ (π j y₀)
  have h7 : dist (π j y₀) w ≤ C + C := hF.dist_proj_le_add hw (by linarith) (by linarith)
  have h8 := hF.proj_bounded j i hij.symm y hy y₀ (hF.proj_mem i x)
  have h9 := dist_triangle (π j y) (π j y₀) w
  rw [dist_comm]
  linarith

/-- If `i` sees `x` and `x'` both far from a point of `j`, then `j` sees them close together. -/
theorem dist_proj_proj_le_of_behrstock (hF : IsRotationFamily Y π N C L) {i j : ι} (hij : i ≠ j)
    {x x' z : X} (hz : z ∈ Y j) (h : 2 * C < dist (π i x) (π i z))
    (h' : 2 * C < dist (π i x') (π i z)) : dist (π j x) (π j x') ≤ 6 * C := by
  have hy : π i x ∈ Y i := hF.proj_mem i x
  have h1 := hF.dist_proj_le_of_behrstock hij hy hz h
  have h2 := hF.dist_proj_le_of_behrstock hij hy hz h'
  have h3 := dist_triangle_right (π j x) (π j x') (π j (π i x))
  linarith

/-- Translates of points of a member lie in the translated member. -/
theorem smul_mem_smul (hF : IsRotationFamily Y π N C L) (g : G) {i : ι} {y : X} (hy : y ∈ Y i) :
    g • y ∈ Y (g • i) := by
  rw [hF.smul_eq]
  exact Set.smul_mem_smul_set hy

/-- A rotation takes each point of its member to a point of the same member. -/
theorem rotation_smul_mem (hF : IsRotationFamily Y π N C L) {i : ι} {h : G} (hh : h ∈ N i)
    {y : X} (hy : y ∈ Y i) : h • y ∈ Y i := by
  simpa [hF.smul_eq_self i h hh] using hF.smul_mem_smul h hy

/-- The rotation groups are conjugated along the family. -/
theorem conj_mem_iff (hF : IsRotationFamily Y π N C L) (g : G) (i : ι) (h : G) :
    g * h * g⁻¹ ∈ N (g • i) ↔ h ∈ N i :=
  ⟨fun hh => by simpa [mul_assoc] using hF.conj_mem g⁻¹ _ _ hh, hF.conj_mem g i h⟩

variable [IsIsometricSMul G X]

/-- Projection commutes with the action up to `C`. -/
theorem dist_proj_smul_le (hF : IsRotationFamily Y π N C L) (g : G) (i : ι) (x : X) :
    dist (π (g • i) (g • x)) (g • π i x) ≤ C := by
  have hm : π (g • i) (g • x) ∈ g • Y i := hF.smul_eq g i ▸ hF.proj_mem (g • i) (g • x)
  obtain ⟨y, hy, hgy⟩ := Set.mem_smul_set.mp hm
  have h1 : dist (g • x) (g • π i x) ≤ dist (g • x) (π (g • i) (g • x)) := by
    rw [← hgy, dist_smul, dist_smul]
    exact hF.dist_proj_le i x y hy
  simpa using hF.dist_proj_le_add (hF.smul_mem_smul g (hF.proj_mem i x)) (e := 0)
    (by simpa using h1) le_rfl

/-- Projection commutes with the rotations of the member up to `C`. -/
theorem dist_proj_rotation_le (hF : IsRotationFamily Y π N C L) {i : ι} {h : G} (hh : h ∈ N i)
    (x : X) : dist (π i (h • x)) (h • π i x) ≤ C := by
  simpa [hF.smul_eq_self i h hh] using hF.dist_proj_smul_le h i x

/-- Translating changes the distance between two projections by at most `2 C`. -/
theorem abs_dist_proj_smul_sub_le (hF : IsRotationFamily Y π N C L) (g : G) (i : ι) (x y : X) :
    |dist (π (g • i) (g • x)) (π (g • i) (g • y)) - dist (π i x) (π i y)| ≤ 2 * C := by
  have h1 := hF.dist_proj_smul_le g i x
  have h2 := hF.dist_proj_smul_le g i y
  have h3 := dist_dist_dist_le (π (g • i) (g • x)) (π (g • i) (g • y)) (g • π i x) (g • π i y)
  rw [dist_smul, Real.dist_eq] at h3
  linarith

/-- A point that no element of `N i` moves nearer to `o` by more than `e` projects to `Y i` no
further from `π i o` than from any rotated copy of `π i o`, up to `C + e`. -/
theorem dist_proj_le_dist_smul_add (hF : IsRotationFamily Y π N C L) {i : ι} {h : G} {o q : X}
    {e : ℝ} (he : 0 ≤ e) (hq : dist o q ≤ dist o (h • q) + e) :
    dist (π i o) (π i q) ≤ dist (π i o) (h • π i q) + C + e := by
  have h1 := dist_nonneg (x := π i o) (y := h • π i q)
  have h2 : dist o (h • q) ≤ dist o (π i o) + dist (π i o) (h • π i q) +
      dist (h • π i q) (h • q) :=
    dist_triangle4 _ _ _ _
  rw [dist_smul] at h2
  rcases hF.contracting i o q with h3 | h3 <;> linarith

end IsRotationFamily

end DehnFilling
