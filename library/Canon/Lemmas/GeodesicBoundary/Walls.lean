/-
The region of a hyperbolic structure with totally geodesic boundary as a chamber of planes.
-/
import Canon.Lemmas.GeodesicBoundary.Components
import Canon.Lemmas.GeodesicBoundary.PathDistance
import Canon.Lemmas.Hyperbolic.BallGeometry
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.Reflection.HalfPairs
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.FurtherProofs.UniversalPairing.ReflectionChamber.Family

/-!
# The boundary planes as walls

The region of a hyperbolic structure with totally geodesic boundary is the intersection of the
closed half-spaces that its boundary planes bound.  The planes form a locally finite family, any
two of them disjoint, and the group of the structure permutes them.

## Main definitions and results

* `ComparisonTheorems.GeodesicBoundary.wall`: the oriented plane of a boundary plane.
* `ComparisonTheorems.GeodesicBoundary.walls`: the family of the boundary planes.
* `ComparisonTheorems.GeodesicBoundary.closedChamber_walls`: the region is the chamber of the family.
* `ComparisonTheorems.GeodesicBoundary.isLocallyFinite_walls`,
  `ComparisonTheorems.GeodesicBoundary.value_wall_image`: local finiteness and the action of the group.
-/

open Set Filter Topology Metric
open Hyperbolic Hyperbolic.UpperHalfSpace Checks.GeodesicBoundaryPlanes

noncomputable section

namespace ComparisonTheorems.GeodesicBoundary

/-- An oriented plane is determined by its points and a point on its positive side. -/
theorem wall_ext {u v : Wall} (h : ∀ p, u.value p = 0 → v.value p = 0) {o : UpperHalfSpace}
    (hu : 0 < u.value o) (hv : 0 < v.value o) : u = v := by
  have hlin : ∀ p, v.value p = u.inner v * u.value p := fun p => by
    obtain ⟨q, hq, k, hk, hval⟩ := u.exists_value_eq_zero p
    have := hval v
    rw [h q hq] at this
    linarith [(mul_eq_zero.1 this.symm).resolve_left hk.ne']
  have h1 := Wall.value_refl v u o
  have h2 := hlin (v.refl o)
  rw [Wall.value_refl_self, h1, Wall.inner_comm v u] at h2
  have h3 := hlin o
  have hc : u.inner v = 1 := by
    have hpos : 0 < u.inner v := pos_of_mul_pos_left (h3 ▸ hv) hu.le
    have : v.value o * (u.inner v * u.inner v - 1) = 0 := by linear_combination (h2 - h3) / 2
    nlinarith [(mul_eq_zero.1 this).resolve_left hv.ne']
  exact Wall.ext_of_value fun p => by rw [hlin p, hc, one_mul]

/-- The half-space `0 ≤ Re z` moved by an isometry is the positive side of an oriented plane. -/
theorem exists_wall_side (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) : ∃ u : Wall, ∀ p,
    (u.value p = 0 ↔ g.symm p ∈ verticalPlane) ∧ (0 ≤ u.value p ↔ g.symm p ∈ side) := by
  obtain ⟨u, hu⟩ := Wall.exists_value_apply_eq g ⟨0, 1, 0, by simp⟩
  refine ⟨u, fun p => ?_⟩
  have ht := (g.symm p).t_pos
  have hval : u.value p = 2 * ((g.symm p).z.re / (g.symm p).t) := by
    conv_lhs => rw [← g.apply_symm_apply p, hu]
    simp [Wall.value, Wall.coordW]
  rw [hval]
  constructor
  · rw [mul_eq_zero_iff_left two_ne_zero, div_eq_zero_iff, or_iff_left ht.ne']
    rfl
  · rw [mul_nonneg_iff_of_pos_left two_pos, le_div_iff₀ ht, zero_mul]
    rfl

variable {M : Type*} [TopologicalSpace M] (S : GeodesicBoundaryStructure M)

/-- A plane contained in the frontier, given by an isometry. -/
theorem preimage_symm_mem_planes {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ x, g.symm x ∈ verticalPlane → x ∈ frontier S.domain) :
    g.symm ⁻¹' verticalPlane ∈ planes S :=
  ⟨h, g, congrFun g.preimage_symm _⟩

/-- A boundary plane is the zero set of an oriented plane with the region on its positive side,
which is convex. -/
theorem exists_wall {P : Set UpperHalfSpace} (hP : P ∈ planes S) : ∃ u : Wall,
    (∀ p, u.value p = 0 ↔ p ∈ P) ∧ (∀ p ∈ S.domain, 0 ≤ u.value p) ∧
    ∀ p q x, 0 ≤ u.value p → 0 ≤ u.value q → dist p x + dist x q = dist p q → 0 ≤ u.value x := by
  obtain ⟨g, hg⟩ := hP.2
  have hx : g (mk 0 1 one_pos) ∈ P := hg ▸ mem_image_of_mem g rfl
  obtain ⟨k, hkx, hplane, hside, -⟩ := exists_halfSpace_of_mem_frontier S (hP.1 hx)
  obtain ⟨u, hu⟩ := exists_wall_side k
  refine ⟨u, fun p => ?_, fun p hp => (hu p).2.2 (hside p hp), fun p q x hp hq hx => (hu x).2.2
    (mem_side_of_dist_add_eq ((hu p).2.1 hp) ((hu q).2.1 hq) (by simpa [k.symm.dist_eq] using hx))⟩
  rw [(hu p).1, (pairwiseDisjoint_planes S).elim_set hP (preimage_symm_mem_planes S hplane) _ hx
    hkx]
  rfl

/-- The oriented plane of a boundary plane. -/
def wall (P : planes S) : Wall := (exists_wall S P.2).choose

variable {S}

/-- The points of a boundary plane. -/
theorem value_wall_eq_zero_iff {P : planes S} {p : UpperHalfSpace} :
    (wall S P).value p = 0 ↔ p ∈ P.1 := (exists_wall S P.2).choose_spec.1 p

/-- The region is on the positive side of its boundary planes. -/
theorem value_wall_nonneg (P : planes S) {p : UpperHalfSpace} (hp : p ∈ S.domain) :
    0 ≤ (wall S P).value p := (exists_wall S P.2).choose_spec.2.1 p hp

/-- The interior points of the region are not on the boundary planes. -/
theorem value_wall_pos (P : planes S) {p : UpperHalfSpace} (hp : p ∈ interior S.domain) :
    0 < (wall S P).value p :=
  (value_wall_nonneg P (interior_subset hp)).lt_of_ne' fun h =>
    (P.2.1 (value_wall_eq_zero_iff.1 h)).2 hp

/-- Two boundary planes are apart and positively placed. -/
theorem inner_wall_le {P Q : planes S} (h : P ≠ Q) : (wall S P).inner (wall S Q) ≤ -1 := by
  have hdisj : ∀ p, (wall S P).value p = 0 → (wall S Q).value p ≠ 0 := fun p hp hq =>
    h (Subtype.ext ((pairwiseDisjoint_planes S).elim_set P.2 Q.2 p (value_wall_eq_zero_iff.1 hp)
      (value_wall_eq_zero_iff.1 hq)))
  obtain ⟨o, ho⟩ := S.interior_nonempty
  by_contra! hn
  have h1 : 1 ≤ (wall S P).inner (wall S Q) := by
    by_contra! hlt
    obtain ⟨q, hq, hq'⟩ := Wall.exists_value_eq_zero_pair (abs_lt.2 ⟨hn, hlt⟩)
    exact hdisj q hq hq'
  have key : ∀ {P Q : planes S}, 1 ≤ (wall S P).inner (wall S Q) →
      ¬ (wall S P).value o < (wall S Q).value o := fun {P Q} h1 hlt => by
    obtain ⟨q, hq, -⟩ := (wall S Q).exists_value_eq_zero o
    have h2 := UniversalPairing.value_lt_value h1 hlt q
    have h3 := value_wall_nonneg P (S.isClosed.frontier_subset
      (Q.2.1 (value_wall_eq_zero_iff.1 hq)))
    linarith
  obtain ⟨q, hq, -⟩ := (wall S P).exists_value_eq_zero o
  refine hdisj q hq ?_
  rw [← UniversalPairing.eq_of_value_eq h1 (le_antisymm (not_lt.1 (key (by rwa [Wall.inner_comm])))
    (not_lt.1 (key h1))), hq]

variable (S)

/-- The family of the boundary planes. -/
def walls : RightAngledWalls (planes S) where
  wall := wall S
  inner_eq_zero_or_le _ _ h := Or.inr (inner_wall_le h)
  base := S.interior_nonempty.some
  value_base_pos P := value_wall_pos P S.interior_nonempty.some_mem

/-- **The region is the intersection of the half-spaces of its boundary planes.** -/
theorem closedChamber_walls : (walls S).closedChamber = S.domain := by
  refine Subset.antisymm ?_ fun p hp P => value_wall_nonneg P hp
  obtain ⟨o, ho⟩ := S.interior_nonempty
  have := isPathConnected_iff_pathConnectedSpace.1 <| isPathConnected_of_convex
    (D := (walls S).closedChamber) ⟨o, fun P => (value_wall_pos P ho).le⟩
    fun p hp q hq x hx P => (exists_wall S P.2).choose_spec.2.2 p q x (hp P) (hq P) hx
  have hclopen : IsClopen {x : (walls S).closedChamber | x.1 ∈ S.domain} := by
    refine ⟨S.isClosed.preimage continuous_subtype_val, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
    obtain ⟨g, hplane, hside, hnear⟩ := exists_halfSpace S hx
    obtain ⟨u, hu⟩ := exists_wall_side g
    let P : planes S := ⟨_, preimage_symm_mem_planes S hplane⟩
    have hP : wall S P = u := by
      refine wall_ext (fun p hp => (hu p).1.2 (value_wall_eq_zero_iff.1 hp))
        (value_wall_pos P ho) ?_
      refine ((hu o).2.2 (hside o (interior_subset ho))).lt_of_ne' fun h => ?_
      exact (hplane o ((hu o).1.1 h)).2 ho
    filter_upwards [(continuous_subtype_val.tendsto x).eventually hnear] with y hy
    exact hy ((hu y).2.1 (hP ▸ y.2 P))
  have huniv := hclopen.eq_univ ⟨⟨o, fun P => (value_wall_pos P ho).le⟩,
    interior_subset (s := S.domain) ho⟩
  exact fun p hp => huniv.superset (mem_univ (⟨p, hp⟩ : (walls S).closedChamber))

/-- The boundary planes are locally finite. -/
theorem locallyFinite_planes : LocallyFinite fun P : planes S => P.1 := fun x => by
  by_cases hx : x ∈ frontier S.domain
  · obtain ⟨P, hP, -, hnear⟩ := exists_mem_planes_mem_nhdsWithin S hx
    obtain ⟨U, hU, hUP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hnear
    refine ⟨U, hU, (finite_singleton (⟨P, hP⟩ : planes S)).subset ?_⟩
    rintro Q ⟨y, hyQ, hyU⟩
    exact Subtype.ext ((pairwiseDisjoint_planes S).elim_set Q.2 hP y hyQ (hUP ⟨hyU, Q.2.1 hyQ⟩))
  · refine ⟨_, isClosed_frontier.isOpen_compl.mem_nhds hx, finite_empty.subset ?_⟩
    rintro Q ⟨y, hyQ, hyU⟩
    exact hyU (Q.2.1 hyQ)

/-- At every point only finitely many functions of the boundary planes are bounded by a given
number. -/
theorem isLocallyFinite_walls : (walls S).IsLocallyFinite := fun c R => by
  refine ((locallyFinite_planes S).finite_nonempty_inter_compact (isCompact_closedBall c R)).subset
    fun P (hP : |(wall S P).value c| ≤ R) => ?_
  -- the plane meets the segment from `c` to its mirror image
  set u := wall S P
  obtain ⟨γ, hγ, h0, hd⟩ := exists_isometry_geodesic c (u.refl c)
  set d := dist c (u.refl c) with hdd
  obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc
    (u.continuous_value.comp hγ.continuous).continuousOn (a := 0) (b := d)
    (show (0 : ℝ) ∈ uIcc (u.value (γ 0)) (u.value (γ d)) by
      rw [h0, hd, u.value_refl_self, mem_uIcc]
      rcases le_total 0 (u.value c) with h | h
      · exact .inr ⟨by linarith, h⟩
      · exact .inl ⟨h, by linarith⟩)
  have h1 := one_add_sq_div_two_le_cosh (dist_nonneg (x := u.refl c) (y := c))
  rw [Wall.cosh_dist_refl, dist_self, Real.cosh_zero, dist_comm, ← hdd] at h1
  refine ⟨γ s, value_wall_eq_zero_iff.1 hs0, mem_closedBall.2 (le_trans ?_ hP)⟩
  calc dist (γ s) c = |s - 0| := by rw [← h0, hγ.dist_eq, Real.dist_eq]
    _ ≤ d := (abs_sub_left_of_mem_uIcc hs).trans_eq (by rw [sub_zero, abs_of_nonneg dist_nonneg])
    _ ≤ |u.value c| := (le_abs_self _).trans (sq_le_sq.1 (by nlinarith))

/-- The action of the group of a structure on the boundary planes. -/
@[implicit_reducible]
def planesAction : MulAction S.Γ (planes S) where
  smul g P := ⟨g.1 '' P.1, image_mem_planes S g.2 P.2⟩
  one_smul P := Subtype.ext (image_id P.1)
  mul_smul g h P := Subtype.ext (image_image g.1 h.1 P.1).symm

variable {S}

/-- The group carries the function of a boundary plane to that of the image plane. -/
theorem value_wall_image {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg : g ∈ S.Γ) (P : planes S)
    (p : UpperHalfSpace) :
    (wall S ⟨g '' P.1, image_mem_planes S hg P.2⟩).value (g p) = (wall S P).value p := by
  obtain ⟨u, hu⟩ := Wall.exists_value_apply_eq g (wall S P)
  obtain ⟨o, ho⟩ := S.interior_nonempty
  have hgo : g o ∈ interior S.domain := by
    have := g.toHomeomorph.image_interior S.domain
    rw [g.coe_toHomeomorph, S.image_domain g hg] at this
    exact this ▸ mem_image_of_mem g ho
  rw [← hu, wall_ext (fun q hq => ?_) (value_wall_pos _ hgo) (hu o ▸ value_wall_pos P ho)]
  obtain ⟨r, hr, rfl⟩ := value_wall_eq_zero_iff.1 hq
  rwa [hu, value_wall_eq_zero_iff]

variable (S)

/-- The group of the structure permutes the boundary planes. -/
theorem isPermutedBy_walls : (walls S).IsPermutedBy S.Γ := fun _ hg P => ⟨_, value_wall_image hg P⟩

end ComparisonTheorems.GeodesicBoundary
