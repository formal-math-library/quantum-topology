/-
The tuples on which the map to the split model of a long neck is defined.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPath

/-!
# The tuples near the split configurations

A tuple of the surface is outer when no point is within `2 r` of the centre, inner when one point
is in the unit disc and the tuple with that point moved to the centre is in the open set `O`.
Read on the model, with a point of the torus near the cross added, an outer tuple has that point
as its only point near the neck, an inner one has two points inside the unit circle, and collapsing
these gives a tuple of `O` and the centre.

## Main results

* `FloerAnalysis.Stab.outerTuples`, `FloerAnalysis.Stab.innerTuples`: the two sets.
* `FloerAnalysis.Stab.exists_others`: an inner tuple is a point of the disc and far others.
* `FloerAnalysis.Stab.IsShrunkCoordinate.map_oldRetract_gluePoint`: the collapse on the model.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PairBlend

/-! ### The cross -/

/-- Lifts of points near the cross are off the lattice by two. -/
theorem centredLift_mem_offLattice_crossNbhd {e : AngleTorus} (he : e ∈ crossNbhd 1) :
    centredLift e ∈ offLattice torusPeriods 2 := by
  obtain ⟨z, hz, rfl⟩ := he
  refine mem_offLattice.2 fun k hk => ?_
  have hp : centredProj (centredLift (AngleTorus.proj z)) = centredProj
    (z - (π + π * Complex.I)) := by
    rw [centredProj_centredLift, centredProj, sub_add_cancel]
  have hlat := add_mem ((centredProj_eq_iff _ _).1 hp) hk
  set w := centredLift (AngleTorus.proj z)
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hlat
  have hpi := Real.pi_gt_three
  have key : ∀ (x : ℝ) (j : ℤ), |x| < 1 → 2 ≤ |x - π - j * (2 * π)| := by
    intro x j hx
    obtain ⟨h1, h2⟩ := abs_lt.1 hx
    rcases le_or_gt 0 j with hj | hj
    · have : (0 : ℝ) ≤ j * (2 * π) := mul_nonneg (by exact_mod_cast hj) (by positivity)
      exact le_trans (by linarith) (neg_le_abs _)
    · have hj1 : (j : ℝ) ≤ -1 := by exact_mod_cast (by omega : j ≤ -1)
      have : (j : ℝ) * (2 * π) ≤ -1 * (2 * π) := mul_le_mul_of_nonneg_right hj1 (by positivity)
      exact le_trans (by linarith) (le_abs_self _)
  have hre := congrArg Complex.re hmn
  have him := congrArg Complex.im hmn
  simp [torusPeriods] at hre him
  rcases hz with hz | hz
  · refine le_trans ?_ (Complex.abs_re_le_norm _)
    rw [show (w - k).re = z.re - π - m * (2 * π) by simp only [Complex.sub_re]; linarith]
    exact key z.re m hz
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [show (w - k).im = z.im - π - n * (2 * π) by simp only [Complex.sub_im]; linarith]
    exact key z.im n hz

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1}

/-- A point near the cross is in the piece of the torus, off the disc at the puncture, and its
image is off the old piece. -/
theorem mem_newMap_source_crossNbhd (hc : (c.coord 0).target = ball 0 4) {e : AngleTorus}
    (he : e ∈ crossNbhd 1) :
    e ∈ (newMap c).source ∧ newMap c e ∉ (oldMap c).target := by
  have hns : e ∉ (torusCoordinates.coord 0).source := fun hs =>
    disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num)) hs he
  have hs : e ∈ (newMap c).source := by
    rw [newMap_source c hc]
    exact notMem_disc torusCoordinates_target (by norm_num) hns
  exact ⟨hs, newMap_notMem_oldMap_target c hs hns⟩

/-! ### The two sets of tuples -/

variable {d m : ℕ}

/-- The tuples with no point within `2 r` of the centre. -/
def outerTuples (c₀ : BoundaryCoordinates X 1) (r : ℝ) : Set (SymmetricProductSpace X d) :=
  {x | ∀ a ∈ points x, a ∉ (c₀.coord 0).symm '' closedBall 0 (2 * r)}

open Classical in
/-- The tuples with one point in the unit disc whose collapse is in `O`. -/
def innerTuples (c₀ : BoundaryCoordinates X 1) (O : Set (SymmetricProductSpace X d)) :
    Set (SymmetricProductSpace X d) :=
  {x | (points x).countP (fun a => a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ < 1) = 1 ∧
    SymmetricProductSpace.map (collapseDisc c₀ 1) x ∈ O}

omit [RiemannSurface X] in
/-- The outer tuples form an open set. -/
theorem isOpen_outerTuples [T2Space X] (ht : (c₀.coord 0).target = ball 0 4) {r : ℝ}
    (hr : 2 * r < 4) : IsOpen (outerTuples (d := d) c₀ r) :=
  isOpen_setOf_forall_mem (isClosed_disc ht hr).isOpen_compl

omit [RiemannSurface X] in
/-- A point off the closed disc in terms of its coordinate. -/
theorem notMem_disc_iff (ht : (c₀.coord 0).target = ball 0 4) {ρ : ℝ} (hρ : ρ < 4) {a : X} :
    a ∉ (c₀.coord 0).symm '' closedBall 0 ρ ↔
      (a ∈ (c₀.coord 0).source → ρ < ‖c₀.coord 0 a‖) := by
  have hsub : closedBall (0 : ℂ) ρ ⊆ (c₀.coord 0).target := ht ▸ closedBall_subset_ball hρ
  constructor
  · intro h ha
    by_contra! hle
    exact h ⟨_, mem_closedBall_zero_iff.2 hle, (c₀.coord 0).left_inv ha⟩
  · rintro h ⟨w, hw, rfl⟩
    have := h ((c₀.coord 0).map_target (hsub hw))
    rw [(c₀.coord 0).right_inv (hsub hw)] at this
    exact this.not_ge (mem_closedBall_zero_iff.1 hw)

omit [RiemannSurface X] in
/-- The centre is the point with coordinate zero and is not on the far side. -/
theorem center_spec : c₀.point 0 ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 (c₀.point 0)‖ = 0 ∧
    c₀.point 0 ∉ farSide c₀ := by
  refine ⟨c₀.point_mem 0, by rw [c₀.coord_point 0, norm_zero], fun h => ?_⟩
  have := norm_coord_of_mem_farSide h (c₀.point_mem 0)
  rw [c₀.coord_point 0, norm_zero] at this
  linarith

omit [RiemannSurface X] in
/-- A point on the far side is not moved. -/
theorem collapseDisc_of_mem_farSide {a : X} (ha : a ∈ farSide c₀) :
    ¬ (a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ < 1) ∧ collapseDisc c₀ 1 a = a := by
  have h : ¬ (a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ < 1) := fun h => by
    linarith [norm_coord_of_mem_farSide ha h.1, h.2]
  exact ⟨h, if_neg h⟩

variable {O : Set (SymmetricProductSpace X d)}
  (hsplit : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m), points x = b ::ₘ points x₃ ∧
    (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧ ∀ a ∈ points x₃, a ∈ farSide c₀)

include hsplit

omit [RiemannSurface X] in
/-- A tuple of `O` through the centre has the others on the far side. -/
theorem far_of_cons_center {x : SymmetricProductSpace X d} (hx : x ∈ O) {R : Multiset X}
    (hp : points x = c₀.point 0 ::ₘ R) : Multiset.card R = m ∧ ∀ a ∈ R, a ∈ farSide c₀ := by
  obtain ⟨b, x₃, hb, -, hfar⟩ := hsplit x hx
  rw [hb, Multiset.cons_eq_cons] at hp
  rcases hp with ⟨-, rfl⟩ | ⟨-, cs, h₁, -⟩
  · exact ⟨card_points _, hfar⟩
  · exact absurd (hfar _ (h₁ ▸ Multiset.mem_cons_self _ _)) center_spec.2.2

open Classical in
omit [RiemannSurface X] in
/-- **An inner tuple** is a point of the unit disc with others on the far side, and their tuple
with the centre is in `O`. -/
theorem exists_others {x : SymmetricProductSpace X d} (hx : x ∈ innerTuples c₀ O) :
    ∃ (b : X) (x₃ : SymmetricProductSpace X m),
      (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧ points x = b ::ₘ points x₃ ∧
      (∀ a ∈ points x₃, a ∈ farSide c₀) ∧
      points (SymmetricProductSpace.map (collapseDisc c₀ 1) x) = c₀.point 0 ::ₘ points x₃ := by
  obtain ⟨h1, hO⟩ := hx
  obtain ⟨b, hb, hbD⟩ := Multiset.countP_pos.1 (h1 ▸ Nat.one_pos)
  obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hb
  rw [hR, Multiset.countP_cons, if_pos hbD, Nat.add_eq_right, Multiset.countP_eq_zero] at h1
  have hcol : points (SymmetricProductSpace.map (collapseDisc c₀ 1) x) = c₀.point 0 ::ₘ R := by
    rw [points_map, hR, Multiset.map_cons, collapseDisc, if_pos hbD]
    refine congrArg _ ((Multiset.map_congr rfl fun a ha => ?_).trans (Multiset.map_id R))
    exact if_neg (h1 a ha)
  obtain ⟨hcard, hfar⟩ := far_of_cons_center hsplit hO hcol
  exact ⟨b, ⟨R, hcard⟩, hbD, hR, hfar, hcol⟩

open Classical in
omit [RiemannSurface X] in
/-- Conversely these data give an inner tuple. -/
theorem mem_innerTuples {x x₀ : SymmetricProductSpace X d} {b : X}
    {x₃ : SymmetricProductSpace X m} (hb : b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1)
    (hp : points x = b ::ₘ points x₃) (hx₀ : x₀ ∈ O)
    (hp₀ : points x₀ = c₀.point 0 ::ₘ points x₃) : x ∈ innerTuples c₀ O := by
  obtain ⟨-, hfar⟩ := far_of_cons_center hsplit hx₀ hp₀
  refine ⟨?_, ?_⟩
  · rw [hp, Multiset.countP_cons, if_pos hb,
      Multiset.countP_eq_zero.2 fun a ha => (collapseDisc_of_mem_farSide (hfar a ha)).1]
  · convert hx₀
    refine SymmetricProductSpace.ext ?_
    rw [points_map, hp, hp₀, Multiset.map_cons, collapseDisc, if_pos hb]
    refine congrArg _ ((Multiset.map_congr rfl fun a ha => ?_).trans (Multiset.map_id _))
    exact (collapseDisc_of_mem_farSide (hfar a ha)).2

omit hsplit

/-! ### On the model -/

variable {l : ℝ} (hc : IsShrunkCoordinate c c₀ l) (hl : 4 * l ≤ 1)

include hc hl

omit hc hl in
/-- A point of the model inside the unit circle is read at the centre. -/
theorem oldRetract_of_mem_innerSide {z : ModelSurface c} (hz : z ∈ innerSide c c₀ 1) :
    oldRetract c c₀ 1 z = c₀.point 0 := if_pos hz

/-- A point of the old piece is read as its collapse. -/
theorem IsShrunkCoordinate.oldRetract_oldMap {a : X} (ha : a ∈ (oldMap c).source) :
    oldRetract c c₀ 1 (oldMap c a) = collapseDisc c₀ 1 a := by
  have h := hc.oldMap_mem_innerSide_iff hl ha
  by_cases hd : a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ < 1
  · rw [oldRetract, if_pos (h.2 hd), collapseDisc, if_pos hd]
  · rw [oldRetract, if_neg fun h' => hd (h.1 h'), collapseDisc, if_neg hd, (oldMap c).left_inv ha]

/-- **The collapse of a tuple with a point of the torus**: the points in the disc and that point
go to the centre. -/
theorem IsShrunkCoordinate.map_oldRetract_gluePoint {x : SymmetricProductSpace X d}
    (hx : ∀ a ∈ points x, a ∈ (oldMap c).source) {e : AngleTorus} (he : e ∈ (newMap c).source) :
    SymmetricProductSpace.map (oldRetract c c₀ 1) (gluePoint (oldMap c) (x, newMap c e)) =
      appendPoint (SymmetricProductSpace.map (collapseDisc c₀ 1) x, c₀.point 0) := by
  refine SymmetricProductSpace.ext ?_
  rw [points_map, points_gluePoint, Multiset.map_cons, Multiset.map_map, points_appendPoint,
    points_map]
  simp only
  rw [oldRetract_of_mem_innerSide (Or.inl ((newMap c).map_source he))]
  exact congrArg _ (Multiset.map_congr rfl fun a ha => hc.oldRetract_oldMap hl (hx a ha))

open Classical in
/-- The number of points inside the unit circle. -/
theorem IsShrunkCoordinate.countP_innerSide_gluePoint {x : SymmetricProductSpace X d}
    (hx : ∀ a ∈ points x, a ∈ (oldMap c).source) {e : AngleTorus} (he : e ∈ (newMap c).source) :
    (points (gluePoint (oldMap c) (x, newMap c e))).countP (· ∈ innerSide c c₀ 1) =
      (points x).countP (fun a => a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ < 1) + 1 := by
  rw [points_gluePoint, Multiset.countP_cons]
  simp only
  have hin : newMap c e ∈ innerSide c c₀ 1 := Or.inl ((newMap c).map_source he)
  rw [if_pos hin, Multiset.countP_map, ← Multiset.countP_eq_card_filter]
  exact congrArg (· + 1) (Multiset.countP_congr rfl fun a ha =>
    propext (hc.oldMap_mem_innerSide_iff hl (hx a ha)))

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
