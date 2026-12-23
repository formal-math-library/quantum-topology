import Canon.Lemmas.FurtherNotions.Band.CycleInversions
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.SquareMap
import Canon.Published3.Heegaard.RegionDistance

/-!
# Distance and badness in the map of a curve system

A system of `α` and `β` circles whose regions are polygons is recorded in two ways: by the quadrants
at its crossings, with the four involutions that cross an axis or run along an edge, and by a cell
decomposition whose darts are the half-edges. Each quadrant has one half-edge on its clockwise side,
so the first record gives one of the second kind, with the same darts. The distance of a region from
the base points, the bad regions and the badness agree.

## Main definitions

* `Published3.Links.SquareMap.toMap`: the cell decomposition made by the circles.

## Main results

* `Published3.Links.SquareMap.dist_eq`: the distance of a region.
* `Published3.Links.SquareMap.isBad_iff`: the bad regions.
* `Published3.Links.SquareMap.badness_face`: the badness of a region.
-/

open Function Equiv

noncomputable section

namespace Published3.Links.SquareMap

variable (M : Canon.Floer.Heegaard.SquareMap)

/-- The next half-edge at the same crossing, counterclockwise. A quadrant stands for the half-edge
on its clockwise side, which is on a `β` circle if its parity is `true`. -/
def rot : Perm M.Dart where
  toFun x := bif M.parity x then M.fA x else M.fB x
  invFun x := bif M.parity x then M.fB x else M.fA x
  left_inv x := by cases h : M.parity x <;> simp [h]
  right_inv x := by cases h : M.parity x <;> simp [h]

/-- The other half of the edge of a half-edge. -/
def flip : Perm M.Dart where
  toFun x := bif M.parity x then M.fB (M.sB x) else M.fA (M.sA x)
  invFun x := bif M.parity x then M.fB (M.sB x) else M.fA (M.sA x)
  left_inv x := by cases h : M.parity x <;> simp [h, M.sA_fA, M.sB_fB]
  right_inv x := by cases h : M.parity x <;> simp [h, M.sA_fA, M.sB_fB]

/-- The walk around a region: from each half-edge to the next one on the boundary. -/
def walk : Perm M.Dart := (rot M)⁻¹ * flip M

/-- An edge has two halves. -/
theorem flip_flip (x : M.Dart) : flip M (flip M x) = x := (flip M).left_inv x

/-- The walk around a region runs along an edge of a circle on the side of the region. -/
theorem walk_apply (x : M.Dart) : walk M x = bif M.parity x then M.sB x else M.sA x := by
  rw [walk, Perm.mul_apply, Perm.inv_eq_iff_eq]
  cases h : M.parity x <;> simp [rot, flip, h]

/-- The cell decomposition that the circles of a system make: the vertices are the crossings, the
edges the arcs between neighbouring crossings and the faces the regions. -/
def toMap : CombinatorialMapB M.Dart (Quotient (Perm.SameCycle.setoid (rot M)))
    (Quotient (Perm.SameCycle.setoid (flip M))) (Quotient (Perm.SameCycle.setoid (walk M))) where
  rot := rot M
  flip := flip M
  vert := Quotient.mk _
  edge := Quotient.mk _
  face := Quotient.mk _
  flip_flip := flip_flip M
  flip_ne x h := by
    cases hx : M.parity x <;> simp only [flip, coe_fn_mk, hx, cond_true, cond_false] at h
    · exact M.sA_ne_fA x (by simpa using congrArg M.fA h)
    · exact M.sB_ne_fB x (by simpa using congrArg M.fB h)
  vert_surjective := Quotient.mk_surjective
  edge_surjective := Quotient.mk_surjective
  face_surjective := Quotient.mk_surjective
  vert_eq_iff _ _ := Quotient.eq
  edge_eq_iff x y := by
    refine Quotient.eq.trans ⟨?_, ?_⟩
    · rintro ⟨n, rfl⟩
      have h2 : flip M ^ (2 : ℤ) = 1 := Perm.ext fun z => by
        rw [zpow_two, Perm.mul_apply, flip_flip, Perm.one_apply]
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · exact .inl (by rw [zpow_mul, h2, one_zpow, Perm.one_apply])
      · exact .inr (by rw [zpow_add_one, zpow_mul, h2, one_zpow, one_mul])
    · rintro (rfl | rfl)
      exacts [Perm.SameCycle.refl _ _, ⟨1, rfl⟩]
  face_eq_iff _ _ := Quotient.eq

/-- The edges on `β` circles. -/
def betaEdges : Set (Quotient (Perm.SameCycle.setoid (flip M))) :=
  (toMap M).edge '' {x | M.parity x = true}

/-- The regions that hold a base point. -/
def markedFaces : Set (Quotient (Perm.SameCycle.setoid (walk M))) :=
  (toMap M).face '' {x | M.marked x}

variable {M}

/-- The half-edges on `β` circles are those of parity `true`. -/
theorem edge_mem_betaEdges {x : M.Dart} : (toMap M).edge x ∈ betaEdges M ↔ M.parity x = true := by
  refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
  rintro ⟨y, hy, h⟩
  rcases ((toMap M).edge_eq_iff y x).1 h with rfl | rfl
  · exact hy
  · have hy : M.parity y = true := hy
    simp [toMap, flip, hy]

/-- The two ends of an edge, on the side of a region, lie in one face. -/
theorem face_eq_of_faceStep {x y : M.Dart} (h : M.FaceStep x y) :
    (toMap M).face x = (toMap M).face y := by
  refine ((toMap M).face_eq_iff x y).2 ?_
  have hx := walk_apply M x
  have hy := walk_apply M y
  cases hp : M.parity x <;> rcases h with rfl | rfl <;> simp only [M.parity_sA, M.parity_sB, hp,
    cond_false, cond_true, Bool.not_false, Bool.not_true, M.sA_sA, M.sB_sB] at hx hy
  exacts [⟨1, hx⟩, Perm.SameCycle.symm ⟨1, hy⟩, Perm.SameCycle.symm ⟨1, hy⟩, ⟨1, hx⟩]

/-- The faces are the regions. -/
theorem face_eq_iff {x y : M.Dart} :
    (toMap M).face x = (toMap M).face y ↔ M.SameFace x y := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨n, rfl⟩ := (((toMap M).face_eq_iff x y).1 h).exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact .refl
    | succ n ih =>
      refine ih.tail ?_
      rw [pow_succ', Perm.mul_apply]
      have h := walk_apply M (((toMap M).rot⁻¹ * (toMap M).flip) ^ n • x)
      cases hp : M.parity (((toMap M).rot⁻¹ * (toMap M).flip) ^ n • x) <;> rw [hp] at h
      exacts [.inl h, .inr h]
  · induction h with
    | refl => rfl
    | tail _ hs ih => exact ih.trans (face_eq_of_faceStep hs)

/-! ### The distance from the base points -/

/-- Regions on the two sides of a `β` edge. -/
theorem face_fB {x : M.Dart} (h : M.parity x = true) :
    (toMap M).face ((toMap M).flip x) = (toMap M).face (M.fB x) := by
  refine (face_eq_of_faceStep (.inr ?_)).symm
  change (flip M) x = _
  simp [flip, h, M.sB_fB]

/-- All darts of a region are reached over as many `β` edges. -/
theorem reach_congr {k : ℕ} {x y : M.Dart} (h : M.Reach k x)
    (hxy : (toMap M).face x = (toMap M).face y) : M.Reach k y := by
  induction face_eq_iff.1 hxy with
  | refl => exact h
  | tail h' hs ih => exact (ih (face_eq_iff.2 h')).face hs

/-- Regions on the two sides of a `β` edge are equal or neighbours. -/
theorem edist_face_fB_le (x : M.Dart) :
    (Heegaard.crossingGraph (toMap M) (betaEdges M)).edist ((toMap M).face x)
      ((toMap M).face (M.fB x)) ≤ 1 := by
  by_cases hne : (toMap M).face x = (toMap M).face (M.fB x)
  · rw [hne, SimpleGraph.edist_self]
    exact zero_le_one
  · refine (SimpleGraph.edist_eq_one_iff_adj.2 ?_).le
    refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, ?_⟩
    cases h : M.parity x
    · have h' : M.parity (M.fB x) = true := by simp [h]
      exact .inr ⟨M.fB x, edge_mem_betaEdges.2 h', rfl, by rw [face_fB h', M.fB_fB]⟩
    · exact .inl ⟨x, edge_mem_betaEdges.2 h, rfl, face_fB h⟩

/-- A way across `k` edges of `β` circles bounds the distance. -/
theorem exists_edist_le {k : ℕ} {x : M.Dart} (h : M.Reach k x) : ∃ w ∈ markedFaces M,
    (Heegaard.crossingGraph (toMap M) (betaEdges M)).edist w ((toMap M).face x) ≤ k := by
  induction h with
  | @marked x h => exact ⟨_, ⟨x, h, rfl⟩, by simp⟩
  | face _ hs ih => rwa [← face_eq_of_faceStep hs]
  | @cross k x _ ih =>
    obtain ⟨w, hw, h⟩ := ih
    exact ⟨w, hw, SimpleGraph.edist_triangle.trans
      (by push_cast; exact add_le_add h (edist_face_fB_le x))⟩

/-- A path of regions from a base point is a way across as many edges of `β` circles. -/
theorem reach_of_walk {w f : Quotient (Perm.SameCycle.setoid (walk M))}
    (p : (Heegaard.crossingGraph (toMap M) (betaEdges M)).Walk w f) (hw : w ∈ markedFaces M)
    {x : M.Dart} (hx : (toMap M).face x = f) : M.Reach p.length x := by
  induction p using SimpleGraph.Walk.concatRec generalizing x with
  | Hnil =>
    obtain ⟨y, hy, rfl⟩ := hw
    exact reach_congr (.marked hy) hx.symm
  | Hconcat p hadj ih =>
    rw [SimpleGraph.Walk.length_concat]
    obtain ⟨-, ⟨d, hd, h1, h2⟩ | ⟨d, hd, h1, h2⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj
    · rw [face_fB (edge_mem_betaEdges.1 hd)] at h2
      exact reach_congr (ih hw h1).cross (h2.trans hx.symm)
    · rw [face_fB (edge_mem_betaEdges.1 hd)] at h2
      have h := (ih hw h2).cross
      rw [M.fB_fB] at h
      exact reach_congr h (h1.trans hx.symm)

/-- The distance of a region is the least number of `β` edges on a way from a base point that
crosses no `α` edge. -/
theorem regionDistance_face (x : M.Dart) :
    Heegaard.regionDistance (toMap M) (betaEdges M) (markedFaces M) ((toMap M).face x) =
      ⨅ k ∈ {k | M.Reach k x}, (k : ℕ∞) := by
  refine le_antisymm (le_iInf₂ fun k hk => ?_) (le_iInf₂ fun w hw => le_iInf fun p => ?_)
  · obtain ⟨w, hw, h⟩ := exists_edist_le hk
    exact iInf₂_le_of_le w hw h
  · exact iInf₂_le p.length (reach_of_walk p hw rfl)

/-- **Distance.** The number of `β` edges between a region and the base points is the distance of
the region, when it can be reached without crossing `α` edges. -/
theorem dist_eq {x : M.Dart} (h : ∃ k, M.Reach k x) :
    (M.dist x : ℕ∞) = Heegaard.regionDistance (toMap M) (betaEdges M) (markedFaces M)
      ((toMap M).face x) := by
  rw [regionDistance_face]
  exact ENat.natCast_sInf h

/-- The distance of a region that cannot be reached is infinite. -/
theorem regionDistance_eq_top_iff {x : M.Dart} :
    Heegaard.regionDistance (toMap M) (betaEdges M) (markedFaces M) ((toMap M).face x) = ⊤ ↔
      ¬ ∃ k, M.Reach k x := by
  simp [regionDistance_face]

/-! ### The number of sides -/

/-- An even number of steps around a region keeps the family of circles, an odd number changes
it. -/
theorem parity_walk_pow (n : ℕ) (x : M.Dart) :
    M.parity ((walk M ^ n) x) = (M.parity x ^^ decide (n % 2 = 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : M.parity (walk M ((walk M ^ n) x)) = !M.parity ((walk M ^ n) x) := by
      rw [walk_apply]
      cases hp : M.parity ((walk M ^ n) x) <;> simp [hp]
    rw [pow_succ', Perm.mul_apply, h, ih]
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [Nat.add_mod, hn]

/-- The walk around a region comes back after `2 n` steps when it has passed `n` edges of `α`
circles. -/
theorem walk_pow_eq_iff (n : ℕ) (x : M.Dart) :
    (walk M ^ (2 * n)) x = x ↔ IsPeriodicPt M.rot n x := by
  let R : Perm M.Dart := ⟨M.rot, fun x => M.sA (M.sB x),
    fun x => by simp [Canon.Floer.Heegaard.SquareMap.rot],
    fun x => by simp [Canon.Floer.Heegaard.SquareMap.rot]⟩
  have hR (y : M.Dart) : walk M (walk M y) = bif M.parity y then R⁻¹ y else R y := by
    rw [walk_apply, walk_apply]
    cases h : M.parity y <;> simp [h] <;> rfl
  have key : (walk M ^ (2 * n)) x = bif M.parity x then (R⁻¹ ^ n) x else (R ^ n) x := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp := parity_walk_pow (2 * n) x
      rw [Nat.mul_mod_right, decide_eq_false zero_ne_one, Bool.xor_false] at hp
      rw [show 2 * (n + 1) = 1 + (1 + 2 * n) by ring, pow_add, pow_add, pow_one, Perm.mul_apply,
        Perm.mul_apply, hR, hp, ih, pow_succ', pow_succ']
      cases M.parity x <;> rfl
  rw [key, IsPeriodicPt, IsFixedPt, show M.rot = R from rfl, Perm.iterate_eq_pow]
  cases M.parity x
  · rfl
  · rw [cond_true, inv_pow, Perm.inv_eq_iff_eq, eq_comm]

/-- The number of sides of a region is twice the number of its `α` edges. -/
theorem sideCount_face (x : M.Dart) :
    Heegaard.sideCount (toMap M) ((toMap M).face x) = 2 * M.half x := by
  classical
  have := Fintype.ofFinite M.Dart
  have h : Heegaard.sideCount (toMap M) ((toMap M).face x) = minimalPeriod (walk M) x := by
    rw [← FurtherNotions.card_sameCycle, Heegaard.sideCount, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun y =>
      eq_comm.trans ((toMap M).face_eq_iff x y))
  rw [h, Canon.Floer.Heegaard.SquareMap.half]
  refine Nat.dvd_right_iff_eq.1 fun m => ?_
  rw [← isPeriodicPt_iff_minimalPeriod_dvd, IsPeriodicPt, IsFixedPt, Perm.iterate_eq_pow]
  rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
  · rw [walk_pow_eq_iff, isPeriodicPt_iff_minimalPeriod_dvd, Nat.mul_dvd_mul_iff_left two_pos]
  · refine iff_of_false (fun h => ?_) fun h => ?_
    · have := parity_walk_pow (2 * n + 1) x
      rw [h] at this
      simp [Nat.add_mod] at this
    · have := (dvd_mul_right 2 _).trans h
      omega

/-- **Bad regions.** A region is bad for the algorithm when it holds no base point and is neither a
bigon nor a square. -/
theorem isBad_iff {x : M.Dart} : M.IsBad x ↔
    (toMap M).face x ∉ markedFaces M ∧ Heegaard.IsBadRegion (toMap M) ((toMap M).face x) := by
  refine and_congr (not_congr ⟨fun h => ⟨x, h, rfl⟩, ?_⟩) ?_
  · rintro ⟨y, hy, h⟩
    exact (face_eq_iff.1 h).marked_iff.1 hy
  · rw [Heegaard.IsBadRegion, sideCount_face]
    have h : 0 < M.half x := minimalPeriod_pos_of_mem_periodicPts
      ((M.sB_injective.comp M.sA_injective).mem_periodicPts x)
    omega

/-- **Badness.** The badness of a region is the same in both records. -/
theorem badness_face (x : M.Dart) :
    Heegaard.badness (toMap M) ((toMap M).face x) = M.badness x := by
  rw [Heegaard.badness, sideCount_face, Nat.mul_div_cancel_left _ two_pos]
  rfl

end Published3.Links.SquareMap
