/-
Chain maps between matched split cubes switched at crossings.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.MatchMaps

/-!
# Chain maps of matched split cubes

Each cube is the cone of the steps at the moving crossing, which may run down or up, as may those
at the two other crossings together.  The map of the faces commutes with the latter; what it
misses of the former is a defect, which a homotopy of the thick face takes away: before the defect
where the crossing steps down, after it where it steps up.

* `KhovanovStudies.LasagnaBraid.TwoWayCube.edge_zero_one` and its companions: parts of the
  differential at different crossings anticommute.
* `KhovanovStudies.LasagnaBraid.SplitMatch.firstToLastMap`, `SplitMatch.lastToFirstMap`: the maps.
* `KhovanovStudies.LasagnaBraid.SplitMatch.firstToLastMap_diff`,
  `SplitMatch.lastToFirstMap_diff`: they are chain maps.
-/

open GlFoam GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

/-- A map commuting with the inner differentials, corrected before a defect that vanishes on the
image of a contraction, is a chain map of the cones. -/
theorem cone_before {R M M' : Type} [CommRing R] [AddCommGroup M] [AddCommGroup M']
    [Module R M] [Module R M'] (φ : M →ₗ[R] M')
    (d x h : M →ₗ[R] M) (d' x' : M' →ₗ[R] M') (p : M →ₗ[R] M)
    (hφ : ∀ v, φ (d v) = d' (φ v))
    (hd : ∀ v, d (x v) + x (d v) = 0) (hd' : ∀ v, d' (x' v) + x' (d' v) = 0)
    (hx' : ∀ v, x' (x' v) = 0) (hh : ∀ v, h (x v) = 0) (hφx : ∀ v, x' (φ (x v)) = 0)
    (hp : ∀ v, p v = v + d (h v) + h (d v)) (hdefect : ∀ v, φ (x (p v)) = x' (φ (p v))) (v : M) :
    φ (d v + x v) + (φ (x (h (d v + x v))) - x' (φ (h (d v + x v)))) =
      d' (φ v + (φ (x (h v)) - x' (φ (h v)))) + x' (φ v + (φ (x (h v)) - x' (φ (h v)))) := by
  have e1 : d (x (h v)) = -x (d (h v)) := eq_neg_of_add_eq_zero_left (hd _)
  have e2 : d' (x' (φ (h v))) = -x' (d' (φ (h v))) := eq_neg_of_add_eq_zero_left (hd' _)
  have e3 : φ (x v) - x' (φ v) + (φ (x (d (h v))) - x' (φ (d (h v)))) +
      (φ (x (h (d v))) - x' (φ (h (d v)))) = 0 := by
    have h3 := sub_eq_zero.2 (hdefect v)
    simp only [hp, map_add] at h3
    rw [← h3]
    abel
  simp only [map_add, map_sub, hh, hx', hφx, e1, e2, ← hφ, map_neg, add_zero, sub_zero]
  rw [← sub_eq_zero, ← e3]
  abel

/-- A map commuting with the inner differentials, corrected after a defect that a contraction
kills, is a chain map of the cones. -/
theorem cone_after {R M M' : Type} [CommRing R] [AddCommGroup M] [AddCommGroup M']
    [Module R M] [Module R M'] (φ : M →ₗ[R] M')
    (d x : M →ₗ[R] M) (d' x' h p : M' →ₗ[R] M') (hφ : ∀ v, φ (d v) = d' (φ v))
    (hd : ∀ v, d (x v) + x (d v) = 0) (hd' : ∀ v, d' (x' v) + x' (d' v) = 0)
    (hx : ∀ v, x (x v) = 0) (hh : ∀ v, x' (h v) = 0) (hφx : ∀ v, x' (φ (x v)) = 0)
    (hp : ∀ v, p v = v + d' (h v) + h (d' v)) (hdefect : ∀ v, p (φ (x v)) = p (x' (φ v)))
    (v : M) :
    φ (d v + x v) - h (φ (x (d v + x v)) - x' (φ (d v + x v))) =
      d' (φ v - h (φ (x v) - x' (φ v))) + x' (φ v - h (φ (x v) - x' (φ v))) := by
  have e1 : x (d v) = -d (x v) := eq_neg_of_add_eq_zero_right (hd _)
  have e2 : x' (d' (φ v)) = -d' (x' (φ v)) := eq_neg_of_add_eq_zero_right (hd' _)
  have e3 := sub_eq_zero.2 (hdefect v)
  rw [hp, hp] at e3
  simp only [map_add, map_sub, hh, hφx, hx, e1, map_neg, hφ, e2, add_zero, sub_zero]
  rw [← sub_eq_zero, ← e3]
  abel

namespace TwoWayCube

variable {R : Type} [CommRing R] {S : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)] (K : TwoWayCube R S)

/-- The differential is the sum of its three parts. -/
theorem switchedDiff_apply (w : Fin 3 → Bool) (v : ∀ x, S x) :
    K.switchedDiff w v = K.edge 0 (w 0) v + K.edge 1 (w 1) v + K.edge 2 (w 2) v := by
  simp [switchedDiff, Fin.sum_univ_three]

set_option maxHeartbeats 1000000 in
-- all corners and directions are checked
/-- The parts at the first two crossings anticommute. -/
theorem edge_zero_one (a b : Bool) (v : ∀ x, S x) :
    K.edge 0 a (K.edge 1 b v) + K.edge 1 b (K.edge 0 a v) = 0 := by
  funext y
  cases a <;> cases b <;> cases y <;>
    simp [K.edge_zero_down, K.edge_one_down, K.edge_zero_up, K.edge_one_up, neg_add_eq_zero,
      add_neg_eq_zero] <;>
    first
      | exact K.down_down _ _ _ _ (by decide) _
      | exact K.up_up _ _ _ _ (by decide) _
      | exact K.down_up _ _ _ _ (by decide) _
      | exact (K.down_up _ _ _ _ (by decide) _).symm

set_option maxHeartbeats 1000000 in
-- all corners and directions are checked
/-- The parts at the outer crossings anticommute. -/
theorem edge_zero_two (a b : Bool) (v : ∀ x, S x) :
    K.edge 0 a (K.edge 2 b v) + K.edge 2 b (K.edge 0 a v) = 0 := by
  funext y
  cases a <;> cases b <;> cases y <;>
    simp [K.edge_zero_down, K.edge_two_down, K.edge_zero_up, K.edge_two_up, neg_add_eq_zero,
      add_neg_eq_zero] <;>
    first
      | exact K.down_down _ _ _ _ (by decide) _
      | exact K.up_up _ _ _ _ (by decide) _
      | exact K.down_up _ _ _ _ (by decide) _
      | exact (K.down_up _ _ _ _ (by decide) _).symm

set_option maxHeartbeats 1000000 in
-- all corners and directions are checked
/-- The parts at the last two crossings anticommute. -/
theorem edge_one_two (a b : Bool) (v : ∀ x, S x) :
    K.edge 1 a (K.edge 2 b v) + K.edge 2 b (K.edge 1 a v) = 0 := by
  funext y
  cases a <;> cases b <;> cases y <;>
    simp [K.edge_one_down, K.edge_two_down, K.edge_one_up, K.edge_two_up, neg_add_eq_zero,
      add_neg_eq_zero] <;>
    first
      | exact K.down_down _ _ _ _ (by decide) _
      | exact K.up_up _ _ _ _ (by decide) _
      | exact K.down_up _ _ _ _ (by decide) _
      | exact (K.down_up _ _ _ _ (by decide) _).symm

end TwoWayCube

variable {R : Type} [CommRing R] {S S' : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)] [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]
  {K : SplitCube R S} {L : SplitCube R S'}

namespace SplitCube

variable (K : SplitCube R S)

/-- The first crossing and the others anticommute. -/
theorem firstInner_edge (u s : Bool) (v : ∀ x, S x) :
    K.firstInner u (K.edge 0 s v) + K.edge 0 s (K.firstInner u v) = 0 := by
  simp only [firstInner, LinearMap.add_apply, map_add]
  rw [show ∀ a b c d : ∀ x, S x, a + b + (c + d) = c + a + (d + b) from
    fun _ _ _ _ => by abel, K.edge_zero_one, K.edge_zero_two, add_zero]

/-- The last crossing and the others anticommute. -/
theorem lastInner_edge (u s : Bool) (v : ∀ x, S x) :
    K.lastInner u (K.edge 2 s v) + K.edge 2 s (K.lastInner u v) = 0 := by
  simp only [lastInner, LinearMap.add_apply, map_add]
  rw [show ∀ a b c d : ∀ x, S x, a + b + (c + d) = a + c + (b + d) from
    fun _ _ _ _ => by abel, K.edge_zero_two, K.edge_one_two, add_zero]

/-- The differential, the first crossing apart. -/
theorem switchedDiff_first (s u : Bool) (v : ∀ x, S x) :
    K.switchedDiff ![s, u, u] v = K.firstInner u v + K.edge 0 s v := by
  simp [K.switchedDiff_apply, firstInner]
  abel

/-- The differential, the last crossing apart. -/
theorem switchedDiff_last (s u : Bool) (v : ∀ x, S x) :
    K.switchedDiff ![u, u, s] v = K.lastInner u v + K.edge 2 s v := by
  simp [K.switchedDiff_apply, lastInner]

set_option maxHeartbeats 1000000 in
-- all corners and directions are checked
/-- Twice the same crossing is nothing. -/
theorem edge_edge (i : Fin 3) (s : Bool) (v : ∀ x, S x) : K.edge i s (K.edge i s v) = 0 := by
  funext y
  fin_cases i <;> cases s <;> cases y <;>
    simp [K.edge_zero_down, K.edge_one_down, K.edge_two_down, K.edge_zero_up, K.edge_one_up,
      K.edge_two_up]

end SplitCube

namespace SplitMatch

variable (m : SplitMatch K L)

/-- The map of the faces commutes with the inner differentials. -/
theorem firstToLast_inner (u : Bool) (v : ∀ x, S x) :
    m.firstToLast (K.firstInner u v) = L.lastInner u (m.firstToLast v) := by
  cases u
  · exact m.firstToLast_inner_down v
  · exact m.firstToLast_inner_up v

/-- The map of the faces commutes with the inner differentials. -/
theorem lastToFirst_inner (u : Bool) (v : ∀ x, S x) :
    m.lastToFirst (K.lastInner u v) = L.firstInner u (m.lastToFirst v) := by
  cases u
  · exact m.lastToFirst_inner_down v
  · exact m.lastToFirst_inner_up v

/-- What the map of the faces misses of the steps at the moving crossing, first in the source. -/
def firstToLastDefect (s : Bool) : (∀ x, S x) →ₗ[R] ∀ x, S' x :=
  m.firstToLast ∘ₗ K.edge 0 s - L.edge 2 s ∘ₗ m.firstToLast

/-- What the map of the faces misses of the steps at the moving crossing, last in the source. -/
def lastToFirstDefect (s : Bool) : (∀ x, S x) →ₗ[R] ∀ x, S' x :=
  m.lastToFirst ∘ₗ K.edge 2 s - L.edge 0 s ∘ₗ m.lastToFirst

/-- **The chain map** from the cube with the moving crossing first: `s` says whether that
crossing steps up, `u` whether the others do. -/
def firstToLastMap (u : Bool) : Bool → ((∀ x, S x) →ₗ[R] ∀ x, S' x)
  | false => m.firstToLast + m.firstToLastDefect false ∘ₗ K.firstHomotopy u
  | true => m.firstToLast - L.lastHomotopy u ∘ₗ m.firstToLastDefect true

/-- **The chain map** from the cube with the moving crossing last. -/
def lastToFirstMap (u : Bool) : Bool → ((∀ x, S x) →ₗ[R] ∀ x, S' x)
  | false => m.lastToFirst + m.lastToFirstDefect false ∘ₗ K.lastHomotopy u
  | true => m.lastToFirst - L.firstHomotopy u ∘ₗ m.lastToFirstDefect true

set_option maxHeartbeats 2000000 in
-- all corners of both cubes are checked
/-- The map from the first crossing is a chain map. -/
theorem firstToLastMap_diff (u s : Bool) (v : ∀ x, S x) :
    m.firstToLastMap u s (K.switchedDiff ![s, u, u] v) =
      L.switchedDiff ![u, u, s] (m.firstToLastMap u s v) := by
  rw [K.switchedDiff_first, L.switchedDiff_last]
  cases s
  · refine cone_before m.firstToLast (K.firstInner u) (K.edge 0 false) (K.firstHomotopy u)
      (L.lastInner u) (L.edge 2 false) K.firstProj (m.firstToLast_inner u)
      (K.firstInner_edge u false) (L.lastInner_edge u false) (L.edge_edge 2 false)
      (fun w => ?_) (fun w => ?_) (K.proj_first u) m.firstToLast_defect_down v
    · funext y
      cases u <;> cases y <;>
        simp [SplitCube.firstHomotopy, crossMap_apply, TwoWayCube.sum_corners,
          SplitCube.firstHomotopyEntry, K.edge_zero_down]
    · funext y
      cases y <;>
        simp [firstToLast, crossMap_apply, TwoWayCube.sum_corners, firstToLastEntry,
          K.edge_zero_down, L.edge_two_down]
  · simp only [firstToLastMap, firstToLastDefect, LinearMap.sub_apply, LinearMap.comp_apply]
    refine cone_after m.firstToLast (K.firstInner u) (K.edge 0 true) (L.lastInner u)
      (L.edge 2 true) (L.lastHomotopy u) L.lastProj (m.firstToLast_inner u)
      (K.firstInner_edge u true) (L.lastInner_edge u true) (K.edge_edge 0 true)
      (fun w => ?_) (fun w => ?_) (L.proj_last u) m.firstToLast_defect_up v
    · funext y
      cases u <;> cases y <;>
        simp [SplitCube.lastHomotopy, crossMap_apply, SplitCube.lastHomotopyEntry, L.edge_two_up]
    · funext y
      cases y <;>
        simp [firstToLast, crossMap_apply, TwoWayCube.sum_corners, firstToLastEntry,
          K.edge_zero_up, L.edge_two_up]

set_option maxHeartbeats 2000000 in
-- all corners of both cubes are checked
/-- The map from the last crossing is a chain map. -/
theorem lastToFirstMap_diff (u s : Bool) (v : ∀ x, S x) :
    m.lastToFirstMap u s (K.switchedDiff ![u, u, s] v) =
      L.switchedDiff ![s, u, u] (m.lastToFirstMap u s v) := by
  rw [K.switchedDiff_last, L.switchedDiff_first]
  cases s
  · refine cone_before m.lastToFirst (K.lastInner u) (K.edge 2 false) (K.lastHomotopy u)
      (L.firstInner u) (L.edge 0 false) K.lastProj (m.lastToFirst_inner u)
      (K.lastInner_edge u false) (L.firstInner_edge u false) (L.edge_edge 0 false)
      (fun w => ?_) (fun w => ?_) (K.proj_last u) m.lastToFirst_defect_down v
    · funext y
      cases u <;> cases y <;>
        simp [SplitCube.lastHomotopy, crossMap_apply, TwoWayCube.sum_corners,
          SplitCube.lastHomotopyEntry, K.edge_two_down]
    · funext y
      cases y <;>
        simp [lastToFirst, crossMap_apply, TwoWayCube.sum_corners, lastToFirstEntry,
          K.edge_two_down, L.edge_zero_down]
  · simp only [lastToFirstMap, lastToFirstDefect, LinearMap.sub_apply, LinearMap.comp_apply]
    refine cone_after m.lastToFirst (K.lastInner u) (K.edge 2 true) (L.firstInner u)
      (L.edge 0 true) (L.firstHomotopy u) L.firstProj (m.lastToFirst_inner u)
      (K.lastInner_edge u true) (L.firstInner_edge u true) (K.edge_edge 2 true)
      (fun w => ?_) (fun w => ?_) (L.proj_first u) m.lastToFirst_defect_up v
    · funext y
      cases u <;> cases y <;>
        simp [SplitCube.firstHomotopy, crossMap_apply, SplitCube.firstHomotopyEntry,
          L.edge_zero_up]
    · funext y
      cases y <;>
        simp [lastToFirst, crossMap_apply, TwoWayCube.sum_corners, lastToFirstEntry,
          K.edge_two_up, L.edge_zero_up]

end SplitMatch

end KhovanovStudies.LasagnaBraid

end
