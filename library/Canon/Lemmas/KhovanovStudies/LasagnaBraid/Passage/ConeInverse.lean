/-
The chain maps of matched split cubes are inverse up to homotopy.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ConeMaps

/-!
# Inverse chain maps of matched split cubes

There and back the maps of the faces are the projection on the small part, which the homotopy of
the face makes the identity; as the homotopies vanish on and into the small parts, the same
homotopy serves the corrected maps of the cones.

* `KhovanovStudies.LasagnaBraid.SplitMatch.lastToFirstMap_firstToLastMap`,
  `SplitMatch.firstToLastMap_lastToFirstMap`: there and back is one up to the homotopy.
* `KhovanovStudies.LasagnaBraid.SplitMatch.symm_symm`: the matching read backwards twice.
-/

open GlFoam GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

section Cone

variable {R M M' : Type} [CommRing R] [AddCommGroup M] [AddCommGroup M'] [Module R M] [Module R M']
  (φ : M →ₗ[R] M') (ψ : M' →ₗ[R] M) (d x h p : M →ₗ[R] M) (x' h' : M' →ₗ[R] M')

/-- Corrected before the defects, there and back is one up to the homotopy. -/
theorem cone_before_back (hψφ : ∀ v, ψ (φ v) = p v) (hp : ∀ v, p v = v + d (h v) + h (d v))
    (hd : ∀ v, d (x v) + x (d v) = 0) (hh : ∀ v, h (x v) = 0) (hφh : ∀ v, φ (h v) = 0)
    (hhφ : ∀ v, h' (φ v) = 0) (v : M) :
    ψ (φ v + (φ (x (h v)) - x' (φ (h v)))) +
        (ψ (x' (h' (φ v + (φ (x (h v)) - x' (φ (h v)))))) -
          x (ψ (h' (φ v + (φ (x (h v)) - x' (φ (h v))))))) =
      v + (d (h v) + x (h v)) + h (d v + x v) := by
  have e : d (x (h v)) = -x (d (h v)) := eq_neg_of_add_eq_zero_left (hd _)
  simp only [hφh, map_add, map_zero, hhφ, add_zero, sub_zero, hψφ, hp, hh, e, map_neg,
    neg_zero]
  abel

/-- Corrected after the defects, there and back is one up to the homotopy. -/
theorem cone_after_back (hψφ : ∀ v, ψ (φ v) = p v) (hp : ∀ v, p v = v + d (h v) + h (d v))
    (hd : ∀ v, d (x v) + x (d v) = 0) (hh : ∀ v, x (h v) = 0) (hh' : ∀ v, x' (h' v) = 0)
    (hψh : ∀ v, ψ (h' v) = 0) (hhψ : ∀ v, h (ψ v) = 0) (v : M) :
    ψ (φ v - h' (φ (x v) - x' (φ v))) -
        h (ψ (x' (φ v - h' (φ (x v) - x' (φ v)))) - x (ψ (φ v - h' (φ (x v) - x' (φ v))))) =
      v + (d (h v) + x (h v)) + h (d v + x v) := by
  have e : x (d (h v)) = -d (x (h v)) := eq_neg_of_add_eq_zero_right (hd _)
  simp only [map_add, map_sub, hψh, hh', hhψ, map_zero, sub_zero, zero_sub, add_zero, hψφ, hp,
    hh, e, neg_zero, sub_neg_eq_add]
  abel

end Cone

variable {R : Type} [CommRing R] {S S' : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)] [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)]
  {K : SplitCube R S} {L : SplitCube R S'}

namespace SplitCube

variable (K : SplitCube R S) (u : Bool)

/-- The homotopy of the face at `a` vanishes after the steps down there. -/
theorem firstHomotopy_edge (v : ∀ x, S x) : K.firstHomotopy u (K.edge 0 false v) = 0 := by
  funext y
  cases u <;> cases y <;>
    simp [firstHomotopy, crossMap_apply, TwoWayCube.sum_corners, firstHomotopyEntry,
      K.edge_zero_down]

/-- The steps up at `a` vanish after the homotopy of the face there. -/
theorem edge_firstHomotopy (v : ∀ x, S x) : K.edge 0 true (K.firstHomotopy u v) = 0 := by
  funext y
  cases u <;> cases y <;>
    simp [firstHomotopy, crossMap_apply, firstHomotopyEntry, K.edge_zero_up]

/-- The homotopy of the face at `c` vanishes after the steps down there. -/
theorem lastHomotopy_edge (v : ∀ x, S x) : K.lastHomotopy u (K.edge 2 false v) = 0 := by
  funext y
  cases u <;> cases y <;>
    simp [lastHomotopy, crossMap_apply, TwoWayCube.sum_corners, lastHomotopyEntry,
      K.edge_two_down]

/-- The steps up at `c` vanish after the homotopy of the face there. -/
theorem edge_lastHomotopy (v : ∀ x, S x) : K.edge 2 true (K.lastHomotopy u v) = 0 := by
  funext y
  cases u <;> cases y <;>
    simp [lastHomotopy, crossMap_apply, lastHomotopyEntry, K.edge_two_up]

end SplitCube

namespace SplitMatch

variable (m : SplitMatch K L) (u : Bool)

/-- The matching read backwards twice. -/
theorem symm_symm : m.symm.symm = m := rfl

/-- The map at the top vanishes on the detour. -/
theorem top_up_sec (p : S .a) :
    m.top (K.up (show IsDrop 1 .abc .ac by decide) (K.sec p)) = 0 := by
  rw [m.top_up_mid, K.ret_sec, map_zero, map_zero, map_zero]

/-- The map of the faces vanishes after the homotopy. -/
theorem firstToLast_firstHomotopy (v : ∀ x, S x) :
    m.firstToLast (K.firstHomotopy u v) = 0 := by
  funext y
  cases u <;> cases y <;>
    simp [firstToLast, SplitCube.firstHomotopy, crossMap_apply, TwoWayCube.sum_corners,
      firstToLastEntry, SplitCube.firstHomotopyEntry, K.ret_sec, m.top_up_sec]

/-- The map of the faces vanishes after the homotopy, the moving crossing last. -/
theorem lastToFirst_lastHomotopy (v : ∀ x, S x) :
    m.lastToFirst (K.lastHomotopy u v) = 0 := by
  funext y
  cases u <;> cases y <;>
    simp [lastToFirst, SplitCube.lastHomotopy, crossMap_apply, TwoWayCube.sum_corners,
      lastToFirstEntry, SplitCube.lastHomotopyEntry, K.ret_sec, m.top_up_sec]

/-- The homotopy vanishes after the map of the faces. -/
theorem lastHomotopy_firstToLast (v : ∀ x, S x) :
    L.lastHomotopy u (m.firstToLast v) = 0 := by
  funext y
  cases u <;> cases y <;>
    simp [firstToLast, SplitCube.lastHomotopy, crossMap_apply, TwoWayCube.sum_corners,
      firstToLastEntry, SplitCube.lastHomotopyEntry, L.ret_sec, m.top_down_mid_last]

/-- The homotopy vanishes after the map of the faces, the moving crossing last. -/
theorem firstHomotopy_lastToFirst (v : ∀ x, S x) :
    L.firstHomotopy u (m.lastToFirst v) = 0 := by
  funext y
  cases u <;> cases y <;>
    simp [lastToFirst, SplitCube.firstHomotopy, crossMap_apply, TwoWayCube.sum_corners,
      lastToFirstEntry, SplitCube.firstHomotopyEntry, L.ret_sec, m.top_down_mid_fst]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
-- sums of maps between spaces of all corners are matched
/-- **There and back, the moving crossing first,** is one up to the homotopy of the face. -/
theorem lastToFirstMap_firstToLastMap (s : Bool) (v : ∀ x, S x) :
    m.symm.lastToFirstMap u s (m.firstToLastMap u s v) =
      v + K.switchedDiff ![s, u, u] (K.firstHomotopy u v) +
        K.firstHomotopy u (K.switchedDiff ![s, u, u] v) := by
  rw [K.switchedDiff_first, K.switchedDiff_first]
  cases s <;>
    simp only [firstToLastMap, lastToFirstMap, firstToLastDefect, lastToFirstDefect,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  · exact cone_before_back m.firstToLast m.symm.lastToFirst (K.firstInner u) (K.edge 0 false)
      (K.firstHomotopy u) K.firstProj (L.edge 2 false) (L.lastHomotopy u)
      m.lastToFirst_firstToLast (K.proj_first u) (K.firstInner_edge u false)
      (K.firstHomotopy_edge u) (m.firstToLast_firstHomotopy u) (m.lastHomotopy_firstToLast u)
      v
  · exact cone_after_back m.firstToLast m.symm.lastToFirst (K.firstInner u) (K.edge 0 true)
      (K.firstHomotopy u) K.firstProj (L.edge 2 true) (L.lastHomotopy u)
      m.lastToFirst_firstToLast (K.proj_first u) (K.firstInner_edge u true)
      (K.edge_firstHomotopy u) (L.edge_lastHomotopy u) (m.symm.lastToFirst_lastHomotopy u)
      (m.symm.firstHomotopy_lastToFirst u) v

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1000000 in
-- sums of maps between spaces of all corners are matched
/-- **There and back, the moving crossing last,** is one up to the homotopy of the face. -/
theorem firstToLastMap_lastToFirstMap (s : Bool) (v : ∀ x, S x) :
    m.symm.firstToLastMap u s (m.lastToFirstMap u s v) =
      v + K.switchedDiff ![u, u, s] (K.lastHomotopy u v) +
        K.lastHomotopy u (K.switchedDiff ![u, u, s] v) := by
  rw [K.switchedDiff_last, K.switchedDiff_last]
  cases s <;>
    simp only [firstToLastMap, lastToFirstMap, firstToLastDefect, lastToFirstDefect,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
  · exact cone_before_back m.lastToFirst m.symm.firstToLast (K.lastInner u) (K.edge 2 false)
      (K.lastHomotopy u) K.lastProj (L.edge 0 false) (L.firstHomotopy u)
      m.firstToLast_lastToFirst (K.proj_last u) (K.lastInner_edge u false)
      (K.lastHomotopy_edge u) (m.lastToFirst_lastHomotopy u) (m.firstHomotopy_lastToFirst u)
      v
  · exact cone_after_back m.lastToFirst m.symm.firstToLast (K.lastInner u) (K.edge 2 true)
      (K.lastHomotopy u) K.lastProj (L.edge 0 true) (L.firstHomotopy u)
      m.firstToLast_lastToFirst (K.proj_last u) (K.lastInner_edge u true)
      (K.edge_lastHomotopy u) (L.edge_firstHomotopy u) (m.symm.firstToLast_firstHomotopy u)
      (m.symm.lastHomotopy_firstToLast u) v

end SplitMatch

end KhovanovStudies.LasagnaBraid

end
