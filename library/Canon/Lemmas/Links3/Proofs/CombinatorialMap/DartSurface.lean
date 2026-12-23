import Canon.Lemmas.Links3.CombinatorialMap.UnionOfTori
import Canon.Lemmas.ThreeDIndex.Homology.LevelLift
import Canon.Published3.CombinatorialMap.CyclicCover

/-!
# Dart surfaces are the combinatorial maps with triangles as faces

A `TuraevViro.DartSurface` with finitely many darts is a triangulated closed oriented surface, given
by the corners of its triangles. It is read here as a `CombinatorialMapB` with the same vertices,
the triangles as faces and the corners as darts, oriented so that `next` turns clockwise around the
triangles: the dart `d` runs along a side from the corner `d` to the corner `next (next d)`. Every
combinatorial map whose faces are triangles arises in this way. Through this dictionary the notions
for normal curves on dart surfaces agree with those for combinatorial maps.

* `isFlat_iff_isUnionOfTori`: a surface is flat when its components are tori.
* `arcCountsEquiv`, `sideWeight_eq_sideLen`: the corner coordinates and the edge weights.
* `curvesEquiv`, `corners_curvesEquiv`: the oriented normal multicurves and their coordinates.
* `exists_cover_equiv`: the cyclic covers.
-/

universe u

open Equiv TuraevViro Published3.CombinatorialMap

namespace Published3.Links.DartMap

section

variable {D Δ V : Type*} (K : DartSurface D Δ V)

/-- The passage across an edge: the sides that start at the corners `d` and `sideFlip K d` are
glued. -/
def sideFlip : Perm D :=
  Function.Involutive.toPerm (fun d => K.next (K.next (K.glue (K.next d)))) fun d => by
    simp only [K.next_three, K.glue_glue]

variable [Finite D]

/-- The combinatorial map of a dart surface. Its faces are the triangles and the dart `d` runs from
the corner `d` of a triangle to the corner `next (next d)`, with the triangle on its left. -/
def toMap : CombinatorialMapB D V (Set.range fun d => s(d, sideFlip K d)) Δ where
  rot := sideFlip K * K.next
  flip := sideFlip K
  vert := K.vert
  edge := Set.rangeFactorization _
  face := K.tri
  flip_flip := Function.Involutive.toPerm_involutive _
  flip_ne d h := K.glue_ne (K.next d) ((K.next_three _).symm.trans (congrArg K.next h))
  vert_surjective := K.vert_surjective
  edge_surjective := Set.rangeFactorization_surjective
  face_surjective := K.tri_surjective
  vert_eq_iff d d' := by
    refine ⟨fun h => ?_, SameCycle.apply_eq_of_sameCycle fun x =>
      (K.vert_glue _).trans (congrArg K.vert (K.next_three x))⟩
    replace h := K.vert_connected d d' h
    induction h with
    | rel x y h => exact ⟨1, h.symm⟩
    | refl x => exact Perm.SameCycle.refl _ x
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  edge_eq_iff d d' := by
    rw [Subtype.ext_iff, Set.rangeFactorization_coe, Set.rangeFactorization_coe]
    exact SameCycle.sym2_eq_iff (Function.Involutive.toPerm_involutive _) d d'
  face_eq_iff d d' := by
    rw [mul_inv_rev, inv_mul_cancel_right, Perm.sameCycle_inv]
    refine ⟨fun h => ?_, SameCycle.apply_eq_of_sameCycle K.tri_next⟩
    rcases K.eq_of_tri_eq d d' h with rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- The next side of a triangle starts at the corner `next (next d)`. -/
theorem dual_rot_toMap (d : D) : (toMap K).dual.rot d = K.next (K.next d) := by
  show ((sideFlip K * K.next)⁻¹ * sideFlip K) d = _
  rw [mul_inv_rev, inv_mul_cancel_right, Perm.inv_eq_iff_eq, K.next_three]

/-- The faces of the combinatorial map of a dart surface are triangles. -/
theorem isTrivalent_dual_toMap : (toMap K).dual.IsTrivalent := fun d => by
  simp only [dual_rot_toMap, K.next_three, true_and]
  exact fun h => K.next_ne d ((congrArg K.next h).symm.trans (K.next_three d))

/-- Every combinatorial map whose faces are triangles is that of a dart surface. -/
theorem exists_toMap_eq {E : Type*} (M : CombinatorialMapB D V E Δ) (hM : M.dual.IsTrivalent) :
    ∃ K : DartSurface D Δ V, (toMap K).rot = M.rot ∧ (toMap K).flip = M.flip ∧
      (toMap K).vert = M.vert ∧ (toMap K).face = M.face := by
  let r : Perm D := M.dual.rot
  have h3 (d : D) : r (r (r d)) = d := (hM d).1
  have hrot (d : D) : M.flip (r (r d)) = M.rot d := Perm.inv_eq_iff_eq.1 (h3 d)
  have hface (d : D) : M.face (r d) = M.face d := M.dual.vert_rot_apply d
  let K : DartSurface D Δ V :=
    { next := ⟨fun d => r (r d), r, h3, h3⟩
      glue := fun d => r (r (M.flip (r d)))
      tri := M.face
      vert := M.vert
      next_three := fun d => by simp only [coe_fn_mk, h3]
      next_ne := hM.rot_rot_ne
      glue_glue := fun d => by rw [h3, M.flip_flip, h3]
      glue_ne := fun d h => M.flip_ne (r d) ((h3 _).symm.trans (congrArg r h))
      tri_next := fun d => (hface _).trans (hface d)
      tri_surjective := M.face_surjective
      eq_of_tri_eq := fun a b h => by
        simp only [coe_fn_mk, h3]
        exact (hM.eq_or_eq_or_eq_of_vert_eq h.symm).imp_right Or.symm
      vert_glue := fun d => by
        simp only [coe_fn_mk, h3]
        rw [← M.vert_rot_apply (r (r d)), ← hrot, h3]
      vert_surjective := M.vert_surjective
      vert_connected := fun a b h => Quot.eqvGen_exact <| SameCycle.apply_eq_of_sameCycle
        (fun x => (Quot.sound (by simp only [coe_fn_mk, h3, hrot])).symm)
        ((M.vert_eq_iff a b).1 h) }
  have hK : sideFlip K = M.flip := Equiv.ext fun d => by
    show r (r (r (r (r (r (M.flip (r (r (r d))))))))) = _
    simp only [h3]
  exact ⟨K, Equiv.ext fun d => (congrFun (congrArg _ hK) _).trans (hrot d), hK, rfl, rfl⟩

/-- The side of the triangle that ends at the corner `next d` is glued to the side of `d`. -/
theorem next_flip_toMap (d : D) : K.next ((toMap K).flip d) = K.glue (K.next d) :=
  K.next_three _

/-- The crossings with a side, counted on the combinatorial map and on the dart surface. -/
theorem sideWeight_toMap (w : D → ℕ) (d : D) :
    sideWeight (toMap K) w d = w (K.next (K.next d)) + w (K.next (K.next (K.next d))) := by
  rw [sideWeight, dual_rot_toMap, K.next_three, add_comm]

variable {K}

/-- The corner coordinates on a dart surface are those on its combinatorial map. -/
def arcCountsEquiv : K.ArcCounts ≃ cornerCoordinates (toMap K) where
  toFun A := ⟨A.len, fun d => by
    rw [sideWeight_toMap, sideWeight_toMap, next_flip_toMap, A.len_glue]⟩
  invFun w := ⟨w.1, fun s => by
    have h := w.2 (K.next (K.next s))
    rwa [sideWeight_toMap, sideWeight_toMap, next_flip_toMap, K.next_three] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The numbers of crossings with a side agree. -/
theorem sideWeight_eq_sideLen (A : K.ArcCounts) (d : D) :
    sideWeight (toMap K) (arcCountsEquiv A).1 d = A.sideLen (K.next d) :=
  sideWeight_toMap K _ d

/-- The crossings with a side are listed from its other end. -/
theorem sideCrossings_toMap (arcs : D → List Bool) (d : D) :
    sideCrossings (toMap K) arcs d = (K.sideList not arcs (K.next d)).reverse := by
  simp [sideCrossings, DartSurface.sideList, dual_rot_toMap, K.next_three]

/-- The curves on a dart surface are the oriented normal multicurves on its combinatorial map. -/
def curvesEquiv : K.Curves ≃ NormalMulticurve (toMap K) where
  toFun A := ⟨A.arcs, fun d => by
    simp [sideCrossings_toMap, next_flip_toMap, A.arcs_glue]⟩
  invFun γ := ⟨γ.arcs, fun s => by
    have h := γ.glue (K.next (K.next s))
    rw [sideCrossings_toMap, sideCrossings_toMap, next_flip_toMap, K.next_three] at h
    simpa using congrArg List.reverse h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The numbers of arcs at the corners agree. -/
theorem corners_curvesEquiv (A : K.Curves) :
    (curvesEquiv A).corners = arcCountsEquiv A.counts :=
  rfl

/-- The signed numbers of arcs at the corners agree. -/
theorem turning_curvesEquiv (A : K.Curves) (d : D) : (curvesEquiv A).turning d = A.turn d := by
  show ((A.arcs d).count true : ℤ) - (A.arcs d).count false = LevelSelect.descent id (A.arcs d)
  induction A.arcs d with
  | nil => rfl
  | cons b l ih =>
    rw [LevelSelect.descent_cons, ← ih]
    cases b <;> simp [LevelSelect.stepValue] <;> ring

/-- **The cyclic covers agree.** The cyclic cover of a dart surface is that of its combinatorial map
with the sheets numbered in the opposite order: a bijection of the darts that preserves the darts of
the surface below respects the passages around a vertex and across an edge, and it carries the
vertex and the triangle with the number `k` to those with the number `-k`. -/
theorem exists_cover_equiv (A : K.Curves) (N : ℕ) [NeZero N] :
    ∃ σ : Perm (D × ZMod N), ∀ x, (σ x).1 = x.1 ∧
      σ ((toMap (A.cover N)).rot x) = ((curvesEquiv A).cyclicCover N).rot (σ x) ∧
      σ ((toMap (A.cover N)).flip x) = ((curvesEquiv A).cyclicCover N).flip (σ x) ∧
      ((curvesEquiv A).cyclicCover N).vert (σ x) =
        (((toMap (A.cover N)).vert x).1, -((toMap (A.cover N)).vert x).2) ∧
      ((curvesEquiv A).cyclicCover N).face (σ x) =
        (((toMap (A.cover N)).face x).1, -((toMap (A.cover N)).face x).2) := by
  refine ⟨Function.Involutive.toPerm (fun x => (x.1, -(x.2 + (A.turn x.1 : ZMod N)))) fun x => by
    simp, fun ⟨d, k⟩ => ⟨rfl, Prod.ext rfl ?_, Prod.ext rfl ?_, rfl, Prod.ext rfl ?_⟩⟩
  · show -(k + (A.height (K.next (K.next d)) : ZMod N) +
      (A.turn (K.next (K.next (K.glue (K.next (K.next d))))) : ZMod N)) = -(k + (A.turn d : ZMod N))
    simp only [DartSurface.Curves.height, K.next_three, Int.cast_sub]
    ring
  · show -(k + (A.height (K.next d) : ZMod N) +
      (A.turn (K.next (K.next (K.glue (K.next d)))) : ZMod N)) = -(k + (A.turn d : ZMod N)) +
        (((curvesEquiv A).turning d - (curvesEquiv A).turning ((toMap K).dual.rot d) : ℤ) : ZMod N)
    simp only [DartSurface.Curves.height, turning_curvesEquiv, dual_rot_toMap, Int.cast_sub]
    ring
  · show -(k + (A.turn d : ZMod N)) + ((curvesEquiv A).turning d : ZMod N) = -k
    simp [turning_curvesEquiv]

end

/-- **Flat surfaces are unions of tori.** All unions of components of a dart surface have half as
many vertices as triangles when the components are tori. -/
theorem isFlat_iff_isUnionOfTori {D Δ V : Type u} [Fintype D] [DecidableEq Δ] [DecidableEq V]
    (K : DartSurface D Δ V) : K.IsFlat ↔ IsUnionOfTori (toMap K) := by
  classical
  let M := toMap K
  rw [isUnionOfTori_iff_of_triangles M (isTrivalent_dual_toMap K)]
  let S (C : Finset M.Component) : Finset D := Finset.univ.filter (M.component · ∈ C)
  have hset {α : Type u} [DecidableEq α] (f : D → α) (c : M.Component) :
      (f '' {d | M.component d = c}).ncard = ((S {c}).image f).card := by
    rw [← Set.ncard_coe_finset]
    simp [S]
  have hsum {α : Type u} [DecidableEq α] (f : D → α)
      (hf : ∀ x y, f x = f y → M.component x = M.component y) (C : Finset M.Component) :
      ((S C).image f).card = ∑ c ∈ C, ((S {c}).image f).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext a
      simp [S]
    · intro c _ c' _ hc
      refine Finset.disjoint_left.2 fun a ha ha' => hc ?_
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton] at ha ha'
      obtain ⟨x, rfl, rfl⟩ := ha
      obtain ⟨y, rfl, h⟩ := ha'
      exact hf x y h.symm
  have hvert (x y : D) (h : K.vert x = K.vert y) : M.component x = M.component y :=
    CombinatorialMapB.component_eq_of_vert_eq h
  have htri (x y : D) (h : K.tri x = K.tri y) : M.component x = M.component y :=
    CombinatorialMapB.component_eq_of_face_eq h
  have hglue (x : D) : K.tri (K.glue (K.next x)) = K.tri (M.flip x) := by
    rw [← next_flip_toMap, K.tri_next]
  constructor
  · intro h c
    have hc (s : D) : K.tri s ∈ (S {c}).image K.tri ↔ M.component s = c := by
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      exact ⟨fun ⟨x, hx, h⟩ => (htri x s h).symm.trans hx, fun h => ⟨s, h, rfl⟩⟩
    have h := h ((S {c}).image K.tri) fun s hs => by
      rw [← K.next_three s, hglue, hc, M.component_flip, ← hc, K.tri_next, K.tri_next]
      exact hs
    show 2 * (K.vert '' {d | M.component d = c}).ncard = (K.tri '' {d | M.component d = c}).ncard
    rw [hset, hset, ← h]
    simp only [hc]
    simp only [S, Finset.mem_singleton]
  · intro h Z hZ
    have hflip (x : D) : K.tri (M.flip x) ∈ Z ↔ K.tri x ∈ Z := by
      rw [← hglue, ← K.tri_next x]
      exact ⟨fun h => K.glue_glue (K.next x) ▸ hZ _ h, hZ _⟩
    have hmem {x y : D} (hxy : M.component x = M.component y) : K.tri x ∈ Z ↔ K.tri y ∈ Z := by
      refine Eq.to_iff (CombinatorialMapB.eq_of_component_eq (fun x => K.tri x ∈ Z)
        (fun x => propext ?_) (fun x => propext (hflip x)) hxy)
      exact (hflip (K.next x)).trans (by rw [K.tri_next])
    have hS : S ((Finset.univ.filter (K.tri · ∈ Z)).image M.component) =
        Finset.univ.filter (K.tri · ∈ Z) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ => (hmem hyx).1 hy, fun hx => ⟨x, hx, rfl⟩⟩
    have hZ' : (Finset.univ.filter (K.tri · ∈ Z)).image K.tri = Z := by
      ext t
      obtain ⟨x, rfl⟩ := K.tri_surjective t
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    conv_rhs => rw [← hZ']
    rw [← hS, hsum _ hvert, hsum _ htri, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← hset, ← hset]
    exact h c

end Published3.Links.DartMap
