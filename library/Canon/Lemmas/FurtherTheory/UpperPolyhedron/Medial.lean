/-
The medial map of a combinatorial map.
-/
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.CombinatorialMap.Truncation
import Canon.Lemmas.Graph.PlanarEdgeList

/-!
# The medial map

The medial map of a combinatorial map has a vertex on every edge and an edge across every corner.
So four edges end at every vertex, and each edge lies between a face of the given map and one of its
vertices.  This is the graph on the boundary of an ideal polyhedron with a checkerboard colouring.

## Main definitions

* `FurtherTheory.medialMap`: the medial map.

## Main results

* `FurtherTheory.isGenusZero_medialMap`: it has genus zero if the given map has.
-/

open Equiv Equiv.Perm

namespace FurtherTheory

/-- A map between the points of two permutations that respects them respects their powers. -/
theorem zpow_apply_of_forall_apply {α β : Type*} {f : Perm α} {g : Perm β} {i : α → β}
    (h : ∀ a, g (i a) = i (f a)) (k : ℤ) (a : α) : (g ^ k) (i a) = i ((f ^ k) a) := by
  have h' (a : α) : g⁻¹ (i a) = i (f⁻¹ a) := by
    rw [inv_eq_iff_eq, h]
    exact congrArg i (f.apply_symm_apply a).symm
  induction k generalizing a with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, zpow_add_one, mul_apply, mul_apply, h, ih]
  | pred n ih => rw [zpow_sub_one, zpow_sub_one, mul_apply, mul_apply, h', ih]

/-- An injective map that respects two permutations respects their cycles. -/
theorem sameCycle_iff_of_forall_apply {α β : Type*} {f : Perm α} {g : Perm β} {i : α → β}
    (h : ∀ a, g (i a) = i (f a)) (hi : Function.Injective i) (a b : α) :
    g.SameCycle (i a) (i b) ↔ f.SameCycle a b :=
  exists_congr fun k => by rw [zpow_apply_of_forall_apply h, hi.eq_iff]

variable {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F)

/-- The rotation of the medial map: at the vertex on the edge of `d` the edge across the corner
after `d` is followed by the one across the corner before `d`. -/
def medialRot : Perm (D × Bool) where
  toFun x := bif x.2 then (M.flip (M.rot x.1), false) else (M.rot⁻¹ x.1, true)
  invFun x := bif x.2 then (M.rot x.1, false) else (M.rot⁻¹ (M.flip x.1), true)
  left_inv := by rintro ⟨d, _ | _⟩ <;> simp [M.flip_flip]
  right_inv := by rintro ⟨d, _ | _⟩ <;> simp [M.flip_flip]

/-- The **medial map** of `M`, with a vertex on every edge of `M` and an edge across every corner.
The edge `d` cuts the corner after the dart `d`: its end `(d, false)` lies on the edge of `d` and
its end `(d, true)` on the edge of the next dart.  It has a face of `M` on one side, to the left of
the end `(d, true)`, and a vertex of `M` on the other. -/
def medialMap : CombinatorialMapB (D × Bool) E D (F ⊕ V) where
  rot := medialRot M
  flip := (Equiv.refl D).prodCongr Equiv.boolNot
  vert x := M.edge (bif x.2 then M.rot x.1 else x.1)
  edge x := x.1
  face x := bif x.2 then .inl (M.face x.1) else .inr (M.vert x.1)
  flip_flip x := Prod.ext rfl (Bool.not_not x.2)
  flip_ne x := by simp [Prod.ext_iff]
  vert_surjective v := by
    obtain ⟨d, rfl⟩ := M.edge_surjective v
    exact ⟨(d, false), rfl⟩
  edge_surjective d := ⟨(d, false), rfl⟩
  face_surjective := by
    rintro (f | v)
    · obtain ⟨d, rfl⟩ := M.face_surjective f
      exact ⟨(d, true), rfl⟩
    · obtain ⟨d, rfl⟩ := M.vert_surjective v
      exact ⟨(d, false), rfl⟩
  vert_eq_iff x y := by
    have hend (x : D × Bool) :
        (medialRot M).SameCycle (bif x.2 then M.rot x.1 else x.1, false) x := by
      obtain ⟨d, _ | _⟩ := x
      · exact .rfl
      · exact ⟨1, by simp [medialRot]⟩
    constructor
    · intro h
      obtain h | h := (M.edge_eq_iff _ _).1 h
      · exact (hend x).symm.trans (h ▸ hend y)
      · refine (hend x).symm.trans (SameCycle.trans ⟨2, ?_⟩ (hend y))
        rw [h, zpow_two]
        simp [medialRot]
    · rintro ⟨k, rfl⟩
      have h := zpow_apply_of_forall_apply (f := medialRot M) (g := (1 : Perm E))
        (i := fun x : D × Bool => M.edge (bif x.2 then M.rot x.1 else x.1)) (fun x => ?_) k x
      · rwa [one_zpow] at h
      · obtain ⟨d, _ | _⟩ := x
        · simp [medialRot]
        · exact (M.edge_eq_iff _ _).2 (Or.inr rfl)
  edge_eq_iff x y := by
    obtain ⟨d, _ | _⟩ := x <;> obtain ⟨d', _ | _⟩ := y <;> simp [Prod.ext_iff, eq_comm]
  face_eq_iff x y := by
    set g := (medialRot M)⁻¹ * (Equiv.refl D).prodCongr Equiv.boolNot
    have h₀ (d : D) : g (d, false) = (M.rot d, false) := rfl
    have h₁ (d : D) : g (d, true) = ((M.rot⁻¹ * M.flip) d, true) := rfl
    have hside (x : D × Bool) (k : ℤ) : ((g ^ k) x).2 = x.2 := by
      obtain ⟨d, _ | _⟩ := x
      · exact (congrArg Prod.snd (zpow_apply_of_forall_apply h₀ k d) :)
      · exact (congrArg Prod.snd (zpow_apply_of_forall_apply h₁ k d) :)
    obtain ⟨d, _ | _⟩ := x <;> obtain ⟨d', _ | _⟩ := y
    · exact (Sum.inr_injective.eq_iff.trans (M.vert_eq_iff _ _)).trans
        (sameCycle_iff_of_forall_apply h₀ (Prod.mk_left_injective false) d d').symm
    · exact ⟨fun h => (Sum.inr_ne_inl h).elim, fun ⟨k, hk⟩ =>
        (Bool.false_ne_true ((hside _ k).symm.trans (congrArg Prod.snd hk))).elim⟩
    · exact ⟨fun h => (Sum.inl_ne_inr h).elim, fun ⟨k, hk⟩ =>
        (Bool.false_ne_true ((congrArg Prod.snd hk).symm.trans (hside _ k))).elim⟩
    · exact (Sum.inl_injective.eq_iff.trans (M.face_eq_iff _ _)).trans
        (sameCycle_iff_of_forall_apply h₁ (Prod.mk_left_injective true) d d').symm

/-- **The medial map of a map of genus zero has genus zero.** -/
theorem isGenusZero_medialMap (h : CombinatorialMapB.IsGenusZero M.rot M.flip) :
    CombinatorialMapB.IsGenusZero (medialMap M).rot (medialMap M).flip := by
  let φ : Perm (D × Bool) :=
    { toFun := fun x => bif x.2 then (M.rot x.1, false) else (x.1, true)
      invFun := fun x => bif x.2 then (x.1, false) else (M.rot⁻¹ x.1, true)
      left_inv := by rintro ⟨d, _ | _⟩ <;> simp
      right_inv := by rintro ⟨d, _ | _⟩ <;> simp }
  refine (CombinatorialMapB.isGenusZero_permCongr_iff φ _ _).1 ?_
  convert h.medial using 1 <;> refine Equiv.ext fun x => ?_ <;> obtain ⟨d, _ | _⟩ := x <;>
    simp [φ, medialMap, medialRot, CombinatorialMapB.medRot, CombinatorialMapB.medFlip]

variable {M}

/-- The face of the medial map round the vertex `x` of `M` has a corner at the vertex on an edge of
`M` when the edge starts at `x`. -/
theorem exists_corner_iff {v : E} {x : V} :
    (∃ d, (medialMap M).vert d = v ∧ (medialMap M).face d = .inr x) ↔
      ∃ e, M.edge e = v ∧ M.vert e = x := by
  constructor
  · rintro ⟨⟨e, _ | _⟩, rfl, h⟩
    · exact ⟨e, rfl, Sum.inr_injective h⟩
    · exact (Sum.inl_ne_inr h).elim
  · rintro ⟨e, rfl, rfl⟩
    exact ⟨(e, false), rfl, rfl⟩

/-- The faces round two vertices of `M` both have a corner at the vertex on an edge of `M` only when
the edge joins these vertices. -/
theorem exists_edge_of_corners {v : E} {x y : V} (hne : x ≠ y)
    (hx : ∃ d, (medialMap M).vert d = v ∧ (medialMap M).face d = .inr x)
    (hy : ∃ d, (medialMap M).vert d = v ∧ (medialMap M).face d = .inr y) :
    ∃ e, M.edge e = v ∧ M.vert e = x ∧ M.vert (M.flip e) = y := by
  obtain ⟨e, rfl, rfl⟩ := exists_corner_iff.1 hx
  obtain ⟨e', he, rfl⟩ := exists_corner_iff.1 hy
  obtain rfl | rfl := (M.edge_eq_iff _ _).1 he.symm
  · exact (hne rfl).elim
  · exact ⟨e, rfl, rfl, rfl⟩

end FurtherTheory
