/-
The boundary circles of a set of faces of a trivalent map.
-/
import Canon.Lemmas.CombinatorialMap.Trivalent
import Canon.Lemmas.LatticeConjectures.Surface.Tree
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod

/-!
# Boundary circles

Let `H` be a set of faces of a trivalent map. A boundary dart has its left side in `H` and its
right side outside. At the head of a boundary dart one of the other two darts continues the
boundary; the third one either lies inside `H` (both sides in `H`) or is a leg, with both sides
outside. So the boundary darts fall into disjoint simple closed edge paths.

When every even chain on the edges at `H` is the boundary of a unique set of faces inside `H`,
as for the hull of a set in a disc, each piece of `H` has only one boundary circle.

## Main definitions

* `LatticeConjectures.Surface.IsBoundaryDart`, `LatticeConjectures.Surface.boundaryPerm`.

## Main results

* `LatticeConjectures.Surface.sameCycle_boundaryPerm`: one boundary circle for each piece.
* `LatticeConjectures.Surface.linked_of_joined`: faces of `H` at vertices joined by edges of `H`
  lie in one piece.
-/

namespace LatticeConjectures.Surface

open CombinatorialMapB

variable {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F} {H : Set F}

/-- A boundary dart of a set of faces: the set is on its left and not on its right. -/
def IsBoundaryDart (M : CombinatorialMapB D V E F) (H : Set F) (d : D) : Prop :=
  M.face d ∈ H ∧ M.face (M.flip d) ∉ H

open Classical in
/-- The dart that continues the boundary at the head of a boundary dart. -/
noncomputable def boundaryNext (M : CombinatorialMapB D V E F) (H : Set F) (d : D) : D :=
  if M.face (M.rot (M.flip d)) ∈ H then M.rot (M.flip d) else M.rot.symm (M.flip d)

/-- Where the third dart at the head of a boundary dart has the set on its left, it continues
the boundary. -/
theorem boundaryNext_of_mem {d : D} (h : M.face (M.rot (M.flip d)) ∈ H) :
    boundaryNext M H d = M.rot (M.flip d) :=
  if_pos h

/-- Otherwise the boundary goes on along the side of the face of the dart. -/
theorem boundaryNext_of_not_mem {d : D} (h : M.face (M.rot (M.flip d)) ∉ H) :
    boundaryNext M H d = M.rot.symm (M.flip d) :=
  if_neg h

/-- The boundary goes on from the head of the dart. -/
theorem vert_boundaryNext (d : D) :
    M.vert (boundaryNext M H d) = M.vert (M.flip d) := by
  by_cases h : M.face (M.rot (M.flip d)) ∈ H
  · rw [boundaryNext_of_mem h, vert_rot_apply]
  · rw [boundaryNext_of_not_mem h, ← vert_rot_apply M (M.rot.symm (M.flip d)),
      Equiv.apply_symm_apply]

variable (hM : M.IsTrivalent)
include hM

/-- The dart after a boundary dart is a boundary dart. -/
theorem isBoundaryDart_boundaryNext {d : D} (hd : IsBoundaryDart M H d) :
    IsBoundaryDart M H (boundaryNext M H d) := by
  by_cases h : M.face (M.rot (M.flip d)) ∈ H
  · rw [boundaryNext_of_mem h]
    refine ⟨h, ?_⟩
    rw [face_flip_eq, Equiv.symm_apply_apply]
    exact hd.2
  · rw [boundaryNext_of_not_mem h]
    refine ⟨?_, ?_⟩
    · rw [← face_flip_eq, M.flip_flip]
      exact hd.1
    · rw [face_flip_eq]
      have hrot : M.rot.symm (M.rot.symm (M.flip d)) = M.rot (M.flip d) := by
        rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq, hM.rot_rot_rot]
      rwa [hrot]

/-- A vertex starts at most one boundary dart. -/
theorem IsBoundaryDart.eq_of_vert_eq {d d' : D} (hd : IsBoundaryDart M H d)
    (hd' : IsBoundaryDart M H d') (h : M.vert d' = M.vert d) : d' = d := by
  rcases hM.eq_or_eq_or_eq_of_vert_eq h with rfl | rfl | rfl
  · rfl
  · refine absurd hd.1 ?_
    have := hd'.2
    rwa [face_flip_eq, Equiv.symm_apply_apply] at this
  · refine absurd hd'.1 ?_
    have := hd.2
    rw [face_flip_eq] at this
    rwa [show M.rot.symm d = M.rot (M.rot d) by
      rw [Equiv.symm_apply_eq, hM.rot_rot_rot]] at this

/-- At most one boundary dart ends at a vertex. -/
theorem IsBoundaryDart.eq_of_vert_flip_eq {d d' : D} (hd : IsBoundaryDart M H d)
    (hd' : IsBoundaryDart M H d') (h : M.vert (M.flip d') = M.vert (M.flip d)) : d' = d := by
  refine M.flip.injective ?_
  have hd₀ : IsBoundaryDart M Hᶜ (M.flip d) :=
    ⟨hd.2, by rw [M.flip_flip]; exact fun h => h hd.1⟩
  have hd₁ : IsBoundaryDart M Hᶜ (M.flip d') :=
    ⟨hd'.2, by rw [M.flip_flip]; exact fun h => h hd'.1⟩
  exact IsBoundaryDart.eq_of_vert_eq hM hd₀ hd₁ h

/-- The permutation of the boundary darts that runs along the boundary circles. -/
noncomputable def boundaryPerm : Equiv.Perm {d // IsBoundaryDart M H d} :=
  Equiv.ofBijective (fun d => ⟨boundaryNext M H d, isBoundaryDart_boundaryNext hM d.2⟩)
    (Finite.injective_iff_bijective.1 fun d d' h => by
      have h' : M.vert (M.flip d) = M.vert (M.flip d') := by
        rw [← vert_boundaryNext (H := H), ← vert_boundaryNext (H := H)]
        exact congrArg (fun x => M.vert x.1) h
      exact Subtype.ext (IsBoundaryDart.eq_of_vert_flip_eq hM d'.2 d.2 h'))

/-- The permutation of the boundary darts is the next dart of the boundary. -/
theorem boundaryPerm_apply (d : {d // IsBoundaryDart M H d}) :
    (boundaryPerm hM d : D) = boundaryNext M H d :=
  rfl

/-- **One circle for each piece.** If every symmetric even chain modulo 2 on the edges at `H` is
the boundary of a set of faces inside `H`, two boundary darts whose left faces are joined in `H`
lie on one boundary circle. -/
theorem sameCycle_boundaryPerm [Fintype D] [DecidableEq V]
    (hcyc : ∀ z : D → ZMod 2, (∀ d, z (M.flip d) = z d) →
      (∀ d, z d ≠ 0 → M.face d ∈ H ∨ M.face (M.flip d) ∈ H) →
      (∀ v, ∑ d ∈ Finset.univ.filter (fun d => M.vert d = v), z d = 0) →
      ∃ m : F → ZMod 2, (∀ p, p ∉ H → m p = 0) ∧
        ∀ d, z d = m (M.face d) + m (M.face (M.flip d)))
    (d d' : {d // IsBoundaryDart M H d}) (h : Linked M H (M.face d) (M.face d')) :
    (boundaryPerm hM).SameCycle d d' := by
  classical
  let O : D → Prop := fun y => ∃ hy : IsBoundaryDart M H y, (boundaryPerm hM).SameCycle d ⟨y, hy⟩
  let a : D → ZMod 2 := fun y => if O y then 1 else 0
  have hout : ∀ v, ∑ y ∈ Finset.univ.filter (fun y => M.vert y = v), a y =
      ∑ y ∈ Finset.univ.filter (fun y => M.vert (M.flip y) = v), a y := by
    intro v
    change ∑ y ∈ _, (if O y then (1 : ZMod 2) else 0) = ∑ y ∈ _, (if O y then (1 : ZMod 2) else 0)
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_filter, Finset.filter_filter]
    refine (Finset.sum_bij (fun y hy => ?_) ?_ ?_ ?_ fun _ _ => rfl).symm
    · exact boundaryNext M H y
    · intro y hy
      obtain ⟨hv, hyb, hyc⟩ := (Finset.mem_filter.1 hy).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [vert_boundaryNext, hv],
        isBoundaryDart_boundaryNext hM hyb, ?_⟩
      exact Equiv.Perm.sameCycle_apply_right.2 hyc
    · intro y hy y' hy' he
      obtain ⟨-, hyb, -⟩ := (Finset.mem_filter.1 hy).2
      obtain ⟨-, hyb', -⟩ := (Finset.mem_filter.1 hy').2
      exact congrArg Subtype.val ((boundaryPerm hM).injective
        (a₁ := ⟨y, hyb⟩) (a₂ := ⟨y', hyb'⟩) (Subtype.ext he))
    · intro w hw
      obtain ⟨hv, hwb, hwc⟩ := (Finset.mem_filter.1 hw).2
      obtain ⟨y, hy⟩ := (boundaryPerm hM).surjective ⟨w, hwb⟩
      have hyw : boundaryNext M H y.1 = w := congrArg Subtype.val hy
      refine ⟨y.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, y.2, ?_⟩, hyw⟩
      · rw [← vert_boundaryNext (H := H), hyw, hv]
      · rw [← Equiv.Perm.sameCycle_apply_right, hy]
        exact hwc
  obtain ⟨m, hm0, hm⟩ := hcyc (fun y => a y + a (M.flip y))
    (fun y => by rw [M.flip_flip, add_comm])
    (fun y hy => by
      by_cases h1 : O y
      · exact Or.inl h1.1.1
      · by_cases h2 : O (M.flip y)
        · exact Or.inr h2.1.1
        · exact absurd (by simp [a, h1, h2]) hy)
    (fun v => by
      rw [Finset.sum_add_distrib, hout, ← CharTwo.add_self_eq_zero
        (∑ y ∈ Finset.univ.filter (fun y => M.vert (M.flip y) = v), a y)]
      refine congrArg _ (Finset.sum_nbij' M.flip M.flip ?_ ?_ ?_ ?_ ?_) <;>
        simp [M.flip_flip])
  have hconst : ∀ {f g}, Linked M H f g → m f = m g := by
    intro f g hfg
    induction hfg with
    | refl => rfl
    | tail _ hs ih =>
      obtain ⟨h1, h2, y, rfl, rfl⟩ := hs
      have := (hm y).symm
      have e1 : ¬O y := fun ho => ho.1.2 h2
      have e2 : ¬O (M.flip y) := fun ho => by
        have := ho.1.2
        rw [M.flip_flip] at this
        exact this h1
      simp only [a, e1, e2, if_false, add_zero] at this
      exact ih.trans (CharTwo.add_eq_zero.1 this)
  have hd : a d.1 + a (M.flip d.1) = 1 := by
    have e1 : O d.1 := ⟨d.2, Equiv.Perm.SameCycle.refl _ _⟩
    have e2 : ¬O (M.flip d.1) := fun ho => d.2.2 ho.1.1
    simp [a, e1, e2]
  have hone : m (M.face d.1) = 1 := by
    have := (hm d.1).symm
    rwa [hm0 _ d.2.2, add_zero, hd] at this
  have hd' := (hm d'.1).symm
  rw [hm0 _ d'.2.2, add_zero, ← hconst h, hone] at hd'
  have e2 : ¬O (M.flip d'.1) := fun ho => d'.2.2 ho.1.1
  by_contra hne
  have e1 : ¬O d'.1 := fun ho => hne ho.2
  simp [a, e1, e2] at hd'

/-- Two faces of a set at one vertex of a trivalent map are linked in the set: they share an
edge. -/
theorem linked_of_vert_eq {a b : D} (ha : M.face a ∈ H) (hb : M.face b ∈ H)
    (hv : M.vert b = M.vert a) : Linked M H (M.face a) (M.face b) := by
  rcases hM.eq_or_eq_or_eq_of_vert_eq hv with rfl | rfl | rfl
  · exact Relation.ReflTransGen.refl
  · refine Linked.symm (Relation.ReflTransGen.single ⟨hb, ha, M.rot a, rfl, ?_⟩)
    rw [face_flip_eq, Equiv.symm_apply_apply]
  · refine Relation.ReflTransGen.single ⟨ha, hb, a, rfl, ?_⟩
    rw [face_flip_eq, show M.rot.symm a = M.rot (M.rot a) by
      rw [Equiv.symm_apply_eq, hM.rot_rot_rot]]

/-- **Edge pieces and face pieces agree.** Faces of a set at two vertices that are joined by edges
with a side in the set are linked in the set. -/
theorem linked_of_joined {a b : D} (ha : M.face a ∈ H) (hb : M.face b ∈ H)
    (h : Joined M {d | M.face d ∈ H ∨ M.face (M.flip d) ∈ H} (M.vert a) (M.vert b)) :
    Linked M H (M.face a) (M.face b) := by
  suffices key : ∀ w, Joined M {d | M.face d ∈ H ∨ M.face (M.flip d) ∈ H} (M.vert a) w →
      ∀ b, M.vert b = w → M.face b ∈ H → Linked M H (M.face a) (M.face b) from key _ h b rfl hb
  intro w hw
  induction hw with
  | refl => exact fun b hv hb => linked_of_vert_eq hM ha hb hv
  | @tail u w _ hs ih =>
    obtain ⟨y, hy, hu, hw⟩ := hs
    intro b hv hb
    have hside : ∀ x, M.face (M.flip x) = M.face (M.rot.symm x) ∧
        M.vert (M.rot.symm x) = M.vert x := fun x =>
      ⟨face_flip_eq M x, by rw [← vert_rot_apply M (M.rot.symm x), Equiv.apply_symm_apply]⟩
    rcases hy with hy | hy
    · have h2 := (hside (M.flip y))
      rw [M.flip_flip] at h2
      refine (ih y hu hy).trans ?_
      rw [h2.1] at hy ⊢
      exact linked_of_vert_eq hM hy hb (by rw [hv, h2.2, hw])
    · have h2 := hside y
      refine (ih (M.rot.symm y) (by rw [h2.2, hu]) (h2.1 ▸ hy)).trans ?_
      rw [← h2.1]
      exact linked_of_vert_eq hM hy hb (by rw [hv, hw])

end LatticeConjectures.Surface
