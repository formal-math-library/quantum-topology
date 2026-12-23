import Canon.Lemmas.FurtherNotions.SurfaceStrata.CircleMap
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Setting
import Mathlib.Data.List.Rotate

/-!
# Special points in cyclic order

The special points on a boundary circle are listed in the positive direction from a point.  Another
point of the circle gives the same list up to rotation.

## Main results

* `FurtherNotions.SurfaceStrata.exists_isRim`, `FurtherNotions.SurfaceStrata.IsRim.eq`: there is one list.
* `FurtherNotions.SurfaceStrata.IsRim.isRotated`: lists from different points.
-/

open ComplementaryLemmas.GluingStage Set

noncomputable section

namespace FurtherNotions.SurfaceStrata

/-- The angle from a point that is met first. -/
theorem angleDiff_of_le {ζ x y : Circle} (h : Circle.angleDiff ζ x ≤ Circle.angleDiff ζ y) :
    Circle.angleDiff x y = Circle.angleDiff ζ y - Circle.angleDiff ζ x :=
  eq_sub_of_add_eq' (Circle.angleDiff_add_of_le h)

/-- The angle from a point that is met later. -/
theorem angleDiff_of_lt {ζ x y : Circle} (h : Circle.angleDiff ζ y < Circle.angleDiff ζ x) :
    Circle.angleDiff x y = Circle.angleDiff ζ y - Circle.angleDiff ζ x + 2 * Real.pi := by
  linarith [angleDiff_of_le h.le, Circle.angleDiff_add_angleDiff (ne_of_apply_ne _ h.ne)]

/-- A list in cyclic order may begin at any of its points. -/
theorem pairwise_of_isRotated {ζ x : Circle} {p q : List Circle}
    (h : p.Pairwise fun y z => Circle.angleDiff ζ y < Circle.angleDiff ζ z) (hr : p ~r x :: q) :
    (x :: q).Pairwise fun y z => Circle.angleDiff x y < Circle.angleDiff x z := by
  obtain ⟨l, r, rfl, rfl⟩ : ∃ l r, p = l ++ x :: r ∧ q = r ++ l := by
    obtain ⟨n, hn, hq⟩ := List.isRotated_iff_mod.1 hr
    rw [List.rotate_eq_drop_append_take hn] at hq
    have hp := (List.take_append_drop n p).symm
    cases hd : p.drop n with
    | nil =>
      rw [hd, List.nil_append] at hq
      rw [hd, List.append_nil, hq] at hp
      exact ⟨[], q, hp, (List.append_nil q).symm⟩
    | cons y r =>
      rw [hd, List.cons_append, List.cons.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨_, r, hd ▸ hp, rfl⟩
  rw [List.pairwise_append, List.pairwise_cons] at h
  obtain ⟨hl, ⟨hx, hr⟩, hlr⟩ := h
  have hl' : ∀ y ∈ l, Circle.angleDiff ζ y < Circle.angleDiff ζ x := fun y hy =>
    hlr y hy x (List.mem_cons_self ..)
  have h2 := Circle.angleDiff_lt_two_pi ζ
  have h1 := Circle.angleDiff_nonneg ζ
  rw [List.pairwise_cons, List.pairwise_append]
  refine ⟨fun y hy => ?_, hr.imp_of_mem fun hy hz h => ?_, hl.imp_of_mem fun hy hz h => ?_,
    fun y hy z hz => ?_⟩
  · rw [Circle.angleDiff_self]
    rcases List.mem_append.1 hy with hy | hy
    · rw [angleDiff_of_le (hx y hy).le]
      linarith [hx y hy]
    · rw [angleDiff_of_lt (hl' y hy)]
      linarith [h1 y, h2 x]
  · rw [angleDiff_of_le (hx _ hy).le, angleDiff_of_le (hx _ hz).le]
    linarith
  · rw [angleDiff_of_lt (hl' _ hy), angleDiff_of_lt (hl' _ hz)]
    linarith
  · rw [angleDiff_of_le (hx _ hy).le, angleDiff_of_lt (hl' _ hz)]
    linarith [h1 z, h2 y]

variable {L : Type*} {α β : OpenClosedBoundary L} {S : BorderedNodalSurface α β}
  {i : Fin S.holes} {ζ ζ' : Circle} {s : Special S} {w w' : List (Special S)}

/-- The special points on a boundary circle can be listed. -/
theorem exists_isRim (S : BorderedNodalSurface α β) (i : Fin S.holes) (ζ : Circle) :
    ∃ w, IsRim S i ζ w := by
  classical
  let r (s t : Special S) : Prop :=
    Circle.angleDiff ζ (place S s).2 ≤ Circle.angleDiff ζ (place S t).2
  have : Std.Total r := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans (Special S) r := ⟨fun _ _ _ => le_trans⟩
  let l := (Finset.univ.filter fun s => (place S s).1 = i).toList
  have hp := List.perm_insertionSort r l
  have hm : ∀ s, s ∈ l.insertionSort r ↔ (place S s).1 = i := fun s => by
    rw [hp.mem_iff, Finset.mem_toList, Finset.mem_filter, and_iff_right (Finset.mem_univ s)]
  refine ⟨l.insertionSort r, ?_, hm⟩
  refine ((List.pairwise_insertionSort r l).and
    (hp.nodup_iff.2 (Finset.nodup_toList _))).imp_of_mem fun {s t} hs ht h => h.1.lt_of_ne fun e =>
      h.2 (S.injective_special (Prod.ext (((hm s).1 hs).trans ((hm t).1 ht).symm) ?_))
  rw [← Circle.exp_angleDiff_mul (x := ζ) (y := (place S s).2), e, Circle.exp_angleDiff_mul]

/-- There is one list. -/
theorem IsRim.eq (h : IsRim S i ζ w) (h' : IsRim S i ζ w') : w = w' :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => (lt_asymm h h').elim) h.1 h'.1
    ((List.perm_ext_iff_of_nodup (h.1.imp fun h e => h.ne (by rw [e]))
      (h'.1.imp fun h e => h.ne (by rw [e]))).2 fun s => (h.2 s).trans (h'.2 s).symm)

/-- A rotation of the list is the list from its first point. -/
theorem IsRim.of_isRotated (h : IsRim S i ζ w) (hw : w ~r s :: w') :
    IsRim S i (place S s).2 (s :: w') := by
  have h' := pairwise_of_isRotated (List.pairwise_map.2 h.1) (hw.map fun s => (place S s).2)
  rw [← List.map_cons (f := fun s => (place S s).2), List.pairwise_map] at h'
  exact ⟨h', fun _ => hw.mem_iff.symm.trans (h.2 _)⟩

/-- A list may begin at its first point. -/
theorem IsRim.of_head (h : IsRim S i ζ (s :: w)) : IsRim S i (place S s).2 (s :: w) :=
  h.of_isRotated (.refl _)

/-- Every rotation of the list is one of this kind. -/
theorem IsRim.rotate (h : IsRim S i ζ w) (hw : w ~r w') : ∃ ζ', IsRim S i ζ' w' := by
  cases w' with
  | nil => exact ⟨ζ, List.isRotated_nil_iff.1 hw ▸ h⟩
  | cons s w' => exact ⟨_, h.of_isRotated hw⟩

/-- Lists that begin at different points are the same up to rotation. -/
theorem IsRim.isRotated (h : IsRim S i ζ w) (h' : IsRim S i ζ' w') : w ~r w' := by
  cases w' with
  | nil =>
    rw [List.eq_nil_iff_forall_not_mem.2 fun s hs => List.not_mem_nil ((h'.2 s).2 ((h.2 s).1 hs))]
  | cons s w' =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem ((h.2 s).2 ((h'.2 s).1 (List.mem_cons_self ..)))
    have hr : l ++ s :: r ~r s :: (r ++ l) := List.isRotated_append
    exact (h.of_isRotated hr).eq h'.of_head ▸ hr

end FurtherNotions.SurfaceStrata
