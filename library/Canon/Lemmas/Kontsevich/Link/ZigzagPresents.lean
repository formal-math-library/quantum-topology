/-
The link picture with a zigzag presents the link with a zigzag on one component.
-/
import Canon.Lemmas.Kontsevich.Link.Blocks
import Canon.Lemmas.Kontsevich.Link.ZigzagPicture
import Canon.Lemmas.Kontsevich.Invariance.ZigzagOuter
import Canon.Lemmas.Kontsevich.Invariance.ZigzagSlabBound

/-!
# The zigzag of an assembly

A link picture that presents a link is made of pictures of the components of the link, one for
each component (`LinkPicture.IsAssembly`).  This file shows that the link picture with a zigzag
on an edge of the component `i₀` (`LinkPicture.zigzag`) is made of the same pictures, except that
the picture of the component `i₀` is replaced by the picture with a zigzag
(`Kontsevich.Invariance.Picture.zigzag`).  Hence it presents every link whose components are
presented by these pictures.

## Main definitions

* `Kontsevich.LinkInvariance.zigMap`: the numbering of the edges of a curve with a zigzag that
  comes from a numbering of the edges of the curve.

## Main results

* `Kontsevich.LinkInvariance.flatMap_zigOrder_finRange`: the edges of a curve with a zigzag, in
  their order, are the edges over the edges of the curve in their order.
* `LinkPicture.presents_of_forall_exists`: a link picture whose components are, edge by edge,
  pictures that present the components of a link presents the link.
* `LinkPicture.IsAssembly.presents_zigzag`: the link picture with a zigzag presents the link
  whose component `i₀` is presented by the picture of the component with a zigzag and whose other
  components are presented by the pictures of the components.
-/

namespace Kontsevich

namespace LinkInvariance

open Invariance

variable {c c' k : ℕ}

/-! ### The edges of a curve with a zigzag -/

/-- An edge over an edge other than `e₀` is not an edge of the zigzag. -/
theorem not_inZig_zigLift (e₀ : Fin c) (t : Bool) {e : Fin c} (he : e ≠ e₀) :
    ¬InZig e₀ (zigLift e₀ t e) := fun h =>
  he ((zigCollapse_zigLift e₀ t e).symm.trans ((zigCollapse_eq_self_iff e₀ _).2 h))

/-- The number of an edge of the zigzag is the number of the edge `e₀` plus its place. -/
theorem val_eq_add_zigPlace (e₀ : Fin c) {x : Fin (c + 2)} (hx : InZig e₀ x) :
    (x : ℕ) = e₀ + (zigPlace e₀ x : ℕ) :=
  (zigPlace_eq_iff e₀ hx _).1 rfl

/-- The edges at the three places of the zigzag are edges of the zigzag. -/
theorem inZig_zigEdge (e₀ : Fin c) (i : Fin 3) : InZig e₀ (zigEdge e₀ i) :=
  (zigCollapse_eq_self_iff e₀ _).1 (zigCollapse_zigEdge e₀ i)

/-- The place of the edge of the zigzag at a place. -/
theorem zigPlace_zigEdge (e₀ : Fin c) (i : Fin 3) : zigPlace e₀ (zigEdge e₀ i) = i :=
  (zigPlace_eq_iff e₀ (inZig_zigEdge e₀ i) i).2 rfl

/-- The edges of a curve with a zigzag, in their order, are the edges over the edges of the
curve, in the order of the curve. -/
theorem flatMap_zigOrder_finRange (a : Fin c) :
    (List.finRange c).flatMap (zigOrder a) = List.finRange (c + 2) := by
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) ?_ (List.pairwise_lt_finRange _) fun x => ?_
  · rw [List.pairwise_flatMap]
    constructor
    · intro e _
      unfold zigOrder
      split_ifs
      · simp [zigEdge]
      · exact List.pairwise_singleton _ _
    · refine (List.pairwise_lt_finRange c).imp ?_
      intro e e' hlt x hx y hy
      have h1 := mem_zigOrder.1 hx
      have h2 := mem_zigOrder.1 hy
      have h3 : (zigCollapse a x : ℕ) < (zigCollapse a y : ℕ) := by
        rw [h1, h2]
        exact hlt
      rw [val_zigCollapse, val_zigCollapse] at h3
      rw [Fin.lt_def]
      split_ifs at h3 <;> omega
  · exact ⟨fun _ => List.mem_finRange x, fun _ => mem_flatMap_zigOrder.2 (List.mem_finRange _)⟩

/-! ### The numbering of the edges of a curve with a zigzag -/

/-- Let `g` number the edges of a curve by some of the edges of a second curve.  The edge of the
second curve with a zigzag on `g a` that corresponds to an edge of the first curve with a zigzag
on `a`: the three edges of the zigzag correspond to the three edges of the zigzag, and an edge
over an edge `y` other than `a` to the edge over `g y`. -/
def zigMap (g : Fin c → Fin c') (a : Fin c) (x : Fin (c + 2)) : Fin (c' + 2) :=
  if (a : ℕ) ≤ x ∧ (x : ℕ) ≤ a + 2 then zigEdge (g a) (zigPlace a x)
  else zigLift (g a) false (g (zigCollapse a x))

section zigMap

variable (g : Fin c → Fin c') (a : Fin c)

/-- The edges of the zigzag correspond to the edges of the zigzag at the same places. -/
theorem zigMap_of_inZig {x : Fin (c + 2)} (hx : InZig a x) :
    zigMap g a x = zigEdge (g a) (zigPlace a x) :=
  if_pos hx

/-- An edge off the zigzag corresponds to the edge over the image of the edge from which it
comes. -/
theorem zigMap_of_not_inZig {x : Fin (c + 2)} (hx : ¬InZig a x) :
    zigMap g a x = zigLift (g a) false (g (zigCollapse a x)) :=
  if_neg hx

/-- The edge that corresponds to an edge comes from the image of the edge from which the edge
comes. -/
theorem zigCollapse_zigMap (x : Fin (c + 2)) :
    zigCollapse (g a) (zigMap g a x) = g (zigCollapse a x) := by
  by_cases hx : InZig a x
  · rw [zigMap_of_inZig g a hx, zigCollapse_zigEdge, (zigCollapse_eq_self_iff a x).2 hx]
  · rw [zigMap_of_not_inZig g a hx, zigCollapse_zigLift]

/-- The edge that corresponds to the edge of the zigzag at a place is the edge of the zigzag at
that place. -/
theorem zigMap_zigEdge (i : Fin 3) : zigMap g a (zigEdge a i) = zigEdge (g a) i := by
  rw [zigMap_of_inZig g a (inZig_zigEdge a i), zigPlace_zigEdge]

variable {g}

/-- The edge that corresponds to the edge over an edge `y` other than `a` is the edge over the
image of `y`. -/
theorem zigMap_zigLift (t : Bool) {y : Fin c} (hy : y ≠ a) :
    zigMap g a (zigLift a t y) = zigLift (g a) false (g y) := by
  rw [zigMap_of_not_inZig g a (not_inZig_zigLift a t hy), zigCollapse_zigLift]

variable (hg : Function.Injective g)
include hg

/-- An edge corresponds to an edge of the zigzag if and only if it is an edge of the zigzag. -/
theorem inZig_zigMap (x : Fin (c + 2)) : InZig (g a) (zigMap g a x) ↔ InZig a x := by
  rw [← zigCollapse_eq_self_iff, zigCollapse_zigMap, hg.eq_iff, zigCollapse_eq_self_iff]

/-- Different edges correspond to different edges. -/
theorem zigMap_injective : Function.Injective (zigMap g a) := by
  intro x y hxy
  have hc : zigCollapse a x = zigCollapse a y := by
    have h1 := zigCollapse_zigMap g a x
    rw [hxy] at h1
    exact hg (h1.symm.trans (zigCollapse_zigMap g a y))
  by_cases hy : InZig a y
  · have hx : InZig a x := by
      rw [← zigCollapse_eq_self_iff] at hy ⊢
      rw [hc, hy]
    rw [zigMap_of_inZig g a hx, zigMap_of_inZig g a hy] at hxy
    have hp := congrArg (zigPlace (g a)) hxy
    rw [zigPlace_zigEdge, zigPlace_zigEdge] at hp
    exact eq_of_zigPlace_eq a hx hy hp
  · exact (zigCollapse_eq_iff_of_not_inZig a hy x).1 hc

/-- The edges over the image of an edge correspond to the edges over the edge, in their
order. -/
theorem zigOrder_apply (y : Fin c) :
    zigOrder (g a) (g y) = (zigOrder a y).map (zigMap g a) := by
  unfold zigOrder
  by_cases hy : y = a
  · rw [if_pos hy, if_pos (congrArg g hy)]
    simp only [List.map_cons, List.map_nil, zigMap_zigEdge]
  · rw [if_neg hy, if_neg fun h => hy (hg h)]
    simp only [List.map_cons, List.map_nil, zigMap_zigLift a false hy]

/-- The directions of corresponding edges of the curves with a zigzag are equal if the
directions of corresponding edges of the curves are. -/
theorem zigUp_zigMap {up : Fin c → Bool} {up' : Fin c' → Bool} (hup : ∀ y, up' (g y) = up y)
    (x : Fin (c + 2)) : zigUp up' (g a) (zigMap g a x) = zigUp up a x := by
  have hiff : ((zigMap g a x : Fin (c' + 2)) : ℕ) = g a + 1 ↔ (x : ℕ) = a + 1 := by
    by_cases hx : InZig a x
    · have h1 := val_eq_add_zigPlace a hx
      have h2 := val_eq_add_zigPlace (g a) ((inZig_zigMap a hg x).2 hx)
      rw [zigMap_of_inZig g a hx, zigPlace_zigEdge, ← zigMap_of_inZig g a hx] at h2
      omega
    · have hx' : ¬InZig (g a) (zigMap g a x) := fun h => hx ((inZig_zigMap a hg x).1 h)
      unfold InZig at hx hx'
      omega
  unfold zigUp
  rw [zigCollapse_zigMap, hup, hup]
  exact if_congr hiff rfl rfl

end zigMap

/-! ### Pictures with a zigzag and numberings of their edges -/

section picture

/-- An edge outside the zigzag has the direction of the edge of the picture without the
zigzag. -/
theorem _root_.Kontsevich.Invariance.Picture.zigzag_up_of_not_inZig (A : Picture)
    (Z : ZigzagProfile) (e₀ : Fin A.c) (h₁ : ℝ) (z₀ w : ℂ) (ε : ℝ) {x : Fin (A.c + 2)}
    (hx : ¬InZig e₀ x) : (A.zigzag Z e₀ h₁ z₀ w ε).up x = A.up (zigCollapse e₀ x) :=
  zigUp_of_ne A.up e₀ fun h => hx ⟨by omega, by omega⟩

variable {A B : Picture} (Z : ZigzagProfile) (h₁ : ℝ) (z₀ w : ℂ) (ε : ℝ)
  {g : Fin A.c → Fin B.c} (hg : Function.Injective g) (a : Fin A.c)
  (hup : ∀ y, B.up (g y) = A.up y)
include hg hup

/-- If `g` numbers the edges of the picture `A` by edges of the picture `B` with the same
directions and lower ends, then corresponding edges of the pictures with a zigzag on `a` and on
`g a` have the same lower end. -/
theorem zigzag_lo_zigMap (hlo : ∀ y, B.lo (g y) = A.lo y) (x : Fin (A.c + 2)) :
    (B.zigzag Z (g a) h₁ z₀ w ε).lo (zigMap g a x) = (A.zigzag Z a h₁ z₀ w ε).lo x := by
  by_cases hx : InZig a x
  · have h1 := val_eq_add_zigPlace a hx
    have h2 := val_eq_add_zigPlace (g a) ((inZig_zigMap a hg x).2 hx)
    rw [zigMap_of_inZig g a hx, zigPlace_zigEdge, ← zigMap_of_inZig g a hx] at h2
    have h3 := zigCollapse_zigMap g a x
    unfold InZig at hx
    show (if _ then _ else _) = (if _ then _ else _)
    rw [h3, hlo, hup]
    refine if_congr ?_ rfl rfl
    split_ifs <;> omega
  · rw [A.zigzag_lo_of_not_inZig Z a h₁ z₀ w ε hx,
      B.zigzag_lo_of_not_inZig Z (g a) h₁ z₀ w ε fun h => hx ((inZig_zigMap a hg x).1 h),
      zigCollapse_zigMap, hlo]

/-- If `g` numbers the edges of the picture `A` by edges of the picture `B` with the same
directions and upper ends, then corresponding edges of the pictures with a zigzag on `a` and on
`g a` have the same upper end. -/
theorem zigzag_hi_zigMap (hhi : ∀ y, B.hi (g y) = A.hi y) (x : Fin (A.c + 2)) :
    (B.zigzag Z (g a) h₁ z₀ w ε).hi (zigMap g a x) = (A.zigzag Z a h₁ z₀ w ε).hi x := by
  by_cases hx : InZig a x
  · have h1 := val_eq_add_zigPlace a hx
    have h2 := val_eq_add_zigPlace (g a) ((inZig_zigMap a hg x).2 hx)
    rw [zigMap_of_inZig g a hx, zigPlace_zigEdge, ← zigMap_of_inZig g a hx] at h2
    have h3 := zigCollapse_zigMap g a x
    unfold InZig at hx
    show (if _ then _ else _) = (if _ then _ else _)
    rw [h3, hhi, hup]
    refine if_congr ?_ rfl rfl
    split_ifs <;> omega
  · rw [A.zigzag_hi_of_not_inZig Z a h₁ z₀ w ε hx,
      B.zigzag_hi_of_not_inZig Z (g a) h₁ z₀ w ε fun h => hx ((inZig_zigMap a hg x).1 h),
      zigCollapse_zigMap, hhi]

/-- If `g` numbers the edges of the picture `A` by edges of the picture `B` with the same
directions and positions, then corresponding edges of the pictures with a zigzag on `a` and on
`g a` have the same positions. -/
theorem zigzag_pos_zigMap (hpos : ∀ y, B.pos (g y) = A.pos y) (x : Fin (A.c + 2)) :
    (B.zigzag Z (g a) h₁ z₀ w ε).pos (zigMap g a x) = (A.zigzag Z a h₁ z₀ w ε).pos x := by
  by_cases hx : InZig a x
  · have hx' := (inZig_zigMap a hg x).2 hx
    have hp : zigPlace (g a) (zigMap g a x) = zigPlace a x := by
      rw [zigMap_of_inZig g a hx, zigPlace_zigEdge]
    funext t
    show (if _ then _ else _) = (if _ then _ else _)
    rw [zigCollapse_zigMap, hpos, hup, hp]
    unfold InZig at hx hx'
    exact if_congr ⟨fun h => ⟨hx.1, hx.2, h.2.2⟩, fun h => ⟨hx'.1, hx'.2, h.2.2⟩⟩ rfl rfl
  · rw [A.zigzag_pos_of_not_inZig Z a h₁ z₀ w hx,
      B.zigzag_pos_of_not_inZig Z (g a) h₁ z₀ w fun h => hx ((inZig_zigMap a hg x).1 h),
      zigCollapse_zigMap, hpos]

end picture

namespace LinkPicture

/-- A link picture presents a link if, for each component, the edges of the component are, in
their order, the edges of a picture that presents the component of the link: there are a picture
`Q` that presents the component `i` and a numbering `ψ` of its edges by the edges of the
component `i` of the link picture, in the order of the component, that keeps directions, ends
and positions. -/
theorem presents_of_forall_exists {N : LinkPicture k} {L : Link3 k}
    (hmem : ∀ e, e ∈ N.order (N.comp e))
    (h : ∀ i, ∃ (Q : Picture) (ψ : Fin Q.c → Fin N.c), Function.Injective ψ ∧
      (∀ x, N.comp (ψ x) = i) ∧ N.order i = (List.finRange Q.c).map ψ ∧
      (∀ x, N.up (ψ x) = Q.up x) ∧ (∀ x, N.lo (ψ x) = Q.lo x) ∧ (∀ x, N.hi (ψ x) = Q.hi x) ∧
      (∀ x, N.pos (ψ x) = Q.pos x) ∧ Q.Presents (L.component i)) :
    N.Presents L := by
  choose P ψ hinj hcomp horder hup hlo hhi hpos hpres using h
  have hbij : Function.Bijective fun x : Σ i, Fin (P i).c => ψ x.1 x.2 := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      have hxy' : ψ i x = ψ j y := hxy
      have hij : i = j := by
        rw [← hcomp i x, ← hcomp j y, hxy']
      subst hij
      rw [hinj i hxy']
    · intro e
      have he := hmem e
      rw [horder, List.mem_map] at he
      obtain ⟨x, -, hx⟩ := he
      exact ⟨⟨N.comp e, x⟩, hx⟩
  exact ⟨P, Equiv.ofBijective _ hbij,
    ⟨fun x => hcomp x.1 x.2, horder, fun x => hup x.1 x.2, fun x => hlo x.1 x.2,
      fun x => hhi x.1 x.2, fun x => hpos x.1 x.2⟩, hpres⟩

/-- Let the link picture `M` be made of the pictures `P i` of its components, and let `a` be an
edge of the picture `P i₀`.  If the picture `P i₀` with a zigzag on the edge `a` presents the
component `i₀` of a link `L'` and the pictures `P i` present the other components of `L'`, then
the link picture `M` with the same zigzag on the edge that `a` is in `M` presents `L'`. -/
theorem IsAssembly.presents_zigzag {M : LinkPicture k} {P : Fin k → Picture}
    {φ : (Σ i, Fin (P i).c) ≃ Fin M.c} (h : M.IsAssembly P φ) (Z : ZigzagProfile) (i₀ : Fin k)
    (a : Fin (P i₀).c) (h₁ : ℝ) (z₀ w : ℂ) (ε : ℝ) {L' : Link3 k}
    (h₀ : ((P i₀).zigzag Z a h₁ z₀ w ε).Presents (L'.component i₀))
    (hne : ∀ i, i ≠ i₀ → (P i).Presents (L'.component i)) :
    (M.zigzag Z (φ ⟨i₀, a⟩) h₁ z₀ w ε).Presents L' := by
  refine presents_of_forall_exists (fun x => (mem_zigList _ h.mem_order x _).2 rfl) fun i => ?_
  by_cases hi : i = i₀
  · subst hi
    have hg : Function.Injective fun y : Fin (P i).c => φ ⟨i, y⟩ := h.injective_mk i
    refine ⟨(P i).zigzag Z a h₁ z₀ w ε, zigMap (fun y => φ ⟨i, y⟩) a, zigMap_injective a hg,
      fun x => ?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, h₀⟩
    · show M.comp (zigCollapse (φ ⟨i, a⟩) (zigMap (fun y => φ ⟨i, y⟩) a x)) = i
      rw [zigCollapse_zigMap (fun y => φ ⟨i, y⟩) a x]
      exact h.comp ⟨i, zigCollapse a x⟩
    · show (M.order i).flatMap (zigOrder (φ ⟨i, a⟩)) = _
      rw [h.order i, List.flatMap_map]
      show _ = List.map (zigMap (fun y => φ ⟨i, y⟩) a) (List.finRange ((P i).c + 2))
      rw [← flatMap_zigOrder_finRange a, List.map_flatMap]
      exact List.flatMap_congr fun y _ => zigOrder_apply a hg y
    · exact zigUp_zigMap a hg (fun y => h.up ⟨i, y⟩) x
    · exact zigzag_lo_zigMap Z h₁ z₀ w ε hg a (fun y => h.up ⟨i, y⟩) (fun y => h.lo ⟨i, y⟩) x
    · exact zigzag_hi_zigMap Z h₁ z₀ w ε hg a (fun y => h.up ⟨i, y⟩) (fun y => h.hi ⟨i, y⟩) x
    · exact zigzag_pos_zigMap Z h₁ z₀ w ε hg a (fun y => h.up ⟨i, y⟩) (fun y => h.pos ⟨i, y⟩) x
  · have hφ : ∀ x : Fin (P i).c, φ ⟨i, x⟩ ≠ φ ⟨i₀, a⟩ := fun x hx =>
      hi (congrArg Sigma.fst (φ.injective hx))
    have hz : ∀ x : Fin (P i).c, ¬InZig (φ ⟨i₀, a⟩) (zigLift (φ ⟨i₀, a⟩) false (φ ⟨i, x⟩)) :=
      fun x => not_inZig_zigLift _ false (hφ x)
    refine ⟨P i, fun x => zigLift (φ ⟨i₀, a⟩) false (φ ⟨i, x⟩), fun x y hxy => ?_,
      fun x => ?_, ?_, fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, hne i hi⟩
    · have hc := congrArg (zigCollapse (φ ⟨i₀, a⟩)) hxy
      rw [zigCollapse_zigLift, zigCollapse_zigLift] at hc
      exact h.injective_mk i hc
    · show M.comp (zigCollapse (φ ⟨i₀, a⟩) (zigLift (φ ⟨i₀, a⟩) false (φ ⟨i, x⟩))) = i
      rw [zigCollapse_zigLift]
      exact h.comp ⟨i, x⟩
    · show (M.order i).flatMap (zigOrder (φ ⟨i₀, a⟩)) =
        List.map (fun x : Fin (P i).c => (zigLift (φ ⟨i₀, a⟩) false (φ ⟨i, x⟩) : Fin (M.c + 2)))
          (List.finRange (P i).c)
      rw [h.order i, List.flatMap_map, List.map_eq_flatMap]
      exact List.flatMap_congr fun x _ => if_neg (hφ x)
    · refine (M.toPicture.zigzag_up_of_not_inZig Z _ h₁ z₀ w ε (hz x)).trans ?_
      rw [zigCollapse_zigLift]
      exact h.up ⟨i, x⟩
    · refine (M.toPicture.zigzag_lo_of_not_inZig Z _ h₁ z₀ w ε (hz x)).trans ?_
      rw [zigCollapse_zigLift]
      exact h.lo ⟨i, x⟩
    · refine (M.toPicture.zigzag_hi_of_not_inZig Z _ h₁ z₀ w ε (hz x)).trans ?_
      rw [zigCollapse_zigLift]
      exact h.hi ⟨i, x⟩
    · refine (M.toPicture.zigzag_pos_of_not_inZig Z _ h₁ z₀ w (hz x)).trans ?_
      rw [zigCollapse_zigLift]
      exact h.pos ⟨i, x⟩

end LinkPicture

end LinkInvariance

end Kontsevich
