/-
The systems of arcs of the skein-template walk and oriented link diagrams.
-/
import Canon.Lemmas.Diagram.Dart
import Canon.Lemmas.Diagram.Iso
import Canon.Lemmas.Homfly.TemplateNet

/-!
# Systems of arcs and oriented diagrams

Kauffman's skein-template walk runs in the proofs on a system of arcs (`LinkPoly.Template.Net`),
which records how the arcs of an oriented diagram pass through the crossings.  Such a system
determines the diagram: two oriented diagrams have the same system, up to the names of the arcs and
crossings, exactly when they are the same diagram up to relabelling.

## Main definitions

* `Published2.Links.LinkPoly.IsRenaming`: two systems are the same up to the given renaming.

## Main results

* `Published2.Links.LinkPoly.exists_isIsoVia_iff`: oriented diagrams and their systems of arcs.
-/

open Diagram LinkPoly.Template

namespace Published2.Links.LinkPoly

/-- A renaming `a` of the arcs and `k` of the crossings carries one system of arcs to another. -/
structure IsRenaming {A K A' K' : Type*} (N : Net A K) (N' : Net A' K') (a : A ≃ A')
    (k : K ≃ K') : Prop where
  hit : ∀ x, N'.hit (a x) = k (N.hit x)
  str : ∀ x, N'.str (a x) = a (N.str x)
  turn : ∀ x, N'.turn (a x) = a (N.turn x)
  isOver : ∀ x, N'.isOver (a x) = N.isOver x
  sign : ∀ c, N'.sign (k c) = N.sign c

section Crossing

/-- At a crossing the over strand leaves at one of the four darts. -/
theorem exists_over_out : ∀ ov out : ZMod 4 → Bool, (∀ i, ov (i + 1) = !ov i) →
    (∀ i, out (i + 2) = !out i) → ∃ i, ov i = true ∧ out i = true := by
  decide

/-- At a crossing each strand leaves at one dart only. -/
theorem eq_of_out : ∀ ov out : ZMod 4 → Bool, (∀ i, ov (i + 1) = !ov i) →
    (∀ i, out (i + 2) = !out i) → ∀ i j, ov i = ov j → out i = true → out j = true → i = j := by
  decide

/-- The sign of a crossing tells on which side of the over strand the under strand leaves. -/
theorem sign_eq_out : ∀ ov out : ZMod 4 → Bool, (∀ i, ov (i + 1) = !ov i) →
    (∀ i, out (i + 2) = !out i) → ∀ i, ov i = true → out i = true →
      ((out 0 == out 1) != ov 1) = out (i + 1) := by
  decide

/-- The labels of the strands at two crossings agree after a rotation if they agree at one dart. -/
theorem over_rotate : ∀ ov ov' : ZMod 4 → Bool, (∀ i, ov (i + 1) = !ov i) →
    (∀ i, ov' (i + 1) = !ov' i) → ∀ i j, ov' j = ov i → ∀ l, ov' (l + (j - i)) = ov l := by
  decide

/-- The directions of the strands at two crossings agree after a rotation if they agree at two
neighbouring darts. -/
theorem out_rotate : ∀ out out' : ZMod 4 → Bool, (∀ i, out (i + 2) = !out i) →
    (∀ i, out' (i + 2) = !out' i) → ∀ i j, out' j = out i → out' (j + 1) = out (i + 1) →
      ∀ l, out' (l + (j - i)) = out l := by
  decide

end Crossing

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation}

/-- Oriented diagrams that differ by a relabelling have the same system of arcs. -/
theorem exists_isRenaming {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4}
    (h : D.IsIsoVia D' e r) (ho : ∀ c i, o'.out (e c, i + r c) = o.out (c, i)) :
    ∃ a, IsRenaming (netOf D o) (netOf D' o') a e := by
  have hd (d : D.Dart) : o'.out (h.dartEquiv d) = o.out d := ho d.1 d.2
  have hturn (d : D.Dart) : turnDart o' (h.dartEquiv d) = h.dartEquiv (turnDart o d) := by
    have h₁ : o'.out ((h.dartEquiv d).1, (h.dartEquiv d).2 + 1) = o.out (d.1, d.2 + 1) := by
      rw [← hd]
      exact congrArg o'.out (Prod.ext rfl (add_right_comm _ _ _))
    rw [turnDart, turnDart, h₁, apply_ite h.dartEquiv]
    exact congrArg₂ (ite _) (Prod.ext rfl (add_right_comm _ _ _))
      (Prod.ext rfl (add_sub_right_comm _ _ _))
  refine ⟨h.dartEquiv.subtypeEquiv fun d => by rw [hd], fun x => ?_, fun x => Subtype.ext ?_,
    fun x => Subtype.ext ?_, fun x => ?_, fun c => ?_⟩
  · exact congrArg Prod.fst (h.edge_dartEquiv x.1)
  · exact (congrArg D'.opp (h.edge_dartEquiv x.1)).trans (h.opp_dartEquiv _)
  · exact (congrArg (turnDart o') (h.edge_dartEquiv x.1)).trans (hturn _)
  · exact (congrArg D'.isOver (h.edge_dartEquiv x.1)).trans (h.isOver_dartEquiv _)
  · have hm : (h.mapOrientation o).out = o'.out := funext fun d => by
      obtain ⟨d, rfl⟩ := h.dartEquiv.surjective d
      rw [h.mapOrientation_out, hd]
    have := h.sign_mapOrientation o c
    rwa [PD.sign, hm] at this

/-- Oriented diagrams with the same system of arcs differ by a relabelling. -/
theorem exists_isIsoVia (hl : D.loops = D'.loops) {a : Arc D o ≃ Arc D' o'}
    {k : D.Crossing ≃ D'.Crossing} (h : IsRenaming (netOf D o) (netOf D' o') a k) :
    ∃ r, D.IsIsoVia D' k r ∧ ∀ c i, o'.out (k c, i + r c) = o.out (c, i) := by
  have hopp (D : PD) (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
    rw [← D.rot_rot, PD.rot, PD.rot, D.isOver_rot, D.isOver_rot, Bool.not_not]
  -- the crossing and the strand of the dart at which an arc leaves
  have hleave (x : Arc D o) : (a x).1.1 = k x.1.1 ∧ D'.isOver (a x).1 = D.isOver x.1 := by
    let y : Arc D o := ⟨D.edge (D.opp x.1), by rw [o.out_edge, o.out_opp, Bool.not_not, x.2]⟩
    have hy : D.edge y.1 = D.opp x.1 := D.edge_edge _
    have hx : (netOf D o).str y = x := Subtype.ext ((congrArg D.opp hy).trans (D.opp_opp _))
    have hax : (a x).1 = D'.opp (D'.edge (a y).1) := by
      conv_lhs => rw [← hx, ← h.str]
      rfl
    rw [hax, hopp]
    exact ⟨(h.hit y).trans (show k (D.edge y.1).1 = k x.1.1 by rw [hy]; rfl),
      (h.isOver y).trans ((congrArg D.isOver hy).trans (hopp D _))⟩
  choose i hov hout using fun c => exists_over_out (fun i => D.isOver (c, i))
    (fun i => o.out (c, i)) (D.isOver_rot c) fun i => o.out_opp (c, i)
  let j (c : D.Crossing) : ZMod 4 := (a ⟨(c, i c), hout c⟩).1.2
  have hj (c : D.Crossing) : (a ⟨(c, i c), hout c⟩).1 = (k c, j c) :=
    Prod.ext (hleave _).1 rfl
  have hov' (c : D.Crossing) : D'.isOver (k c, j c) = true := by
    rw [← hj, (hleave _).2]
    exact hov c
  have hout' (c : D.Crossing) : o'.out (k c, j c) = true := by
    rw [← hj]
    exact (a _).2
  have hO (c : D.Crossing) (l : ZMod 4) : D'.isOver (k c, l + (j c - i c)) = D.isOver (c, l) :=
    over_rotate (fun l => D.isOver (c, l)) (fun l => D'.isOver (k c, l)) (D.isOver_rot c)
      (D'.isOver_rot _) (i c) (j c) ((hov' c).trans (hov c).symm) l
  have hU (c : D.Crossing) (l : ZMod 4) : o'.out (k c, l + (j c - i c)) = o.out (c, l) := by
    refine out_rotate (fun l => o.out (c, l)) (fun l => o'.out (k c, l)) (fun l => o.out_opp (c, l))
      (fun l => o'.out_opp (k c, l)) (i c) (j c) ((hout' c).trans (hout c).symm) ?_ l
    have h₁ := sign_eq_out (fun i => D.isOver (c, i)) (fun i => o.out (c, i)) (D.isOver_rot c)
      (fun i => o.out_opp (c, i)) (i c) (hov c) (hout c)
    have h₂ := sign_eq_out (fun i => D'.isOver (k c, i)) (fun i => o'.out (k c, i))
      (D'.isOver_rot _) (fun i => o'.out_opp (k c, i)) (j c) (hov' c) (hout' c)
    have h₃ : D'.sign o' (k c) = D.sign o c := h.sign c
    have h₄ : ∀ b b' : Bool, (if b then (1 : ℤ) else -1) = (if b' then 1 else -1) → b = b' := by
      decide
    exact h₂.symm.trans ((h₄ _ _ h₃).trans h₁)
  have hA (x : Arc D o) : (a x).1 = (k x.1.1, x.1.2 + (j x.1.1 - i x.1.1)) := by
    refine Prod.ext (hleave x).1 (eq_of_out (fun l => D'.isOver (k x.1.1, l))
      (fun l => o'.out (k x.1.1, l)) (D'.isOver_rot _) (fun l => o'.out_opp (k x.1.1, l)) _ _ ?_ ?_
      ((hU _ _).trans x.2))
    · rw [hO, ← (hleave x).1]
      exact (hleave x).2
    · rw [← (hleave x).1]
      exact (a x).2
  let f (d : D.Dart) : D'.Dart := (k d.1, d.2 + (j d.1 - i d.1))
  have hE (d : D.Dart) (hd : o.out d = true) : D'.edge (f d) = f (D.edge d) := by
    have h₁ : D'.opp (D'.edge (a ⟨d, hd⟩).1) = (a ((netOf D o).str ⟨d, hd⟩)).1 :=
      congrArg Subtype.val (h.str ⟨d, hd⟩)
    rw [hA, hA] at h₁
    refine D'.oppPerm.injective (h₁.trans ?_)
    exact Prod.ext rfl (add_right_comm _ _ _)
  refine ⟨fun c => j c - i c, ⟨hl, fun c l => ?_, hO⟩, hU⟩
  change D'.edge (f (c, l)) = f (D.edge (c, l))
  cases hd : o.out (c, l) with
  | true => exact hE _ hd
  | false =>
    have h₁ := hE (D.edge (c, l)) (by rw [o.out_edge, hd]; rfl)
    rw [D.edge_edge] at h₁
    rw [← h₁, D'.edge_edge]

/-- **Systems of arcs of oriented diagrams**: two oriented diagrams differ by a relabelling that
respects the orientations exactly when they have as many components without crossings and their
systems of arcs are the same up to the names of the arcs and of the crossings. -/
theorem exists_isIsoVia_iff :
    (∃ e r, D.IsIsoVia D' e r ∧ ∀ c i, o'.out (e c, i + r c) = o.out (c, i)) ↔
      D.loops = D'.loops ∧ ∃ a k, IsRenaming (netOf D o) (netOf D' o') a k := by
  constructor
  · rintro ⟨e, r, h, ho⟩
    obtain ⟨a, ha⟩ := exists_isRenaming h ho
    exact ⟨h.loops_eq, a, e, ha⟩
  · rintro ⟨hl, a, k, h⟩
    exact ⟨k, exists_isIsoVia hl h⟩

end Published2.Links.LinkPoly
