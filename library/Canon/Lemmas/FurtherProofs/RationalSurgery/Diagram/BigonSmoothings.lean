/-
Surgery on combinatorial link diagrams: the smoothings at the two corners of a face with two
sides.
-/
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.PlanarResolve
import Canon.Lemmas.Diagram.ResolveCurl
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.SmoothedCommute

/-!
# Smoothing the corners of a face with two sides

Two strands of a diagram that cross at two crossings `x` and `y` and bound a face with two sides
between them, one strand passing over the other at both crossings.  The computation of the value
of an oriented diagram by switching crossings meets two smoothed diagrams there: the diagram with
`x` smoothed, and the diagram with `x` changed and `y` smoothed, both smoothings respecting the
orientation.  This file compares the two.

If the two strands run along the face in the same direction, the two smoothed diagrams differ by
a relabelling: the crossing that remains takes the place of the other one, turned by a half turn.
If they run in opposite directions, each smoothed diagram has a curl at the crossing that remains,
and erasing the two curls gives the same diagram.

## Main results

* `Diagram.detach_detach_bigon`: the statement on pairings behind the relabelling.
* `Diagram.PD.resolve_edge_of_bigon`: smoothing one corner of the face so that its two sides are
  joined leaves a curl at the other corner.
* `Diagram.PD.isoCarrying_resolve_of_bigon`: the relabelling, for strands in the same direction.
* `Diagram.PD.exists_erasesCarrying_of_bigon`: the common diagram without the curls, for strands
  in opposite directions.
* `LinkPoly.Descent.bigon_smoothings`: the two cases together, for the oriented smoothings.
-/

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram
open FurtherProofs.RationalSurgery

section Detach

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- Four points `a₀`, `a₁`, `a₂`, `a₃` of a pairing `e`, the partners of `a₁` and `a₀` being two
further points `b₀` and `b₁`.  The pairing with the pairs `a₀ a₃` and `a₁ a₂` cut out, in closed
form: the four points are paired among themselves; `b₀` and `b₁` become partners of each other
when `a₂` and `a₃` were, and otherwise get the former partners of `a₂` and `a₃`, which get them;
all other points keep their partners. -/
theorem detach_detach_corner (he : Function.Involutive e) (hne : ∀ x, e x ≠ x)
    {a₀ a₁ a₂ a₃ b₀ b₁ : α}
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha03 : a₀ ≠ a₃) (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃)
    (ha23 : a₂ ≠ a₃) (h₁ : e a₁ = b₀) (h₂ : e a₀ = b₁)
    (hb0 : b₀ ≠ a₀ ∧ b₀ ≠ a₁ ∧ b₀ ≠ a₂ ∧ b₀ ≠ a₃) (hb1 : b₁ ≠ a₀ ∧ b₁ ≠ a₁ ∧ b₁ ≠ a₂ ∧ b₁ ≠ a₃)
    (p : α) :
    detach (detach e a₀ a₃) a₁ a₂ p = if p = a₀ then a₃ else if p = a₃ then a₀
      else if p = a₁ then a₂ else if p = a₂ then a₁
      else if p = b₀ then (if e a₂ = a₃ then b₁ else e a₂)
      else if p = b₁ then (if e a₃ = a₂ then b₀ else e a₃)
      else if e p = a₂ then b₀ else if e p = a₃ then b₁ else e p := by
  have inv : ∀ p q, e p = q → e q = p := fun p q h => by rw [← h, he]
  rw [detach_apply_eq_ite (detach_involutive he _ _) (detach_ne hne _ _) ha12]
  simp only [detach_apply_eq_ite he hne ha03]
  grind

/-- **Cutting out the two corners of a face with two sides.**  Two families of four points
`a₀ a₁ a₂ a₃` and `b₀ b₁ b₂ b₃` of a pairing `e`, told apart by a function `f`, with `a₁` paired
to `b₀` and `b₁` to `a₀`.  Let `φ` send `b₀`, `b₁`, `b₂`, `b₃` to `a₂`, `a₃`, `a₀`, `a₁` and fix
the other points.  Then `φ` carries the pairing with the pairs `a₀ a₃` and `a₁ a₂` cut out, away
from these four points, to the pairing with the pairs `b₀ b₃` and `b₁ b₂` cut out. -/
theorem detach_detach_bigon (he : Function.Involutive e) (hne : ∀ x, e x ≠ x)
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : α}
    (ha01 : a₀ ≠ a₁) (ha02 : a₀ ≠ a₂) (ha03 : a₀ ≠ a₃) (ha12 : a₁ ≠ a₂) (ha13 : a₁ ≠ a₃)
    (ha23 : a₂ ≠ a₃) (hb01 : b₀ ≠ b₁) (hb02 : b₀ ≠ b₂) (hb03 : b₀ ≠ b₃) (hb12 : b₁ ≠ b₂)
    (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃) {β : Type*} (f : α → β) {u v : β} (huv : u ≠ v)
    (hfa : f a₀ = u ∧ f a₁ = u ∧ f a₂ = u ∧ f a₃ = u)
    (hfb : f b₀ = v ∧ f b₁ = v ∧ f b₂ = v ∧ f b₃ = v)
    (h₁ : e a₁ = b₀) (h₂ : e b₁ = a₀) {φ : α → α}
    (hφ : ∀ p, φ p = if p = b₀ then a₂ else if p = b₁ then a₃ else if p = b₂ then a₀
      else if p = b₃ then a₁ else p)
    {p : α} (hp0 : p ≠ a₀) (hp1 : p ≠ a₁) (hp2 : p ≠ a₂) (hp3 : p ≠ a₃) :
    detach (detach e b₀ b₃) b₁ b₂ (φ p) = φ (detach (detach e a₀ a₃) a₁ a₂ p) := by
  have inv : ∀ p q, e p = q → e q = p := fun p q h => by rw [← h, he]
  have h₂' : e a₀ = b₁ := inv _ _ h₂
  have h₁' : e b₀ = a₁ := inv _ _ h₁
  have n : ∀ x y, f x = u → f y = v → x ≠ y := fun x y hx hy h =>
    huv (hx.symm.trans ((congrArg f h).trans hy))
  obtain ⟨fa0, fa1, fa2, fa3⟩ := hfa
  obtain ⟨fb0, fb1, fb2, fb3⟩ := hfb
  have k1 := fun q => detach_detach_corner he hne ha01 ha02 ha03 ha12 ha13 ha23 h₁ h₂'
    ⟨(n _ _ fa0 fb0).symm, (n _ _ fa1 fb0).symm, (n _ _ fa2 fb0).symm, (n _ _ fa3 fb0).symm⟩
    ⟨(n _ _ fa0 fb1).symm, (n _ _ fa1 fb1).symm, (n _ _ fa2 fb1).symm, (n _ _ fa3 fb1).symm⟩ q
  have k2 := fun q => detach_detach_corner he hne hb01 hb02 hb03 hb12 hb13 hb23 h₂ h₁'
    ⟨n _ _ fa0 fb0, n _ _ fa0 fb1, n _ _ fa0 fb2, n _ _ fa0 fb3⟩
    ⟨n _ _ fa1 fb0, n _ _ fa1 fb1, n _ _ fa1 fb2, n _ _ fa1 fb3⟩ q
  have n20 := n _ _ fa2 fb0
  have n21 := n _ _ fa2 fb1
  have n22 := n _ _ fa2 fb2
  have n23 := n _ _ fa2 fb3
  have n30 := n _ _ fa3 fb0
  have n31 := n _ _ fa3 fb1
  have n32 := n _ _ fa3 fb2
  have n33 := n _ _ fa3 fb3
  have n00 := n _ _ fa0 fb0
  have n01 := n _ _ fa0 fb1
  have n02 := n _ _ fa0 fb2
  have n03 := n _ _ fa0 fb3
  have n10 := n _ _ fa1 fb0
  have n11 := n _ _ fa1 fb1
  have n12 := n _ _ fa1 fb2
  have n13 := n _ _ fa1 fb3
  rw [k1, k2]
  simp only [hφ]
  clear k1 k2 n hφ fa0 fa1 fa2 fa3 fb0 fb1 fb2 fb3 huv
  grind

end Detach

namespace PD

open _root_.Diagram.PD

/-- Smoothings of equal codes at crossings with the same number are equal. -/
theorem resolve_congr {D D' : PD} (h : D = D') {c : D.Crossing} {c' : D'.Crossing}
    (hc : c.1 = c'.1) (b : Bool) : D.resolve c b = D'.resolve c' b := by
  subst h
  obtain rfl : c = c' := Fin.ext hc
  rfl

/-- A code is determined by the code with one more circle without crossings. -/
theorem addLoop_injective : Function.Injective addLoop := by
  rintro ⟨n, e, h1, h2, io, h3, l⟩ ⟨n', e', h1', h2', io', h3', l'⟩ h
  have h' : (⟨n, e, h1, h2, io, h3, l + 1⟩ : PD) = ⟨n', e', h1', h2', io', h3', l' + 1⟩ := h
  injection h' with hn he hio hl
  subst hn
  obtain rfl := eq_of_heq he
  obtain rfl := eq_of_heq hio
  obtain rfl : l = l' := Nat.succ_injective hl
  rfl

/-- A relabelling that exhibits a code as a code with some crossings erased, and carries
directions to the directions of an equal code, exhibits the equal code, with its directions, as
the code with these crossings erased. -/
theorem ErasesVia.erasesCarrying_of_eq {D' D₁ D₂ : PD} {cs : List D'.Crossing}
    {f : D₁.Crossing → D'.Crossing} {r : D₁.Crossing → ZMod 4} (hE : D'.ErasesVia cs D₁ f r)
    (h : D₁ = D₂) (dir' : D'.Dart → Bool) (dir : D₂.Dart → Bool)
    (hdir : ∀ x i, dir' (f x, i + r x) = dir (Fin.cast (congrArg numCrossings h) x, i)) :
    D'.ErasesCarrying cs D₂ dir' dir := by
  subst h
  exact ⟨f, r, hE, hdir⟩

variable (D : PD)

/-- The smoothing that respects the orientation at the crossing of a dart `p`, when strands leave
the crossing both at `p` and at the next dart counterclockwise, or arrive at both: it joins `p`
to the next dart clockwise. -/
theorem orientedState_of_out_rot_eq (o : D.Orientation) {p : D.Dart}
    (h : o.out (D.rot p) = o.out p) : D.orientedState o p.1 = !D.isOver p := by
  obtain ⟨c, i⟩ := p
  have key : ∀ (f : ZMod 4 → Bool) (v : Bool), (∀ j, f (j + 2) = !f j) → ∀ i, f (i + 1) = f i →
      ((f 0 == f 1) == v) = !(decide (i = 1 ∨ i = 3) == v) := by decide
  rw [D.isOver_eq c i, D.orientedState_apply o c]
  exact key (fun j => o.out (c, j)) (D.oddOver c) (fun j => o.out_opp (c, j)) i h

/-- The smoothing that respects the orientation at the crossing of a dart `p`, when a strand
leaves the crossing at one of `p` and the next dart counterclockwise and arrives at the other: it
joins these two darts. -/
theorem orientedState_of_out_rot_ne (o : D.Orientation) {p : D.Dart}
    (h : o.out (D.rot p) ≠ o.out p) : D.orientedState o p.1 = D.isOver p := by
  obtain ⟨c, i⟩ := p
  have key : ∀ (f : ZMod 4 → Bool) (v : Bool), (∀ j, f (j + 2) = !f j) → ∀ i, f (i + 1) ≠ f i →
      ((f 0 == f 1) == v) = (decide (i = 1 ∨ i = 3) == v) := by decide
  rw [D.isOver_eq c i, D.orientedState_apply o c]
  exact key (fun j => o.out (c, j)) (D.oddOver c) (fun j => o.out_opp (c, j)) i h

/-- The smoothing of a crossing whose value is the label of a dart `d` joins `d` to the next dart
counterclockwise. -/
theorem smooth_const_of_isOver {d : D.Dart} {β : Bool} (h : D.isOver d = β) :
    D.smooth (fun _ => β) d = D.rot d ∧ D.smooth (fun _ => β) (D.rot d) = d := by
  have h1 : D.smooth (fun _ => β) d = D.rot d := if_pos h
  exact ⟨h1, by rw [← h1, D.smooth_involutive]⟩

/-- **Smoothing a corner of a face with two sides.**  Let the arcs from the darts after `a` and
after `b` counterclockwise lead to `b` and to `a`, at two different crossings.  In the smoothing
of the crossing of `a` that joins `a` to the next dart counterclockwise, an arc joins the dart
coming from `b` to the next dart counterclockwise: the two sides of the face have become a
curl. -/
theorem resolve_edge_of_bigon {a b : D.Dart} (hab : a.1 ≠ b.1) (h₁ : D.edge (D.rot a) = b)
    (h₂ : D.edge (D.rot b) = a) {β : Bool} (hβ : D.isOver a = β) :
    (D.resolve a.1 β).edge (unskip a.1 b.1 hab.symm, b.2) =
      (D.resolve a.1 β).rot (unskip a.1 b.1 hab.symm, b.2) := by
  apply D.resolveDart_injective a.1 β
  have e0 : D.resolveDart a.1 β (unskip a.1 b.1 hab.symm, b.2) = b :=
    Prod.ext (skip_unskip a.1 b.1 hab.symm) rfl
  have e1 : D.resolveDart a.1 β ((D.resolve a.1 β).rot (unskip a.1 b.1 hab.symm, b.2)) =
      D.rot b := Prod.ext (skip_unskip a.1 b.1 hab.symm) rfl
  have hb : D.edge b = D.rot a := by rw [← h₁, D.edge_edge]
  have ha : D.edge a = D.rot b := by rw [← h₂, D.edge_edge]
  have hs := (D.smooth_const_of_isOver hβ).2
  rw [D.resolveDart_edge, e0, e1, D.resolveEdge_of_edge a.1 β b hab.symm (by rw [hb]; rfl)
    (by rw [hb, hs, ha]; exact hab.symm), hb, hs, ha]

/-- If an arc joins a dart `d` to the next dart counterclockwise at the same crossing, then the
smoothing of this crossing that joins `d` to that dart is the other smoothing with one more circle
without crossings: the form of `resolve_curl_eq_addLoop` for a smoothing named by its value. -/
theorem resolve_eq_addLoop_of_curl {d : D.Dart} (hd : D.edge d = D.rot d) {β : Bool}
    (hβ : D.isOver d = β) : D.resolve d.1 β = (D.resolve d.1 (!β)).addLoop := by
  subst hβ
  exact D.resolve_curl_eq_addLoop hd

/-- If an arc joins a dart `d` to the next dart counterclockwise at the same crossing, then the
smoothing of this crossing that does not join `d` to that dart is the diagram with the crossing
erased: the form of `erasesVia_resolve_curl` for a smoothing named by its value. -/
theorem erasesVia_resolve_of_curl {d : D.Dart} (hd : D.edge d = D.rot d) {β : Bool}
    (hβ : D.isOver d = !β) : D.ErasesVia [d.1] (D.resolve d.1 β) (skip d.1) fun _ => 0 := by
  obtain rfl : β = !D.isOver d := by rw [hβ, Bool.not_not]
  exact D.erasesVia_resolve_curl hd

/-- **A face with two sides between strands that run in opposite directions.**  Let the arcs from
the darts after `a` and after `b` counterclockwise lead to `b` and to `a`, at two different
crossings of a planar diagram, where `a` and `b` carry different labels.  Smooth the crossing of
`a` by joining `a` to the next dart counterclockwise; or change this crossing and smooth the
crossing of `b` by joining `b` to the next dart counterclockwise.  Both diagrams, with directions
induced from those of the diagram, have a curl at the crossing that remains of the two, and
erasing the two curls gives the same planar diagram with the same directions. -/
theorem exists_erasesCarrying_of_bigon (E : PD) (hE : E.IsPlanar) (o : E.Orientation)
    {a b : E.Dart} (hab : a.1 ≠ b.1) (h₁ : E.edge (E.rot a) = b) (h₂ : E.edge (E.rot b) = a)
    {βx βy : Bool} (ha : E.isOver a = βx) (hb : E.isOver b = βy) (hxy : βy = !βx)
    (o₁ : (E.resolve a.1 βx).Orientation)
    (o₂ : ((E.crossingChange a.1).resolve b.1 βy).Orientation)
    (ho₁ : ∀ p, o₁.out p = o.out (E.resolveDart a.1 βx p))
    (ho₂ : ∀ p, o₂.out p = o.out ((E.crossingChange a.1).resolveDart b.1 βy p)) :
    ∃ (Z : Σ D : PD, D.Orientation) (d₁ : (E.resolve a.1 βx).Dart)
      (d₂ : ((E.crossingChange a.1).resolve b.1 βy).Dart), Z.1.IsPlanar ∧
      (E.resolve a.1 βx).edge d₁ = (E.resolve a.1 βx).rot d₁ ∧
      (E.resolve a.1 βx).ErasesCarrying [d₁.1] Z.1 o₁.out Z.2.out ∧
      ((E.crossingChange a.1).resolve b.1 βy).edge d₂ =
        ((E.crossingChange a.1).resolve b.1 βy).rot d₂ ∧
      ((E.crossingChange a.1).resolve b.1 βy).ErasesCarrying [d₂.1] Z.1 o₂.out Z.2.out := by
  subst hxy
  have hFb : (E.crossingChange a.1).isOver b = !βx := (if_neg hab.symm).trans hb
  have hFa : (E.crossingChange a.1).isOver a = !βx := (if_pos rfl).trans (congrArg not ha)
  have hd₁ := E.resolve_edge_of_bigon hab h₁ h₂ ha
  have hd₂ := (E.crossingChange a.1).resolve_edge_of_bigon hab.symm h₂ h₁ hFb
  have hdT := E.resolve_edge_of_bigon hab.symm h₂ h₁ hb
  have hio₁ : (E.resolve a.1 βx).isOver (unskip a.1 b.1 hab.symm, b.2) = !βx :=
    (congrArg (fun c => E.isOver (c, b.2)) (skip_unskip a.1 b.1 hab.symm)).trans hb
  have hio₂ : ((E.crossingChange a.1).resolve b.1 (!βx)).isOver (unskip b.1 a.1 hab, a.2) =
      !βx :=
    (congrArg (fun c => (E.crossingChange a.1).isOver (c, a.2))
      (skip_unskip b.1 a.1 hab)).trans hFa
  have hioT : (E.resolve b.1 (!βx)).isOver (unskip b.1 a.1 hab, a.2) = βx :=
    (congrArg (fun c => E.isOver (c, a.2)) (skip_unskip b.1 a.1 hab)).trans ha
  have hEr₁ := (E.resolve a.1 βx).erasesVia_resolve_of_curl hd₁ hio₁
  have hEr₂ := ((E.crossingChange a.1).resolve b.1 (!βx)).erasesVia_resolve_of_curl hd₂ hio₂
  have hS₂ : (E.crossingChange a.1).resolve b.1 (!βx) =
      (E.resolve b.1 (!βx)).crossingChange (unskip b.1 a.1 hab) :=
    E.resolve_crossingChange_of_ne hab (!βx)
  have e1 : ((E.crossingChange a.1).resolve b.1 (!βx)).resolve (unskip b.1 a.1 hab) βx =
      (E.resolve b.1 (!βx)).resolve (unskip b.1 a.1 hab) (!βx) :=
    (resolve_congr hS₂ rfl βx).trans
      ((E.resolve b.1 (!βx)).resolve_crossingChange (unskip b.1 a.1 hab) βx)
  have e2 : ((E.resolve a.1 βx).resolve (unskip a.1 b.1 hab.symm) βx).addLoop =
      ((E.resolve b.1 (!βx)).resolve (unskip b.1 a.1 hab) (!βx)).addLoop := by
    have k1 := (E.resolve a.1 βx).resolve_eq_addLoop_of_curl hd₁ hio₁
    rw [Bool.not_not] at k1
    have k2 := (E.resolve b.1 (!βx)).resolve_eq_addLoop_of_curl hdT hioT
    exact k1.symm.trans ((E.resolve_resolve_comm hab βx (!βx)).trans k2)
  have hZ : ((E.crossingChange a.1).resolve b.1 (!βx)).resolve (unskip b.1 a.1 hab) βx =
      (E.resolve a.1 βx).resolve (unskip a.1 b.1 hab.symm) βx :=
    e1.trans (addLoop_injective e2).symm
  obtain ⟨oZ, hoZ⟩ := hEr₁.exists_orientation o₁
  refine ⟨⟨_, oZ⟩, (unskip a.1 b.1 hab.symm, b.2), (unskip b.1 a.1 hab, a.2),
    (hE.resolve _ _).resolve _ _, hd₁, ⟨_, _, hEr₁, hoZ⟩, hd₂,
    hEr₂.erasesCarrying_of_eq hZ _ _ fun u i => ?_⟩
  rw [ho₂, ← hoZ, ho₁]
  exact congrArg o.out (Prod.ext (skip_skip_comm a.1 b.1 hab u).symm rfl)

/-- The arcs of the smoothing of the crossing of a dart `p` that joins `p` to the next dart
clockwise: the pairs `p`, `p - 1` and `p + 1`, `p + 2` are cut out of the arcs of the diagram. -/
theorem resolveEdge_not_isOver (p : D.Dart) :
    D.resolveEdge p.1 (!D.isOver p) =
      detach (detach D.edge p (p.1, p.2 + 3)) (p.1, p.2 + 1) (p.1, p.2 + 2) := by
  obtain ⟨c, i⟩ := p
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hne : ∀ b : Bool, b ≠ !b := by decide
  have h1 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
  have h2 : D.isOver (c, 2) = D.isOver (c, 0) := by
    rw [D.isOver_eq c 2, D.isOver_eq c 0]
    rfl
  have h3 : D.isOver (c, 3) = !D.isOver (c, 0) := (D.isOver_rot c 2).trans (congrArg not h2)
  have n : ∀ i j : ZMod 4, i ≠ j → ((c, i) : D.Dart) ≠ (c, j) := fun i j h =>
    dart_ne_of_snd_ne h
  have i1 := fun x y : D.Dart => detach_involutive D.edge_edge x y
  have m1 := fun x y : D.Dart => detach_ne D.edge_ne x y
  rw [D.resolveEdge_eq_detach c]
  rcases hi i with rfl | rfl | rfl | rfl
  · rw [(D.smooth_const_of_isOver_ne c (hne _)).1, (D.smooth_const_of_isOver_ne c (hne _)).2]
    exact detach_comm (i1 _ _) (m1 _ _) (n 2 1 (by decide))
  · have h : D.isOver (c, 0) = !D.isOver (c, 1) := by rw [h1, Bool.not_not]
    rw [(D.smooth_const_of_isOver_eq c h).1, (D.smooth_const_of_isOver_eq c h).2,
      detach_comm D.edge_edge D.edge_ne (n 0 1 (by decide))]
    rfl
  · have h : D.isOver (c, 0) ≠ !D.isOver (c, 2) := by
      rw [h2]
      exact hne _
    rw [(D.smooth_const_of_isOver_ne c h).1, (D.smooth_const_of_isOver_ne c h).2,
      detach_detach_comm D.edge_edge D.edge_ne (n 0 3 (by decide)) (n 2 1 (by decide))
        (n 0 2 (by decide)) (n 0 1 (by decide)) (n 3 2 (by decide)) (n 3 1 (by decide))]
    exact detach_comm (i1 _ _) (m1 _ _) (n 0 3 (by decide))
  · have h : D.isOver (c, 0) = !D.isOver (c, 3) := by rw [h3, Bool.not_not]
    rw [(D.smooth_const_of_isOver_eq c h).1, (D.smooth_const_of_isOver_eq c h).2,
      detach_detach_comm D.edge_edge D.edge_ne (n 0 1 (by decide)) (n 2 3 (by decide))
        (n 0 2 (by decide)) (n 0 3 (by decide)) (n 1 2 (by decide)) (n 1 3 (by decide)),
      detach_comm D.edge_edge D.edge_ne (n 2 3 (by decide))]
    rfl

/-- **A face with two sides between strands that run in the same direction.**  Let the arcs from
the darts after `a` and after `b` counterclockwise lead to `b` and to `a`, at two different
crossings, where `a` and `b` carry different labels.  Smooth the crossing of `a` by joining `a`
to the next dart clockwise; or change this crossing and smooth the crossing of `b` by joining `b`
to the next dart clockwise.  The two diagrams differ by the relabelling that exchanges the two
crossings and turns the darts at the crossing of `b` onto those at the crossing of `a`, the dart
`b` going to the dart opposite to `a`; it carries to each other directions that come from a
function on the darts of the diagram with the same values at corresponding darts. -/
theorem isoCarrying_resolve_of_bigon (E : PD) {a b : E.Dart} (hab : a.1 ≠ b.1)
    (h₁ : E.edge (E.rot a) = b) (h₂ : E.edge (E.rot b) = a) (hov : E.isOver a ≠ E.isOver b)
    {βx βy : Bool} (hx : βx = !E.isOver a) (hy : βy = !E.isOver b) (out : E.Dart → Bool)
    (hout : ∀ k, out (a.1, a.2 + 2 + k) = out (b.1, b.2 + k))
    (dir₁ : (E.resolve a.1 βx).Dart → Bool)
    (dir₂ : ((E.crossingChange a.1).resolve b.1 βy).Dart → Bool)
    (hd₁ : ∀ p, dir₁ p = out (E.resolveDart a.1 βx p))
    (hd₂ : ∀ p, dir₂ p = out ((E.crossingChange a.1).resolveDart b.1 βy p)) :
    IsoCarrying (E.resolve a.1 βx) ((E.crossingChange a.1).resolve b.1 βy) dir₁ dir₂ := by
  subst hx hy
  obtain ⟨x, i⟩ := a
  obtain ⟨y, j⟩ := b
  have hxy : x ≠ y := hab
  have h₁' : E.edge (x, i + 1) = (y, j) := h₁
  have h₂' : E.edge (y, j + 1) = (x, i) := h₂
  have hout' : ∀ k, out (x, i + 2 + k) = out (y, j + k) := hout
  -- the relabelling
  have hsk : ∀ u, skip y (skipEquiv (Equiv.swap x y) x u) = Equiv.swap x y (skip x u) := by
    intro u
    have h := skip_skipEquiv (Equiv.swap x y) x u
    rwa [Equiv.swap_apply_left] at h
  let r : Fin (E.numCrossings - 1) → ZMod 4 := fun u => if skip x u = y then i + 2 - j else 0
  let Φ : E.Dart → E.Dart := fun p => if p.1 = y then (x, p.2 + (i + 2 - j)) else p
  have hΦ : ∀ u m, ((skip y (skipEquiv (Equiv.swap x y) x u), m + r u) : E.Dart) =
      Φ (skip x u, m) := by
    intro u m
    by_cases hu : skip x u = y
    · have e1 : r u = i + 2 - j := if_pos hu
      have e2 : Φ (skip x u, m) = (x, m + (i + 2 - j)) := if_pos hu
      rw [e1, e2, hsk, hu, Equiv.swap_apply_right]
    · have e1 : r u = 0 := if_neg hu
      have e2 : Φ (skip x u, m) = (skip x u, m) := if_neg hu
      rw [e1, e2, hsk, Equiv.swap_apply_of_ne_of_ne (skip_ne x u) hu, add_zero]
  have k4 : ∀ j m : ZMod 4, m = j ∨ m = j + 1 ∨ m = j + 2 ∨ m = j + 3 := by decide
  have kd : ∀ j : ZMod 4, j ≠ j + 1 ∧ j ≠ j + 2 ∧ j ≠ j + 3 ∧ j + 1 ≠ j + 2 ∧ j + 1 ≠ j + 3 ∧
      j + 2 ≠ j + 3 := by decide
  have ks : ∀ i j : ZMod 4, j + (i + 2 - j) = i + 2 ∧ j + 1 + (i + 2 - j) = i + 3 ∧
      j + 2 + (i + 2 - j) = i ∧ j + 3 + (i + 2 - j) = i + 1 := by decide
  have nd : ∀ (c : E.Crossing) (k l : ZMod 4), k ≠ l → ((c, k) : E.Dart) ≠ (c, l) :=
    fun c k l h h' => h (congrArg Prod.snd h')
  have hφ : ∀ p : E.Dart, Φ p = if p = (y, j) then (x, i + 2) else if p = (y, j + 1) then
      (x, i + 3) else if p = (y, j + 2) then (x, i) else if p = (y, j + 3) then (x, i + 1)
      else p := by
    rintro ⟨c, m⟩
    by_cases hc : c = y
    · subst hc
      have e1 : Φ (c, m) = (x, m + (i + 2 - j)) := if_pos rfl
      rw [e1]
      rcases k4 j m with rfl | rfl | rfl | rfl
      · rw [if_pos rfl, (ks i m).1]
      · rw [if_neg (nd c _ _ (kd j).1.symm), if_pos rfl, (ks i j).2.1]
      · rw [if_neg (nd c _ _ (kd j).2.1.symm), if_neg (nd c _ _ (kd j).2.2.2.1.symm), if_pos rfl,
          (ks i j).2.2.1]
      · rw [if_neg (nd c _ _ (kd j).2.2.1.symm), if_neg (nd c _ _ (kd j).2.2.2.2.1.symm),
          if_neg (nd c _ _ (kd j).2.2.2.2.2.symm), if_pos rfl, (ks i j).2.2.2]
    · have e1 : Φ (c, m) = (c, m) := if_neg hc
      have hne : ∀ k, ((c, m) : E.Dart) ≠ (y, k) := fun k h => hc (congrArg Prod.fst h)
      rw [e1, if_neg (hne _), if_neg (hne _), if_neg (hne _), if_neg (hne _)]
  have hedge : ∀ p : E.Dart, p.1 ≠ x → E.resolveEdge y (!E.isOver (y, j)) (Φ p) =
      Φ (E.resolveEdge x (!E.isOver (x, i)) p) := by
    intro p hp
    have hpx : ∀ k, p ≠ (x, k) := fun k h => hp (congrArg Prod.fst h)
    have ea := congrFun (E.resolveEdge_not_isOver (x, i)) p
    have eb := congrFun (E.resolveEdge_not_isOver (y, j)) (Φ p)
    rw [ea, eb]
    exact detach_detach_bigon E.edge_edge E.edge_ne (nd x _ _ (kd i).1) (nd x _ _ (kd i).2.1)
      (nd x _ _ (kd i).2.2.1) (nd x _ _ (kd i).2.2.2.1) (nd x _ _ (kd i).2.2.2.2.1)
      (nd x _ _ (kd i).2.2.2.2.2) (nd y _ _ (kd j).1) (nd y _ _ (kd j).2.1)
      (nd y _ _ (kd j).2.2.1) (nd y _ _ (kd j).2.2.2.1) (nd y _ _ (kd j).2.2.2.2.1)
      (nd y _ _ (kd j).2.2.2.2.2) Prod.fst hxy ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ h₁' h₂'
      hφ (hpx _) (hpx _) (hpx _) (hpx _)
  have key : ∀ (i j m : ZMod 4) (vx vy : Bool),
      (decide (i = 1 ∨ i = 3) == vx) ≠ (decide (j = 1 ∨ j = 3) == vy) →
      (!(decide (m + (i + 2 - j) = 1 ∨ m + (i + 2 - j) = 3) == vx)) =
        (decide (m = 1 ∨ m = 3) == vy) := by decide
  have hover : ∀ p : E.Dart, p.1 ≠ x → (E.crossingChange x).isOver (Φ p) = E.isOver p := by
    rintro ⟨c, m⟩ hc
    by_cases hcy : c = y
    · subst hcy
      have e1 : Φ (c, m) = (x, m + (i + 2 - j)) := if_pos rfl
      have e2 : (E.crossingChange x).isOver (x, m + (i + 2 - j)) =
          !E.isOver (x, m + (i + 2 - j)) := if_pos rfl
      have e3 : (!E.isOver (x, m + (i + 2 - j))) = E.isOver (c, m) := by
        rw [E.isOver_eq x, E.isOver_eq c]
        rw [E.isOver_eq x i, E.isOver_eq c j] at hov
        exact key i j m _ _ hov
      exact (congrArg (E.crossingChange x).isOver e1).trans (e2.trans e3)
    · have e1 : Φ (c, m) = (c, m) := if_neg hcy
      exact (congrArg (E.crossingChange x).isOver e1).trans (if_neg hc)
  have hdir : ∀ p : E.Dart, p.1 ≠ x → out (Φ p) = out p := by
    rintro ⟨c, m⟩ hc
    by_cases hcy : c = y
    · subst hcy
      have e1 : Φ (c, m) = (x, m + (i + 2 - j)) := if_pos rfl
      have h := hout' (m - j)
      rw [add_sub_cancel] at h
      rw [e1, ← h]
      exact congrArg (fun k => out (x, k)) (by ring)
    · have e1 : Φ (c, m) = (c, m) := if_neg hcy
      rw [e1]
  have hb : E.isOver (y, j) = !E.isOver (x, i) := by
    revert hov
    cases E.isOver (x, i) <;> cases E.isOver (y, j) <;> simp
  have hiso : (E.resolve x (!E.isOver (x, i))).IsIsoVia
      ((E.crossingChange x).resolve y (!E.isOver (y, j))) (skipEquiv (Equiv.swap x y) x) r := by
    refine IsIsoVia.of_numCircles_eq (fun u m => ?_) (fun u m => ?_)
      (fun _ => !E.isOver (y, j)) ?_
    · apply (E.crossingChange x).resolveDart_injective y (!E.isOver (y, j))
      exact ((E.crossingChange x).resolveDart_edge y _ _).trans
        ((congrArg _ (hΦ u m)).trans
          ((congrFun (E.resolveEdge_crossingChange_of_ne hxy (!E.isOver (y, j))) _).trans
            ((hedge _ (skip_ne x u)).trans
              ((congrArg Φ (E.resolveDart_edge x (!E.isOver (x, i)) (u, m))).symm.trans
                (hΦ _ _).symm))))
    · exact (congrArg (E.crossingChange x).isOver (hΦ u m)).trans (hover _ (skip_ne x u))
    · have n2 : ((E.crossingChange x).resolve y (!E.isOver (y, j))).numCircles
          (fun _ => !E.isOver (y, j)) =
          E.numCircles (Function.update (fun _ => !E.isOver (y, j)) x (!(!E.isOver (y, j)))) :=
        ((E.crossingChange x).numCircles_resolve_of_eq y (!E.isOver (y, j))
          (fun _ => !E.isOver (y, j)) rfl).trans (E.numCircles_crossingChange x _)
      have ht : Function.update (fun _ : E.Crossing => !E.isOver (y, j)) x
          (!(!E.isOver (y, j))) x = !E.isOver (x, i) := by
        rw [Function.update_self, Bool.not_not, hb]
      have n1 := E.numCircles_resolve_of_eq x (!E.isOver (x, i)) _ ht
      have hfun : (fun u : (E.resolve x (!E.isOver (x, i))).Crossing =>
          Function.update (fun _ : E.Crossing => !E.isOver (y, j)) x
            (!(!E.isOver (y, j))) (skip x u)) = fun _ => !E.isOver (y, j) :=
        funext fun u => Function.update_of_ne (skip_ne x u) _ _
      exact ((congrArg (E.resolve x (!E.isOver (x, i))).numCircles hfun).symm.trans n1).trans
        n2.symm
  refine ⟨hiso.1, _, _, hiso.2.1, hiso.2.2, fun u m => ?_⟩
  exact (hd₂ (skipEquiv (Equiv.swap x y) x u, m + r u)).trans
    (((congrArg out (hΦ u m)).trans (hdir _ (skip_ne x u))).trans (hd₁ (u, m)).symm)

end PD

end FurtherProofs.RationalSurgery.Diagram

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram FurtherProofs.RationalSurgery.Diagram PD

/-- **The two smoothings at a face with two sides.**  Let the arcs from the darts after `a` and
after `b` counterclockwise lead to `b` and to `a`, at two different crossings of a planar
oriented diagram, one strand passing over the other at both crossings.  Then the diagram with the
crossing of `a` smoothed, and the diagram with this crossing changed and the crossing of `b`
smoothed, all smoothings respecting the orientation, either differ by a relabelling that carries
directions to directions, or each have a curl whose erasing gives one and the same planar
oriented diagram.  The first case occurs when the two strands run along the face in the same
direction, the second when they run in opposite directions. -/
theorem bigon_smoothings {Y : Σ D : PD, D.Orientation} (hY : Y.1.IsPlanar) {a b : Y.1.Dart}
    (hab : a.1 ≠ b.1) (h₁ : Y.1.edge (Y.1.rot a) = b) (h₂ : Y.1.edge (Y.1.rot b) = a)
    (hov : Y.1.isOver a ≠ Y.1.isOver b) :
    IsoCarrying (smoothed Y a.1).1 (smoothed (switched Y a.1) b.1).1
        (smoothed Y a.1).2.out (smoothed (switched Y a.1) b.1).2.out ∨
      ∃ (Z : Σ D : PD, D.Orientation) (d₁ : (smoothed Y a.1).1.Dart)
        (d₂ : (smoothed (switched Y a.1) b.1).1.Dart), Z.1.IsPlanar ∧
        (smoothed Y a.1).1.edge d₁ = (smoothed Y a.1).1.rot d₁ ∧
        (smoothed Y a.1).1.ErasesCarrying [d₁.1] Z.1 (smoothed Y a.1).2.out Z.2.out ∧
        (smoothed (switched Y a.1) b.1).1.edge d₂ = (smoothed (switched Y a.1) b.1).1.rot d₂ ∧
        (smoothed (switched Y a.1) b.1).1.ErasesCarrying [d₂.1] Z.1
          (smoothed (switched Y a.1) b.1).2.out Z.2.out := by
  have hsw : (switched Y a.1).1.orientedState (switched Y a.1).2 b.1 =
      Y.1.orientedState Y.2 b.1 := orientedState_switched_of_ne (X := Y) (c := b.1) (f := a.1) hab
  have ob : Y.2.out b = !Y.2.out (Y.1.rot a) := by rw [← h₁, Y.2.out_edge]
  have oa : Y.2.out a = !Y.2.out (Y.1.rot b) := by rw [← h₂, Y.2.out_edge]
  by_cases hpar : Y.2.out (Y.1.rot a) = Y.2.out a
  · left
    have hparb : Y.2.out (Y.1.rot b) = Y.2.out b := by
      rw [ob, hpar, oa, Bool.not_not]
    have hx : Y.1.orientedState Y.2 a.1 = !Y.1.isOver a :=
      Y.1.orientedState_of_out_rot_eq Y.2 hpar
    have hy : (switched Y a.1).1.orientedState (switched Y a.1).2 b.1 = !Y.1.isOver b :=
      hsw.trans (Y.1.orientedState_of_out_rot_eq Y.2 hparb)
    have f0 : Y.2.out (a.1, a.2 + 2 + 0) = Y.2.out (b.1, b.2 + 0) := by
      rw [add_zero, add_zero]
      exact (Y.2.out_opp a).trans ((congrArg not hpar.symm).trans ob.symm)
    have f1 : Y.2.out (a.1, a.2 + 2 + 1) = Y.2.out (b.1, b.2 + 1) := by
      rw [add_right_comm]
      exact (Y.2.out_opp (Y.1.rot a)).trans ((congrArg not hpar).trans
        ((congrArg not oa).trans (Bool.not_not _)))
    have hout : ∀ k, Y.2.out (a.1, a.2 + 2 + k) = Y.2.out (b.1, b.2 + k) := by
      have k4 : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 0 + 2 ∨ k = 1 + 2 := by decide
      intro k
      rcases k4 k with rfl | rfl | rfl | rfl
      · exact f0
      · exact f1
      · rw [← add_assoc, ← add_assoc]
        exact (Y.2.out_opp (a.1, a.2 + 2 + 0)).trans ((congrArg not f0).trans
          (Y.2.out_opp (b.1, b.2 + 0)).symm)
      · rw [← add_assoc, ← add_assoc]
        exact (Y.2.out_opp (a.1, a.2 + 2 + 1)).trans ((congrArg not f1).trans
          (Y.2.out_opp (b.1, b.2 + 1)).symm)
    exact Y.1.isoCarrying_resolve_of_bigon hab h₁ h₂ hov hx hy Y.2.out hout _ _
      (out_smoothed Y a.1) (out_smoothed (switched Y a.1) b.1)
  · right
    have hparb : Y.2.out (Y.1.rot b) ≠ Y.2.out b := fun h =>
      hpar (by rw [oa, h, ob, Bool.not_not])
    have hx : Y.1.isOver a = Y.1.orientedState Y.2 a.1 :=
      (Y.1.orientedState_of_out_rot_ne Y.2 hpar).symm
    have hy : Y.1.isOver b = (switched Y a.1).1.orientedState (switched Y a.1).2 b.1 :=
      (Y.1.orientedState_of_out_rot_ne Y.2 hparb).symm.trans hsw.symm
    have hxy : (switched Y a.1).1.orientedState (switched Y a.1).2 b.1 =
        !Y.1.orientedState Y.2 a.1 := by
      rw [← hy, ← hx]
      revert hov
      cases Y.1.isOver a <;> cases Y.1.isOver b <;> simp
    exact Y.1.exists_erasesCarrying_of_bigon hY Y.2 hab h₁ h₂ hx hy hxy _ _
      (out_smoothed Y a.1) (out_smoothed (switched Y a.1) b.1)

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
