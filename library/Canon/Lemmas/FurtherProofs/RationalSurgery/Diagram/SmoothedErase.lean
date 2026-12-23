/-
A curl and a face with two sides of an oriented link diagram survive a crossing change and a
smoothing elsewhere.
-/
import Canon.Lemmas.Diagram.ResolveMoves
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.DescentValue

/-!
# A curl and a face with two sides after a crossing change or a smoothing elsewhere

Let the oriented diagram `X` be the oriented diagram `Y` with a curl or a face with two sides
erased.  A crossing `y` of `Y` away from the curl or the face comes from a crossing `x` of `X`
of the same sign; `Y` with `y` changed is `X` with `x` changed and the curl or the face added,
and the smoothing of `Y` at `y` that respects the orientation is the smoothing of `X` at `x`
with the curl or the face added.  This is what makes an induction on the number of crossings
pass from the two diagrams of a first or second Reidemeister move to the diagrams of the skein
relation at a crossing away from the move.

## Main results

* `LinkPoly.Descent.erasesCarrying_switched_smoothed`: the common statement, for a diagram with
  the crossings of any list erased.
* `LinkPoly.Descent.curl_switched_smoothed`: a curl.
* `LinkPoly.Descent.bigon_switched_smoothed`: a face with two sides.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

namespace Descent

open _root_.Diagram PD

/-- Two crossings of oriented diagrams with the same sign are smoothed in the same way by the
smoothings that respect the orientations. -/
theorem orientedState_eq_of_sign_eq {D D' : PD} (o : D.Orientation) (o' : D'.Orientation)
    {c : D.Crossing} {c' : D'.Crossing} (h : D'.sign o' c' = D.sign o c) :
    D'.orientedState o' c' = D.orientedState o c := by
  have key : ∀ p q p' q' : Bool, (if (p' != q') = true then (1 : ℤ) else -1) =
      (if (p != q) = true then (1 : ℤ) else -1) → (p' == q') = (p == q) := by decide
  rw [D'.orientedState_apply o' c', D.orientedState_apply o c]
  exact key _ _ _ _ h

/-- **Erased crossings survive a crossing change and a smoothing elsewhere.**  Let `X` be the
oriented diagram `Y` with the crossings of the list `cs` erased, by the relabelling `f`, `r`,
which carries directions to directions, and let `x` be a crossing of `X`.  Then `x` and `f x` have
the same sign; `X` with `x` changed is `Y` with `f x` changed and the same crossings erased; and
the smoothing of `X` at `x` is the smoothing of `Y` at `f x` with the crossings erased that come
from those of the list. -/
theorem erasesCarrying_switched_smoothed {X Y : Σ D : PD, D.Orientation}
    {cs : List Y.1.Crossing} {f : X.1.Crossing → Y.1.Crossing} {r : X.1.Crossing → ZMod 4}
    (hvia : Y.1.ErasesVia cs X.1 f r) (hdir : ∀ x i, Y.2.out (f x, i + r x) = X.2.out (x, i))
    (x : X.1.Crossing) :
    X.1.sign X.2 x = Y.1.sign Y.2 (f x) ∧
      (switched Y (f x)).1.ErasesCarrying cs (switched X x).1 (switched Y (f x)).2.out
        (switched X x).2.out ∧
      ∀ cs₁ : List (smoothed Y (f x)).1.Crossing, cs₁.map (skip (f x)) = cs →
        (smoothed Y (f x)).1.ErasesCarrying cs₁ (smoothed X x).1 (smoothed Y (f x)).2.out
          (smoothed X x).2.out := by
  have hs : Y.1.sign Y.2 (f x) = X.1.sign X.2 x :=
    sign_eq_of_dart_eq X.2 Y.2 x (f x) (r x) (fun i => hvia.2.2.2.2 x i) fun i => hdir x i
  refine ⟨hs.symm, ⟨f, r, hvia.crossingChange x, hdir⟩, fun cs₁ hcs₁ => ?_⟩
  have key : ∀ (b' : Bool) (oY : (Y.1.resolve (f x) b').Orientation),
      b' = X.1.orientedState X.2 x → Y.2.IsInduced (f x) b' oY →
      ∀ cs₁ : List (Y.1.resolve (f x) b').Crossing, cs₁.map (skip (f x)) = cs →
        (Y.1.resolve (f x) b').ErasesCarrying cs₁ (smoothed X x).1 oY.out
          (smoothed X x).2.out := by
    intro b' oY hb hoY cs₁ hcs₁
    subst hb
    have h1 := hvia.resolve_carrying hdir x (X.1.orientedState X.2 x) hcs₁
    have e1 : oY.out = fun z => Y.2.out (Y.1.resolveDart (f x) (X.1.orientedState X.2 x) z) :=
      funext hoY.1
    have e2 : (smoothed X x).2.out =
        fun z => X.2.out (X.1.resolveDart x (X.1.orientedState X.2 x) z) :=
      funext (isInduced_smoothed X x).1
    rw [e1, e2]
    exact h1
  exact key _ _ (orientedState_eq_of_sign_eq X.2 Y.2 hs) (isInduced_smoothed Y (f x)) cs₁ hcs₁

/-- **A curl survives a crossing change and a smoothing elsewhere.**  If the oriented diagram `X`
is the oriented diagram `Y` with the curl at the dart `d` erased and `y` is another crossing of
`Y`, then `y` comes from a crossing `x` of `X` of the same sign; `X` with `x` changed is `Y` with
`y` changed and the curl erased; and the smoothing of `Y` at `y` has a curl whose erasure gives
the smoothing of `X` at `x`. -/
theorem curl_switched_smoothed {X Y : Σ D : PD, D.Orientation} {d : Y.1.Dart}
    (hd : Y.1.edge d = Y.1.rot d) (he : Y.1.ErasesCarrying [d.1] X.1 Y.2.out X.2.out)
    (y : Y.1.Crossing) (hy : y ≠ d.1) :
    ∃ x : X.1.Crossing, X.1.sign X.2 x = Y.1.sign Y.2 y ∧
      (switched Y y).1.ErasesCarrying [d.1] (switched X x).1 (switched Y y).2.out
        (switched X x).2.out ∧
      ∃ d' : (smoothed Y y).1.Dart, (smoothed Y y).1.edge d' = (smoothed Y y).1.rot d' ∧
        (smoothed Y y).1.ErasesCarrying [d'.1] (smoothed X x).1 (smoothed Y y).2.out
          (smoothed X x).2.out := by
  obtain ⟨f, r, hvia, hdir⟩ := he
  obtain ⟨x, rfl⟩ := hvia.exists_eq_of_notMem (y := y) fun h => hy (List.mem_singleton.mp h)
  obtain ⟨hs, hsw, hsm⟩ := erasesCarrying_switched_smoothed hvia hdir x
  have hd1 : skip (f x) (unskip (f x) d.1 (Ne.symm hy)) = d.1 := skip_unskip _ _ _
  refine ⟨x, hs, hsw, (unskip (f x) d.1 (Ne.symm hy), d.2), ?_,
    hsm [unskip (f x) d.1 (Ne.symm hy)] (congrArg (fun c => [c]) hd1)⟩
  have hd' : Y.1.resolveDart (f x) (Y.1.orientedState Y.2 (f x))
      (unskip (f x) d.1 (Ne.symm hy), d.2) = d := Prod.ext hd1 rfl
  apply Y.1.resolveDart_injective (f x) (Y.1.orientedState Y.2 (f x))
  have h1 := Y.1.resolveDart_edge_of_ne (f x) (Y.1.orientedState Y.2 (f x))
    (unskip (f x) d.1 (Ne.symm hy), d.2) (by rw [hd', hd]; exact Ne.symm hy)
  rw [hd', hd] at h1
  exact h1.trans (congrArg Y.1.rot hd'.symm)

/-- **A face with two sides survives a crossing change and a smoothing elsewhere.**  If the
oriented diagram `X` is the oriented diagram `Y` with the two crossings of a face with two sides,
one strand passing over the other, erased and `y` is another crossing of `Y`, then `y` comes from
a crossing `x` of `X` of the same sign; `X` with `x` changed is `Y` with `y` changed and the two
crossings erased; and the smoothing of `Y` at `y` has such a face whose erasure gives the
smoothing of `X` at `x`. -/
theorem bigon_switched_smoothed {X Y : Σ D : PD, D.Orientation} {a b : Y.1.Dart}
    (hab : a.1 ≠ b.1) (h₁ : Y.1.edge (Y.1.rot a) = b) (h₂ : Y.1.edge (Y.1.rot b) = a)
    (hov : Y.1.isOver a ≠ Y.1.isOver b)
    (he : Y.1.ErasesCarrying [a.1, b.1] X.1 Y.2.out X.2.out)
    (y : Y.1.Crossing) (hya : y ≠ a.1) (hyb : y ≠ b.1) :
    ∃ x : X.1.Crossing, X.1.sign X.2 x = Y.1.sign Y.2 y ∧
      (switched Y y).1.ErasesCarrying [a.1, b.1] (switched X x).1 (switched Y y).2.out
        (switched X x).2.out ∧
      ∃ a' b' : (smoothed Y y).1.Dart, a'.1 ≠ b'.1 ∧
        (smoothed Y y).1.edge ((smoothed Y y).1.rot a') = b' ∧
        (smoothed Y y).1.edge ((smoothed Y y).1.rot b') = a' ∧
        (smoothed Y y).1.isOver a' ≠ (smoothed Y y).1.isOver b' ∧
        (smoothed Y y).1.ErasesCarrying [a'.1, b'.1] (smoothed X x).1 (smoothed Y y).2.out
          (smoothed X x).2.out := by
  obtain ⟨f, r, hvia, hdir⟩ := he
  obtain ⟨x, rfl⟩ := hvia.exists_eq_of_notMem (y := y) fun h => by
    rcases List.mem_cons.mp h with h | h
    · exact hya h
    · exact hyb (List.mem_singleton.mp h)
  obtain ⟨hs, hsw, hsm⟩ := erasesCarrying_switched_smoothed hvia hdir x
  have ha1 : skip (f x) (unskip (f x) a.1 (Ne.symm hya)) = a.1 := skip_unskip _ _ _
  have hb1 : skip (f x) (unskip (f x) b.1 (Ne.symm hyb)) = b.1 := skip_unskip _ _ _
  have ha' : Y.1.resolveDart (f x) (Y.1.orientedState Y.2 (f x))
      (unskip (f x) a.1 (Ne.symm hya), a.2) = a := Prod.ext ha1 rfl
  have hb' : Y.1.resolveDart (f x) (Y.1.orientedState Y.2 (f x))
      (unskip (f x) b.1 (Ne.symm hyb), b.2) = b := Prod.ext hb1 rfl
  refine ⟨x, hs, hsw, (unskip (f x) a.1 (Ne.symm hya), a.2),
    (unskip (f x) b.1 (Ne.symm hyb), b.2), ?_, ?_, ?_, ?_,
    hsm [unskip (f x) a.1 (Ne.symm hya), unskip (f x) b.1 (Ne.symm hyb)]
      (congrArg₂ (fun c c' => [c, c']) ha1 hb1)⟩
  · intro h
    exact hab (ha1.symm.trans ((congrArg (skip (f x)) h).trans hb1))
  · apply Y.1.resolveDart_injective (f x) (Y.1.orientedState Y.2 (f x))
    have h1 := Y.1.resolveDart_edge_of_ne (f x) (Y.1.orientedState Y.2 (f x))
      ((smoothed Y (f x)).1.rot (unskip (f x) a.1 (Ne.symm hya), a.2))
      (by
        rw [show Y.1.resolveDart (f x) (Y.1.orientedState Y.2 (f x))
          ((smoothed Y (f x)).1.rot (unskip (f x) a.1 (Ne.symm hya), a.2)) = Y.1.rot a from
          congrArg Y.1.rot ha', h₁]
        exact Ne.symm hyb)
    rw [show Y.1.resolveDart (f x) (Y.1.orientedState Y.2 (f x))
      ((smoothed Y (f x)).1.rot (unskip (f x) a.1 (Ne.symm hya), a.2)) = Y.1.rot a from
      congrArg Y.1.rot ha', h₁] at h1
    exact h1.trans hb'.symm
  · apply Y.1.resolveDart_injective (f x) (Y.1.orientedState Y.2 (f x))
    have h1 := Y.1.resolveDart_edge_of_ne (f x) (Y.1.orientedState Y.2 (f x))
      ((smoothed Y (f x)).1.rot (unskip (f x) b.1 (Ne.symm hyb), b.2))
      (by
        rw [show Y.1.resolveDart (f x) (Y.1.orientedState Y.2 (f x))
          ((smoothed Y (f x)).1.rot (unskip (f x) b.1 (Ne.symm hyb), b.2)) = Y.1.rot b from
          congrArg Y.1.rot hb', h₂]
        exact Ne.symm hya)
    rw [show Y.1.resolveDart (f x) (Y.1.orientedState Y.2 (f x))
      ((smoothed Y (f x)).1.rot (unskip (f x) b.1 (Ne.symm hyb), b.2)) = Y.1.rot b from
      congrArg Y.1.rot hb', h₂] at h1
    exact h1.trans ha'.symm
  · have e1 : (smoothed Y (f x)).1.isOver (unskip (f x) a.1 (Ne.symm hya), a.2) = Y.1.isOver a :=
      congrArg Y.1.isOver ha'
    have e2 : (smoothed Y (f x)).1.isOver (unskip (f x) b.1 (Ne.symm hyb), b.2) = Y.1.isOver b :=
      congrArg Y.1.isOver hb'
    rw [e1, e2]
    exact hov

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
