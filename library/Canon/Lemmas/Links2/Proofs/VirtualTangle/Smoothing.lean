import Canon.Bridge.Proofs.Diagram.TangleCode
import Canon.Lemmas.Tangle.LinkCode
import Canon.Tangle.KauffmanBracket

/-!
# The smoothings of the crossings of a tangle code

A state of a tangle code `Canon.UnorientedVirtualTangleDiagram b` is the set `B` of the crossings
that get the `B`-smoothing, and `smoothPartner B` joins the four slots of every crossing in pairs.
Officially the crossings of a link diagram are smoothed by `Diagram.PD.smooth`.  The two agree at
every crossing of every code, virtual codes and codes with ends included.

## Main results

* `Published2.Links.VirtualTangle.smoothPartner_eq_iff`: two slots of a crossing are joined in a
  state exactly when the official smoothing joins the corresponding ends at a crossing of a link
  diagram, the over strands lying on corresponding ends.
* `Published2.Links.VirtualTangle.placeMap_smoothPartner`: for the code of a plane tangle diagram.
* `Published2.Links.VirtualTangle.placeMap_smoothPartner_ofLinkCode`: for the code of a link
  diagram.
-/

open Canon Sum

namespace Published2.Links.VirtualTangle

variable {a b : ℕ}

/-- The two smoothings of one crossing: the slots `1` and `3` lie on the over strand, and the arcs
turn counterclockwise from it in the `B`-smoothing and clockwise in the `A`-smoothing. -/
theorem smoothPartner_inl (D : UnorientedVirtualTangleDiagram b) (B : Finset (Fin D.numCrossings))
    (c : Fin D.numCrossings) (i : Fin 4) :
    D.smoothPartner B (inl (c, i)) =
      inl (c, if decide (i = 1 ∨ i = 3) = decide (c ∈ B) then i + 1 else i - 1) := by
  have key : ∀ (t : Bool) (i : Fin 4), (if t = true then (![3, 2, 1, 0] : Fin 4 → Fin 4) i
      else (![1, 0, 3, 2] : Fin 4 → Fin 4) i) =
        if decide (i = 1 ∨ i = 3) = t then i + 1 else i - 1 := by decide
  refine congrArg (fun j => inl (c, j)) (Eq.trans ?_ (key (decide (c ∈ B)) i))
  exact if_congr decide_eq_true_iff.symm rfl rfl

/-- **The smoothings agree** at every crossing of every tangle code: number the ends at a crossing
`c'` of a link diagram such that the over strand runs through the ends `1 + k` and `3 + k`, and
smooth the crossings `c` and `c'` in the same way.  Then the slots `i` and `j` of the crossing `c`
are joined exactly when the ends `i + k` and `j + k` at `c'` are. -/
theorem smoothPartner_eq_iff (D : UnorientedVirtualTangleDiagram b)
    (B : Finset (Fin D.numCrossings)) (P : Diagram.PD) (s : P.State) {c : Fin D.numCrossings}
    {c' : P.Crossing} (h : s c' = true ↔ c ∈ B) {k : ZMod 4} (hk : P.isOver (c', 1 + k) = true)
    (i j : Fin 4) :
    D.smoothPartner B (inl (c, i)) = inl (c, j) ↔
      P.smooth s (c', (ZMod.finEquiv 4) i + k) = (c', (ZMod.finEquiv 4) j + k) := by
  have hs : s c' = decide (c ∈ B) := by
    cases hs : s c' <;> simp_all
  rw [smoothPartner_inl, Diagram.PD.smooth, P.isOver_eq, hs]
  rw [P.isOver_eq] at hk
  have key : ∀ (t o : Bool) (k : ZMod 4) (i j : Fin 4), (decide (1 + k = 1 ∨ 1 + k = 3) == o) = true →
      ((if decide (i = 1 ∨ i = 3) = t then i + 1 else i - 1) = j ↔
        (if (decide ((ZMod.finEquiv 4) i + k = 1 ∨ (ZMod.finEquiv 4) i + k = 3) == o) = t
          then (ZMod.finEquiv 4) i + k + 1 else (ZMod.finEquiv 4) i + k - 1) =
            (ZMod.finEquiv 4) j + k) := by decide
  have key' := key (decide (c ∈ B)) (P.oddOver c') k i j hk
  simp only [inl.injEq, Prod.mk.injEq, true_and, key']
  split_ifs <;> simp

/-- For the code of a plane tangle diagram the smoothing in the state `B` is the official one for
the resolution that is `true` on `B`: the names of the ends carry one to the other. -/
theorem placeMap_smoothPartner (T : TangleB.PD a b) (B : Finset T.Crossing)
    {x : T.Crossing × Fin 4} {y : T.Crossing × ZMod 4} (h : T.placeMap (inl x) = inl y) :
    T.placeMap (T.toUnoriented.smoothPartner B (inl x)) =
      inl (T.smooth (fun c => decide (c ∈ B)) y) := by
  obtain rfl : (x.1, (ZMod.finEquiv 4) x.2 + T.slotShift x.1) = y := inl_injective h
  obtain ⟨c, i⟩ := x
  have key : ∀ (t o : Bool) (i : Fin 4),
      (ZMod.finEquiv 4) (if decide (i = 1 ∨ i = 3) = t then i + 1 else i - 1) +
          (if o = true then 0 else 1) =
        if (decide ((ZMod.finEquiv 4) i + (if o = true then 0 else 1) = 1 ∨
            (ZMod.finEquiv 4) i + (if o = true then 0 else 1) = 3) == o) = t
          then (ZMod.finEquiv 4) i + (if o = true then 0 else 1) + 1
          else (ZMod.finEquiv 4) i + (if o = true then 0 else 1) - 1 := by decide
  refine (congrArg T.placeMap (smoothPartner_inl T.toUnoriented B c i)).trans
    (congrArg inl ?_)
  exact (congrArg (Prod.mk c) (key (decide (c ∈ B)) (T.oddOver c) i)).trans
    (apply_ite (Prod.mk c) _ _ _)

/-- For the code of a link diagram `P`, as a tangle code without ends, the smoothing in the state
`B` is `Diagram.PD.smooth` for the state of `P` that is `true` on `B`. -/
theorem placeMap_smoothPartner_ofLinkCode (P : Diagram.PD) (B : Finset P.Crossing)
    {x : P.Crossing × Fin 4} {y : P.Dart}
    (h : (TangleB.PD.ofLinkCode P).placeMap (inl x) = inl y) :
    (TangleB.PD.ofLinkCode P).placeMap
        ((TangleB.PD.ofLinkCode P).toUnoriented.smoothPartner B (inl x)) =
      inl (P.smooth (fun c => decide (c ∈ B)) y) := by
  refine (placeMap_smoothPartner _ B h).trans (congrArg inl ?_)
  simp only [TangleB.PD.smooth, Diagram.PD.smooth, TangleB.PD.isOver, P.isOver_eq]
  rfl

end Published2.Links.VirtualTangle
