/-
One diagram that contains both sides of the braid-like third move.
-/
import Canon.Lemmas.Diagram.LensFlip
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeErasure
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodedRealisation
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdLocalCode

/-!
# The ambient diagram of the braid-like third move

Let three crossings `p`, `q`, `r` of a drawn diagram form the braid word `121`.  The two strands
that leave `r` and `q` upwards on the right can be pushed across each other above the triangle.
The diagram so obtained has the word `1212` followed by an inverse letter: two new crossings, a
positive one near the triangle and a negative one beyond it.  The three lowest crossings still
form `121`, the second to the fourth form `212`, and every other arc stays.

* `GlFoam.DrawnDiagram.BigonInsertion`: two drawn diagrams of which the second has such a pair
  of crossings on two arcs of the first.
* `GlFoam.DrawnDiagram.IsCodedBy.exists_bigonInsertion`: it exists above a triangle `121`.
-/

namespace GlFoam

open Diagram

namespace DrawnDiagram

/-- Two crossings, `near` positive and `far` negative, put on the arcs that leave the passages
`x` and `y` of `D`, the first of which comes to `near` from the lower left and the second from
the lower right. -/
structure BigonInsertion (D Dp : DrawnDiagram) (x y : Fin D.numCrossings × Bool) where
  /-- The crossings of the given diagram. -/
  crossing : Fin D.numCrossings ↪ Fin Dp.numCrossings
  /-- The crossing that the two arcs reach first. -/
  near : Fin Dp.numCrossings
  /-- The crossing beyond it. -/
  far : Fin Dp.numCrossings
  /-- The new crossings are two. -/
  near_ne_far : near ≠ far
  /-- They are new. -/
  crossing_ne : ∀ c, crossing c ≠ near ∧ crossing c ≠ far
  /-- There are no other crossings. -/
  eq_or : ∀ d, (∃ c, crossing c = d) ∨ d = near ∨ d = far
  /-- The old crossings keep their signs. -/
  positive_iff : ∀ c, Dp.IsPositive (crossing c) ↔ D.IsPositive c
  /-- The nearer crossing is positive. -/
  near_positive : Dp.IsPositive near
  /-- The crossing beyond it is negative. -/
  far_negative : ¬ Dp.IsPositive far
  /-- The other arcs stay. -/
  arcEnd_map : ∀ z, z ≠ x → z ≠ y →
    Dp.arcEnd (Prod.map crossing id z) = Prod.map crossing id (D.arcEnd z)
  /-- The first arc comes to the nearer crossing from the lower left. -/
  arcEnd_left : Dp.arcEnd (Prod.map crossing id x) = (near, true)
  /-- The second arc comes to it from the lower right. -/
  arcEnd_right : Dp.arcEnd (Prod.map crossing id y) = (near, false)
  /-- The two crossings bound a face with two sides. -/
  arcEnd_near : ∀ l, Dp.arcEnd (near, l) = (far, !l)
  /-- The first arc goes on to its old end. -/
  arcEnd_far_false : Dp.arcEnd (far, false) = Prod.map crossing id (D.arcEnd x)
  /-- The second arc goes on to its old end. -/
  arcEnd_far_true : Dp.arcEnd (far, true) = Prod.map crossing id (D.arcEnd y)
  /-- The corresponding component without crossings. -/
  loop : D.PlainLoop ≃ Dp.PlainLoop

namespace BigonInsertion

variable {D Dp : DrawnDiagram} {x y : Fin D.numCrossings × Bool}
  (m : BigonInsertion D Dp x y)

variable {c : Fin 3 → Fin D.numCrossings} (n : BigonInsertion D Dp (c 2, true) (c 1, true))
  (h : D.IsBraidTriangle true c)

include h

/-- The three lowest crossings form the word `121`. -/
theorem triangle_lower : Dp.IsBraidTriangle true (n.crossing ∘ c) := by
  obtain ⟨h₁, h₂, -⟩ := h.ne
  refine ⟨n.crossing.injective.comp h.injective, ?_, ?_, ?_⟩
  · exact (n.arcEnd_map (c 0, true) (fun e => h₂ (congrArg Prod.fst e))
      fun e => h₁ (congrArg Prod.fst e)).trans (congrArg (Prod.map n.crossing id) h.arc₀₁)
  · exact (n.arcEnd_map (c 1, false) (fun e => Bool.false_ne_true (congrArg Prod.snd e))
      fun e => Bool.false_ne_true (congrArg Prod.snd e)).trans
        (congrArg (Prod.map n.crossing id) h.arc₁₂)
  · exact (n.arcEnd_map (c 0, false) (fun e => Bool.false_ne_true (congrArg Prod.snd e))
      fun e => Bool.false_ne_true (congrArg Prod.snd e)).trans
        (congrArg (Prod.map n.crossing id) h.arc₀₂)

/-- The second, the third and the nearer new crossing form the word `212`. -/
theorem triangle_upper :
    Dp.IsBraidTriangle false ![n.crossing (c 1), n.crossing (c 2), n.near] := by
  obtain ⟨-, -, h₃⟩ := h.ne
  refine ⟨?_, ?_, n.arcEnd_left, n.arcEnd_right⟩
  · intro i j hij
    have e₁ := n.crossing.injective.ne h₃
    have e₂ := (n.crossing_ne (c 1)).1
    have e₃ := (n.crossing_ne (c 2)).1
    fin_cases i <;> fin_cases j <;> simp [e₁, e₁.symm, e₂, e₂.symm, e₃, e₃.symm] at hij ⊢
  · exact (n.arcEnd_map (c 1, false) (fun e => Bool.false_ne_true (congrArg Prod.snd e))
      fun e => Bool.false_ne_true (congrArg Prod.snd e)).trans
        (congrArg (Prod.map n.crossing id) h.arc₁₂)

end BigonInsertion

/-- **The ambient diagram.**  Above a triangle `121` of a diagram with a code the two strands on
the right can be pushed across each other in a drawn diagram. -/
theorem IsCodedBy.exists_bigonInsertion {D : DrawnDiagram} {P : PD} {o : P.Orientation}
    (h : D.IsCodedBy P o) {c : Fin 3 → Fin D.numCrossings} (tri : D.IsBraidTriangle true c) :
    ∃ Dp : DrawnDiagram, (∀ e, Dp.colour e = 1) ∧
      Nonempty (BigonInsertion D Dp (c 2, true) (c 1, true)) := by
  obtain ⟨σ, k, hin, hpos, harc, hloops⟩ := h
  obtain ⟨r, hr⟩ := σ.surjective (c 2)
  obtain ⟨q, hq⟩ := σ.surjective (c 1)
  have hrq : r ≠ q := fun e => tri.ne.2.2 (by rw [← hq, ← hr, e])
  have side : P.edge (P.rot (r, k r)) = (q, k q + 3) := by
    have e := edge_arcEnd harc q false
    rw [hq, show D.arcEnd (c 1, false) = (c 2, false) from tri.arc₁₂, ← hr,
      Equiv.symm_apply_apply] at e
    exact ((congrArg P.edge e).symm.trans (P.edge_edge _))
  have hout : ∀ z l, o.out (z, k z + bif l then 2 else 3) = true := fun z l =>
    (out_inDart hin (z, l)).2
  have turn : ∀ i : ZMod 4, i + 3 + 1 + 2 = i + 2 := by decide
  have hface : ∀ g : P.Dart → ℚ, (∀ d, g (P.rot (P.edge d)) = g d) →
      g (r, k r + 2) = g (P.edge (q, k q + 2)) := fun g hg => by
    have := PD.face_of_edge_rot side g hg
    simpa only [PD.opp, PD.rot, turn] using this
  have hxy : ((r, k r + 2) : P.Dart) ≠ (q, k q + 2) := fun e => hrq (congrArg Prod.fst e)
  let Z := P.insertBigon (r, k r + 2) (q, k q + 2) true hxy hface
  let oZ := P.insertBigonOrientation (r, k r + 2) (q, k q + 2) true hxy hface o
  obtain ⟨Dp, hcol, σ', k', hin', hpos', harc', hloops'⟩ := exists_drawnDiagram_isCodedBy Z oZ
  have kold : ∀ z : P.Crossing, k' z.castSucc.castSucc = k z := fun z =>
    eq_of_out_false oZ _ (hin' _).1 (hin' _).2
      ((PD.insertBigonOrientation_out o (z, k z)).trans (hin z).1)
      ((PD.insertBigonOrientation_out o (z, k z + 1)).trans (hin z).2)
  have olast : ∀ i, oZ.out (Fin.last (P.numCrossings + 1), i) = PD.bigonOut true true i := by
    intro i
    refine (PD.insertBigonOut_last P _ _ o.out i).trans ?_
    rw [show o.out (r, k r + 2) = true from hout r true,
      show o.out (q, k q + 2) = true from hout q true]
  have oinner : ∀ i, oZ.out (liftDart (Fin.last P.numCrossings, i)) =
      PD.bigonOut true true i := by
    intro i
    refine (PD.insertBigonOut_inner P _ _ o.out i).trans ?_
    rw [show o.out (r, k r + 2) = true from hout r true,
      show o.out (q, k q + 2) = true from hout q true]
  have klast : k' (Fin.last (P.numCrossings + 1)) = 0 :=
    eq_of_out_false oZ _ (hin' _).1 (hin' _).2 ((olast 0).trans (by decide))
      ((olast _).trans (by decide))
  have kinner : k' (Fin.last P.numCrossings).castSucc = 0 :=
    eq_of_out_false oZ _ (hin' _).1 (hin' _).2 ((oinner 0).trans (by decide))
      ((oinner _).trans (by decide))
  let f : Fin D.numCrossings → Fin Dp.numCrossings := fun z => σ' (σ.symm z).castSucc.castSucc
  have hold : ∀ z l w i, σ w = i →
      (σ.symm z, k (σ.symm z) + bif l then 2 else 3) = ((w, k w + 2) : P.Dart) →
        (z, l) = (i, true) := by
    intro z l w i hw e
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    simp only at e₁ e₂
    rw [e₁, add_right_inj] at e₂
    refine Prod.ext ((σ.symm_apply_eq.1 e₁).trans hw) ?_
    show l = true
    revert e₂; cases l <;> decide
  -- the dart at which the arc after a passage of `D` ends, seen in the new code
  have hend : ∀ z l,
      liftDart (liftDart (P.edge (σ.symm z, k (σ.symm z) + bif l then 2 else 3))) =
      (((σ.symm (D.arcEnd (z, l)).1).castSucc.castSucc,
        k' (σ.symm (D.arcEnd (z, l)).1).castSucc.castSucc +
          bif (D.arcEnd (z, l)).2 then 0 else 1) : Z.Dart) := by
    intro z l
    rw [kold, edge_arcEnd harc, Equiv.apply_symm_apply]
    rfl
  have hpart : ∀ u v : P.Dart, o.out u = true → o.out v = true → P.edge u ≠ v := by
    intro u v hu hv e
    have := o.out_edge u
    rw [e, hv, hu] at this
    simp at this
  have hne : f (c 2) = σ' r.castSucc.castSucc ∧ f (c 1) = σ' q.castSucc.castSucc := by
    simp [f, ← hr, ← hq]
  refine ⟨Dp, hcol, ⟨{
    crossing := ⟨f, fun z z' e => σ.symm.injective (Fin.castSucc_injective _
      (Fin.castSucc_injective _ (σ'.injective e)))⟩
    near := σ' (Fin.last (P.numCrossings + 1))
    far := σ' (Fin.last P.numCrossings).castSucc
    near_ne_far := σ'.injective.ne (Fin.castSucc_ne_last _).symm
    crossing_ne := fun z => ⟨σ'.injective.ne (Fin.castSucc_ne_last _),
      σ'.injective.ne fun e => Fin.castSucc_ne_last _ (Fin.castSucc_injective _ e)⟩
    eq_or := ?_, positive_iff := ?_, near_positive := ?_, far_negative := ?_, arcEnd_map := ?_,
    arcEnd_left := ?_, arcEnd_right := ?_, arcEnd_near := ?_, arcEnd_far_false := ?_,
    arcEnd_far_true := ?_, loop := (Finite.card_eq.1 ?_).some }⟩⟩
  · intro d
    obtain ⟨d, rfl⟩ := σ'.surjective d
    induction d using Fin.lastCases with
    | last => exact .inr (.inl rfl)
    | cast d =>
      induction d using Fin.lastCases with
      | last => exact .inr (.inr rfl)
      | cast d =>
        exact .inl ⟨σ d, congrArg (fun z => σ' z.castSucc.castSucc) (σ.symm_apply_apply d)⟩
  · intro z
    show Dp.IsPositive (f z) ↔ _
    rw [← hpos', kold, ← σ.apply_symm_apply z, ← hpos, Equiv.symm_apply_apply]
    exact Iff.of_eq (congrArg (· = true)
      (PD.insertBigon_isOver_liftDart P _ _ _ hxy hface (σ.symm z, k (σ.symm z))))
  · rw [← hpos', klast]
    exact PD.insertBigon_isOver_last P _ _ _ hxy hface 0
  · rw [← hpos', kinner]
    exact fun e => Bool.false_ne_true
      ((PD.insertBigon_isOver_inner P _ _ _ hxy hface 0).symm.trans e)
  · intro z hzx hzy
    obtain ⟨z, l⟩ := z
    refine arcEnd_eq_of_edge harc' ?_
    rw [kold]
    refine (PD.insertBigon_edge_liftDart_of_ne P _ _ _ hxy hface
      (d := (σ.symm z, k (σ.symm z) + bif l then 2 else 3)) (fun e => hzx (hold z l r _ hr e))
      (fun e => hzy (hold z l q _ hq e)) (hpart _ _ (hout _ l) (hout r true))
      (hpart _ _ (hout _ l) (hout q true))).trans ?_
    exact hend z l
  · show Dp.arcEnd (f (c 2), true) = _
    rw [hne.1]
    refine arcEnd_eq_of_edge harc' ?_
    rw [kold, klast]
    exact PD.insertBigon_edge_left P _ _ _ hxy hface
  · show Dp.arcEnd (f (c 1), true) = _
    rw [hne.2]
    refine arcEnd_eq_of_edge harc' ?_
    rw [kold, klast]
    exact PD.insertBigon_edge_right P _ _ _ hxy hface
  · intro l
    refine arcEnd_eq_of_edge harc' ?_
    rw [klast, kinner]
    cases l
    · exact PD.insertBigon_edge_last_three P _ _ _ hxy hface
    · exact PD.insertBigon_edge_last_two P _ _ _ hxy hface
  · refine arcEnd_eq_of_edge harc' ?_
    rw [kinner]
    refine (PD.insertBigon_edge_inner_three P _ _ _ hxy hface).trans ?_
    have h₀ : P.edge (r, k r + 2) ≠ (q, k q + 2) := hpart _ _ (hout r true) (hout q true)
    rw [if_neg h₀, ← hr]
    have := hend (σ r) true
    rw [Equiv.symm_apply_apply] at this
    exact this
  · refine arcEnd_eq_of_edge harc' ?_
    rw [kinner]
    refine (PD.insertBigon_edge_inner_two P _ _ _ hxy hface).trans ?_
    have h₀ : P.edge (q, k q + 2) ≠ (r, k r + 2) := hpart _ _ (hout q true) (hout r true)
    rw [if_neg h₀, ← hq]
    have := hend (σ q) true
    rw [Equiv.symm_apply_apply] at this
    exact this
  · rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← hloops, ← hloops']

end DrawnDiagram

end GlFoam
