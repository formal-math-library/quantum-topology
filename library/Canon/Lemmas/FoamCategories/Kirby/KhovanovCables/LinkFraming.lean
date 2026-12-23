/-
The framings and linking numbers of tangle diagrams without ends on plane diagrams of their links.
-/
import Canon.FoamCategories.Kirby.Framing
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.FlatResolution
import Canon.Lemmas.Diagram.PresentsSelfWrithe
import Canon.Lemmas.Diagram.SlicedDarts
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.LinkDiagram
import Canon.Lemmas.FoamCategories.Sl2.SmoothedWord

/-!
# The framing of a link diagram

A framed tangle diagram without ends draws a link.  The framing of a component is the signed number
of its self-crossings in the plane diagram of the link, so it is the framing by the vertical vector.
The linking number of two components is that of the link.

## Main results

* `FoamCat.FramedTangle.finsum_overCrossings_eq_framing`: the self-crossings of a component.
* `FoamCat.FramedTangle.IsDiagramOf.linkingNumber_eq`: the linking number of two components.
-/

open Diagram Diagram.Layered Diagram.Sliced
open scoped Manifold
open CautisKamnitzer (layerRow elementaryPiece IsTanglePath)

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- Without their names the layers of a diagram still fit together. -/
theorem isTanglePath_dropNames : ∀ {ls : List (TangleLayer r)} {u v : List (TangleStrand r)},
    IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim u ls v →
      IsTanglePath (u.map Prod.snd) (ls.map TangleLayer.dropNames) (v.map Prod.snd)
  | [], _, _, h => congrArg (List.map Prod.snd) h
  | l :: ls, _, v, h => by
    obtain ⟨rfl, h⟩ := h
    have h' := isTanglePath_dropNames h
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    all_goals
      refine ⟨?_, ?_⟩
      · simp [TangleLayer.dropNames, Layer.dom, Piece.dom, Piece.cap, Piece.cup, Piece.cross,
          TangleStrand.reverse, CautisKamnitzer.opposite]
      · simpa [TangleLayer.dropNames, Layer.cod, Piece.cod, Piece.cap, Piece.cup, Piece.cross,
          TangleStrand.reverse, CautisKamnitzer.opposite] using h'

namespace FramedTangle

variable (T : FramedTangle r [] [])

/-- The rows of a diagram without ends are a closed sliced word. -/
theorem isSliced_rows : IsSliced T.rows 0 0 := by
  have h := CautisKamnitzer.FlatResolution.isSliced_map_layerRow (isTanglePath_dropNames T.isPath)
  rwa [List.map_map] at h

/-- A row is that of a layer. -/
theorem exists_layer_of_getElem?_rows {i : ℕ} {s : List Elementary} (h : T.rows[i]? = some s) :
    ∃ j l, i + j + 1 = T.layers.length ∧ T.layers[j]? = some l ∧
      s = layerRow (TangleLayer.dropNames l) := by
  obtain ⟨hi, hs⟩ := List.getElem?_eq_some_iff.1 h
  simp only [rows, List.length_reverse, List.length_map] at hi
  rw [show T.rows[i] = layerRow (TangleLayer.dropNames (T.layers[T.layers.length - 1 - i])) by
    simp [rows, List.getElem_reverse]] at hs
  exact ⟨T.layers.length - 1 - i, _, by omega, List.getElem?_eq_getElem _, hs.symm⟩

/-- The row of a layer. -/
theorem getElem?_rows {i j : ℕ} {l : TangleLayer r} (hij : i + j + 1 = T.layers.length)
    (h : T.layers[j]? = some l) : T.rows[i]? = some (layerRow (TangleLayer.dropNames l)) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [rows, List.getElem?_reverse (by simp; omega), List.getElem?_map, List.length_map,
    show T.layers.length - 1 - i = j by omega, List.getElem?_eq_getElem hj]
  rfl

/-- Every crossing of the rows is the crossing of a layer. -/
theorem exists_layer_of_crossing (c : Fin ((dartEnds T.rows).length / 4)) :
    ∃ i j p x y o q, i + j + 1 = T.layers.length ∧
      T.layers[j]? = some (p, .cross x y o, q) ∧
      isNegEnd T.rows (dartEnd T.rows (c, 0)) = !o ∧
      dartEnd T.rows (c, 0) = (i, false, p.length) ∧
      dartEnd T.rows (c, 2) = (i, true, p.length + 1) ∧
      dartEnd T.rows (c, 3) = (i, true, p.length) := by
  obtain ⟨i, s₁, e, s₂, hrow, he, h0, -, h2, h3⟩ := exists_piece_dartEnd c
  obtain ⟨j, l, hij, hl, hs⟩ := T.exists_layer_of_getElem?_rows hrow
  have hid : ∀ m, e ∉ List.replicate m Elementary.id := fun m h => by
    rw [List.eq_of_mem_replicate h] at he
    exact Bool.false_ne_true he
  rw [layerRow] at hs
  obtain ⟨hs1, hs2, -⟩ := (List.append_cons_inj_of_notMem (hid _) (hid _)).1 hs.symm
  have hp : ∀ b, simpleEnds s₁ b = l.1.length := fun b => by
    rw [← hs1]
    simp [simpleEnds, Elementary.ends, TangleLayer.dropNames]
  have hneg : isNegEnd T.rows (dartEnd T.rows (c, 0)) = decide (e = .crossNeg) := by
    have h := pieceAt_eq T.rows i s₁ s₂ e hrow false 0 (by cases e <;> simp_all [Elementary.ends,
      Elementary.isCross])
    rw [h0, isNegEnd, ← Nat.add_zero (simpleEnds s₁ false), h]
    cases e <;> rfl
  rw [hp] at h0 h2 h3
  obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
  · exact f.elim
  · rw [← hs2] at he
    exact absurd he Bool.false_ne_true
  · rw [← hs2] at he
    exact absurd he Bool.false_ne_true
  · refine ⟨i, j, p, x, y, o, q, hij, hl, hneg.trans ?_, h0, h2, h3⟩
    rw [← hs2]
    cases o <;> rfl

/-- The crossings of the rows between components that satisfy a condition and those of the layers
have the same signed number. -/
theorem sum_sign_eq_crossingSum {o : (Sliced.toPD T.rows).Orientation} {D : PlaneDiagram r}
    {comp : (Sliced.toPD T.rows).Dart → Fin r} {par : (Sliced.toPD T.rows).Dart → ℝ}
    (hm : (Sliced.toPD T.rows).IsMarking o D comp par)
    (hc : ∀ c i, let g := (Sliced.dartEnds T.rows).getD (4 * c.val + i.val) (0, false, 0)
      ∃ up : Bool, T.strandAtEnd g = some (some (comp (c, i)), up) ∧
        o.out (c, i) = (g.2.1 == up)) (Q : Option (Fin r) → Option (Fin r) → Prop)
    [DecidableRel Q] :
    ∑ c with Q (some (comp (c, 0))) (some (comp (c, 1))), (Sliced.toPD T.rows).sign o c =
      crossingSum Q T.layers := by
  generalize hP : Sliced.toPD T.rows = P at o comp par hm hc
  obtain rfl : P = wordPD T.rows T.isSliced_rows := hP.symm.trans (toPD_eq_wordPD _)
  rw [Finset.sum_filter, crossingSum, ← Fin.sum_univ_fun_getElem]
  -- every crossing of the rows and the contribution of its layer
  have key : ∀ c : (wordPD T.rows T.isSliced_rows).Crossing, ∃ (j : Fin T.layers.length)
      (p : List (TangleStrand r)) (x y : TangleStrand r) (b : Bool) (q : List (TangleStrand r)),
      (dartEnd T.rows (c, 0)).1 + j.val + 1 = T.layers.length ∧
      T.layers[j] = (p, .cross x y b, q) ∧ (dartEnd T.rows (c, 0)).2 = (false, p.length) ∧
      x.1 = some (comp (c, 0)) ∧ y.1 = some (comp (c, 1)) ∧
      (wordPD T.rows T.isSliced_rows).sign o c = crossingSign x y b := by
    intro c
    obtain ⟨i, j, p, x, y, b, q, hij, hl, hneg, h0, h2, h3⟩ := T.exists_layer_of_crossing c
    obtain ⟨hj, hl⟩ := List.getElem?_eq_some_iff.1 hl
    have hlevel : ∀ a, T.strandAtEnd (i, true, a) = (p ++ [y, x] ++ q)[a]? := fun a => by
      rw [strandAtEnd, if_pos rfl, show T.layers.length - i = j + 1 by omega, levelWord,
        List.getElem?_eq_getElem hj, hl]
      rfl
    obtain ⟨u, hu, hu'⟩ := hc c 2
    obtain ⟨v, hv, hv'⟩ := hc c 3
    change T.strandAtEnd (dartEnd T.rows (c, 2)) = _ at hu
    change T.strandAtEnd (dartEnd T.rows (c, 3)) = _ at hv
    change o.out (c, 2) = ((dartEnd T.rows (c, 2)).2.1 == u) at hu'
    change o.out (c, 3) = ((dartEnd T.rows (c, 3)).2.1 == v) at hv'
    rw [h2, hlevel] at hu
    rw [h3, hlevel] at hv
    rw [h2] at hu'
    rw [h3] at hv'
    have hx : x = (some (comp (c, 2)), u) := by simpa using hu
    have hy : y = (some (comp (c, 3)), v) := by simpa using hv
    have h02 : comp (c, 2) = comp (c, 0) := (hm.1 (c, 0)).1
    have h13 : comp (c, 3) = comp (c, 1) := (hm.1 (c, 1)).1
    refine ⟨⟨j, hj⟩, p, x, y, b, q, by rw [h0]; exact hij, hl, by rw [h0], by rw [hx, h02],
      by rw [hy, h13], ?_⟩
    have ho0 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
    have ho1 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
    have hodd : (wordPD T.rows T.isSliced_rows).oddOver c = !b := by
      rw [← hneg]
      simp [PD.oddOver, PD.overOfOdd, dartEnd]
    rw [PD.sign, hodd, crossingSign, hx, hy]
    rw [ho0] at hu'
    rw [ho1] at hv'
    revert hu' hv'
    cases o.out (c, 0) <;> cases o.out (c, 1) <;> cases u <;> cases v <;> cases b <;> simp
  choose j p x y b q hj hl hend hx hy hs using key
  simp only [Fin.getElem_fin] at hl
  have hterm : ∀ c, (if Q (some (comp (c, 0))) (some (comp (c, 1))) then
      (wordPD T.rows T.isSliced_rows).sign o c else 0) =
        match T.layers[(j c).val].2.1 with
        | .inr (.inr (.inr (x, y, b))) => if Q x.1 y.1 then crossingSign x y b else 0
        | _ => 0 := fun c => by
    rw [hl c, hs, ← hx c, ← hy c]
    rfl
  refine Finset.sum_bij_ne_zero (fun c _ _ => j c) (fun _ _ _ => Finset.mem_univ _)
    (fun c _ _ c' _ _ h => ?_) (fun l _ hne => ?_) fun c _ _ => hterm c
  · have h1 := hj c
    have h2 := hj c'
    have h3 := hl c
    rw [h, hl c'] at h3
    have h4 : dartEnd T.rows (c, 0) = dartEnd T.rows (c', 0) :=
      Prod.ext (by rw [h] at h1; omega) (by rw [hend, hend, (Prod.mk.inj h3).1])
    exact (Prod.mk.inj (dartEnd_injective h4)).1
  · obtain ⟨c, hc⟩ : ∃ c, j c = l := by
      have hrow := T.getElem?_rows (i := T.layers.length - 1 - l.val) (by omega)
        (List.getElem?_eq_getElem l.isLt)
      rcases hq : T.layers[l.val] with ⟨p', f | z | z | ⟨z, z', b'⟩, q'⟩
      · exact f.elim
      · simp [hq] at hne
      · simp [hq] at hne
      · rw [hq] at hrow
        obtain ⟨c, hc, -⟩ := exists_crossing_dartEnd hrow (by cases b' <;> rfl)
        refine ⟨c, Fin.ext ?_⟩
        have := hj c
        rw [hc] at this
        dsimp only at this
        omega
    subst hc
    exact ⟨c, Finset.mem_univ _, (hterm c).trans_ne hne, rfl⟩

/-- **The framing of a component** is the signed number of its self-crossings in the plane diagram
off which the rows are read. -/
theorem finsum_overCrossings_eq_framing {o : (Sliced.toPD T.rows).Orientation} {D : PlaneDiagram r}
    {comp : (Sliced.toPD T.rows).Dart → Fin r} {par : (Sliced.toPD T.rows).Dart → ℝ}
    (hm : (Sliced.toPD T.rows).IsMarking o D comp par)
    (hc : ∀ c i, let g := (Sliced.dartEnds T.rows).getD (4 * c.val + i.val) (0, false, 0)
      ∃ up : Bool, T.strandAtEnd g = some (some (comp (c, i)), up) ∧
        o.out (c, i) = (g.2.1 == up)) (i : Fin r) :
    ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p = T.framing i := by
  rw [← hm.sum_sign_self i, framing, ← T.sum_sign_eq_crossingSum hm hc]
  simp only [Option.some_inj]

variable {T}

/-- **The linking number of two components** of a diagram is the linking number of these components
in every link that the diagram draws. -/
theorem IsDiagramOf.linkingNumber_eq {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}
    (hT : T.IsDiagramOf L) {i j : Fin r} (hij : i ≠ j) :
    T.linkingNumber i j = L.linkingNumber i j := by
  obtain ⟨o, D, comp, par, hm, ⟨L', hL, hD⟩, hc⟩ := hT
  rw [linkingNumber, if_neg hij, ← T.sum_sign_eq_crossingSum hm hc, hL.linkingNumber_eq i j]
  simp only [Option.some_inj]
  rw [hm.sum_sign_pair hij, ← hD.two_mul_linkingNumber_eq hij]
  simp

end FramedTangle

end FoamCat

end
