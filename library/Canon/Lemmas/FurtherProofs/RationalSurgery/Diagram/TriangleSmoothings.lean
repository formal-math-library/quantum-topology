/-
Lemma file: the smoothing that cuts a corner of a triangle off, before and after the move.
-/
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.BigonSmoothings
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.SmoothedFlip
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.TriangleSmoothingIso
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.SmoothingComponents

/-!
# Cutting a corner of a triangle off, before and after the third Reidemeister move

Let `a`, `b`, `c` be the corners of a triangle of a planar diagram code, at three different
crossings.  One of the two smoothings of the crossing of `a` joins `a` to the next dart and so
cuts the corner off: in the smoothed code the two other sides of the triangle bound a face with
two sides.  The third Reidemeister move across the triangle replaces the arcs of the code by
their images under the exchange of passages `Diagram.PD.trianglePerm`; afterwards the triangle
has the opposite darts as its corners, and the same smoothing cuts its corner off again.

This file shows that the two smoothed codes become one and the same planar code when the two
crossings of their faces with two sides are erased (two second Reidemeister moves), by the same
relabelling of the crossings.

The arcs after the move enter as a function `e₂` with the equation that says what they are, so
that the statements apply to `Diagram.PD.flipTriangle` and to any other way of writing the code
after the move.

## Main statements

* `Diagram.detach_triangle_corner`: for any pairing of points, the six cuts of the corner and
  of the two other strands agree, away from the triangle, with three cuts of outer darts.
* `Diagram.PD.resolve_triangle_bigon`: the face with two sides after the corner is cut off.
* `Diagram.PD.conj_trianglePerm_rot_opp`: the triangle after the move.
* `Diagram.PD.numCircles_conj_trianglePerm`: a state that cuts the corner at `a` off and passes
  between the strands at the two other corners has as many circles after the move as before.
* `Diagram.PD.straightened_resolve_conj_trianglePerm`: the two smoothed codes, with the two
  strands pulled straight, pair the remaining darts in the same way.
* `Diagram.PD.exists_erasesVia_resolve_conj_trianglePerm`: the common planar code with the two
  crossings erased.
* `LinkPoly.Descent.triangle_smoothings_bigon`: the same for oriented diagrams, when the
  smoothing of the crossing of `a` that respects the orientation cuts the corner off.
* `LinkPoly.Descent.triangle_smoothings`: the two cases for the oriented smoothing of a corner of
  a triangle before and after the move, the other case being
  `LinkPoly.Descent.triangle_smoothings_iso`.
-/

open Equiv

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram
open FurtherProofs.RationalSurgery

section Cut

variable {α : Type*} [DecidableEq α] {e : α → α}

/-- Cutting a pair out of a pairing carried along by a permutation: the pairing with the
corresponding pair cut out, carried along. -/
theorem detach_conj_perm (ρ : Perm α) (e : α → α) (a b : α) :
    detach (fun d => ρ (e (ρ.symm d))) (ρ a) (ρ b) = fun d => ρ (detach e a b (ρ.symm d)) := by
  funext d
  obtain ⟨d, rfl⟩ := ρ.surjective d
  unfold detach
  simp only [Equiv.symm_apply_apply, ρ.injective.swap_apply]

/-- Cutting out a pair `a`, `b` exchanges `a` with the partner of `b`. -/
theorem detach_eq_conj_swap (e : α → α) (a : α) {b c : α} (h : e b = c) :
    detach e a b = fun d => swap a c (e ((swap a c).symm d)) := by
  funext d
  unfold detach
  rw [h, symm_swap]

/-- **Fusion of two cuts.**  If `x` and `z` are partners, cutting out the pair `x`, `y` and then
the pair `z`, `w` joins the former partners of `y` and `w`, as cutting out the pair `y`, `w` does;
the two pairings differ by the exchange of `x` and `w`. -/
theorem detach_detach_fuse (he : Function.Involutive e) (hne : ∀ x, e x ≠ x) {x y z w : α}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) (h : e x = z) :
    detach (detach e x y) z w = fun d => swap x w (detach e y w ((swap x w).symm d)) := by
  have he1 := detach_involutive he x y
  have hne1 := detach_ne hne x y
  have inv : ∀ p q, e p = q → e q = p := fun p q h => by rw [← h, he]
  funext d
  rw [detach_apply_eq_ite he1 hne1 hzw, symm_swap, detach_apply_eq_ite he hne hyw]
  simp only [detach_apply_eq_ite he hne hxy, swap_apply_def]
  grind

/-- **The corner of a triangle cut off and the two other strands pulled straight.**  Let twelve
different points `j (m, t)` be the darts at three crossings, the sides of a triangle pairing
`j (0, 1)` with `j (1, 0)`, `j (1, 1)` with `j (2, 0)` and `j (2, 1)` with `j (0, 0)`.  Cut out
of the pairing the two arcs of the smoothing of the first crossing that cuts the corner off, and
the two strands through each of the other crossings.  Away from the twelve points, the result
joins the points as the pairing does after only three pairs are cut out: the pair of the outer
darts at the first crossing, and the two pairs of outer darts of the strands through the other
crossings. -/
theorem detach_triangle_corner (he : Function.Involutive e) (hne : ∀ x, e x ≠ x)
    {j : Fin 3 × ZMod 4 → α} (hj : Function.Injective j)
    (h1 : e (j (0, 1)) = j (1, 0)) (h2 : e (j (1, 1)) = j (2, 0)) (h3 : e (j (2, 1)) = j (0, 0))
    {d : α} (hd : d ∉ Set.range j)
    (hd' : detach (detach (detach (detach (detach (detach e (j (0, 0)) (j (0, 1))) (j (0, 2))
      (j (0, 3))) (j (2, 0)) (j (2, 2))) (j (2, 1)) (j (2, 3))) (j (1, 0)) (j (1, 2))) (j (1, 1))
      (j (1, 3)) d ∉ Set.range j) :
    detach (detach (detach (detach (detach (detach e (j (0, 0)) (j (0, 1))) (j (0, 2))
      (j (0, 3))) (j (2, 0)) (j (2, 2))) (j (2, 1)) (j (2, 3))) (j (1, 0)) (j (1, 2))) (j (1, 1))
      (j (1, 3)) d =
    detach (detach (detach e (j (0, 2)) (j (0, 3))) (j (2, 3)) (j (1, 2))) (j (2, 2)) (j (1, 3))
      d := by
  have ne : ∀ {p q : Fin 3 × ZMod 4}, p ≠ q → j p ≠ j q := fun h => hj.ne h
  have fix : ∀ (p q r : Fin 3 × ZMod 4), r ≠ p → r ≠ q → swap (j p) (j q) (j r) = j r :=
    fun p q r h h' => swap_apply_of_ne_of_ne (ne h) (ne h')
  -- the pairing after the corner is cut off
  set g := detach (detach e (j (0, 0)) (j (0, 1))) (j (0, 2)) (j (0, 3)) with hg
  have hgi : Function.Involutive g := detach_involutive (detach_involutive he _ _) _ _
  have hgn : ∀ x, g x ≠ x := detach_ne (detach_ne hne _ _) _ _
  have k3 : e (j (2, 0)) = j (1, 1) := by rw [← h2, he]
  have g1 : g (j (2, 1)) = j (1, 0) := by
    refine detach_of_pair (detach_involutive he _ _) ?_ (ne (by decide)) (ne (by decide))
      (ne (by decide)) (ne (by decide))
    rw [detach_apply_of_eq_left he hne (ne (by decide)) h3, h1]
  have g0 : g (j (2, 0)) = j (1, 1) :=
    detach_of_pair (detach_involutive he _ _)
      (detach_of_pair he k3 (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)))
      (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
  have hgc : g = fun x => swap (j (0, 0)) (j (1, 0)) (detach e (j (0, 2)) (j (0, 3))
      ((swap (j (0, 0)) (j (1, 0))).symm x)) := by
    rw [hg, detach_eq_conj_swap e (j (0, 0)) h1]
    exact detach_conj _ e (fix _ _ _ (by decide) (by decide))
      (fix _ _ _ (by decide) (by decide))
  -- reorder the four cuts
  have r1 : detach (detach (detach (detach g (j (2, 0)) (j (2, 2))) (j (2, 1)) (j (2, 3)))
      (j (1, 0)) (j (1, 2))) (j (1, 1)) (j (1, 3)) =
      detach (detach (detach (detach g (j (2, 1)) (j (2, 3))) (j (1, 0)) (j (1, 2)))
        (j (2, 0)) (j (2, 2))) (j (1, 1)) (j (1, 3)) := by
    rw [detach_detach_comm hgi hgn (ne (by decide)) (ne (by decide)) (ne (by decide))
        (ne (by decide)) (ne (by decide)) (ne (by decide)),
      detach_detach_comm (detach_involutive hgi _ _) (detach_ne hgn _ _)
        (a := j (2, 0)) (b := j (2, 2)) (a' := j (1, 0)) (b' := j (1, 2)) (ne (by decide))
        (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))]
  -- first fusion
  have f1 := detach_detach_fuse hgi hgn (x := j (2, 1)) (y := j (2, 3)) (z := j (1, 0))
    (w := j (1, 2)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) g1
  -- second fusion
  set F := detach g (j (2, 3)) (j (1, 2)) with hF
  have hFi : Function.Involutive F := detach_involutive hgi _ _
  have hFn : ∀ x, F x ≠ x := detach_ne hgn _ _
  have F0 : F (j (2, 0)) = j (1, 1) :=
    detach_of_pair hgi g0 (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
  have f2 := detach_detach_fuse hFi hFn (x := j (2, 0)) (y := j (2, 2)) (z := j (1, 1))
    (w := j (1, 3)) (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide))
    (ne (by decide)) F0
  have hFc : F = fun x => swap (j (0, 0)) (j (1, 0)) (detach (detach e (j (0, 2)) (j (0, 3)))
      (j (2, 3)) (j (1, 2)) ((swap (j (0, 0)) (j (1, 0))).symm x)) := by
    rw [hF, hgc]
    exact detach_conj _ _ (fix _ _ _ (by decide) (by decide))
      (fix _ _ _ (by decide) (by decide))
  have hF2 : detach F (j (2, 2)) (j (1, 3)) = fun x => swap (j (0, 0)) (j (1, 0))
      (detach (detach (detach e (j (0, 2)) (j (0, 3))) (j (2, 3)) (j (1, 2))) (j (2, 2))
        (j (1, 3)) ((swap (j (0, 0)) (j (1, 0))).symm x)) := by
    rw [hFc]
    exact detach_conj _ _ (fix _ _ _ (by decide) (by decide))
      (fix _ _ _ (by decide) (by decide))
  have total : detach (detach (detach (detach g (j (2, 1)) (j (2, 3))) (j (1, 0)) (j (1, 2)))
      (j (2, 0)) (j (2, 2))) (j (1, 1)) (j (1, 3)) = fun x =>
      swap (j (2, 1)) (j (1, 2)) (swap (j (2, 0)) (j (1, 3)) (swap (j (0, 0)) (j (1, 0))
        (detach (detach (detach e (j (0, 2)) (j (0, 3))) (j (2, 3)) (j (1, 2))) (j (2, 2))
          (j (1, 3)) ((swap (j (0, 0)) (j (1, 0))).symm ((swap (j (2, 0)) (j (1, 3))).symm
            ((swap (j (2, 1)) (j (1, 2))).symm x)))))) := by
    rw [f1, detach_conj _ _ (fix _ _ _ (by decide) (by decide))
      (fix _ _ _ (by decide) (by decide)), detach_conj _ _
      (fix _ _ _ (by decide) (by decide)) (fix _ _ _ (by decide) (by decide)), f2, hF2]
  rw [r1] at hd' ⊢
  have hfix : ∀ (p q : Fin 3 × ZMod 4) (x : α), x ∉ Set.range j → swap (j p) (j q) x = x :=
    fun p q x hx => swap_apply_of_ne_of_ne (fun h => hx ⟨p, h.symm⟩) (fun h => hx ⟨q, h.symm⟩)
  have hval := congrFun total d
  simp only [symm_swap] at hval
  rw [hfix _ _ d hd, hfix _ _ d hd, hfix _ _ d hd] at hval
  rw [hval] at hd' ⊢
  -- the three exchanges fix the value, which lies away from the twelve points
  set q := detach (detach (detach e (j (0, 2)) (j (0, 3))) (j (2, 3)) (j (1, 2))) (j (2, 2))
    (j (1, 3)) d with hq
  generalize hy : swap (j (2, 1)) (j (1, 2)) (swap (j (2, 0)) (j (1, 3))
    (swap (j (0, 0)) (j (1, 0)) q)) = y at hd' ⊢
  have e1 : q = swap (j (0, 0)) (j (1, 0)) (swap (j (2, 0)) (j (1, 3))
      (swap (j (2, 1)) (j (1, 2)) y)) := by
    rw [← hy, swap_apply_self, swap_apply_self, swap_apply_self]
  rw [e1, hfix _ _ _ hd', hfix _ _ _ hd', hfix _ _ _ hd']

end Cut

namespace PD

open _root_.Diagram.PD
open Goeritz

variable (D : PD)

/-- The two darts of a strand at a crossing carry the same label. -/
theorem isOver_opp (d : D.Dart) : D.isOver (D.opp d) = D.isOver d := by
  obtain ⟨c, i⟩ := d
  have h1 := D.isOver_rot c i
  have h2 := D.isOver_rot c (i + 1)
  rw [h1, Bool.not_not, add_assoc] at h2
  exact h2

/-- The arcs of a smoothing of the crossing of a dart `x`: the arcs of the diagram with the arc
of the smoothing at `x` and the arc of the smoothing at the opposite dart cut out. -/
theorem resolveEdge_eq_detach_dart (x : D.Dart) (b : Bool) :
    D.resolveEdge x.1 b = detach (detach D.edge x (D.smooth (fun _ => b) x)) (D.opp x)
      (D.smooth (fun _ => b) (D.opp x)) := by
  obtain ⟨c, i⟩ := x
  rw [D.resolveEdge_eq_detach c b]
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := D.smooth_zero_two_ne (fun _ => b) c
  have hS := D.smooth_involutive (fun _ => b)
  have o0 : D.opp ((c, 0) : D.Dart) = (c, 2) := rfl
  have o2 : D.opp ((c, 2) : D.Dart) = (c, 0) := rfl
  have he : Function.Involutive D.edge := D.edge_edge
  rcases D.eq_of_fst_eq c (fun _ => b) (u := (c, i)) rfl with h | h | h | h
  · rw [h, o0]
  · rw [h, ← LinkPoly.Descent.smooth_opp D, o0, hS (c, 0), hS (c, 2),
      detach_comm D.edge_edge D.edge_ne n1,
      detach_comm (detach_involutive he _ _) (detach_ne D.edge_ne _ _) n6]
  · rw [h, o2]
    exact detach_detach_comm he D.edge_ne n1 n6 n2 n3 n4 n5
  · rw [h, ← LinkPoly.Descent.smooth_opp D, o2, hS (c, 2), hS (c, 0),
      detach_detach_comm he D.edge_ne n1 n6 n2 n3 n4 n5, detach_comm D.edge_edge D.edge_ne n6,
      detach_comm (detach_involutive he _ _) (detach_ne D.edge_ne _ _) n1]

/-- The two strands through the crossing of a dart `x`, cut out of a pairing of the darts: the
pair of `x` and the opposite dart, and the pair of the next dart and its opposite. -/
theorem detach_detach_strands {g : D.Dart → D.Dart} (hg : Function.Involutive g)
    (hgn : ∀ d, g d ≠ d) (x : D.Dart) :
    detach (detach g (x.1, 0) (x.1, 2)) (x.1, 1) (x.1, 3) =
      detach (detach g x (D.opp x)) (D.rot x) (D.opp (D.rot x)) := by
  obtain ⟨c, i⟩ := x
  have hc : ∀ i j : ZMod 4, i ≠ j → ((c, i) : D.Dart) ≠ (c, j) := fun i j h h' =>
    h (congrArg Prod.snd h')
  have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have o0 : D.opp ((c, 0) : D.Dart) = (c, 2) := Prod.ext rfl (by decide : (0 : ZMod 4) + 2 = 2)
  have o1 : D.opp ((c, 1) : D.Dart) = (c, 3) := Prod.ext rfl (by decide : (1 : ZMod 4) + 2 = 3)
  have o2 : D.opp ((c, 2) : D.Dart) = (c, 0) := Prod.ext rfl (by decide : (2 : ZMod 4) + 2 = 0)
  have o3 : D.opp ((c, 3) : D.Dart) = (c, 1) := Prod.ext rfl (by decide : (3 : ZMod 4) + 2 = 1)
  have r0 : D.rot ((c, 0) : D.Dart) = (c, 1) := Prod.ext rfl (by decide : (0 : ZMod 4) + 1 = 1)
  have r1 : D.rot ((c, 1) : D.Dart) = (c, 2) := Prod.ext rfl (by decide : (1 : ZMod 4) + 1 = 2)
  have r2 : D.rot ((c, 2) : D.Dart) = (c, 3) := Prod.ext rfl (by decide : (2 : ZMod 4) + 1 = 3)
  have r3 : D.rot ((c, 3) : D.Dart) = (c, 0) := Prod.ext rfl (by decide : (3 : ZMod 4) + 1 = 0)
  rcases hi i with rfl | rfl | rfl | rfl
  · rw [o0, r0, o1]
  · rw [o1, r1, o2]
    change detach (detach g (c, 0) (c, 2)) (c, 1) (c, 3) = _
    rw [detach_detach_comm hg hgn (hc 0 2 (by decide)) (hc 1 3 (by decide)) (hc 0 1 (by decide))
      (hc 0 3 (by decide)) (hc 2 1 (by decide)) (hc 2 3 (by decide))]
    exact detach_comm (detach_involutive hg _ _) (detach_ne hgn _ _) (hc 0 2 (by decide))
  · rw [o2, r2, o3]
    change detach (detach g (c, 0) (c, 2)) (c, 1) (c, 3) = _
    rw [detach_comm hg hgn (hc 0 2 (by decide))]
    exact detach_comm (detach_involutive hg _ _) (detach_ne hgn _ _) (hc 1 3 (by decide))
  · rw [o3, r3, o0]
    change detach (detach g (c, 0) (c, 2)) (c, 1) (c, 3) = _
    rw [detach_detach_comm hg hgn (hc 0 2 (by decide)) (hc 1 3 (by decide)) (hc 0 1 (by decide))
      (hc 0 3 (by decide)) (hc 2 1 (by decide)) (hc 2 3 (by decide)),
      detach_comm hg hgn (hc 1 3 (by decide))]

variable {D}

/-- A dart at a crossing other than the three crossings of a triangle is not one of the twelve
darts at the triangle. -/
theorem notMem_range_triDart {a b c v : D.Dart} (ha : v.1 ≠ a.1) (hb : v.1 ≠ b.1)
    (hc : v.1 ≠ c.1) : v ∉ Set.range (triDart D a b c) := by
  rintro ⟨⟨m, t⟩, rfl⟩
  fin_cases m
  · exact ha rfl
  · exact hb rfl
  · exact hc rfl

/-- **The triangle after its corner is cut off.**  Let `a`, `b`, `c` be the corners of a
triangle of a code, at three different crossings, and let a smoothing of the crossing of `a` join
`a` to the next dart, cutting the corner off.  In the smoothed code the darts coming from `b` and
`c` are the corners of a face with two sides. -/
theorem resolve_triangle_bigon {a b c : D.Dart} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    {s : Bool} (hs : D.smooth (fun _ => s) a = D.rot a) :
    (D.resolve a.1 s).edge ((D.resolve a.1 s).rot (unskip a.1 b.1 (Ne.symm hab), b.2)) =
        (unskip a.1 c.1 (Ne.symm hac), c.2) ∧
      (D.resolve a.1 s).edge ((D.resolve a.1 s).rot (unskip a.1 c.1 (Ne.symm hac), c.2)) =
        (unskip a.1 b.1 (Ne.symm hab), b.2) := by
  have hι := D.resolveDart_injective a.1 s
  have hb : D.resolveDart a.1 s (unskip a.1 b.1 (Ne.symm hab), b.2) = b :=
    Prod.ext (skip_unskip a.1 b.1 (Ne.symm hab)) rfl
  have hc : D.resolveDart a.1 s (unskip a.1 c.1 (Ne.symm hac), c.2) = c :=
    Prod.ext (skip_unskip a.1 c.1 (Ne.symm hac)) rfl
  have hrb : D.resolveDart a.1 s ((D.resolve a.1 s).rot (unskip a.1 b.1 (Ne.symm hab), b.2)) =
      D.rot b := Prod.ext (skip_unskip a.1 b.1 (Ne.symm hab)) rfl
  have hrc : D.resolveDart a.1 s ((D.resolve a.1 s).rot (unskip a.1 c.1 (Ne.symm hac), c.2)) =
      D.rot c := Prod.ext (skip_unskip a.1 c.1 (Ne.symm hac)) rfl
  constructor
  · apply hι
    exact (D.resolveDart_edge a.1 s _).trans ((congrArg _ hrb).trans
      ((D.resolveEdge_of_ne a.1 s (D.rot b) (Ne.symm hab)
        (by rw [h₂]; exact Ne.symm hac)).trans (h₂.trans hc.symm)))
  · apply hι
    refine (D.resolveDart_edge a.1 s _).trans ((congrArg _ hrc).trans
      ((D.resolveEdge_of_edge a.1 s (D.rot c) (Ne.symm hac) (by rw [h₃])
        (by rw [h₃, hs, h₁]; exact Ne.symm hab)).trans ?_))
    rw [h₃, hs, h₁]
    exact hb.symm

/-- A dart of a smoothing of the crossing of `a`, away from the crossings coming from those of
`b` and `c`, comes from a dart of the code away from the three crossings. -/
theorem resolveDart_notMem_range_triDart {a b c : D.Dart} (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1)
    (s : Bool) {x : (D.resolve a.1 s).Dart} (hxb : x.1 ≠ unskip a.1 b.1 (Ne.symm hab))
    (hxc : x.1 ≠ unskip a.1 c.1 (Ne.symm hac)) :
    D.resolveDart a.1 s x ∉ Set.range (triDart D a b c) :=
  notMem_range_triDart (skip_ne _ _)
    (fun h => hxb ((skip_eq_iff_eq_unskip a.1 b.1 (Ne.symm hab) x.1).1 h))
    (fun h => hxc ((skip_eq_iff_eq_unskip a.1 c.1 (Ne.symm hac) x.1).1 h))

/-- Pulling the strands through two crossings straight pairs the darts at the other crossings
among themselves. -/
theorem straightened_pair_fst_ne (S : PD) {u v : S.Crossing} {w : S.Dart} (hu : w.1 ≠ u)
    (hv : w.1 ≠ v) : (S.straightened [u, v] w).1 ≠ u ∧ (S.straightened [u, v] w).1 ≠ v := by
  have hout := S.straightened_fst_not_mem (cs := [u, v]) (d := w) (fun h => by
    rcases List.mem_cons.1 h with h | h
    · exact hu h
    · exact hv (List.mem_singleton.1 h))
  exact ⟨fun h => hout (List.mem_cons.2 (Or.inl h)),
    fun h => hout (List.mem_cons.2 (Or.inr (List.mem_singleton.2 h)))⟩

/-- **The arcs after the corner of a triangle is cut off and the two other crossings are
erased.**  Let `a`, `b`, `c` be the corners of a triangle of a code, at three different
crossings, and let a smoothing of the crossing of `a` cut the corner off.  In the smoothed code,
pull the strands straight through the crossings coming from those of `b` and `c`.  The partner
of a dart away from these is found, among the darts of the given code, by cutting three pairs
out of its arcs: the two outer darts at the crossing of `a`, and the outer darts of the two
strands through the crossings of `b` and `c` that cross at the triangle. -/
theorem resolveDart_straightened_triangle {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) {s : Bool} (hs : D.smooth (fun _ => s) a = D.rot a)
    (w : (D.resolve a.1 s).Dart) (hwb : w.1 ≠ unskip a.1 b.1 (Ne.symm hab))
    (hwc : w.1 ≠ unskip a.1 c.1 (Ne.symm hac)) :
    D.resolveDart a.1 s ((D.resolve a.1 s).straightened
        [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)] w) =
      detach (detach (detach D.edge (triDart D a b c (0, 2)) (triDart D a b c (0, 3)))
        (triDart D a b c (2, 3)) (triDart D a b c (1, 2))) (triDart D a b c (2, 2))
        (triDart D a b c (1, 3)) (D.resolveDart a.1 s w) := by
  have hι := D.resolveDart_injective a.1 s
  have hB : ∀ k : ZMod 4,
      D.resolveDart a.1 s (unskip a.1 b.1 (Ne.symm hab), k) = (b.1, k) :=
    fun k => Prod.ext (skip_unskip a.1 b.1 (Ne.symm hab)) rfl
  have hC : ∀ k : ZMod 4,
      D.resolveDart a.1 s (unskip a.1 c.1 (Ne.symm hac), k) = (c.1, k) :=
    fun k => Prod.ext (skip_unskip a.1 c.1 (Ne.symm hac)) rfl
  -- the pairing of the smoothed code, in terms of the darts of the code
  have key : D.resolveDart a.1 s ((D.resolve a.1 s).straightened
      [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)] w) =
      detach (detach (detach (detach (detach (detach D.edge (triDart D a b c (0, 0))
        (triDart D a b c (0, 1))) (triDart D a b c (0, 2)) (triDart D a b c (0, 3)))
        (triDart D a b c (2, 0)) (triDart D a b c (2, 2))) (triDart D a b c (2, 1))
        (triDart D a b c (2, 3))) (triDart D a b c (1, 0)) (triDart D a b c (1, 2)))
        (triDart D a b c (1, 1)) (triDart D a b c (1, 3)) (D.resolveDart a.1 s w) := by
    have step : D.resolveDart a.1 s ((D.resolve a.1 s).straightened
        [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)] w) =
        detach (detach (detach (detach (D.resolveEdge a.1 s) (c.1, 0) (c.1, 2)) (c.1, 1)
          (c.1, 3)) (b.1, 0) (b.1, 2)) (b.1, 1) (b.1, 3) (D.resolveDart a.1 s w) := by
      rw [← hB 0, ← hB 1, ← hB 2, ← hB 3, ← hC 0, ← hC 1, ← hC 2, ← hC 3]
      exact (detach_map hι (fun l => detach_map hι (fun l => detach_map hι
        (fun l => detach_map hι (fun l => (D.resolveDart_edge a.1 s l).symm) _ _ l) _ _ l)
        _ _ l) _ _ w).symm
    have hgi := D.resolveEdge_involutive a.1 s
    have hgn := D.resolveEdge_ne a.1 s
    rw [step, D.detach_detach_strands hgi hgn c,
      D.detach_detach_strands (detach_involutive (detach_involutive hgi _ _) _ _)
        (detach_ne (detach_ne hgn _ _) _ _) b,
      D.resolveEdge_eq_detach_dart a s, LinkPoly.Descent.smooth_opp D, hs]
    have t03 : triDart D a b c (0, 3) = D.opp (D.rot a) := (opp_triDart D a b c (0, 1)).symm
    have t13 : triDart D a b c (1, 3) = D.opp (D.rot b) := (opp_triDart D a b c (1, 1)).symm
    have t23 : triDart D a b c (2, 3) = D.opp (D.rot c) := (opp_triDart D a b c (2, 1)).symm
    have t01 : triDart D a b c (0, 1) = D.rot a := rfl
    have t11 : triDart D a b c (1, 1) = D.rot b := rfl
    have t21 : triDart D a b c (2, 1) = D.rot c := rfl
    have t02 : triDart D a b c (0, 2) = D.opp a := rfl
    have t12 : triDart D a b c (1, 2) = D.opp b := rfl
    have t22 : triDart D a b c (2, 2) = D.opp c := rfl
    rw [t03, t13, t23, t01, t11, t21, t02, t12, t22, triDart_zero, triDart_one, triDart_two]
  have hj := triDart_injective hab hbc hac
  have hout := (D.resolve a.1 s).straightened_pair_fst_ne hwb hwc
  have hd' := D.resolveDart_notMem_range_triDart hab hac s hout.1 hout.2
  rw [key] at hd' ⊢
  exact detach_triangle_corner D.edge_edge D.edge_ne hj
    (by rw [triDart_one]; exact h₁) (by rw [triDart_two]; exact h₂)
    (by rw [triDart_zero]; exact h₃) (D.resolveDart_notMem_range_triDart hab hac s hwb hwc) hd'

/-- The sides of the triangle after a strand is moved across it: for arcs `e₂` obtained from
the arcs of the code by the exchange of passages at the triangle with corners `a`, `b`, `c`, the
darts opposite to the corners are the corners of a triangle. -/
theorem conj_trianglePerm_rot_opp {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) {e₂ : D.Dart → D.Dart}
    (heq : ∀ d, e₂ d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) :
    e₂ (D.rot (D.opp a)) = D.opp b ∧ e₂ (D.rot (D.opp b)) = D.opp c ∧
      e₂ (D.rot (D.opp c)) = D.opp a := by
  have hτ := triDart_injective hab hbc hac
  have hin : ∀ m : Fin 3, (triSwap (m, 3)).2 = 0 ∨ (triSwap (m, 3)).2 = 1 := by decide
  have key : ∀ m : Fin 3, e₂ (triDart D a b c (m, 3)) = triDart D a b c (m + 1, 2) := fun m => by
    rw [heq, trianglePerm_symm_apply hτ, trianglePerm_triDart hτ,
      pair_triDart D.edge_edge h₁ h₂ h₃ _ (hin m), trianglePerm_triDart hτ,
      triSwap_triEdge_triSwap]
  have q3 : ∀ x : D.Dart, D.rot (D.opp x) = D.opp (D.rot x) := fun x =>
    Prod.ext rfl (add_right_comm x.2 2 1)
  have t03 : triDart D a b c (0, 3) = D.opp (D.rot a) := (opp_triDart D a b c (0, 1)).symm
  have t13 : triDart D a b c (1, 3) = D.opp (D.rot b) := (opp_triDart D a b c (1, 1)).symm
  have t23 : triDart D a b c (2, 3) = D.opp (D.rot c) := (opp_triDart D a b c (2, 1)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [q3, ← t03]
    exact key 0
  · rw [q3, ← t13]
    exact key 1
  · rw [q3, ← t23]
    exact key 2

/-- **A state that cuts one corner of a triangle off, before and after the move.**  Let the arcs
`e₂` be obtained from the arcs of a code by the exchange of passages at a triangle with corners
`a`, `b`, `c`.  A state whose smoothing joins `a` to the next dart, and neither `b` nor `c`, has
as many circles for the arcs `e₂` as for the arcs of the code. -/
theorem numCircles_conj_trianglePerm {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1)
    (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) (e₂ : D.Dart → D.Dart) (he₂ : ∀ d, e₂ (e₂ d) = d)
    (hne₂ : ∀ d, e₂ d ≠ d) (hp₂ : Fact (IsPlanarPairing e₂))
    (heq : ∀ d, e₂ d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
    (t : D.State) (hta : t a.1 = D.isOver a) (htb : t b.1 = !D.isOver b)
    (htc : t c.1 = !D.isOver c) :
    PD.numCircles { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } t =
      D.numCircles t := by
  classical
  have hT : ∀ x, decide (x ∈ Finset.univ.filter fun x => t x = true) = t x := fun x => by
    simp
  have hfun : (fun x => decide (x ∈ Finset.univ.filter fun x => t x = true)) = t := funext hT
  have k1 := LinkPoly.numCircles_eq_triangleCount hab hbc hac h₁ h₂ h₃
    (Finset.univ.filter fun x => t x = true)
  have k2 := LinkPoly.numCircles_conj_eq_triangleCount hab hbc hac h₁ h₂ h₃
    (Finset.univ.filter fun x => t x = true)
  have fa : ∀ v : Bool, (v == v) = true := by decide
  have fb : ∀ v : Bool, ((!v) == v) = false := by decide
  have fc : ∀ (Pc Ps Qx Qy Qz : Finset D.Crossing → ℕ) (S : Finset D.Crossing),
      StateSum.triangleCount Pc Ps Qx Qy Qz true false false S = Qx S :=
    fun _ _ _ _ _ _ => rfl
  rw [hT a.1, hT b.1, hT c.1, hta, htb, htc, hfun, fa, fb, fb, fc] at k1 k2
  have k3 : PD.numCircles { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } t
      =
      StateCircles.numCircles e₂ (D.smooth t) + D.loops :=
    PD.numCircles_eq { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } t
  rw [k3, (funext heq : e₂ = _), k1]
  exact k2

/-- **Cutting the corner off before and after the move.**  Let the arcs `e₂` be obtained from
the arcs of a code by the exchange of passages at a triangle with corners `a`, `b`, `c`, and let
a smoothing of the crossing of `a` cut the corner off.  Pulling the strands straight through the
crossings coming from those of `b` and `c` gives, away from these crossings, the same pairing of
the darts for the smoothed code with arcs `e₂` as for the smoothed code. -/
theorem straightened_resolve_conj_trianglePerm {a b c : D.Dart} (hab : a.1 ≠ b.1)
    (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c)
    (h₃ : D.edge (D.rot c) = a) {s : Bool} (hs : D.isOver a = s) (e₂ : D.Dart → D.Dart)
    (he₂ : ∀ d, e₂ (e₂ d) = d) (hne₂ : ∀ d, e₂ d ≠ d) (hp₂ : Fact (IsPlanarPairing e₂))
    (heq : ∀ d, e₂ d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
    (w : (D.resolve a.1 s).Dart) (hwb : w.1 ≠ unskip a.1 b.1 (Ne.symm hab))
    (hwc : w.1 ≠ unskip a.1 c.1 (Ne.symm hac)) :
    PD.straightened (PD.resolve
        { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1 s)
        [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)] w =
      (D.resolve a.1 s).straightened
        [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)] w := by
  have hτ := triDart_injective hab hbc hac
  have ne : ∀ {p q : Fin 3 × ZMod 4}, p ≠ q → triDart D a b c p ≠ triDart D a b c q :=
    fun h => hτ.ne h
  have hsm := (D.smooth_const_of_isOver hs).1
  obtain ⟨e0, e1, e2⟩ := D.conj_trianglePerm_rot_opp hab hbc hac h₁ h₂ h₃ heq
  -- the pairing of the first smoothed code
  have T1 := D.resolveDart_straightened_triangle hab hbc hac h₁ h₂ h₃ hsm w hwb hwc
  rw [detach_detach_comm D.edge_edge D.edge_ne (ne (by decide)) (ne (by decide))
      (ne (by decide)) (ne (by decide)) (ne (by decide)) (ne (by decide)),
    detach_comm (detach_involutive (detach_involutive D.edge_edge _ _) _ _)
      (detach_ne (detach_ne D.edge_ne _ _) _ _) (ne (by decide))] at T1
  -- the pairing of the second smoothed code
  have T2 : D.resolveDart a.1 s (PD.straightened
      (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1 s)
      [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)] w) =
      detach (detach (detach e₂ (triDart D (D.opp a) (D.opp b) (D.opp c) (0, 2))
        (triDart D (D.opp a) (D.opp b) (D.opp c) (0, 3)))
        (triDart D (D.opp a) (D.opp b) (D.opp c) (2, 3))
        (triDart D (D.opp a) (D.opp b) (D.opp c) (1, 2)))
        (triDart D (D.opp a) (D.opp b) (D.opp c) (2, 2))
        (triDart D (D.opp a) (D.opp b) (D.opp c) (1, 3)) (D.resolveDart a.1 s w) :=
    PD.resolveDart_straightened_triangle
      (D := { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }) (a := D.opp a)
      (b := D.opp b) (c := D.opp c) hab hbc hac e0 e1 e2
      (PD.smooth_const_of_isOver
        (D := { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }) (d := D.opp
            a)
        ((D.isOver_opp a).trans hs)).1 w hwb hwc
  have T2' : D.resolveDart a.1 s (PD.straightened
      (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1 s)
      [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)] w) =
      detach (detach (detach e₂ (triDart D a b c (0, 0)) (triDart D a b c (0, 1)))
        (triDart D a b c (2, 1)) (triDart D a b c (1, 0))) (triDart D a b c (2, 0))
        (triDart D a b c (1, 1)) (D.resolveDart a.1 s w) := by
    simp only [triDart_opp] at T2
    exact T2
  have c00 : D.trianglePerm a b c (triDart D a b c (2, 3)) = triDart D a b c (0, 0) :=
    (trianglePerm_triDart hτ (2, 3)).trans (congrArg (triDart D a b c) (by decide))
  have c01 : D.trianglePerm a b c (triDart D a b c (1, 2)) = triDart D a b c (0, 1) :=
    (trianglePerm_triDart hτ (1, 2)).trans (congrArg (triDart D a b c) (by decide))
  have c21 : D.trianglePerm a b c (triDart D a b c (0, 2)) = triDart D a b c (2, 1) :=
    (trianglePerm_triDart hτ (0, 2)).trans (congrArg (triDart D a b c) (by decide))
  have c10 : D.trianglePerm a b c (triDart D a b c (0, 3)) = triDart D a b c (1, 0) :=
    (trianglePerm_triDart hτ (0, 3)).trans (congrArg (triDart D a b c) (by decide))
  have c20 : D.trianglePerm a b c (triDart D a b c (1, 3)) = triDart D a b c (2, 0) :=
    (trianglePerm_triDart hτ (1, 3)).trans (congrArg (triDart D a b c) (by decide))
  have c11 : D.trianglePerm a b c (triDart D a b c (2, 2)) = triDart D a b c (1, 1) :=
    (trianglePerm_triDart hτ (2, 2)).trans (congrArg (triDart D a b c) (by decide))
  have hΦ : detach (detach (detach e₂ (triDart D a b c (0, 0)) (triDart D a b c (0, 1)))
      (triDart D a b c (2, 1)) (triDart D a b c (1, 0))) (triDart D a b c (2, 0))
      (triDart D a b c (1, 1)) = fun d => D.trianglePerm a b c
        (detach (detach (detach D.edge (triDart D a b c (2, 3)) (triDart D a b c (1, 2)))
          (triDart D a b c (0, 2)) (triDart D a b c (0, 3))) (triDart D a b c (1, 3))
          (triDart D a b c (2, 2)) ((D.trianglePerm a b c).symm d)) := by
    rw [(funext heq : e₂ = fun d => D.trianglePerm a b c
      (D.edge ((D.trianglePerm a b c).symm d))), ← c00, ← c01, ← c21, ← c10, ← c20, ← c11,
      detach_conj_perm, detach_conj_perm, detach_conj_perm]
  rw [hΦ] at T2'
  beta_reduce at T2'
  -- the exchange of passages fixes the darts away from the triangle
  have hrd := D.resolveDart_notMem_range_triDart hab hac s hwb hwc
  have hout := (D.resolve a.1 s).straightened_pair_fst_ne hwb hwc
  have hrd' := D.resolveDart_notMem_range_triDart hab hac s hout.1 hout.2
  rw [trianglePerm_symm_apply hτ, trianglePerm_of_notMem hrd, ← T1,
    trianglePerm_of_notMem hrd'] at T2'
  exact D.resolveDart_injective a.1 s T2'

/-- **The smoothing that cuts the corner of a triangle off, before and after the move.**  Let
the arcs `e₂` be obtained from the arcs of a planar code by the exchange of passages at a
triangle with corners `a`, `b`, `c`, and let a smoothing of the crossing of `a` cut the corner
off.  Then the smoothed code and the smoothed code with arcs `e₂` have a common planar code with
the crossings coming from those of `b` and `c` erased, by the same relabelling. -/
theorem exists_erasesVia_resolve_conj_trianglePerm (hD : D.IsPlanar) {a b c : D.Dart}
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : D.edge (D.rot a) = b)
    (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a) {s : Bool} (hs : D.isOver a = s)
    (e₂ : D.Dart → D.Dart) (he₂ : ∀ d, e₂ (e₂ d) = d) (hne₂ : ∀ d, e₂ d ≠ d) (hp₂ : Fact
        (IsPlanarPairing e₂))
    (heq : ∀ d, e₂ d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d))) :
    ∃ (Z : PD) (f : Z.Crossing → (D.resolve a.1 s).Crossing) (r : Z.Crossing → ZMod 4),
      Z.IsPlanar ∧
      (D.resolve a.1 s).ErasesVia
        [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)] Z f r ∧
      PD.ErasesVia (PD.resolve
          { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1 s)
        [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)] Z f r := by
  have hsm := (D.smooth_const_of_isOver hs).1
  obtain ⟨hb1, hb2⟩ := D.resolve_triangle_bigon hab hac h₁ h₂ h₃ hsm
  have huv : unskip a.1 b.1 (Ne.symm hab) ≠ unskip a.1 c.1 (Ne.symm hac) := fun h => hbc (by
    have h' := congrArg (skip a.1) h
    rwa [skip_unskip, skip_unskip] at h')
  obtain ⟨Z, ⟨f, r, hv⟩, hZ⟩ := (hD.resolve a.1 s).exists_erases_bigon huv hb1 hb2
  refine ⟨Z, f, r, hZ, hv, ?_⟩
  have hnd : [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)].Nodup :=
    List.nodup_cons.2 ⟨fun hm => huv (List.mem_singleton.1 hm), List.nodup_singleton _⟩
  have q1 := hv.numCircles_eq hnd
  obtain ⟨hl, hinj, hmem, hedge, hover⟩ := hv
  have hfb : ∀ x, f x ≠ unskip a.1 b.1 (Ne.symm hab) := fun x =>
    (hmem _).1 (List.mem_cons.2 (Or.inl rfl)) x
  have hfc : ∀ x, f x ≠ unskip a.1 c.1 (Ne.symm hac) := fun x =>
    (hmem _).1 (List.mem_cons.2 (Or.inr (List.mem_singleton.2 rfl))) x
  have hedge₂ : ∀ x i, PD.straightened
      (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1 s)
      [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)] (f x, i + r x) =
      (f (Z.edge (x, i)).1, (Z.edge (x, i)).2 + r (Z.edge (x, i)).1) := fun x i =>
    (D.straightened_resolve_conj_trianglePerm hab hbc hac h₁ h₂ h₃ hs e₂ he₂ hne₂ hp₂ heq
      (f x, i + r x) (hfb x) (hfc x)).trans (hedge x i)
  refine ⟨?_, hinj, hmem, hedge₂, hover⟩
  -- a state that cuts the corner at `a` off and passes between the strands at `b` and `c`
  obtain ⟨t, hta, htb, htc⟩ : ∃ t : D.State, t a.1 = s ∧ t b.1 = (!D.isOver b) ∧
      t c.1 = !D.isOver c :=
    ⟨fun x => if x = a.1 then s else if x = b.1 then !D.isOver b else !D.isOver c, if_pos rfl,
      (if_neg (Ne.symm hab)).trans (if_pos rfl),
      (if_neg (Ne.symm hac)).trans (if_neg (Ne.symm hbc))⟩
  have hnum := D.numCircles_conj_trianglePerm hab hbc hac h₁ h₂ h₃ e₂ he₂ hne₂ hp₂ heq t
    (hta.trans hs.symm) htb htc
  have n1 := D.numCircles_resolve_of_eq a.1 s t hta
  have n2 := PD.numCircles_resolve_of_eq
    { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1 s t hta
  have hnb : ∀ v : Bool, v ≠ !v := by decide
  have htB : t (skip a.1 (unskip a.1 b.1 (Ne.symm hab))) = !D.isOver b :=
    (congrArg t (skip_unskip a.1 b.1 (Ne.symm hab))).trans htb
  have htC : t (skip a.1 (unskip a.1 c.1 (Ne.symm hac))) = !D.isOver c :=
    (congrArg t (skip_unskip a.1 c.1 (Ne.symm hac))).trans htc
  -- the circles of the erased code, counted in the first smoothed code
  have hiB : (D.resolve a.1 s).isOver (unskip a.1 b.1 (Ne.symm hab), b.2) = D.isOver b :=
    congrArg (fun x => D.isOver (x, b.2)) (skip_unskip a.1 b.1 (Ne.symm hab))
  have hiC : (D.resolve a.1 s).isOver (unskip a.1 c.1 (Ne.symm hac), c.2) = D.isOver c :=
    congrArg (fun x => D.isOver (x, c.2)) (skip_unskip a.1 c.1 (Ne.symm hac))
  have p1 := numCircles_smooth_of_bigon_pass (D := D.resolve a.1 s) huv hb1 hb2
    (fun x => t (skip a.1 x)) (fun h => hnb _ (hiB.symm.trans (h.trans htB)))
    (fun h => hnb _ (hiC.symm.trans (h.trans htC)))
  have r1 : Z.numCircles (fun x => t (skip a.1 (f x))) = D.numCircles t :=
    (q1 fun x => t (skip a.1 x)).trans ((congrArg (· + (D.resolve a.1 s).loops) p1.symm).trans
      (((D.resolve a.1 s).numCircles_eq _).symm.trans n1))
  -- the same for the second smoothed code
  obtain ⟨e0, e1, e2⟩ := D.conj_trianglePerm_rot_opp hab hbc hac h₁ h₂ h₃ heq
  obtain ⟨hb1', hb2'⟩ := PD.resolve_triangle_bigon
    (D := { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }) (a := D.opp a)
    (b := D.opp b) (c := D.opp c) hab hac e0 e1 e2
    (PD.smooth_const_of_isOver
      (D := { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }) (d := D.opp a)
      ((D.isOver_opp a).trans hs)).1
  have hiB' : PD.isOver (PD.resolve
      { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }
      a.1 s) (unskip a.1 b.1 (Ne.symm hab), (D.opp b).2) = D.isOver b :=
    (congrArg (fun x => D.isOver (x, (D.opp b).2)) (skip_unskip a.1 b.1 (Ne.symm hab))).trans
      (D.isOver_opp b)
  have hiC' : PD.isOver (PD.resolve
      { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }
      a.1 s) (unskip a.1 c.1 (Ne.symm hac), (D.opp c).2) = D.isOver c :=
    (congrArg (fun x => D.isOver (x, (D.opp c).2)) (skip_unskip a.1 c.1 (Ne.symm hac))).trans
      (D.isOver_opp c)
  have p2 := numCircles_smooth_of_bigon_pass
    (D := PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1 s)
        huv hb1'
    hb2' (fun x => t (skip a.1 x)) (fun h => hnb _ (hiB'.symm.trans (h.trans htB)))
    (fun h => hnb _ (hiC'.symm.trans (h.trans htC)))
  have hv₂ : PD.ErasesVia
      (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1 s)
      [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)]
      { Z with loops := ((PD.resolve
          { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }
          a.1 s).loops + PD.closedStrands
            (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1
                s)
            [unskip a.1 b.1 (Ne.symm hab), unskip a.1 c.1 (Ne.symm hac)]) } f r :=
    ⟨rfl, hinj, hmem, hedge₂, hover⟩
  have r2 := (hv₂.numCircles_eq hnd fun x => t (skip a.1 x)).trans
    ((congrArg (· + (PD.resolve
        { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }
        a.1 s).loops) p2.symm).trans
      (((PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }
        a.1 s).numCircles_eq _).symm.trans (n2.trans hnum)))
  have k1 : Z.numCircles (fun x => t (skip a.1 (f x))) =
      PD.numCircles { Z with loops := 0 } (fun x => t (skip a.1 (f x))) + Z.loops := rfl
  have k2 := r2.trans r1.symm
  have k3 : ∀ L : ℕ, PD.numCircles { Z with loops := L } (fun x => t (skip a.1 (f x))) =
      PD.numCircles { Z with loops := 0 } (fun x => t (skip a.1 (f x))) + L := fun _ => rfl
  rw [k1] at r1
  rw [k3] at r2
  omega

end PD

end FurtherProofs.RationalSurgery.Diagram

namespace FurtherProofs.RationalSurgery.Diagram

open _root_.Diagram
open FurtherProofs.RationalSurgery

namespace PD

open _root_.Diagram.PD
open Equiv

/-- **The corner of a triangle cut off, before and after the move, with directions.**  Let the
arcs `e₂` be obtained from the arcs of a planar code by the exchange of passages at a triangle
with corners `a`, `b`, `c`, where `b` and `c` carry different labels, and let both codes be
smoothed at the crossing of `a` by joining `a` to the next dart counterclockwise, with directions
induced from directions on the darts of the code.  In each of the two smoothed codes the triangle
has become a face with two sides, with corners of different labels, and erasing the two corners
gives the same planar code with the same directions. -/
theorem exists_erasesCarrying_resolve_conj_trianglePerm {D : PD} (hD : D.IsPlanar)
    (o : D.Orientation) {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (hov : D.isOver b ≠ D.isOver c) {s s₂ : Bool} (hs : D.isOver a = s) (hs₂ : D.isOver a = s₂)
    (e₂ : D.Dart → D.Dart) (he₂ : ∀ d, e₂ (e₂ d) = d) (hne₂ : ∀ d, e₂ d ≠ d) (hp₂ : Fact
        (IsPlanarPairing e₂))
    (heq : ∀ d, e₂ d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
    (o₁ : (D.resolve a.1 s).Orientation)
    (o₂ : (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1
      s₂).Orientation)
    (ho₁ : ∀ p, o₁.out p = o.out (D.resolveDart a.1 s p))
    (ho₂ : ∀ p, o₂.out p = o.out
      (PD.resolveDart { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1
          s₂ p)) :
    ∃ (Z : Σ D : PD, D.Orientation) (u v : (D.resolve a.1 s).Dart)
      (u' v' : (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }
          a.1
        s₂).Dart), Z.1.IsPlanar ∧
      u.1 ≠ v.1 ∧ (D.resolve a.1 s).edge ((D.resolve a.1 s).rot u) = v ∧
      (D.resolve a.1 s).edge ((D.resolve a.1 s).rot v) = u ∧
      (D.resolve a.1 s).isOver u ≠ (D.resolve a.1 s).isOver v ∧
      (D.resolve a.1 s).ErasesCarrying [u.1, v.1] Z.1 o₁.out Z.2.out ∧
      u'.1 ≠ v'.1 ∧
      (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1
          s₂).edge
        ((PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1
            s₂).rot u') =
          v' ∧
      (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1
          s₂).edge
        ((PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1
            s₂).rot v') =
          u' ∧
      (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1
          s₂).isOver u' ≠
        (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1
            s₂).isOver v' ∧
      (PD.resolve { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ } a.1
          s₂).ErasesCarrying
        [u'.1, v'.1] Z.1 o₂.out Z.2.out := by
  subst hs
  subst hs₂
  -- the two corners of the face, before and after the move
  have hne : unskip a.1 b.1 (Ne.symm hab) ≠ unskip a.1 c.1 (Ne.symm hac) := fun h =>
    hbc ((skip_unskip a.1 b.1 (Ne.symm hab)).symm.trans
      ((congrArg (skip a.1) h).trans (skip_unskip a.1 c.1 (Ne.symm hac))))
  have hF₁ := resolve_triangle_bigon hab hac h₁ h₂ h₃ (D.smooth_const_of_isOver rfl).1
  obtain ⟨q₁, q₂, q₃⟩ := conj_trianglePerm_rot_opp hab hbc hac h₁ h₂ h₃ heq
  have hF₂ := resolve_triangle_bigon
    (D := { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }) (a := D.opp a)
    (b := D.opp b) (c := D.opp c) hab hac q₁ q₂ q₃
    (s := D.isOver a) (if_pos (D.isOver_opp a))
  obtain ⟨Z, f, r, hZ, hE₁, hE₂⟩ := exists_erasesVia_resolve_conj_trianglePerm hD hab hbc hac
    h₁ h₂ h₃ rfl e₂ he₂ hne₂ hp₂ heq
  obtain ⟨oZ, hoZ⟩ := hE₁.exists_orientation o₁
  have hio : ∀ (x : D.Dart) (hx : a.1 ≠ x.1) (k : ZMod 4),
      D.isOver (skip a.1 (unskip a.1 x.1 (Ne.symm hx)), x.2 + k) = D.isOver (x.1, x.2 + k) :=
    fun x hx k => congrArg (fun y => D.isOver (y, x.2 + k)) (skip_unskip a.1 x.1 (Ne.symm hx))
  refine ⟨⟨Z, oZ⟩, (unskip a.1 b.1 (Ne.symm hab), b.2), (unskip a.1 c.1 (Ne.symm hac), c.2),
    (unskip a.1 b.1 (Ne.symm hab), b.2 + 2), (unskip a.1 c.1 (Ne.symm hac), c.2 + 2), hZ, hne,
    hF₁.1, hF₁.2, ?_, ⟨f, r, hE₁, hoZ⟩, hne, hF₂.1, hF₂.2, ?_, ⟨f, r, hE₂, fun x i => ?_⟩⟩
  · have k1 := hio b hab 0
    have k2 := hio c hac 0
    rw [add_zero] at k1 k2
    show D.isOver (skip a.1 (unskip a.1 b.1 (Ne.symm hab)), b.2) ≠
      D.isOver (skip a.1 (unskip a.1 c.1 (Ne.symm hac)), c.2)
    rw [k1, k2]
    exact hov
  · show D.isOver (skip a.1 (unskip a.1 b.1 (Ne.symm hab)), b.2 + 2) ≠
      D.isOver (skip a.1 (unskip a.1 c.1 (Ne.symm hac)), c.2 + 2)
    rw [hio b hab 2, hio c hac 2]
    exact fun h => hov ((D.isOver_opp b).symm.trans (h.trans (D.isOver_opp c)))
  · rw [ho₂, ← hoZ, ho₁]
    rfl

end PD

end FurtherProofs.RationalSurgery.Diagram

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram FurtherProofs.RationalSurgery.Diagram PD

/-- The oriented form of `Diagram.PD.exists_erasesCarrying_resolve_conj_trianglePerm`: the
statement of `LinkPoly.Descent.triangle_smoothings_bigon` for arcs `e₂` given by the exchange of
passages at the triangle. -/
theorem triangle_smoothings_bigon_aux {D : PD} (hD : D.IsPlanar) (o : D.Orientation)
    {a b c : D.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : D.edge (D.rot a) = b) (h₂ : D.edge (D.rot b) = c) (h₃ : D.edge (D.rot c) = a)
    (hov : D.isOver b ≠ D.isOver c) (hout : o.out a ≠ o.out (D.rot a))
    (e₂ : D.Dart → D.Dart) (he₂ : ∀ d, e₂ (e₂ d) = d) (hne₂ : ∀ d, e₂ d ≠ d) (hp₂ : Fact
        (IsPlanarPairing e₂))
    (heq : ∀ d, e₂ d = D.trianglePerm a b c (D.edge ((D.trianglePerm a b c).symm d)))
    (hoe₂ : ∀ d, o.out (e₂ d) = !o.out d) :
    ∃ (Z : Σ D : PD, D.Orientation) (u v : (smoothed ⟨D, o⟩ a.1).1.Dart)
      (u' v' : (smoothed ⟨{ D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ },
        ⟨o.out, hoe₂, o.out_opp, o.loopDir⟩⟩ a.1).1.Dart), Z.1.IsPlanar ∧
      u.1 ≠ v.1 ∧ (smoothed ⟨D, o⟩ a.1).1.edge ((smoothed ⟨D, o⟩ a.1).1.rot u) = v ∧
      (smoothed ⟨D, o⟩ a.1).1.edge ((smoothed ⟨D, o⟩ a.1).1.rot v) = u ∧
      (smoothed ⟨D, o⟩ a.1).1.isOver u ≠ (smoothed ⟨D, o⟩ a.1).1.isOver v ∧
      (smoothed ⟨D, o⟩ a.1).1.ErasesCarrying [u.1, v.1] Z.1 (smoothed ⟨D, o⟩ a.1).2.out
        Z.2.out ∧
      u'.1 ≠ v'.1 ∧
      (smoothed ⟨{ D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ },
        ⟨o.out, hoe₂, o.out_opp, o.loopDir⟩⟩ a.1).1.edge
        ((smoothed ⟨{ D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ },
          ⟨o.out, hoe₂, o.out_opp, o.loopDir⟩⟩ a.1).1.rot u') = v' ∧
      (smoothed ⟨{ D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ },
        ⟨o.out, hoe₂, o.out_opp, o.loopDir⟩⟩ a.1).1.edge
        ((smoothed ⟨{ D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ },
          ⟨o.out, hoe₂, o.out_opp, o.loopDir⟩⟩ a.1).1.rot v') = u' ∧
      (smoothed ⟨{ D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ },
        ⟨o.out, hoe₂, o.out_opp, o.loopDir⟩⟩ a.1).1.isOver u' ≠
        (smoothed ⟨{ D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ },
          ⟨o.out, hoe₂, o.out_opp, o.loopDir⟩⟩ a.1).1.isOver v' ∧
      (smoothed ⟨{ D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ },
        ⟨o.out, hoe₂, o.out_opp, o.loopDir⟩⟩ a.1).1.ErasesCarrying [u'.1, v'.1] Z.1
        (smoothed ⟨{ D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ },
          ⟨o.out, hoe₂, o.out_opp, o.loopDir⟩⟩ a.1).2.out Z.2.out := by
  have hs : D.isOver a = D.orientedState o a.1 :=
    (D.orientedState_of_out_rot_ne o (Ne.symm hout)).symm
  exact exists_erasesCarrying_resolve_conj_trianglePerm hD o hab hbc hac h₁ h₂ h₃ hov hs
    (PD.orientedState_of_out_rot_ne
        { D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ }
      ⟨o.out, hoe₂, o.out_opp, o.loopDir⟩ (p := a) (Ne.symm hout)).symm e₂ he₂ hne₂ hp₂ heq _ _
    (out_smoothed ⟨D, o⟩ a.1)
    (out_smoothed ⟨{ D with edge := e₂, edge_edge := he₂, edge_ne := hne₂, planar := hp₂ },
      ⟨o.out, hoe₂, o.out_opp, o.loopDir⟩⟩ a.1)

/-- **The smoothing that cuts a corner of a triangle off, before and after the move.**  Let `a`,
`b`, `c` be the corners of a triangle of a planar oriented diagram, where `b` and `c` carry
different labels, and let the strand leave the crossing of `a` at exactly one of `a` and the next
dart counterclockwise, so that the smoothing that respects the orientation joins these two darts.
In the smoothed diagram, and in the smoothing of the diagram with the strand moved across the
triangle, the triangle has become a face with two sides whose corners carry different labels,
and erasing the two corners gives the same planar oriented diagram. -/
theorem triangle_smoothings_bigon {X : Σ D : PD, D.Orientation} (hX : X.1.IsPlanar)
    {a b c : X.1.Dart} (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1)
    (h₁ : X.1.edge (X.1.rot a) = b) (h₂ : X.1.edge (X.1.rot b) = c)
    (h₃ : X.1.edge (X.1.rot c) = a) (hov : X.1.isOver b ≠ X.1.isOver c)
    (hout : X.2.out a ≠ X.2.out (X.1.rot a)) :
    ∃ (Z : Σ D : PD, D.Orientation) (u v : (smoothed X a.1).1.Dart)
      (u' v' : (smoothed (flipped X h₁ h₂ h₃) a.1).1.Dart), Z.1.IsPlanar ∧
      u.1 ≠ v.1 ∧ (smoothed X a.1).1.edge ((smoothed X a.1).1.rot u) = v ∧
      (smoothed X a.1).1.edge ((smoothed X a.1).1.rot v) = u ∧
      (smoothed X a.1).1.isOver u ≠ (smoothed X a.1).1.isOver v ∧
      (smoothed X a.1).1.ErasesCarrying [u.1, v.1] Z.1 (smoothed X a.1).2.out Z.2.out ∧
      u'.1 ≠ v'.1 ∧
      (smoothed (flipped X h₁ h₂ h₃) a.1).1.edge
        ((smoothed (flipped X h₁ h₂ h₃) a.1).1.rot u') = v' ∧
      (smoothed (flipped X h₁ h₂ h₃) a.1).1.edge
        ((smoothed (flipped X h₁ h₂ h₃) a.1).1.rot v') = u' ∧
      (smoothed (flipped X h₁ h₂ h₃) a.1).1.isOver u' ≠
        (smoothed (flipped X h₁ h₂ h₃) a.1).1.isOver v' ∧
      (smoothed (flipped X h₁ h₂ h₃) a.1).1.ErasesCarrying [u'.1, v'.1] Z.1
        (smoothed (flipped X h₁ h₂ h₃) a.1).2.out Z.2.out := by
  obtain ⟨D, o⟩ := X
  exact triangle_smoothings_bigon_aux hX o hab hbc hac h₁ h₂ h₃ hov hout _ _ _ _
    (PD.flipTriangle_edge hab hbc hac h₁ h₂ h₃) _

/-- **The smoothings of a corner of a triangle before and after the move.**  Let `a`, `b`, `c`
be the corners of a triangle of a planar oriented diagram, where `b` and `c` carry different
labels.  The smoothing of the crossing of `a` that respects the orientation, and the same
smoothing after the strand is moved across the triangle, either are the same oriented diagram up
to a relabelling, or both have a face with two sides whose corners carry different labels, and
erasing the two corners gives the same planar oriented diagram. -/
theorem triangle_smoothings {X : Σ D : PD, D.Orientation} (hX : X.1.IsPlanar) {a b c : X.1.Dart}
    (hab : a.1 ≠ b.1) (hbc : b.1 ≠ c.1) (hac : a.1 ≠ c.1) (h₁ : X.1.edge (X.1.rot a) = b)
    (h₂ : X.1.edge (X.1.rot b) = c) (h₃ : X.1.edge (X.1.rot c) = a)
    (hov : X.1.isOver b ≠ X.1.isOver c) :
    IsoCarrying (smoothed X a.1).1 (smoothed (flipped X h₁ h₂ h₃) a.1).1
        (smoothed X a.1).2.out (smoothed (flipped X h₁ h₂ h₃) a.1).2.out ∨
      ∃ (Z : Σ D : PD, D.Orientation) (u v : (smoothed X a.1).1.Dart)
        (u' v' : (smoothed (flipped X h₁ h₂ h₃) a.1).1.Dart), Z.1.IsPlanar ∧
        u.1 ≠ v.1 ∧ (smoothed X a.1).1.edge ((smoothed X a.1).1.rot u) = v ∧
        (smoothed X a.1).1.edge ((smoothed X a.1).1.rot v) = u ∧
        (smoothed X a.1).1.isOver u ≠ (smoothed X a.1).1.isOver v ∧
        (smoothed X a.1).1.ErasesCarrying [u.1, v.1] Z.1 (smoothed X a.1).2.out Z.2.out ∧
        u'.1 ≠ v'.1 ∧
        (smoothed (flipped X h₁ h₂ h₃) a.1).1.edge
          ((smoothed (flipped X h₁ h₂ h₃) a.1).1.rot u') = v' ∧
        (smoothed (flipped X h₁ h₂ h₃) a.1).1.edge
          ((smoothed (flipped X h₁ h₂ h₃) a.1).1.rot v') = u' ∧
        (smoothed (flipped X h₁ h₂ h₃) a.1).1.isOver u' ≠
          (smoothed (flipped X h₁ h₂ h₃) a.1).1.isOver v' ∧
        (smoothed (flipped X h₁ h₂ h₃) a.1).1.ErasesCarrying [u'.1, v'.1] Z.1
          (smoothed (flipped X h₁ h₂ h₃) a.1).2.out Z.2.out := by
  by_cases hout : X.2.out a = X.2.out (X.1.rot a)
  · exact Or.inl (triangle_smoothings_iso hab hbc hac h₁ h₂ h₃ hov hout)
  · exact Or.inr (triangle_smoothings_bigon hX hab hbc hac h₁ h₂ h₃ hov hout)

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
