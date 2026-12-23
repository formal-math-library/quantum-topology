/-
The state sums of a closed braid at all arcs.
-/
import Canon.Lemmas.Braid.ClosureDiagram.Relabel
import Canon.Lemmas.Lescop.ClosureColouring
import Canon.Lemmas.Lescop.StateSumTransport

/-!
# The state sums at the arcs of a closed braid

The state sum at every arc of a closed braid is the sum over paths of covered gaps at the cut of
the word below the arc, and these sums are proportional to `x - x⁻¹` for the variable `x` of the
arc.

* `Lescop.potentialSum_below`: the state sums at all arcs.
* `Lescop.map_topSum`: the sums over paths at other values of the colours.
* `Lescop.potentialSum_mul_eq`: proportionality.
-/

namespace Lescop

open Braid Diagram LinkPoly

variable {n : ℕ} {R : Type*} [CommRing R]

/-! ### Other values of the colours -/

/-- A ring homomorphism carries the sums over paths along. -/
theorem map_pathSum {S : Type*} [CommRing S] (f : R →+* S) :
    ∀ (w : List (Fin (n + 1 - 1) × Bool)) (T : Fin (n + 1) → Rˣ) (σ τ : Finset (Fin (n + 2))),
      f (pathSum w T σ τ) = pathSum w (fun q => (T q).map f.toMonoidHom) σ τ
  | [], _, _, _ => by simp [pathSum, apply_ite f]
  | a :: w, T, σ, τ => by
    have hweight : ∀ (b : Bool) (l r : Rˣ) (k : ZMod 4), f (cornerWeight b l r k) =
        cornerWeight b (l.map f.toMonoidHom) (r.map f.toMonoidHom) k := fun b l r k => by
      cases b <;> simp [cornerWeight, apply_ite f]
    simp only [pathSum, map_sum, apply_ite f, map_mul, map_zero, hweight, map_pathSum f w]
    rfl

/-- **A ring homomorphism carries the sums at the top along.** -/
theorem map_topSum {S : Type*} [CommRing S] (f : R →+* S) (w : List (Fin (n + 1 - 1) × Bool))
    (T : Fin (n + 1) → Rˣ) (p : Fin (n + 1)) :
    f (topSum w T p) = topSum w (fun q => (T q).map f.toMonoidHom) p := by
  simp only [topSum, map_sum, map_pathSum]

/-! ### All arcs -/

/-- The colouring of the darts below a letter. -/
theorem IsColouring.below {w : List (Fin (n + 1 - 1) × Bool)} {T : Fin (n + 1) → Rˣ}
    {x : Fin w.length × ZMod 4 → Rˣ} (hx : IsColouring w T x) {j : Fin w.length}
    {p : Fin (n + 1)} (hj : Touches w p.val j) :
    x (j, dartAt w j p.val true) = coloursAfter (w.take (j.val + 1)) T p := by
  obtain ⟨h2, h1, h0, h3⟩ := hx j
  rw [List.take_add_one, List.getElem?_eq_getElem j.isLt, Option.toList_some,
    coloursAfter_append]
  change _ = coloursAfter (w.take j.val) T (Equiv.swap _ _ p)
  rcases hj with h | h
  · rw [show dartAt w j p.val true = 3 from (if_pos h).trans (if_pos rfl), h3, h1,
      show p = Burau.lo (w.get j).1 from Fin.ext h]
    exact congrArg _ (Equiv.swap_apply_left _ _).symm
  · rw [show dartAt w j p.val true = 0 from (if_neg (by omega)).trans (if_pos rfl), h0, h2,
      show p = Burau.hi (w.get j).1 from Fin.ext h]
    exact congrArg _ (Equiv.swap_apply_right _ _).symm

/-- Colours that come back below a word come back below each rotation of it. -/
theorem coloursAfter_rotate (u v : List (Fin (n + 1 - 1) × Bool)) {T : Fin (n + 1) → Rˣ}
    (hT : coloursAfter (u ++ v) T = T) :
    coloursAfter (v ++ u) (coloursAfter u T) = coloursAfter u T := by
  rw [coloursAfter_append, ← coloursAfter_append u v, hT]

/-- **The state sum at the arc below any letter.** -/
theorem potentialSum_below : ∀ (u v w : List (Fin (n + 1 - 1) × Bool)), w = u ++ v →
    ∀ (T : Fin (n + 1) → Rˣ), coloursAfter w T = T →
      ∀ (x : Fin w.length × ZMod 4 → Rˣ), IsColouring w T x →
        ∀ (j : Fin w.length) (p : Fin (n + 1)), j.val + 1 = u.length → Touches w p.val j →
          potentialSum (closureDiagram w) (closureOrientation w) x
              (Sum.inl (j, dartAt w j p.val true)) =
            topSum (v ++ u) (coloursAfter u T) p
  | [], v, w, _, T, _, x, _, j, p, hj, _ => absurd hj (by simp)
  | a :: u, v, w, hw, T, hT, x, hx, j, p, hj, htouch => by
    subst hw
    set r := u ++ v with hr
    set e := rotateLetters a r with he
    have hiso := closureDiagram_cons_isIsoVia a r
    set x' : Fin (r ++ [a]).length × ZMod 4 → Rˣ := fun d => x (e.symm d.1, d.2) with hx'
    have hget : ∀ m, (r ++ [a]).get (e m) = (a :: r).get m := get_rotateLetters a r
    have hT' : coloursAfter (r ++ [a]) (coloursBelow a T) = coloursBelow a T :=
      coloursAfter_rotate [a] r hT
    have hxa : IsColouring (r ++ [a]) (coloursBelow a T) x' := by
      intro j'
      obtain ⟨m, rfl⟩ := e.surjective j'
      obtain ⟨h2, h1, h0, h3⟩ := hx m
      have hcol : coloursAfter ((r ++ [a]).take (e m).val) (coloursBelow a T) =
          coloursAfter ((a :: r).take m.val) T := by
        by_cases hm : m.val = 0
        · rw [rotateLetters_val_zero a r m hm, List.take_left, hm, List.take_zero]
          exact hT
        · obtain ⟨s, hs⟩ : ∃ s, m.val = s + 1 := ⟨m.val - 1, by omega⟩
          have hlt := m.isLt
          simp only [List.length_cons] at hlt
          rw [show (e m).val = s from (rotateLetters_val_succ a r m hm).trans (by omega), hs,
            List.take_append_of_le_length (by omega), List.take_succ_cons]
          rfl
      simp only [hx', e.symm_apply_apply, hget, hcol]
      exact ⟨h2, h1, h0, h3⟩
    have hopp : ∀ d, x' ((closureDiagram (r ++ [a])).opp d) = x' d := by
      rintro ⟨c, k⟩
      obtain ⟨-, -, h0, h3⟩ := hxa c
      obtain rfl | rfl | rfl | rfl := zmod_four_cases k
      exacts [h0.symm, h3, h0, h3.symm]
    have hout : ∀ d, (closureOrientation (r ++ [a])).out (hiso.dartEquiv d) =
        (closureOrientation (a :: r)).out d := fun d => by
      rw [hiso.dartEquiv_apply]
      change decide (d.2 + 0 = 0 ∨ d.2 + 0 = 3) = _
      rw [add_zero]
      rfl
    have htr := potentialSum_dartEquiv hiso hout x' hopp
      (Sum.inl (j, dartAt (a :: r) j p.val true))
    have hcomp : (fun d : Fin (a :: r).length × ZMod 4 => x' (e d.1, d.2 + 0)) = x :=
      funext fun d => by
        change x (e.symm (e d.1), d.2 + 0) = x d
        rw [e.symm_apply_apply, add_zero]
        rfl
    change potentialSum (closureDiagram (r ++ [a])) _ x'
        (Sum.inl (e j, dartAt (a :: r) j p.val true + 0)) =
      potentialSum (closureDiagram (a :: r)) _
        (fun d : Fin (a :: r).length × ZMod 4 => x' (e d.1, d.2 + 0)) _ at htr
    have hd : dartAt (a :: r) j p.val true = dartAt (r ++ [a]) (e j) p.val true := by
      unfold dartAt
      rw [hget]
    have htouch' : Touches (r ++ [a]) p.val (e j) := by
      unfold Touches
      rw [hget]
      exact htouch
    refine (congrArg (fun y => potentialSum (closureDiagram (a :: r))
      (closureOrientation (a :: r)) y (Sum.inl (j, dartAt (a :: r) j p.val true)))
      hcomp.symm).trans (htr.symm.trans ?_)
    rw [add_zero, hd]
    rcases Nat.eq_zero_or_pos j.val with h0 | h0
    · obtain rfl : u = [] := List.eq_nil_of_length_eq_zero (by simp at hj; omega)
      refine (potentialSum_top hxa ?_ htouch').trans rfl
      rw [rotateLetters_val_zero a r j h0]
      simp
    · refine (potentialSum_below u (v ++ [a]) _ (by rw [hr, List.append_assoc]) _ hT' x' hxa
        (e j) p ?_ htouch').trans ?_
      · rw [rotateLetters_val_succ a r j (by omega)]
        simp only [List.length_cons] at hj
        omega
      · rw [List.append_assoc, List.singleton_append]
        rfl

/-! ### All arcs at once -/

/-- The state sums at the two ends of an arc agree. -/
theorem potentialSum_edge (D : PD) (o : D.Orientation) (x : D.Dart → Rˣ) (b : D.Dart) :
    potentialSum D o x (Sum.inl (D.edge b)) = potentialSum D o x (Sum.inl b) := by
  have h : ∀ s, IsPotentialState D (D.edge b) s ↔ IsPotentialState D b s := fun s => by
    simp only [IsPotentialState, D.edge_edge]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;>
      exact ⟨fun c => (h1 c).symm, h2, fun d => or_left_comm.1 (h3 d)⟩
  simp only [potentialSum, h]

/-- A position without crossings leaves no sum. -/
theorem topSum_eq_zero_of_not_touches {w : List (Fin (n + 1 - 1) × Bool)} (hn : 0 < n)
    {q : Fin (n + 1)} (hq : ∀ j, ¬ Touches w q.val j) (T : Fin (n + 1) → Rˣ) (p : Fin (n + 1)) :
    topSum w T p = 0 := by
  rcases Nat.eq_zero_or_pos w.length with hw | hw
  · obtain rfl := List.eq_nil_of_length_eq_zero hw
    refine topSum_eq_zero_of_midCount_eq_zero T p (g := ⟨1, by omega⟩) ?_ ?_ ?_
    · simp
    · simp [Fin.ext_iff]
      omega
    · simp [midCount, midsBefore]
  · obtain ⟨g, h0, hl, hg⟩ := exists_midCount_eq_zero_of_not_touches hw hq
    exact topSum_eq_zero_of_midCount_eq_zero T p h0 hl hg

/-- **The state sums at all arcs are proportional**, when the variables are read on the
components and the strands at the top are labelled by their components. -/
theorem potentialSum_mul_eq {w : List (Fin (n + 1 - 1) × Bool)}
    {X : (closureDiagram w).Component → Rˣ} {lab : Fin (n + 1) → (closureDiagram w).Component}
    (hT : coloursAfter w (X ∘ lab) = X ∘ lab)
    (hx : IsColouring w (X ∘ lab) fun d => X ((closureDiagram w).componentOf d))
    (b : Fin w.length × ZMod 4) :
    potentialSum (closureDiagram w) (closureOrientation w)
          (fun e => X ((closureDiagram w).componentOf e)) (Sum.inl b) *
        ((X (lab (Fin.last n)) : R) - ((X (lab (Fin.last n)))⁻¹ : Rˣ)) =
      topSum w (X ∘ lab) (Fin.last n) *
        ((X ((closureDiagram w).componentOf b) : R) -
          ((X ((closureDiagram w).componentOf b))⁻¹ : Rˣ)) := by
  let D := closureDiagram w
  set T := X ∘ lab
  set Q := topSum w T (Fin.last n)
  let d : D.Component → R := fun c => (X c : R) - ((X c)⁻¹ : Rˣ)
  set a := lab (Fin.last n)
  have hbelow : ∀ (b : Fin w.length × ZMod 4) (j : Fin w.length) (p : Fin (n + 1)),
      Touches w p.val j → ((j, dartAt w j p.val true) : Fin w.length × ZMod 4) = b →
        potentialSum D (closureOrientation w) (fun e => X (D.componentOf e)) (Sum.inl b) * d a =
          Q * d (D.componentOf b) := by
    rintro _ j p hj rfl
    have hsplit : w = w.take (j.val + 1) ++ w.drop (j.val + 1) := (List.take_append_drop _ _).symm
    have hsum := potentialSum_below (w.take (j.val + 1)) (w.drop (j.val + 1)) w hsplit T hT _ hx
      j p (by rw [List.length_take]; omega) hj
    have hcut := topSum_cut_mul (w.take (j.val + 1)) (w.drop (j.val + 1))
      (T := T) (by rw [← hsplit]; exact hT) p
    rw [← hsplit, ← hx.below hj] at hcut
    exact (congrArg (· * d a) hsum).trans hcut
  by_cases hb : b.2 = 0 ∨ b.2 = 3
  · refine hbelow b b.1 ⟨dartPosition w b, dartPosition_lt w b⟩
      ((mem_lettersAt w _ _).1 (mem_lettersAt_dartPosition w b)) (Prod.ext rfl ?_)
    exact (congrArg (dartAt w b.1 (dartPosition w b)) (decide_eq_true hb).symm).trans
      (dartAt_dartPosition w b)
  · have hlow : (closureEdge w b).2 = 0 ∨ (closureEdge w b).2 = 3 :=
      (closureEdge_below_iff w b).2 hb
    have h := hbelow (closureEdge w b) (closureEdge w b).1
      ⟨dartPosition w (closureEdge w b), dartPosition_lt w _⟩
      ((mem_lettersAt w _ _).1 (mem_lettersAt_dartPosition w _)) (Prod.ext rfl
        ((congrArg (dartAt w _ _) (decide_eq_true hlow).symm).trans (dartAt_dartPosition w _)))
    exact ((congrArg (· * d a) (potentialSum_edge D (closureOrientation w) _ b)).symm.trans
      h).trans (congrArg (fun c => Q * d c) (D.componentOf_edge b))

/-- Without a crossing at some position all state sums vanish. -/
theorem potentialSum_eq_zero_of_loops {w : List (Fin (n + 1 - 1) × Bool)}
    (h2 : 2 ≤ Fintype.card (closureDiagram w).Component) (hl : (closureDiagram w).loops ≠ 0)
    (x : Fin w.length × ZMod 4 → Rˣ)
    (b : (Fin w.length × ZMod 4) ⊕ Fin (closureDiagram w).loops) :
    potentialSum (closureDiagram w) (closureOrientation w) x b = 0 := by
  rcases b with b | k
  · exact if_neg hl
  · refine if_neg ?_
    rintro ⟨hc, hl⟩
    have hsub : Subsingleton (closureDiagram w).Component := ⟨fun a a' => by
      have : IsEmpty (closureDiagram w).Dart := ⟨fun d => (Fin.cast hc d.1).elim0⟩
      have : Subsingleton (Fin (closureDiagram w).loops) := by rw [hl]; infer_instance
      rcases (closureDiagram w).exists_eq_componentOf_or_loopComponent a with ⟨d, -⟩ | ⟨i, rfl⟩
      · exact (IsEmpty.false d).elim
      rcases (closureDiagram w).exists_eq_componentOf_or_loopComponent a' with ⟨d, -⟩ | ⟨i', rfl⟩
      · exact (IsEmpty.false d).elim
      rw [Subsingleton.elim i i']⟩
    have := Fintype.card_le_one_iff_subsingleton.2 hsub
    omega

/-- A position without crossings makes the sum at the top vanish. -/
theorem topSum_eq_zero_of_loops {w : List (Fin (n + 1 - 1) × Bool)} (hn : 0 < n)
    (hl : (closureDiagram w).loops ≠ 0) (T : Fin (n + 1) → Rˣ) (p : Fin (n + 1)) :
    topSum w T p = 0 := by
  obtain ⟨q, hq⟩ : ∃ q : Fin (n + 1), ∀ j, ¬ Touches w q.val j := by
    by_contra hne
    refine hl ?_
    rw [loops_closureDiagram_eq_natCard, Nat.card_eq_zero]
    exact Or.inl ⟨fun q => hne ⟨q.1, q.2⟩⟩
  exact topSum_eq_zero_of_not_touches hn hq T p

end Lescop
