import Canon.Lemmas.LinkPoly.SmoothingComponents
import Canon.Published3.Diagram.PartialResolution

/-!
# The components of a partial resolution

The components of a partial resolution of a link diagram can be followed in the diagram itself: one
runs along an arc, and at the next crossing along an arc of its smoothing or straight on, as is
prescribed there.

## Main definitions

* `Published3.PartialResolution.join v`: how the ends of strands at each crossing are joined.

## Main results

* `Published3.PartialResolution.numResolvedComponents_eq`: the number of components.
-/

namespace Published3.PartialResolution

open Diagram Diagram.PD LinkPoly.Descent

variable (D : PD) (v : D.Crossing → ZMod 3)

/-- The end of a strand that is joined to a given one at the same crossing. -/
def join (d : D.Dart) : D.Dart :=
  if v d.1 = 2 then D.opp d else D.smooth (fun c => v c = 1) d

/-- The ends of strands at the crossings are joined in pairs. -/
theorem join_involutive : Function.Involutive (join D v) := by
  intro d
  by_cases h : v d.1 = 2
  · rw [join, join, if_pos h, if_pos (show v (D.opp d).1 = 2 from h)]
    exact D.opp_opp d
  · rw [join, join, if_neg h, D.smooth_fst, if_neg h]
    exact D.smooth_involutive _ d

/-- The number of closed curves that are followed in this way. -/
def numCurves : ℕ :=
  numCycles ((join_involutive D v).toPerm * D.edgePerm) / 2 + D.loops

/-- Smoothing one crossing as prescribed does not change the curves. -/
theorem numCurves_resolve {c : D.Crossing} (hc : v c ≠ 2) :
    numCurves (D.resolve c (v c = 1)) (fun x => v (skip c x)) = numCurves D v := by
  generalize hb : decide (v c = 1) = b
  have hS := join_involutive D v
  have hSc : ∀ d : D.Dart, d.1 = c → join D v d = D.smooth (fun _ => b) d := by
    rintro ⟨_, i⟩ rfl
    refine (if_neg hc).trans ?_
    simp only [PD.smooth, hb]
  obtain ⟨n1, -, -, -, -, n6⟩ := D.smooth_zero_two_ne (fun _ => b) c
  have he : Function.Involutive D.edge := D.edge_edge
  have he1 := detach_involutive he (c, 0) (D.smooth (fun _ => b) (c, 0))
  have e1 := numCycles_mul_detach_add he D.edge_ne hS n1 (hSc _ rfl)
  have e2 := numCycles_mul_detach_add he1 (detach_ne D.edge_ne _ _) hS n6 (hSc _ rfl)
  have hL := D.resolveLoops_eq_detach c b
  have hcard : Nat.card {d : D.Dart // d ∉ Set.range (D.resolveDart c b)} = 4 := by
    have h1 := D.card_darts_mem (cs := [c]) (List.nodup_singleton _)
    rw [List.length_singleton, mul_one] at h1
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun d => ?_)).trans h1
    rw [List.mem_singleton]
    refine ⟨fun h => by_contra fun hd => h (D.exists_resolveDart_eq c b hd), ?_⟩
    rintro h ⟨u, rfl⟩
    exact D.resolveDart_fst_ne c b u h
  have hE : ∀ d, detach (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2)
      (D.smooth (fun _ => b) (c, 2)) d = D.resolveEdge c b d := fun d =>
    (congrFun (D.resolveEdge_eq_detach c b) d).symm
  have e3 := numCycles_eq_add_card_not_range
    ((join_involutive (D.resolve c b) fun x => v (skip c x)).toPerm * (D.resolve c b).edgePerm)
    (hS.toPerm * (detach_involutive he1 (c, 2) (D.smooth (fun _ => b) (c, 2))).toPerm _)
    (D.resolveDart c b) (D.resolveDart_injective c b)
    (fun y => by
      change join D v (detach (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2)
        (D.smooth (fun _ => b) (c, 2)) (D.resolveDart c b y)) = D.resolveDart c b
          (join (D.resolve c b) (fun x => v (skip c x)) ((D.resolve c b).edge y))
      rw [hE, ← D.resolveDart_edge]
      generalize (D.resolve c b).edge y = z
      unfold join
      by_cases hz : v (skip c z.1) = 2
      · exact (if_pos hz).trans (congrArg (D.resolveDart c b) (if_pos hz :
          (if v (skip c z.1) = 2 then (D.resolve c b).opp z else _) = (D.resolve c b).opp z)).symm
      · exact (if_neg hz).trans ((D.resolveDart_smooth c b (fun x => v x = 1) z).symm.trans
          (congrArg (D.resolveDart c b) (if_neg hz).symm)))
    (fun x hx => by
      have hxc : x.1 = c := by
        by_contra h
        exact hx (D.exists_resolveDart_eq c b h)
      change join D v (detach (detach D.edge (c, 0) (D.smooth (fun _ => b) (c, 0))) (c, 2)
        (D.smooth (fun _ => b) (c, 2)) x) = x
      rw [hE]
      have h1 : D.resolveEdge c b x = D.smooth (fun _ => b) x := if_pos hxc
      rw [h1, hSc _ ((D.smooth_fst _ x).trans hxc)]
      exact D.smooth_involutive _ x)
  rw [hcard] at e3
  have e5 : (he.toPerm D.edge : Equiv.Perm D.Dart) = D.edgePerm := rfl
  rw [e5] at e1
  rw [numCurves, numCurves, loops_resolve, hL]
  split_ifs at e1 e2 ⊢ <;> omega

/-- When all crossings are kept, the curves are the components. -/
theorem numCurves_two : numCurves D (fun _ => 2) = D.numComponentsB := by
  have h : (join_involutive D fun _ => 2).toPerm = D.oppPerm := Equiv.ext fun _ => rfl
  rw [numCurves, h]
  rfl

/-- The crossings with the numbers below `i` are smoothed or kept, the others kept. -/
theorem numComponents_smoothFirst (w : ℕ → ZMod 3) (i : ℕ) (hi : i ≤ D.numCrossings) :
    (smoothFirst i (fun j => w j) D).numComponentsB =
      numCurves D fun c => if c.1 < i then w c else 2 := by
  induction i generalizing D with
  | zero => exact (numCurves_two D).symm
  | succ i ih =>
    let u : D.Crossing → ZMod 3 := fun c => if c.1 < i + 1 then w c else 2
    have hu : u ⟨i, hi⟩ = w i := if_pos i.lt_succ_self
    by_cases h : w i = 2
    · have h1 : smoothFirst (i + 1) (fun j => w j) D = smoothFirst i (fun j => w j) D :=
        congrArg (smoothFirst i fun j => w j) (dif_neg fun h' => h'.1 h)
      rw [h1, ih D (Nat.le_of_succ_le hi)]
      congr 1
      funext c
      rcases lt_trichotomy c.1 i with hc | hc | hc
      · rw [if_pos hc, if_pos (Nat.lt_succ_of_lt hc)]
      · rw [if_neg hc.not_lt, if_pos (by omega), hc, h]
      · rw [if_neg (by omega), if_neg (by omega)]
    · have h1 : smoothFirst (i + 1) (fun j => w j) D =
          smoothFirst i (fun j => w j) (D.resolve ⟨i, hi⟩ (w i = 1)) :=
        congrArg (smoothFirst i fun j => w j) (dif_pos ⟨h, hi⟩)
      have h2 := numCurves_resolve D u (c := ⟨i, hi⟩) (hu ▸ h)
      rw [hu] at h2
      rw [h1, ih _ (show i ≤ D.numCrossings - 1 by omega), ← h2]
      congr 1
      funext x
      have hx := skip_val (⟨i, hi⟩ : Fin D.numCrossings) x
      change (if x.1 < i then w x.1 else 2) = if (skip (⟨i, hi⟩ : Fin D.numCrossings) x).1 < i + 1
        then w (skip (⟨i, hi⟩ : Fin D.numCrossings) x).1 else 2
      rw [hx]
      by_cases hxi : x.1 < i
      · rw [if_pos hxi, if_pos hxi, if_pos (Nat.lt_succ_of_lt hxi)]
      · rw [if_neg hxi, if_neg hxi, if_neg (by omega)]

/-- **The number of components** of a partial resolution is the number of curves that are followed
in the diagram as it prescribes. -/
theorem numResolvedComponents_eq : numResolvedComponents D v = numCurves D v := by
  let w : ℕ → ZMod 3 := fun i => if h : i < D.numCrossings then v ⟨i, h⟩ else 2
  have hw : (fun j : Fin D.numCrossings => w j) = v := funext fun j => dif_pos j.2
  have h := numComponents_smoothFirst D w _ le_rfl
  rw [hw] at h
  exact h.trans (congrArg (numCurves D) (funext fun c => (if_pos c.2).trans (dif_pos c.2)))

/-- Crossings that are kept stay as they are. -/
theorem smoothFirst_eq_self {w : ℕ → ZMod 3} {i : ℕ} (h : ∀ j < i, w j = 2) :
    smoothFirst i (fun j => w j) D = D := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h1 : smoothFirst (i + 1) (fun j => w j) D = smoothFirst i (fun j => w j) D :=
      congrArg (smoothFirst i fun j => w j) (dif_neg fun h' => h'.1 (h i i.lt_succ_self))
    rw [h1, ih fun j hj => h j (Nat.lt_succ_of_lt hj)]

end Published3.PartialResolution
