/-
The edges along which plaquette curves run.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.CutFaces
import Canon.Lemmas.LatticeConjectures.WalkerWang.Surface.Crossing
import Canon.FurtherNotions.BoundaryStrings.SurfacePath

/-!
# Chains of edges and crossings

Each curve on the boundary surface of the thickened graph runs along a chain of edges. A combination
of curves whose chain is zero is the jump of a function on the gaps at each vertex. The changes of
this function across the middles of the edges are a cocycle: they add up to zero along each curve.

## Main results

* `FurtherTheorems.WalkerWang.sum_curveWeight`: the chain of a combination of curves.
* `FurtherTheorems.WalkerWang.sum_crossing_loop`: the cocycle of a function with given jumps.
* `FurtherNotions.BoundaryStrings.SurfacePath.loop_none`: a closed path runs once round its curve.
-/

open CombinatorialMapB Function LatticeConjectures LatticeConjectures.PlaquetteCurves
  FurtherNotions.BoundaryStrings FurtherNotions.WalkerWang

namespace FurtherTheorems.WalkerWang

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}

section List

variable {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The chain of edges of a curve as a sum over the curve. -/
theorem edgeChain_eq_sum (l : List (Γ.SidePoint mid corner)) (d : D) :
    edgeChain l d = (l.map fun x => (if x.2.1 = false ∧ x.1 = d then (1 : ℤ) else 0) -
      if x.2.1 = false ∧ x.1 = Γ.flip d then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [edgeChain, List.countP_cons, decide_eq_true_eq]
    push_cast
    ring

/-- The value of an antisymmetric function at the chain of a curve is twice its sum along the
curve. -/
theorem sum_mul_edgeChain {m : D → ℤ} (hm : ∀ d, m (Γ.flip d) = -m d)
    (l : List (Γ.SidePoint mid corner)) :
    ∑ d, m d * edgeChain l d = 2 * (l.map fun x => if x.2.1 then 0 else m x.1).sum := by
  simp only [edgeChain_eq_sum]
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    refine congrArg (· + _) ?_
    have h : ∀ d, x.1 = Γ.flip d ↔ d = Γ.flip x.1 := fun d =>
      ⟨fun h => by rw [h, Γ.flip_flip], fun h => by rw [h, Γ.flip_flip]⟩
    cases hx : x.2.1
    · simp [mul_sub, Finset.sum_sub_distrib, h, hm]
      ring
    · simp

end List

variable {P : Type*} (L : PlaquetteCurves Γ P)

/-- The sum of a weight of the curves over the middle of an edge is its chain of edges. -/
theorem sum_curveWeight [Fintype P] (σ : P → ℤ) (d : D) :
    ∑ top, ∑ i, curveWeight L.chord joinPoint L.start σ ⟨d, false, top, i⟩ =
      ∑ p, σ p * edgeChain (L.loop p) d := by
  classical
  let I : D → Γ.SidePoint L.mid L.corner → ℤ := fun d x => if x.2.1 = false ∧ x.1 = d then 1 else 0
  have hI : ∀ x, I (Γ.flip d) (joinPoint x) = I d x := by
    rintro ⟨d', _ | _, t, i⟩
    · exact if_congr (and_congr_right fun _ => Γ.flip.injective.eq_iff) rfl rfl
    · rfl
  have hsum : ∀ f : Γ.SidePoint L.mid L.corner → ℤ, ∑ top, ∑ i, f ⟨d, false, top, i⟩ =
      ∑ x, I d x * f x := fun f => by
    rw [Fintype.sum_sigma, Finset.sum_eq_single d]
    · simp [Fintype.sum_sigma, I]
    · intro d' _ h
      simp [I, h]
    · simp
  have hp : ∀ p, edgeChain (L.loop p) d = ∑ x, I d x *
      ((if EntersAt L.chord joinPoint L.start p x then 1 else 0) -
        if EntersAt L.chord joinPoint L.start p (L.chord x) then 1 else 0) := fun p => by
    rw [edgeChain_eq_sum, ← L.sum_filter_entersAt p, Finset.sum_sub_distrib, Finset.sum_filter,
      Finset.sum_filter]
    refine (congrArg (_ - ·)
      (Equiv.sum_comp (Involutive.toPerm joinPoint joinPoint_joinPoint) _).symm).trans ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (if _ then I d x else 0) - (if EntersAt L.chord joinPoint L.start p (joinPoint x) then
      I (Γ.flip d) (joinPoint x) else 0) = _
    rw [hI, L.isCurveFamily.entersAt_join_iff]
    split_ifs <;> ring
  rw [hsum]
  simp only [hp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ * ∑ p, _ = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

variable {L}

/-- The edges along which a curve runs are the same for a larger family. -/
theorem edgeChain_subsystem {Q : Type*} {K : PlaquetteCurves Γ Q} {ι : P → Q} {f}
    (h : IsSubsystem ι L K f) (p : P) :
    edgeChain (K.loop (ι p)) = edgeChain (L.loop p) := by
  rw [loop_subsystem h.1 h.2.1 h.2.2]
  funext d
  simp only [edgeChain, List.countP_map]
  rfl

variable {s : Γ.SidePoint L.mid L.corner → ℤ} {h : L.Gap → ℤ}

/-- A local potential changes by its crossing across the middle of an edge and not at all across a
corner. -/
theorem potential_joinGap (hs : ∀ x, s (joinPoint x) = -s x)
    (hh : IsLocalPotential L (sheetJump L s) h) :
    ∀ g : L.Gap, h (L.joinGap g) = h g + if g.2.1 then 0 else crossing L h g.1
  | ⟨d, true, t, i⟩ => by
    have key : h ⟨d, true, false, i⟩ = h ⟨d, true, true, i⟩ := by
      rw [hh.apply_eq_add_sum d true false i, hh.apply_eq_add_sum d true true i, hh.across]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => by rw [sheetJump_corner hs])
    rw [if_pos rfl, add_zero]
    cases t
    · exact key.symm
    · exact key
  | ⟨d, false, t, i⟩ => by
    rw [if_neg Bool.false_ne_true]
    induction i using Fin.induction with
    | zero =>
      cases t
      · rw [joinGap_mid_zero, hh.turn_mid, hh.across, ← hh.turn_mid, ← joinGap_mid_zero,
          hh.apply_bottom (sheetJump_corner hs), crossing, add_sub_cancel]
      · rw [crossing, add_sub_cancel]
    | succ i ih =>
      have h₁ := hh.jump ⟨d, false, t, i⟩
      have h₂ := hh.jump (joinPoint ⟨d, false, t, i⟩)
      rw [← (joinGap_gapBefore L ⟨d, false, t, i⟩).trans (if_neg Bool.false_ne_true),
        ← (joinGap_gapAfter L ⟨d, false, t, i⟩).trans (if_neg Bool.false_ne_true),
        sheetJump_joinPoint_mid hs rfl] at h₂
      change h ⟨d, false, t, i.succ⟩ = h ⟨d, false, t, i.castSucc⟩ + _ at h₁
      change h (L.joinGap ⟨d, false, t, i.castSucc⟩) = h (L.joinGap ⟨d, false, t, i.succ⟩) + _ at h₂
      rw [h₁]
      linarith

/-- A local potential is constant round each region. -/
theorem potential_cutTurn (hs : ∀ x, s (L.chord x) = -s x)
    (hh : IsLocalPotential L (sheetJump L s) h) (g : L.Gap) : h (cutTurn L g) = h g := by
  have hnext : ∀ g, h (gapNext L g) = h g := fun g => by
    rcases eq_gapBefore_or_last L g with ⟨x, rfl⟩ | e
    · rw [gapNext_gapBefore, hh.chord (sheetJump_chord hs), L.chord_chord]
    · obtain ⟨d, c, t, i⟩ := g
      dsimp only at e
      rw [e, gapNext_last]
      cases c
      · exact (hh.turn_mid d t).symm
      · exact (hh.turn_corner d t).symm
  rcases Bool.eq_false_or_eq_true g.2.2.1 with e | e
  · rw [cutTurn_of_top L e, ← hnext, gapNext_gapPrev]
  · rw [cutTurn_of_bottom L e, hnext]

/-- Along each curve the crossings of a local potential add up to zero. -/
theorem sum_crossing_loop (hs : ∀ x, s (L.chord x) = -s x) (hs' : ∀ x, s (joinPoint x) = -s x)
    (hh : IsLocalPotential L (sheetJump L s) h) (p : P) :
    ((L.loop p).map fun x => if x.2.1 then 0 else crossing L h x.1).sum = 0 := by
  classical
  have hstep : ∀ x, (if x.2.1 then 0 else crossing L h x.1) =
      h (sideGap L (L.chord (joinPoint x))) - h (sideGap L x) := fun x => by
    rw [← cutTurn_join_sideGap, potential_cutTurn hs hh]
    have := potential_joinGap hs' hh (sideGap L x)
    change _ = h (L.joinGap (sideGap L x)) - _
    rw [this, add_sub_cancel_left]
    obtain ⟨d, c, t, i⟩ := x
    cases t <;> rfl
  rw [← L.sum_filter_entersAt]
  simp only [hstep, Finset.sum_sub_distrib, sub_eq_zero]
  refine Finset.sum_nbij' (fun x => L.chord (joinPoint x)) (fun x => joinPoint (L.chord x))
    (fun x hx => ?_) (fun x hx => ?_) (fun x _ => ?_) (fun x _ => ?_) fun _ _ => rfl
  · simpa [entersAt_chord_join_iff] using hx
  · simpa [L.isCurveFamily.entersAt_next_iff] using hx
  · rw [L.chord_chord, joinPoint_joinPoint]
  · rw [joinPoint_joinPoint, L.chord_chord]

/-- A closed path runs once round its curve. -/
theorem _root_.FurtherNotions.BoundaryStrings.SurfacePath.loop_none [DecidableEq V] {X : Type*}
    [TopologicalSpace X] {S : LatticeIn L X} {K : PlaquetteCurves Γ (Option P)}
    (C : SurfacePath S K some none) (hC : C.stop = C.start) : K.loop none = C.start :: C.inner := by
  have hf := C.follows
  have hn : C.start :: C.inner = List.iterate K.next C.start (C.inner.length + 1) := by
    have h := congrArg (List.take (C.inner.length + 1)) hf
    rwa [List.take_iterate, min_eq_left (Nat.le_succ _), List.take_succ_cons,
      List.take_left] at h
  have hper : K.next^[C.inner.length + 1] C.start = C.start := by
    have h := congrArg (fun l => l[C.inner.length + 1]?) hf
    rw [List.getElem?_iterate _ _ _ _ (Nat.lt_succ_self _)] at h
    simpa [hC] using h.symm
  have hmin : Function.minimalPeriod K.next C.start = C.inner.length + 1 := by
    refine le_antisymm (Function.IsPeriodicPt.minimalPeriod_le (Nat.succ_pos _) hper) ?_
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < Function.minimalPeriod K.next C.start :=
      Function.minimalPeriod_pos_of_mem_periodicPts ⟨_, Nat.succ_pos _, hper⟩
    have hmem : C.start ∈ C.inner := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hpos
      rw [zero_add] at hm
      have h := congrArg (fun l => l[m + 1]?) hn
      rw [← hm, List.getElem?_iterate _ _ _ _ hlt, Function.iterate_minimalPeriod, hm,
        List.getElem?_cons_succ] at h
      exact List.mem_of_getElem? h
    exact (List.pairwise_cons.1 C.once).1 _ hmem C.ends_mid.1 C.ends_mid.1 rfl
  rw [PlaquetteCurves.loop, ← C.start_eq, hmin, ← hn]

end FurtherTheorems.WalkerWang
