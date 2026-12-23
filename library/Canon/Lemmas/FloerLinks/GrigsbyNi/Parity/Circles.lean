/-
The generators of an annular diagram of one annular degree as choices of sides of its arcs.
-/
import Canon.Diagram.AnnularCode
import Canon.Khovanov.AnnularComplex
import Canon.Lemmas.Diagram.AnnularWeight
import Canon.Lemmas.Diagram.MergeSplit
import Canon.Lemmas.Khovanov.AnnularFiltration

/-!
# Annular generators as choices of sides

A choice of one side of every arc is a direction of every arc.  It follows a state if it directs
every circle of the state coherently.  Its flux is the number of the meetings with the path from
`X` to `O` at a chosen side less that at the other sides.  The generators of annular degree `k`
over one state are as many as the choices that follow the state and have flux `k`: along a circle
the meetings alternate between the two sides, so a coherently directed circle has flux `1` or `-1`
if it is essential and `0` otherwise.

## Main definitions and results

* `FloerLinks.GrigsbyNi.flux`: the flux of a choice of sides.
* `FloerLinks.GrigsbyNi.card_kDegree_state`: the generators over one state.
-/

open Diagram KhovanovB

namespace FloerLinks.GrigsbyNi

noncomputable section

variable (A : AnnularPD)

/-- The flux of a choice of sides across the path: the meetings at chosen sides count `1`, the
others `-1`. -/
def flux (S : A.toPD.Side → Bool) : ℤ :=
  ∑ m : Fin A.gamma.length, if S (A.gamma.get m) = true then 1 else -1

/-- The choice of sides takes exactly one side of every arc. -/
def IsSideChoice (S : A.toPD.Side → Bool) : Prop :=
  ∀ a, S (A.toPD.otherSide a) = !S a

/-- The directions of the arcs given by a choice of sides agree along the smoothing of a state. -/
def Follows (s : A.toPD.State) (S : A.toPD.Side → Bool) : Prop :=
  ∀ d, S (Sum.inl (A.toPD.smooth s d)) = !S (Sum.inl d)

variable (s : A.toPD.State)

/-- The circle through the arc of a side. -/
def sideCircle (a : A.toPD.Side) : A.toPD.Circle s :=
  A.toPD.circleOf s (A.toPD.sideEdge a)

/-- The two sides of an arc lie on one circle. -/
theorem sideCircle_otherSide (a : A.toPD.Side) :
    sideCircle A s (A.toPD.otherSide a) = sideCircle A s a := by
  rcases a with d | p
  · exact A.toPD.dartCircle_edge s d
  · rfl

/-- Every circle has a side. -/
theorem sideCircle_surjective : Function.Surjective (sideCircle A s) := by
  intro C
  rcases A.toPD.exists_eq_dartCircle_or_eq_loopCircle s C with ⟨d, rfl⟩ | ⟨l, rfl⟩
  · exact ⟨Sum.inl d, rfl⟩
  · exact ⟨Sum.inr (l, false), rfl⟩

/-- The chosen function on sides that tells the two sides of a circle apart. -/
def circleSide (C : A.toPD.Circle s) : A.toPD.Side → ZMod 2 :=
  (A.exists_side s C).choose

/-- A side is inner if the function of its circle takes the value one there. -/
def innerSide (a : A.toPD.Side) : Bool :=
  decide (circleSide A s (sideCircle A s a) a = 1)

/-- Of the two values modulo two exactly one is one. -/
theorem decide_add_one (x : ZMod 2) : decide (x + 1 = 1) = !decide (x = 1) := by
  revert x
  decide

/-- The inner sides are a choice of sides. -/
theorem isSideChoice_innerSide : IsSideChoice A (innerSide A s) := by
  intro a
  simp only [innerSide, sideCircle_otherSide]
  rw [circleSide, (A.exists_side s (sideCircle A s a)).choose_spec.2.1 a,
    if_pos (show A.toPD.circleOf s (A.toPD.sideEdge a) = sideCircle A s a from rfl)]
  exact decide_add_one _

/-- The smoothing passes a circle from one of its sides to the other. -/
theorem circleSide_smooth (d : A.toPD.Dart) :
    circleSide A s (A.toPD.dartCircle s d) (Sum.inl (A.toPD.smooth s d)) =
      circleSide A s (A.toPD.dartCircle s d) (Sum.inl d) + 1 := by
  obtain ⟨hface, hother, -⟩ := (A.exists_side s (A.toPD.dartCircle s d)).choose_spec
  simp only [← circleSide.eq_def] at hface hother
  have hrot : ∀ x : A.toPD.Dart, A.toPD.dartCircle s x = A.toPD.dartCircle s d →
      circleSide A s (A.toPD.dartCircle s d) (Sum.inl (A.toPD.rot x)) =
        circleSide A s (A.toPD.dartCircle s d) (Sum.inl x) + 1 := by
    intro x hx
    have h1 := hface (Sum.inl (A.toPD.edge x)) (Sum.inl (A.toPD.rot x)) <| by
      refine ⟨1, ?_⟩
      rw [zpow_one]
      change A.toPD.rot (A.toPD.edge (A.toPD.edge x)) = _
      rw [A.toPD.edge_edge]
    rw [← h1]
    have h2 := hother (Sum.inl x)
    rw [if_pos (show A.toPD.circleOf s (A.toPD.sideEdge (Sum.inl x)) = _ from hx)] at h2
    exact h2
  rcases A.toPD.smooth_eq_rot_or s d with h | h
  · rw [h, hrot d rfl]
  · have h1 := hrot (A.toPD.smooth s d) (A.toPD.dartCircle_smooth s d)
    rw [h] at h1
    rw [h1, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]

/-- The inner sides follow the state. -/
theorem follows_innerSide : Follows A s (innerSide A s) := by
  intro d
  have h : sideCircle A s (Sum.inl (A.toPD.smooth s d)) = A.toPD.dartCircle s d :=
    A.toPD.dartCircle_smooth s d
  simp only [innerSide, h]
  rw [circleSide_smooth A s d]
  exact decide_add_one _

/-- A choice of sides that follows a state agrees with the inner sides everywhere or nowhere on
each circle. -/
theorem innerSide_beq_eq {S : A.toPD.Side → Bool} (hS : IsSideChoice A S) (hs : Follows A s S)
    {a b : A.toPD.Side} (h : sideCircle A s a = sideCircle A s b) :
    (S a == innerSide A s a) = (S b == innerSide A s b) := by
  rcases a with d | ⟨l, c⟩ <;> rcases b with d' | ⟨l', c'⟩
  · have h' : StateCircles.circleSetoid A.toPD.edge (A.toPD.smooth s) d d' :=
      (A.toPD.dartCircle_eq_iff_circleSetoid s d d').1 h
    clear h
    induction h' with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · rw [show (Sum.inl (A.toPD.edge x) : A.toPD.Side) = A.toPD.otherSide (Sum.inl x) from rfl,
          hS, isSideChoice_innerSide]
        cases S (Sum.inl x) <;> cases innerSide A s (Sum.inl x) <;> rfl
      · rw [hs, follows_innerSide]
        cases S (Sum.inl x) <;> cases innerSide A s (Sum.inl x) <;> rfl
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih ih' => exact ih.trans ih'
  · exact absurd h (A.toPD.dartCircle_ne_loopCircle s d l')
  · exact absurd h.symm (A.toPD.dartCircle_ne_loopCircle s d' l)
  · obtain rfl : l = l' := A.toPD.loopCircle_injective s h
    rcases Bool.eq_or_eq_not c' c with rfl | rfl
    · rfl
    · rw [show (Sum.inr (l, !c) : A.toPD.Side) = A.toPD.otherSide (Sum.inr (l, c)) from rfl,
        hS, isSideChoice_innerSide]
      cases S (Sum.inr (l, c)) <;> cases innerSide A s (Sum.inr (l, c)) <;> rfl

/-- The flux of the inner sides of one circle. -/
def circleFlux (C : A.toPD.Circle s) : ℤ :=
  ∑ m : Fin A.gamma.length,
    if A.meetingCircle s m = C then (if innerSide A s (A.gamma.get m) = true then 1 else -1) else 0

/-- **A coherently directed circle has flux `1` or `-1` if it is essential, and `0` otherwise.** -/
theorem abs_circleFlux (C : A.toPD.Circle s) :
    |circleFlux A s C| = if A.IsEssential s C then 1 else 0 := by
  classical
  by_cases hex : ∃ i, A.meetingCircle s i = C
  swap
  · push Not at hex
    rw [circleFlux, Finset.sum_eq_zero fun i _ => if_neg (hex i), abs_zero, if_neg]
    unfold AnnularPD.IsEssential
    rw [Finset.filter_false_of_mem fun i _ => hex i]
    simp
  obtain ⟨i₀, hi₀⟩ := hex
  set x₀ := A.gamma.get i₀
  set W := A.faceWalk s x₀ with hW
  have hS : ∃ t, W.circ (W.h t) = C := ⟨i₀, (A.circ_faceWalk s x₀ i₀).trans hi₀⟩
  set f := Nat.find hS
  have hf : W.circ (W.h f) = C := Nat.find_spec hS
  have hfirst : ∀ t, t < f → W.circ (W.h t) ≠ C := fun t ht => Nat.find_min hS ht
  have halt : ∀ t, t < W.n → W.circ (W.h t) = C →
      W.side C (W.h t) = W.side C (W.h f) + (W.count C t : ZMod 2) := by
    intro t htn ht
    have hft : f ≤ t := not_lt.1 fun h => hfirst t h ht
    rw [W.side_eq_add C hft htn (W.piece_of_circ _ _ (hf.trans ht.symm))]
    congr 1
    rw [W.natCast_count, ← Finset.sum_range_add_sum_Ico _ hft,
      Finset.sum_eq_zero (s := Finset.range f) (f := W.hit C) fun u hu =>
        if_neg (hfirst u (Finset.mem_range.1 hu)), zero_add]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : W.circ (W.h u) = C
    · rw [if_pos (W.piece_of_circ _ _ (hu.trans hf.symm))]
    · simp [FaceWalk.hit, hu]
  set σ : ℤ := if W.side C (W.h f) = 1 then 1 else -1 with hσ
  have hsum : ∀ m, m ≤ W.n → ∑ t ∈ Finset.range m, (if W.circ (W.h t) = C then
      (if W.side C (W.h t) = 1 then (1 : ℤ) else -1) else 0) =
        if Odd (W.count C m) then σ else 0 := by
    intro m hm
    induction m with
    | zero => simp [FaceWalk.count]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih (by omega), W.count_succ]
      by_cases hmC : W.circ (W.h m) = C
      · rw [if_pos hmC, if_pos hmC, halt m (by omega) hmC]
        rcases Nat.even_or_odd (W.count C m) with he | ho
        · rw [if_neg (Nat.not_odd_iff_even.2 he), if_pos he.add_one,
            ZMod.natCast_eq_zero_iff_even.2 he, add_zero, zero_add]
        · rw [if_pos ho, if_neg (Nat.not_odd_iff_even.2 ho.add_one),
            ZMod.natCast_eq_one_iff_odd.2 ho, hσ]
          have key : ∀ x : ZMod 2,
              ((if x = 1 then (1 : ℤ) else -1) + if x + 1 = 1 then 1 else -1) = 0 := by decide
          exact key _
      · simp [hmC]
  have hval : circleFlux A s C = if Odd (W.count C W.n) then σ else 0 := by
    rw [← hsum W.n le_rfl]
    change _ = ∑ t ∈ Finset.range A.gamma.length, _
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hW, A.circ_faceWalk s x₀ i]
    by_cases hi : A.meetingCircle s i = C
    · rw [if_pos hi, if_pos hi]
      have hget : A.gamma.getD i x₀ = A.gamma.get i := by simp
      have hdef : (A.faceWalk s x₀).side C ((A.faceWalk s x₀).h i) =
          circleSide A s C (A.gamma.get i) := by
        rw [← hget]
        rfl
      have hc : sideCircle A s (A.gamma.get i) = C := hi
      simp only [hdef, innerSide, hc, decide_eq_true_eq]
    · rw [if_neg hi, if_neg hi]
  rw [hval, A.count_faceWalk]
  by_cases ho : A.IsEssential s C
  · rw [if_pos (show Odd _ from ho), if_pos ho, hσ]
    split_ifs <;> simp
  · rw [if_neg (show ¬ Odd _ from ho), if_neg ho, abs_zero]

/-- The direction of a circle with a given label that makes its flux the contribution of the
label to the annular degree. -/
def labelTurn (label : A.toPD.Circle s → Bool) (C : A.toPD.Circle s) : Bool :=
  (!label C) == decide (0 ≤ circleFlux A s C)

/-- The flux of a choice of sides that turns every circle as told. -/
theorem flux_turn (τ : A.toPD.Circle s → Bool) :
    flux A (fun a => innerSide A s a == τ (sideCircle A s a)) =
      ∑ C, if τ C = true then circleFlux A s C else -circleFlux A s C := by
  classical
  unfold flux circleFlux
  have h : ∀ C, (if τ C = true then
      ∑ m : Fin A.gamma.length, (if A.meetingCircle s m = C then
        (if innerSide A s (A.gamma.get m) = true then (1 : ℤ) else -1) else 0)
      else -∑ m : Fin A.gamma.length, (if A.meetingCircle s m = C then
        (if innerSide A s (A.gamma.get m) = true then (1 : ℤ) else -1) else 0)) =
      ∑ m : Fin A.gamma.length, (if A.meetingCircle s m = C then
        (if (innerSide A s (A.gamma.get m) == τ C) = true then (1 : ℤ) else -1) else 0) := by
    intro C
    cases τ C
    · rw [if_neg (by decide), ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      cases innerSide A s (A.gamma.get m) <;> split_ifs <;> simp_all
    · rw [if_pos rfl]
      refine Finset.sum_congr rfl fun m _ => ?_
      cases innerSide A s (A.gamma.get m) <;> rfl
  rw [Finset.sum_congr rfl fun C _ => h C, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rfl

/-- The annular degree of a generator is the flux of the choice of sides of its labels. -/
theorem flux_labelTurn (x : EnhancedState A.toPD) :
    flux A (fun a => innerSide A x.state a == labelTurn A x.state x.label (sideCircle A x.state a))
      = kDegree A x := by
  classical
  rw [flux_turn]
  unfold kDegree
  rw [Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun C _ => ?_
  have h := abs_circleFlux A x.state C
  unfold labelTurn
  by_cases hC : A.IsEssential x.state C
  · rw [if_pos hC] at h
    rcases (abs_eq zero_le_one).1 h with h | h <;> simp [h, hC] <;> cases x.label C <;> simp
  · rw [if_neg hC, abs_eq_zero] at h
    simp [h, hC]

open Classical in
/-- **The generators over one state by flux.** -/
theorem card_kDegree_state (k : ℤ) :
    (Finset.univ.filter fun x : EnhancedState A.toPD => x.state = s ∧ kDegree A x = k).card =
      (Finset.univ.filter fun S : A.toPD.Side → Bool =>
        IsSideChoice A S ∧ Follows A s S ∧ flux A S = k).card := by
  refine Finset.card_bij (fun x _ => fun a =>
    innerSide A x.state a == labelTurn A x.state x.label (sideCircle A x.state a)) ?_ ?_ ?_
  · intro x hx
    obtain ⟨-, rfl, hk⟩ := Finset.mem_filter.1 hx
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun a => ?_, fun d => ?_, ?_⟩
    · simp only [sideCircle_otherSide, isSideChoice_innerSide A x.state a]
      cases innerSide A x.state a <;>
        cases labelTurn A x.state x.label (sideCircle A x.state a) <;> rfl
    · have hc : sideCircle A x.state (Sum.inl (A.toPD.smooth x.state d)) =
          sideCircle A x.state (Sum.inl d) := A.toPD.dartCircle_smooth _ d
      simp only [follows_innerSide A x.state d, hc]
      cases innerSide A x.state (Sum.inl d) <;>
        cases labelTurn A x.state x.label (sideCircle A x.state (Sum.inl d)) <;> rfl
    · rw [flux_labelTurn, hk]
  · intro x hx y hy hxy
    obtain ⟨-, hxs, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨-, hys, -⟩ := Finset.mem_filter.1 hy
    obtain ⟨t, f⟩ := x
    obtain ⟨u, g⟩ := y
    simp only at hxs hys
    subst hxs
    subst hys
    refine congrArg (EnhancedState.mk _) (funext fun C => ?_)
    obtain ⟨a, rfl⟩ := sideCircle_surjective A _ C
    have h := congrFun hxy a
    have key : ∀ i p q r : Bool, ((i == ((!p) == r)) = (i == ((!q) == r))) → p = q := by decide
    exact key _ _ _ _ h
  · intro S hS
    obtain ⟨-, hside, hfol, hflux⟩ := Finset.mem_filter.1 hS
    let label : A.toPD.Circle s → Bool := fun C =>
      (!(S (Function.surjInv (sideCircle_surjective A s) C) ==
        innerSide A s (Function.surjInv (sideCircle_surjective A s) C))) ==
          decide (0 ≤ circleFlux A s C)
    have hturn : (fun a => innerSide A s a == labelTurn A s label (sideCircle A s a)) = S := by
      funext a
      have h := innerSide_beq_eq A s hside hfol
        (Function.surjInv_eq (sideCircle_surjective A s) (sideCircle A s a))
      simp only [labelTurn, label]
      rw [h]
      cases innerSide A s a <;> cases S a <;>
        cases decide (0 ≤ circleFlux A s (sideCircle A s a)) <;> rfl
    refine ⟨⟨s, label⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl, ?_⟩, hturn⟩
    rw [← flux_labelTurn A ⟨s, label⟩, hturn, hflux]

end

end FloerLinks.GrigsbyNi
