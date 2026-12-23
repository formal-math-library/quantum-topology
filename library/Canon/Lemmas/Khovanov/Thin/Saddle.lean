/-
The marked saddle at a crossing.
-/
import Canon.Lemmas.Khovanov.Thin.MarkMul
import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.Diagram.MergeSplit

/-!
# The saddle at a crossing on the chains that are `x` at one of its arcs

Let `p` and `q` be the arcs at the darts `0` and `2` of a crossing `c`.  An enhanced state with
the `A`-smoothing at `c` and the label `x` at `p` has an image `KhovanovB.saddleImage`: the
`B`-smoothing at `c`, the label `x` at `p` and the same labels elsewhere.  The edge of the cube at
`c` sends the chains killed by multiplication by `x` at `p` along this map, up to the sign of the
edge, provided the label at `q` is `1` in the case of a merge, and kills the other states.

## Main results

* `KhovanovB.differential_apply_saddleImage`: the component of the differential across the edge;
* `KhovanovB.differential_apply_eq_zero_of_label`: the states outside the image.
-/

namespace KhovanovB

open Diagram

universe u

variable {R : Type u} [CommRing R] {D : PD} (c : D.Crossing)

/-- The image of an enhanced state under the saddle at `c` that keeps the label `x` on the circle
of the dart `(c, 0)`: the `B`-smoothing at `c`, with the label `x` on the circle through that
dart and the old label on every other circle. -/
noncomputable def saddleImage (x : EnhancedState D) : EnhancedState D :=
  ⟨Function.update x.state c true, fun K =>
    if K = D.circleOf (Function.update x.state c true) (D.edgeOf (c, 0)) then true
    else x.label (D.circleOf x.state
      (D.circleOf_surjective (Function.update x.state c true) K).choose)⟩

/-- The state of the image under the saddle. -/
theorem saddleImage_state (x : EnhancedState D) :
    (saddleImage c x).state = Function.update x.state c true :=
  rfl

/-- The image under the saddle has the label `x` at the first arc of the crossing. -/
theorem saddleImage_label_zero (x : EnhancedState D) :
    (saddleImage c x).label (D.circleOf (saddleImage c x).state (D.edgeOf (c, 0))) = true :=
  if_pos rfl

/-- Away from the two circles at the crossing the saddle keeps the labels. -/
theorem saddleImage_label (x : EnhancedState D) (hx : x.state c = false) (u : D.Edge)
    (h0 : D.circleOf x.state u ≠ D.circleOf x.state (D.edgeOf (c, 0)))
    (h2 : D.circleOf x.state u ≠ D.circleOf x.state (D.edgeOf (c, 2))) :
    (saddleImage c x).label (D.circleOf (saddleImage c x).state u) =
      x.label (D.circleOf x.state u) := by
  set s' := Function.update x.state c true
  show (if D.circleOf s' u = _ then true else _) = _
  set v := (D.circleOf_surjective s' (D.circleOf s' u)).choose
  have hv : D.circleOf s' v = D.circleOf s' u :=
    (D.circleOf_surjective s' (D.circleOf s' u)).choose_spec
  rcases D.isPlanar.circleOf_merge_or_split x.state c hx with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
  · rw [if_neg]
    · congr 1
      rcases (h3 v u).1 hv with h | ⟨-, h | h⟩
      · exact h
      · exact absurd h h0
      · exact absurd h h2
    · intro h
      rcases (h3 u _).1 h with h | ⟨h | h, -⟩
      exacts [h0 h, h0 h, h2 h]
  · rw [if_neg]
    · exact congrArg x.label ((h3 v u).2 (Or.inl hv))
    · exact fun h => h0 ((h3 u _).2 (Or.inl h))

/-- In the split case the second new circle keeps the label of the circle that is split. -/
theorem saddleImage_label_two (x : EnhancedState D) (hx : x.state c = false)
    (hsplit : D.circleOf x.state (D.edgeOf (c, 0)) = D.circleOf x.state (D.edgeOf (c, 2)))
    (hp : x.label (D.circleOf x.state (D.edgeOf (c, 0))) = true) :
    (saddleImage c x).label (D.circleOf (saddleImage c x).state (D.edgeOf (c, 2))) = true := by
  set s' := Function.update x.state c true
  show (if D.circleOf s' (D.edgeOf (c, 2)) = _ then true else _) = _
  split_ifs with h
  · rfl
  · rcases D.isPlanar.circleOf_merge_or_split x.state c hx with ⟨h1, -, -⟩ | ⟨-, -, h3⟩
    · exact absurd hsplit h1
    · exact ((congrArg x.label ((h3 _ (D.edgeOf (c, 2))).2
        (Or.inl (D.circleOf_surjective s' (D.circleOf s' (D.edgeOf (c, 2)))).choose_spec))).trans
        (congrArg x.label hsplit.symm)).trans hp

/-- Two enhanced states with one state and the same label on every arc are equal. -/
theorem EnhancedState.eq_of_edge_label {x y : EnhancedState D} (hs : x.state = y.state)
    (h : ∀ u : D.Edge, x.label (D.circleOf x.state u) = y.label (D.circleOf y.state u)) : x = y :=
  (EnhancedState.eq_iff_label x y).2 ⟨hs, fun d => h (D.edgeOf d), fun l => h (Sum.inr l)⟩

/-- The entry of the edge at `c` vanishes unless the labels away from the crossing are kept. -/
theorem edgeIncidence_eq_zero_of_label {x y : EnhancedState D} {u : D.Edge}
    (h0 : D.circleOf x.state u ≠ D.circleOf x.state (D.edgeOf (c, 0)))
    (h2 : D.circleOf x.state u ≠ D.circleOf x.state (D.edgeOf (c, 2)))
    (h : y.label (D.circleOf y.state u) ≠ x.label (D.circleOf x.state u)) :
    edgeIncidence mulCoeff comulCoeff D c x y = 0 := by
  unfold edgeIncidence
  split_ifs with hc
  all_goals first
    | rfl
    | (exfalso
       obtain ⟨-, -, hd, hl⟩ := hc
       exact h ((forall_edge_label_iff x y _ _).2 ⟨hd, fun l _ _ => hl l⟩ u h0 h2))

/-- The labels at the crossing of two enhanced states with a non-zero entry at the edge. -/
theorem edgeIncidence_ne_zero_labels {x y : EnhancedState D}
    (h : edgeIncidence mulCoeff comulCoeff D c x y ≠ 0)
    (hx : x.label (D.circleOf x.state (D.edgeOf (c, 0))) = true) :
    x.state c = false ∧ y.state = Function.update x.state c true ∧
    y.label (D.circleOf y.state (D.edgeOf (c, 0))) = true ∧
    y.label (D.circleOf y.state (D.edgeOf (c, 2))) = true ∧
    (D.circleOf x.state (D.edgeOf (c, 0)) ≠ D.circleOf x.state (D.edgeOf (c, 2)) →
      x.label (D.circleOf x.state (D.edgeOf (c, 2))) = false) := by
  obtain ⟨hc, hy⟩ := edgeIncidence_ne_zero h
  unfold edgeIncidence at h
  split_ifs at h with h1 h2 h3
  · refine ⟨hc, hy, ?_⟩
    change D.circleOf x.state (D.edgeOf (c, 0)) ≠ D.circleOf x.state (D.edgeOf (c, 2)) ∧
      D.circleOf y.state (D.edgeOf (c, 0)) = D.circleOf y.state (D.edgeOf (c, 2)) at h2
    change mulCoeff (x.label (D.circleOf x.state (D.edgeOf (c, 0))))
      (x.label (D.circleOf x.state (D.edgeOf (c, 2))))
      (y.label (D.circleOf y.state (D.edgeOf (c, 0)))) ≠ 0 at h
    rw [hx] at h
    have key : ∀ b e : Bool, mulCoeff true b e ≠ 0 → b = false ∧ e = true := by decide
    obtain ⟨hb, he⟩ := key _ _ h
    exact ⟨he, h2.2 ▸ he, fun _ => hb⟩
  · refine ⟨hc, hy, ?_⟩
    change D.circleOf x.state (D.edgeOf (c, 0)) = D.circleOf x.state (D.edgeOf (c, 2)) ∧
      D.circleOf y.state (D.edgeOf (c, 0)) ≠ D.circleOf y.state (D.edgeOf (c, 2)) at h3
    change comulCoeff (x.label (D.circleOf x.state (D.edgeOf (c, 0))))
      (y.label (D.circleOf y.state (D.edgeOf (c, 0))))
      (y.label (D.circleOf y.state (D.edgeOf (c, 2)))) ≠ 0 at h
    rw [hx] at h
    have key : ∀ b e : Bool, comulCoeff true b e ≠ 0 → b = true ∧ e = true := by decide
    obtain ⟨hb, he⟩ := key _ _ h
    exact ⟨hb, he, fun hne => absurd h3.1 hne⟩
  · exact absurd rfl h
  · exact absurd rfl h

/-- A non-zero entry of the edge at a state with the label `x` at the first arc leads to the image
under the saddle. -/
theorem eq_saddleImage_of_edgeIncidence_ne_zero {x y : EnhancedState D}
    (h : edgeIncidence mulCoeff comulCoeff D c x y ≠ 0)
    (hx : x.label (D.circleOf x.state (D.edgeOf (c, 0))) = true) : y = saddleImage c x := by
  obtain ⟨hc, hy, hy0, hy2, hxq⟩ := edgeIncidence_ne_zero_labels c h hx
  refine EnhancedState.eq_of_edge_label hy fun u => ?_
  have hq0 : (saddleImage c x).label
      (D.circleOf (saddleImage c x).state (D.edgeOf (c, 0))) = true := saddleImage_label_zero c x
  have hq2 : (saddleImage c x).label
      (D.circleOf (saddleImage c x).state (D.edgeOf (c, 2))) = true := by
    rcases D.isPlanar.circleOf_merge_or_split x.state c hc with ⟨-, h2, -⟩ | ⟨h1, -, -⟩
    · exact (congrArg (saddleImage c x).label h2.symm).trans hq0
    · exact saddleImage_label_two c x hc h1 hx
  obtain ⟨s, ℓ⟩ := y
  obtain rfl : s = Function.update x.state c true := hy
  by_cases h0 : D.circleOf x.state u = D.circleOf x.state (D.edgeOf (c, 0))
  all_goals by_cases h2 : D.circleOf x.state u = D.circleOf x.state (D.edgeOf (c, 2))
  all_goals try
    by_contra hne
    exact h (edgeIncidence_eq_zero_of_label c h0 h2 (by rwa [saddleImage_label c x hc u h0 h2] at hne))
  all_goals
    rcases D.isPlanar.circleOf_merge_or_split x.state c hc with ⟨h1, h2', h3⟩ | ⟨h1, -, h3⟩
    · have hu : D.circleOf (Function.update x.state c true) u =
          D.circleOf (Function.update x.state c true) (D.edgeOf (c, 0)) :=
        (h3 _ _).2 (Or.inr ⟨by tauto, Or.inl rfl⟩)
      exact ((congrArg ℓ hu).trans hy0).trans
        (hq0.symm.trans (congrArg (saddleImage c x).label hu.symm))
    · have hu := (h3 u (D.edgeOf (c, 0))).1 (by
        first | exact h0 | exact h2.trans h1.symm)
      rcases hu with hu | ⟨hu | hu, -⟩
      · exact ((congrArg ℓ hu).trans hy0).trans
          (hq0.symm.trans (congrArg (saddleImage c x).label hu.symm))
      · exact ((congrArg ℓ hu).trans hy0).trans
          (hq0.symm.trans (congrArg (saddleImage c x).label hu.symm))
      · exact ((congrArg ℓ hu).trans hy2).trans
          (hq2.symm.trans (congrArg (saddleImage c x).label hu.symm))

/-- The entry of the edge from a state to its image under the saddle is one, provided that the
label at the second arc is `1` in the case of a merge. -/
theorem edgeIncidence_saddleImage (x : EnhancedState D) (hc : x.state c = false)
    (hx : x.label (D.circleOf x.state (D.edgeOf (c, 0))) = true)
    (hq : D.circleOf x.state (D.edgeOf (c, 0)) ≠ D.circleOf x.state (D.edgeOf (c, 2)) →
      x.label (D.circleOf x.state (D.edgeOf (c, 2))) = false) :
    edgeIncidence mulCoeff comulCoeff D c x (saddleImage c x) = 1 := by
  have hcond := (forall_edge_label_iff x (saddleImage c x)
    (D.dartCircle x.state (c, 0)) (D.dartCircle x.state (c, 2))).1
    fun z h0 h2 => saddleImage_label c x hc z h0 h2
  unfold edgeIncidence
  rw [if_pos ⟨hc, rfl, hcond.1, fun l =>
    hcond.2 l (fun h => Sum.inr_ne_inl h) (fun h => Sum.inr_ne_inl h)⟩]
  have hs0 := saddleImage_label_zero c x
  rcases D.isPlanar.circleOf_merge_or_split x.state c hc with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · rw [if_pos ⟨h1, h2⟩]
    show mulCoeff (x.label (D.circleOf x.state (D.edgeOf (c, 0))))
      (x.label (D.circleOf x.state (D.edgeOf (c, 2))))
      ((saddleImage c x).label (D.circleOf (saddleImage c x).state (D.edgeOf (c, 0)))) = 1
    rw [hx, hq h1, hs0]
    decide
  · rw [if_neg (fun h => h.1 h1), if_pos ⟨h1, h2⟩]
    show comulCoeff (x.label (D.circleOf x.state (D.edgeOf (c, 0))))
      ((saddleImage c x).label (D.circleOf (saddleImage c x).state (D.edgeOf (c, 0))))
      ((saddleImage c x).label (D.circleOf (saddleImage c x).state (D.edgeOf (c, 2)))) = 1
    rw [hx, hs0, saddleImage_label_two c x hc h1 hx]
    decide

/-- The saddle is one-to-one on the states it is used for. -/
theorem saddleImage_inj {x x' : EnhancedState D} (hc : x.state c = false) (hc' : x'.state c = false)
    (hx : x.label (D.circleOf x.state (D.edgeOf (c, 0))) = true)
    (hx' : x'.label (D.circleOf x'.state (D.edgeOf (c, 0))) = true)
    (hq : D.circleOf x.state (D.edgeOf (c, 0)) ≠ D.circleOf x.state (D.edgeOf (c, 2)) →
      x.label (D.circleOf x.state (D.edgeOf (c, 2))) = false)
    (hq' : D.circleOf x'.state (D.edgeOf (c, 0)) ≠ D.circleOf x'.state (D.edgeOf (c, 2)) →
      x'.label (D.circleOf x'.state (D.edgeOf (c, 2))) = false)
    (h : saddleImage c x = saddleImage c x') : x = x' := by
  have hst : x.state = x'.state := by
    funext k
    by_cases hk : k = c
    · subst hk; rw [hc, hc']
    · have := congrFun (congrArg EnhancedState.state h) k
      rwa [saddleImage_state, saddleImage_state, Function.update_of_ne hk,
        Function.update_of_ne hk] at this
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨s', ℓ'⟩ := x'
  obtain rfl : s = s' := hst
  refine EnhancedState.eq_of_edge_label rfl fun u => ?_
  dsimp only at *
  by_cases h0 : D.circleOf s u = D.circleOf s (D.edgeOf (c, 0))
  · rw [h0, hx, hx']
  by_cases h2 : D.circleOf s u = D.circleOf s (D.edgeOf (c, 2))
  · have hne : D.circleOf s (D.edgeOf (c, 0)) ≠ D.circleOf s (D.edgeOf (c, 2)) :=
      fun e => h0 (h2.trans e.symm)
    rw [h2, hq hne, hq' hne]
  · have h1 := saddleImage_label c ⟨s, ℓ⟩ hc u h0 h2
    have h1' := saddleImage_label c ⟨s, ℓ'⟩ hc u h0 h2
    exact h1.symm.trans
      ((congrArg (fun y : EnhancedState D => y.label (D.circleOf y.state u)) h).trans h1')

/-- Every enhanced state with the `B`-smoothing at `c` and the label `x` at both arcs there is the
image of a state under the saddle. -/
theorem exists_saddleImage_eq (y : EnhancedState D) (hy : y.state c = true)
    (h0 : y.label (D.circleOf y.state (D.edgeOf (c, 0))) = true)
    (h2 : y.label (D.circleOf y.state (D.edgeOf (c, 2))) = true) :
    ∃ x : EnhancedState D, x.state c = false ∧
      x.label (D.circleOf x.state (D.edgeOf (c, 0))) = true ∧
      (D.circleOf x.state (D.edgeOf (c, 0)) ≠ D.circleOf x.state (D.edgeOf (c, 2)) →
        x.label (D.circleOf x.state (D.edgeOf (c, 2))) = false) ∧
      saddleImage c x = y := by
  obtain ⟨t, ℓ⟩ := y
  dsimp only at hy h0 h2
  set s := Function.update t c false with hs
  have hsc : s c = false := Function.update_self ..
  have hst : Function.update s c true = t := by
    rw [hs, Function.update_idem, ← hy, Function.update_eq_self]
  let x : EnhancedState D := ⟨s, fun K =>
    if K = D.circleOf s (D.edgeOf (c, 0)) then true
    else if K = D.circleOf s (D.edgeOf (c, 2)) then false
    else ℓ (D.circleOf t (D.circleOf_surjective s K).choose)⟩
  have hx0 : x.label (D.circleOf x.state (D.edgeOf (c, 0))) = true := if_pos rfl
  refine ⟨x, hsc, hx0, fun hne => by
    show (if _ then true else _) = false
    rw [if_neg hne.symm, if_pos rfl], ?_⟩
  refine (eq_saddleImage_of_edgeIncidence_ne_zero c ?_ hx0).symm
  have hag : ∀ z : D.Edge, D.circleOf s z ≠ D.dartCircle s (c, 0) →
      D.circleOf s z ≠ D.dartCircle s (c, 2) →
      ℓ (D.circleOf t z) = x.label (D.circleOf s z) := by
    intro z hz0 hz2
    show _ = if _ then true else _
    rw [if_neg (show ¬ D.circleOf s z = D.circleOf s (D.edgeOf (c, 0)) from hz0)]
    rw [if_neg (show ¬ D.circleOf s z = D.circleOf s (D.edgeOf (c, 2)) from hz2)]
    set w := (D.circleOf_surjective s (D.circleOf s z)).choose
    have hw : D.circleOf s w = D.circleOf s z :=
      (D.circleOf_surjective s (D.circleOf s z)).choose_spec
    rcases D.isPlanar.circleOf_merge_or_split s c hsc with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
    · rw [hst] at h3
      rw [(h3 w z).2 (Or.inl hw)]
    · rcases (h3 w z).1 hw with h | ⟨-, h⟩
      · rw [hst] at h; rw [h]
      · refine absurd ?_ hz0
        rcases h with h | h
        · exact (h3 z _).2 (Or.inl h)
        · exact (h3 z _).2 (Or.inr ⟨Or.inr h, Or.inl rfl⟩)
  have hcond := (forall_edge_label_iff x (⟨t, ℓ⟩ : EnhancedState D) _ _).1 hag
  unfold edgeIncidence
  rw [if_pos ⟨hsc, hst.symm, hcond.1, fun l =>
    hcond.2 l (fun h => Sum.inr_ne_inl h) (fun h => Sum.inr_ne_inl h)⟩]
  rcases D.isPlanar.circleOf_merge_or_split s c hsc with ⟨h1, h1', -⟩ | ⟨h1, h1', -⟩
  · rw [hst] at h1'
    rw [if_pos ⟨h1, h1'⟩]
    show mulCoeff (x.label (D.circleOf s (D.edgeOf (c, 0))))
      (x.label (D.circleOf s (D.edgeOf (c, 2)))) (ℓ (D.circleOf t (D.edgeOf (c, 0)))) ≠ 0
    rw [hx0, h0, show x.label (D.circleOf s (D.edgeOf (c, 2))) = false from
      (if_neg (Ne.symm h1)).trans (if_pos rfl)]
    decide
  · rw [hst] at h1'
    rw [if_neg (fun h => h.1 h1), if_pos ⟨h1, h1'⟩]
    show comulCoeff (x.label (D.circleOf s (D.edgeOf (c, 0)))) (ℓ (D.circleOf t (D.edgeOf (c, 0))))
      (ℓ (D.circleOf t (D.edgeOf (c, 2)))) ≠ 0
    rw [hx0, h0, h2]
    decide

/-- **The component across the edge, at an image under the saddle.**  For a chain on the states
with the `A`-smoothing at `c` that is killed by multiplication by `x` at the first arc, the
differential takes at the image of a state the value of the chain there, up to the sign of the
edge. -/
theorem differential_apply_saddleImage {f : EnhancedState D → R} (hf : f ∈ onFace R D c false)
    (hYf : markMul R D (D.edgeOf (c, 0)) f = 0) {x : EnhancedState D} (hc : x.state c = false)
    (hx : x.label (D.circleOf x.state (D.edgeOf (c, 0))) = true)
    (hq : D.circleOf x.state (D.edgeOf (c, 0)) ≠ D.circleOf x.state (D.edgeOf (c, 2)) →
      x.label (D.circleOf x.state (D.edgeOf (c, 2))) = false) :
    differential R D f (saddleImage c x) = (edgeSign x.state c : R) * f x := by
  have hy : (saddleImage c x).state c = true := Function.update_self ..
  rw [differential_apply, Finset.sum_eq_single x]
  · rw [incidence_eq_edgeSign_mul c x _ hc hy, edgeIncidence_saddleImage c x hc hx hq, mul_one,
      mul_comm]
  · intro z _ hz
    by_cases hzc : z.state c = false
    · by_cases hz0 : z.label (D.circleOf z.state (D.edgeOf (c, 0))) = true
      · rw [incidence_eq_edgeSign_mul c z _ hzc hy]
        by_cases he : edgeIncidence mulCoeff comulCoeff D c z (saddleImage c x) = 0
        · rw [he, mul_zero, Int.cast_zero, mul_zero]
        · exact absurd (saddleImage_inj c hzc hc hz0 hx (edgeIncidence_ne_zero_labels c he hz0).2.2.2.2
            hq (eq_saddleImage_of_edgeIncidence_ne_zero c he hz0).symm) hz
      · rw [(markMul_eq_zero_iff _ f).1 hYf z (Bool.eq_false_iff.2 hz0), zero_mul]
    · rw [hf z hzc, zero_mul]
  · exact fun h => absurd (Finset.mem_univ x) h

/-- The component across the edge of such a chain vanishes at the states in which one of the arcs
at the crossing is labelled `1`. -/
theorem differential_apply_eq_zero_of_label {f : EnhancedState D → R}
    (hf : f ∈ onFace R D c false) (hYf : markMul R D (D.edgeOf (c, 0)) f = 0) {y : EnhancedState D}
    (hy : y.state c = true)
    (h : y.label (D.circleOf y.state (D.edgeOf (c, 0))) = false ∨
      y.label (D.circleOf y.state (D.edgeOf (c, 2))) = false) :
    differential R D f y = 0 := by
  rw [differential_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hzc : z.state c = false
  · by_cases hz0 : z.label (D.circleOf z.state (D.edgeOf (c, 0))) = true
    · rw [incidence_eq_edgeSign_mul c z _ hzc hy]
      by_cases he : edgeIncidence mulCoeff comulCoeff D c z y = 0
      · rw [he, mul_zero, Int.cast_zero, mul_zero]
      · obtain ⟨-, -, h1, h2, -⟩ := edgeIncidence_ne_zero_labels c he hz0
        rcases h with h | h
        · rw [h1] at h; exact absurd h Bool.noConfusion
        · rw [h2] at h; exact absurd h Bool.noConfusion
    · rw [(markMul_eq_zero_iff _ f).1 hYf z (Bool.eq_false_iff.2 hz0), zero_mul]
  · rw [hf z hzc, zero_mul]

/-- The image under the saddle has the height one higher and the same degree. -/
theorem saddleImage_height_qDegree (x : EnhancedState D) (hc : x.state c = false)
    (hx : x.label (D.circleOf x.state (D.edgeOf (c, 0))) = true)
    (hq : D.circleOf x.state (D.edgeOf (c, 0)) ≠ D.circleOf x.state (D.edgeOf (c, 2)) →
      x.label (D.circleOf x.state (D.edgeOf (c, 2))) = false) :
    (saddleImage c x).height = x.height + 1 ∧ (saddleImage c x).qDegree = x.qDegree := by
  refine incidence_ne_zero D.isPlanar ?_
  rw [incidence_eq_edgeSign_mul c x _ hc (Function.update_self ..),
    edgeIncidence_saddleImage c x hc hx hq, mul_one]
  rcases edgeSign_eq_one_or x.state c with h | h <;> rw [h] <;> decide

end KhovanovB
