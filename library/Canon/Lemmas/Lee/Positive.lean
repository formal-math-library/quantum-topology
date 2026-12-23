/-
Lee's canonical generator of an orientation, and Rasmussen's invariant of a positive diagram.
-/
import Canon.Khovanov.Rasmussen
import Canon.Diagram.Positive
import Canon.Diagram.Resolve
import Canon.Lemmas.Lee.Canonical
import Canon.Lemmas.Lee.AlternatingStates
import Canon.Lemmas.Diagram.Checkerboard
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Khovanov.PlanarCube
import Canon.Lemmas.Khovanov.Rasmussen
import Canon.Lemmas.Filtration.Basic

/-!
# Rasmussen's invariant of a positive diagram

An orientation of a planar diagram and a checkerboard colouring of its faces give a colouring of
the arcs that changes across every crossing, hence an alternating enhanced state: Lee's canonical
generator of the orientation.  Its state is the oriented smoothing, the state that gives the
`1`-smoothing exactly to the negative crossings.

For a positive diagram with `n` crossings the oriented smoothing is the state without
`1`-smoothings.  No boundary of Lee's complex meets this state, and every generator has
`q`-grading at least `n - O`, where `O` is the number of circles of that state (the Seifert
circles).  The canonical cycle has a nonzero coefficient at the one generator of `q`-grading
`n - O`, so its class has grading `n - O` and `s_min = n - O`; for a knot diagram Rasmussen's
invariant is `n - O + 1`.

## Main results

* `Diagram.PD.stateOfColouring_xor_out`: the state of Lee's colouring of an orientation is the
  oriented smoothing.
* `Diagram.PD.IsPlanar.exists_isAlternating_state_eq`: an alternating enhanced state on the
  oriented smoothing.
* `KhovanovB.sMin_of_isPositive`: `s_min = n - O` for a positive planar diagram.
* `KhovanovB.rasmussenS_of_isPositive`: `s = n - O + 1` for a positive planar knot diagram.
-/

namespace Diagram

namespace PD

variable {D : PD}

/-- The oriented smoothing of an oriented diagram gives the `1`-smoothing exactly to the
negative crossings. -/
theorem orientedState_eq_decide_sign (D : PD) (o : D.Orientation) (c : D.Crossing) :
    D.orientedState o c = decide (D.sign o c = -1) := by
  rw [D.orientedState_apply o c]
  unfold sign
  generalize o.out (c, 0) = u
  generalize o.out (c, 1) = v
  generalize D.oddOver c = w
  revert u v w
  decide

/-- The oriented smoothing of a positive diagram is the state without `1`-smoothings. -/
theorem orientedState_of_isPositive {o : D.Orientation} (h : D.IsPositive o) :
    D.orientedState o = fun _ => false := by
  funext c
  rw [orientedState_eq_decide_sign, h c]
  decide

/-- Lee's colouring of the arcs of an oriented diagram with a checkerboard colouring `χ` of its
faces: the colour of the face on one side of the arc, changed when the arc leaves the crossing.
It is constant along arcs. -/
theorem xor_out_edge {χ : D.Dart → Bool} (h2 : ∀ d, χ (D.edge d) = !χ d) (o : D.Orientation)
    (d : D.Dart) : xor (χ (D.edge d)) (o.out (D.edge d)) = xor (χ d) (o.out d) := by
  rw [h2, o.out_edge]
  cases χ d <;> cases o.out d <;> rfl

/-- Lee's colouring of the arcs of an oriented diagram changes across every crossing. -/
theorem xor_out_opp {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (o : D.Orientation) (d : D.Dart) :
    xor (χ (D.opp d)) (o.out (D.opp d)) = !xor (χ d) (o.out d) := by
  rw [D.checkerboard_opp h1 h2, o.out_opp]
  cases χ d <;> cases o.out d <;> rfl

/-- **The canonical generator of an orientation lies on the oriented smoothing.**  The state of
Lee's colouring of the arcs of an oriented diagram gives the `1`-smoothing exactly to the
negative crossings. -/
theorem stateOfColouring_xor_out {χ : D.Dart → Bool} (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d)
    (h2 : ∀ d, χ (D.edge d) = !χ d) (o : D.Orientation) :
    Alternating.stateOfColouring D (fun d => xor (χ d) (o.out d)) = D.orientedState o := by
  funext c
  have e1 : χ (c, 1) = !χ (c, 0) := D.checkerboard_rot h1 h2 (c, 0)
  have e2 : D.isOver (c, 1) = !D.isOver (c, 0) := D.isOver_rot c 0
  rw [orientedState_eq_decide_sign]
  unfold Alternating.stateOfColouring sign oddOver
  beta_reduce
  rw [e1, e2]
  generalize χ (c, 0) = a
  generalize o.out (c, 0) = u
  generalize o.out (c, 1) = v
  generalize D.isOver (c, 0) = w
  revert a u v w
  decide

/-- **Lee's canonical generator of an orientation.**  A planar diagram with an orientation has
an alternating enhanced state on the oriented smoothing. -/
theorem IsPlanar.exists_isAlternating_state_eq (h : D.IsPlanar) (o : D.Orientation) :
    ∃ x : KhovanovB.EnhancedState D, x.IsAlternating ∧ x.state = D.orientedState o := by
  obtain ⟨χ, h1, h2⟩ := h.exists_checkerboard
  have k1 : ∀ d, xor (χ (D.edge d)) (o.out (D.edge d)) = xor (χ d) (o.out d) :=
    xor_out_edge h2 o
  have k2 : ∀ d, xor (χ (D.opp d)) (o.out (D.opp d)) = !xor (χ d) (o.out d) :=
    xor_out_opp h1 h2 o
  obtain ⟨f, hf, -⟩ := Alternating.exists_label D
    (Alternating.stateOfColouring D (fun d => xor (χ d) (o.out d)))
    (fun d => xor (χ d) (o.out d))
    (fun d d' hd => Alternating.eq_of_dartCircle_eq D (κ := fun d => xor (χ d) (o.out d)) k1
      (Alternating.smooth_stateOfColouring D (κ := fun d => xor (χ d) (o.out d)) k2) hd)
    (fun _ => false)
  refine ⟨⟨_, f⟩, fun c => ?_, stateOfColouring_xor_out h1 h2 o⟩
  show f (D.dartCircle _ (c, 0)) ≠ f (D.dartCircle _ (c, 2))
  rw [hf, hf]
  have h3 := k2 (c, 0)
  have h4 : D.opp (c, 0) = (c, 2) := rfl
  rw [h4] at h3
  rw [h3]
  cases xor (χ (c, 0)) (o.out (c, 0)) <;> simp

end PD

end Diagram

namespace KhovanovB

open Diagram FilteredComplex

variable {D : PD}

/-- No edge of the cube of resolutions ends at an enhanced state without `1`-smoothings. -/
theorem leeIncidence_eq_zero_of_state_eq (x : EnhancedState D) {y : EnhancedState D}
    (hy : y.state = fun _ => false) : leeIncidence D x y = 0 := by
  unfold leeIncidence cubeIncidence
  refine Finset.sum_eq_zero fun c _ => ?_
  have h : edgeIncidence leeMulCoeff leeComulCoeff D c x y = 0 := by
    unfold edgeIncidence
    refine if_neg fun hc => ?_
    have h1 := congrFun hc.2.1 c
    rw [hy, Function.update_self] at h1
    exact Bool.false_ne_true h1
  rw [h, mul_zero]

/-- A boundary of Lee's complex has no coefficient at an enhanced state without
`1`-smoothings. -/
theorem leeDifferential_apply_eq_zero_of_state_eq (g : EnhancedState D → ℚ)
    {y : EnhancedState D} (hy : y.state = fun _ => false) : leeDifferential D g y = 0 := by
  rw [leeDifferential_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [leeIncidence_eq_zero_of_state_eq x hy, Int.cast_zero, mul_zero]

/-- On a planar diagram a state with `k` crossings smoothed by the `1`-smoothing has at most `k`
circles more than the state without `1`-smoothings. -/
theorem card_circle_le_of_isPlanar (h : D.IsPlanar) (s : D.State) :
    Fintype.card (D.Circle s) ≤
      Fintype.card (D.Circle fun _ => false) + (Finset.univ.filter fun c => s c = true).card := by
  classical
  have key : ∀ t : Finset D.Crossing,
      Fintype.card (D.Circle fun c => decide (c ∈ t)) ≤
        Fintype.card (D.Circle fun _ => false) + t.card := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have h0 : (fun c : D.Crossing => decide (c ∈ (∅ : Finset D.Crossing))) = fun _ => false := by
        funext c
        simp
      rw [h0]
      exact Nat.le_add_right _ _
    | insert a t ha ih =>
      have h1 : (fun c : D.Crossing => decide (c ∈ insert a t)) =
          Function.update (fun c : D.Crossing => decide (c ∈ t)) a true := by
        funext c
        by_cases hc : c = a
        · subst hc
          simp
        · simp [hc]
      have h2 : (fun c : D.Crossing => decide (c ∈ t)) a = false := by
        simp [ha]
      rw [h1, Finset.card_insert_of_notMem ha]
      rcases PlanarCube.card_circle_update h (fun c : D.Crossing => decide (c ∈ t)) a h2 with
        ⟨-, h3⟩ | ⟨-, h3⟩ <;> omega
  have hs : s = fun c => decide (c ∈ Finset.univ.filter fun c => s c = true) := by
    funext c
    simp
  have h5 := key (Finset.univ.filter fun c => s c = true)
  rw [← hs] at h5
  exact h5

/-- On a planar diagram every generator of Lee's complex has degree at least minus the number of
circles of the state without `1`-smoothings. -/
theorem neg_card_circle_le_qDegree (h : D.IsPlanar) (x : EnhancedState D) :
    -(Fintype.card (D.Circle fun _ => false) : ℤ) ≤ x.qDegree := by
  have h1 := card_circle_le_of_isPlanar h x.state
  have h2 : (Finset.univ.filter fun C => x.label C = true).card ≤ Fintype.card (D.Circle x.state) :=
    Finset.card_le_univ _
  unfold EnhancedState.qDegree EnhancedState.height
  omega

/-- The degree of the enhanced state without `1`-smoothings all of whose circles carry the
label `v₋`. -/
theorem qDegree_bottom (ℓ : D.Circle (fun _ => false) → Bool) (hℓ : ∀ C, ℓ C = true) :
    (⟨fun _ => false, ℓ⟩ : EnhancedState D).qDegree =
      -(Fintype.card (D.Circle fun _ => false) : ℤ) := by
  unfold EnhancedState.qDegree EnhancedState.height
  have h1 : (Finset.univ.filter fun C : D.Circle (fun _ => false) => ℓ C = false) = ∅ :=
    Finset.filter_false_of_mem fun C _ => by simp [hℓ C]
  have h2 : (Finset.univ.filter fun C : D.Circle (fun _ => false) => ℓ C = true) = Finset.univ :=
    Finset.filter_true_of_mem fun C _ => hℓ C
  have h3 : (Finset.univ.filter fun c : D.Crossing => (fun _ : D.Crossing => false) c = true) = ∅ :=
    Finset.filter_false_of_mem fun c _ => by simp
  simp only [h1, h2, h3, Finset.card_empty, Finset.card_univ]
  simp

/-- The coefficients of the idempotent of a colouring at the labellings of its state are not
zero. -/
theorem leeCanonicalCycle_apply_ne_zero (s : D.State) (ℓ ε : D.Circle s → Bool) :
    leeCanonicalCycle (⟨s, ℓ⟩ : EnhancedState D) ⟨s, ε⟩ ≠ 0 := by
  have h1 : leeCanonicalCycle (⟨s, ℓ⟩ : EnhancedState D) ⟨s, ε⟩ =
      ((2 : ℚ) ^ Fintype.card (D.Circle s))⁻¹ * LeeCube.chi ε ℓ := by
    show LeeCube.charInv (fun s => D.Circle s) ⟨s, ℓ⟩ ⟨s, ε⟩ = _
    unfold LeeCube.charInv
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  rw [h1]
  refine mul_ne_zero (inv_ne_zero (pow_ne_zero _ two_ne_zero)) ?_
  unfold LeeCube.chi
  exact Finset.prod_ne_zero_iff.2 fun a _ => LeeCube.sg_ne_zero _

variable (o : D.Orientation)

/-- The numbers of positive and negative crossings of a positive diagram. -/
theorem card_sign_of_isPositive (hpos : D.IsPositive o) :
    (Finset.univ.filter fun c => D.sign o c = 1).card = D.numCrossings ∧
      (Finset.univ.filter fun c => D.sign o c = -1).card = 0 := by
  constructor
  · rw [Finset.filter_true_of_mem fun c _ => hpos c, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.filter_false_of_mem fun c _ => by rw [hpos c]; decide, Finset.card_empty]

/-- **The least grading of the Lee homology of a positive diagram.**  For a positive planar
diagram with `n` crossings, `s_min = n - O`, where `O` is the number of circles of the state
without `1`-smoothings, the Seifert circles of the diagram. -/
theorem sMin_of_isPositive (h : D.IsPlanar) (hpos : D.IsPositive o) :
    sMin D o = (D.numCrossings : ℤ) - (D.numCircles fun _ => false : ℕ) := by
  obtain ⟨hp, hn⟩ := card_sign_of_isPositive o hpos
  -- the canonical generator of the orientation
  obtain ⟨⟨s, ℓ⟩, hx, hs⟩ := h.exists_isAlternating_state_eq o
  have hs' : s = fun _ => false := hs.trans (PD.orientedState_of_isPositive hpos)
  subst hs'
  have hcyc : leeCanonicalCycle (⟨_, ℓ⟩ : EnhancedState D) ∈ LinearMap.ker (leeDifferential D) :=
    LinearMap.mem_ker.2 (leeDifferential_leeCanonicalCycle h hx)
  -- the `q`-grading of a generator, and its least value
  have hq : ∀ x : EnhancedState D, (D.numCrossings : ℤ) - (D.numCircles fun _ => false : ℕ) ≤
      x.qDegree + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
        - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) := by
    intro x
    have h1 := neg_card_circle_le_qDegree h x
    rw [D.card_circle] at h1
    rw [hp, hn]
    push_cast
    omega
  have htop : leeFiltration D o ((D.numCrossings : ℤ) - (D.numCircles fun _ => false : ℕ)) = ⊤ :=
    inducedFiltration_eq_top _ _ (by
      rw [qFiltration_eq_degreeFiltration]
      exact degreeFiltration_eq_top _ _ hq)
  have hanti : Antitone (leeFiltration D o) :=
    inducedFiltration_antitone _ _ (by
      rw [qFiltration_eq_degreeFiltration]
      exact degreeFiltration_antitone _ _)
  -- the class of the canonical cycle is not in the next term of the filtration
  have hnot : (Submodule.Quotient.mk ⟨_, hcyc⟩ : LeeHomology D) ∉
      leeFiltration D o ((D.numCrossings : ℤ) - (D.numCircles fun _ => false : ℕ) + 1) := by
    intro hmem
    obtain ⟨w, hw, hwz⟩ := (mem_inducedFiltration_iff _ _).1 hmem
    have h1 : w - ⟨_, hcyc⟩ ∈
        (LinearMap.range (leeDifferential D)).submoduleOf (LinearMap.ker (leeDifferential D)) :=
      (Submodule.Quotient.eq _).1 hwz
    obtain ⟨g, hg⟩ : ∃ g, leeDifferential D g =
        (w : EnhancedState D → ℚ) - leeCanonicalCycle (⟨_, ℓ⟩ : EnhancedState D) := h1
    have h2 := congrFun hg ⟨fun _ => false, fun _ => true⟩
    rw [leeDifferential_apply_eq_zero_of_state_eq g rfl] at h2
    have h3 : (w : EnhancedState D → ℚ) ⟨fun _ => false, fun _ => true⟩ ≠ 0 := by
      have h4 := leeCanonicalCycle_apply_ne_zero (fun _ => false) ℓ (fun _ => true)
      have h5 : (w : EnhancedState D → ℚ) ⟨fun _ => false, fun _ => true⟩ =
          leeCanonicalCycle (⟨_, ℓ⟩ : EnhancedState D) ⟨fun _ => false, fun _ => true⟩ := by
        have h6 : (0 : ℚ) = (w : EnhancedState D → ℚ) ⟨fun _ => false, fun _ => true⟩ -
            leeCanonicalCycle (⟨_, ℓ⟩ : EnhancedState D) ⟨fun _ => false, fun _ => true⟩ := h2
        linarith
      rw [h5]
      exact h4
    have h7 := (mem_qFiltration_iff D o _ _).1 hw _ h3
    rw [qDegree_bottom _ (fun _ => rfl), D.card_circle, hp, hn] at h7
    push_cast at h7
    omega
  have hne : (Submodule.Quotient.mk ⟨_, hcyc⟩ : LeeHomology D) ≠ 0 := by
    intro h0
    rw [h0] at hnot
    exact hnot (Submodule.zero_mem _)
  -- the least grading
  have hleast : IsLeast {i | ∃ x : LeeHomology D, x ≠ 0 ∧ HasGrading (leeFiltration D o) x i}
      ((D.numCrossings : ℤ) - (D.numCircles fun _ => false : ℕ)) := by
    refine ⟨⟨_, hne, ?_, hnot⟩, ?_⟩
    · rw [htop]
      exact Submodule.mem_top
    · rintro i ⟨x, -, -, hx2⟩
      by_contra hlt
      push Not at hlt
      refine hx2 (hanti
        (by omega : i + 1 ≤ (D.numCrossings : ℤ) - (D.numCircles fun _ => false : ℕ)) ?_)
      rw [htop]
      exact Submodule.mem_top
  exact hleast.csInf_eq

/-- **Rasmussen's invariant of a positive knot diagram.**  For a positive planar diagram of a
knot with `n` crossings and `O` Seifert circles (the circles of the state without
`1`-smoothings), `s = n - O + 1`. -/
theorem rasmussenS_of_isPositive (h : D.IsPlanar) (h1 : D.numComponentsB = 1)
    (hpos : D.IsPositive o) :
    rasmussenS D o = (D.numCrossings : ℤ) - (D.numCircles fun _ => false : ℕ) + 1 := by
  rw [(leeHomology_of_isPlanar o h h1).2.2.2.2.2.1, sMin_of_isPositive o h hpos]

end KhovanovB
