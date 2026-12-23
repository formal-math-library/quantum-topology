/-
The value of turned insides against turned outsides.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TurnLayering
import Canon.Lemmas.LinkPoly.Mutation.Valley

/-!
# The value under a turn of inside and outside

A turning of a marked code keeps the value of its diagram.  By the skein relation at the crossings
away from the circle it is enough to treat a code that agrees with a stacking in which the circle
is lowest and the heights rise along every component.  The image is then stacked too: the circle
stays lowest and the heights of the other components are inverted if the plane is reflected.  A
stacked diagram has the value of a trivial link, whatever the directions.  As glued codes of
turned insides and outsides are turned, the value of a turned inside against a turned outside is
the old value.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.circleFirst`: heights in which the circle is lowest.

## Main statements

* `LinkPoly.Mutation.MarkedCode.Turning.homflyValue_eq`: a turning keeps the value of the diagram.
* `LinkPoly.Mutation.MarkedCode.Turning.value_eq_value`: turned insides have against turned
  outsides the value of the codes.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking target arrival arrival_eq_or out_arrival arrival_opp
  arrival_of_out_eq_false componentOf_eq_iff_sameCycle_arrival isStacking_of_isMarking)

/-- Rising heights turned upside down still have one local minimum on every component. -/
theorem isStacking_sub_of_isMarking {D : PD} (o : D.Orientation) {t : D.Dart → ℕ}
    (ht : IsMarking ⟨D, o⟩ t) {M : ℕ} (hM : ∀ d, t (arrival o d) ≤ M) :
    IsStacking D fun d => M - t (arrival o d) := by
  have hu := isStacking_of_isMarking o ht
  have inj : ∀ d d', M - t (arrival o d) = M - t (arrival o d') →
      t (arrival o d) = t (arrival o d') := fun d d' e => by
    have := hM d
    have := hM d'
    omega
  refine ⟨fun d => by rw [arrival_opp], fun d d' e => hu.injective d d' (inj d d' e), fun d => ?_,
    fun d₁ d₂ d' h2 h' hlt => ?_⟩
  · have hx := out_arrival o d
    have hn : arrival o (nextPass D (arrival o d)) = nextPass D (arrival o d) :=
      arrival_of_out_eq_false o ((out_nextPass o _).trans hx)
    rcases ht.step _ hx with h1 | h1
    · change t (arrival o d) < t (nextPass D (arrival o d)) at h1
      have hle := hM (nextPass D (arrival o d))
      rw [hn] at hle
      rcases arrival_eq_or o d with e | e <;> rw [e] at h1 hle hn
      · refine Or.inr (Or.inl ?_)
        rw [nextPass_apply] at h1 hle hn
        simp only [hn, e]
        omega
      · refine Or.inl ?_
        rw [nextPass_apply, D.opp_opp] at h1 hle hn
        simp only [hn, e]
        omega
    · exact Or.inr (Or.inr fun d' hd' => Nat.sub_le_sub_left
        (h1 _ ((componentOf_eq_iff_sameCycle_arrival o d d').1 hd'.symm)).2 M)
  · rcases lt_trichotomy (t (arrival o d')) (t (arrival o d₂)) with h3 | h3 | h3
    · have := hM d₂
      show M - t (arrival o d₂) < M - t (arrival o d')
      omega
    · rcases hu.injective _ _ h3 with e | e
      · exact absurd (by rw [← e, h2] : D.componentOf d' = D.componentOf d₁) h'
      · exact absurd (by rw [← D.componentOf_opp d', ← e, h2] :
          D.componentOf d' = D.componentOf d₁) h'
    · have := hu.separated d₂ d₁ d' h2.symm (fun e => h' (e.trans h2)) h3
      have := hM d'
      have : M - t (arrival o d₁) < M - t (arrival o d') := hlt
      omega

namespace MarkedCode

variable {N : ℕ} [NeZero N] {W W' : MarkedCode N}

/-- A component with a dart of the circle lies on the circle. -/
theorem region_eq_none_of_componentOf {d e : W.code.Dart}
    (h : W.code.componentOf d = W.code.componentOf e) (hd : W.region d = none) :
    W.region e = none := by
  have key := W.code.eq_of_componentOf_eq (fun x => decide (W.region x = none))
    (fun x => by simp only [W.region_edge])
    (fun x => decide_eq_decide.2 (W.region_opp_eq_none_iff x)) h
  exact (decide_eq_decide.1 key).1 hd

variable (W) in
/-- The heights `u` on the circle and `M + w` on the other components. -/
def circleFirst (u w : W.code.Dart → ℕ) (M : ℕ) (d : W.code.Dart) : ℕ :=
  if W.region d = none then u d else M + w d

/-- Two stackings give one with the circle lowest. -/
theorem isStacking_circleFirst {u w : W.code.Dart → ℕ} {M : ℕ} (hu : IsStacking W.code u)
    (hw : IsStacking W.code w) (hM : ∀ d, u d < M) :
    IsStacking W.code (W.circleFirst u w M) := by
  refine ⟨fun d => ?_, fun d d' e => ?_, fun d => ?_, fun d₁ d₂ d' h2 h' hlt => ?_⟩
  · simp only [circleFirst, W.region_opp_eq_none_iff, hu.opp, hw.opp]
  · have := hM d
    have := hM d'
    simp only [circleFirst] at e
    split_ifs at e with h1 h2
    · exact hu.injective _ _ e
    · omega
    · omega
    · exact hw.injective _ _ (by omega)
  · by_cases h1 : W.region d = none
    · have he := (W.region_edge d).trans h1
      have ho := (W.region_edge (W.code.opp d)).trans ((W.region_opp_eq_none_iff d).2 h1)
      simp only [circleFirst, if_pos he, if_pos h1, if_pos ho]
      rcases hu.unimodal d with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr fun d' hd' => ?_)
        rw [if_pos (region_eq_none_of_componentOf hd'.symm h1)]
        exact h2 d' hd'
    · have he : ¬ W.region (W.code.edge d) = none := by rwa [W.region_edge]
      have ho : ¬ W.region (W.code.edge (W.code.opp d)) = none := by
        rwa [W.region_edge, region_opp_eq_none_iff]
      simp only [circleFirst, if_neg he, if_neg h1, if_neg ho, Nat.add_lt_add_iff_left]
      rcases hw.unimodal d with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
      · refine Or.inr (Or.inr fun d' hd' => ?_)
        rw [if_neg fun e => h1 (region_eq_none_of_componentOf hd' e), Nat.add_le_add_iff_left]
        exact h2 d' hd'
  · have := hM d₁
    have := hM d'
    have := hM d₂
    by_cases h1 : W.region d₁ = none
    · simp only [circleFirst, if_pos h1,
        if_pos (region_eq_none_of_componentOf h2.symm h1)] at hlt ⊢
      split_ifs at hlt ⊢
      · exact hu.separated d₁ d₂ d' h2 h' hlt
      · omega
    · have h1' : ¬ W.region d₂ = none := fun e => h1 (region_eq_none_of_componentOf h2 e)
      simp only [circleFirst, if_neg h1, if_neg h1'] at hlt ⊢
      split_ifs at hlt ⊢
      · omega
      · exact Nat.add_lt_add_left (hw.separated d₁ d₂ d' h2 h' (by omega)) M

namespace Turning

variable {m v : Bool} {π : ZMod N → ZMod N}

/-- A stacking goes to a stacking. -/
theorem isStacking_comp_symm (h : Turning W W' m v π) {k : W.code.Dart → ℕ}
    (hk : IsStacking W.code k) : IsStacking W'.code (k ∘ h.dart.symm) := by
  have hc : ∀ {x y : W.code.Dart},
      W'.code.componentOf (h.dart x) = W'.code.componentOf (h.dart y) →
      W.code.componentOf x = W.code.componentOf y := fun e => (h.componentOf_dart_iff _ _).1 e
  refine ⟨fun d => ?_, fun d d' e => ?_, fun d => ?_, fun d₁ d₂ d' h2 h' hlt => ?_⟩
  · obtain ⟨x, rfl⟩ := h.dart.surjective d
    simp only [Function.comp_apply, h.opp_dart, Equiv.symm_apply_apply, hk.opp]
  · obtain ⟨x, rfl⟩ := h.dart.surjective d
    obtain ⟨y, rfl⟩ := h.dart.surjective d'
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at e
    rw [h.opp_dart]
    exact (hk.injective x y e).imp (congrArg _) (congrArg _)
  · obtain ⟨x, rfl⟩ := h.dart.surjective d
    simp only [Function.comp_apply, h.opp_dart, h.edge_dart, Equiv.symm_apply_apply]
    refine (hk.unimodal x).imp id (Or.imp id fun h2 d' hd' => ?_)
    obtain ⟨y, rfl⟩ := h.dart.surjective d'
    simp only [Equiv.symm_apply_apply]
    exact h2 y (hc hd')
  · obtain ⟨x, rfl⟩ := h.dart.surjective d₁
    obtain ⟨y, rfl⟩ := h.dart.surjective d₂
    obtain ⟨w, rfl⟩ := h.dart.surjective d'
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at hlt ⊢
    exact hk.separated x y w (hc h2) (fun e => h' ((h.componentOf_dart_iff _ _).2 e)) hlt

/-- The image of a code that agrees with rising heights, the circle lowest, agrees with those
heights, the others inverted if the plane is reflected. -/
theorem oddOver_eq_target (h : Turning W W' m v π) {u : W.code.Dart → ℕ} {M : ℕ}
    (hu : IsStacking W.code u) (hM : ∀ d, u d < M)
    (hstd : ∀ c, W.code.oddOver c = target W.code (W.circleFirst u u M) c)
    (x : W'.code.Crossing) :
    W'.code.oddOver x = target W'.code
      (W.circleFirst u (fun d => if m then M - u d else u d) M ∘ h.dart.symm) x := by
  obtain ⟨c, rfl⟩ := h.cross.surjective x
  have hsym : ∀ j, h.dart.symm (h.cross c, j) = (c, turnPlace m (j - h.shift c)) := fun j => by
    refine Prod.ext (h.cross.symm_apply_apply c) ?_
    show turnPlace m (j - h.shift (h.cross.symm (h.cross c))) = _
    rw [Equiv.symm_apply_apply]
  unfold target
  simp only [Function.comp_apply, hsym]
  by_cases hm : W.IsMarked c
  · obtain ⟨q, rfl⟩ := hm
    obtain ⟨p, rfl⟩ := h.surjective_map q
    simp only [h.shift_mark, sub_zero, circleFirst, W.region_mark]
    have r1 : (if turnPlace m 1 = 0 then some true else
        if turnPlace m 1 = 2 then some false else none) = (none : Option Bool) := by
      cases m <;> decide
    rw [r1, turnPlace_zero, h.cross_mark, show W'.code.oddOver (W'.mark p) = true from
      W'.circle_over p]
    simp only [if_true, reduceCtorEq, if_false]
    exact (decide_eq_true (by have := hM (W.mark (π p), turnPlace m 1); omega)).symm
  · have hr : ∀ i, W.region (c, i) ≠ none := fun i => by
      rw [W.region_of_not_isMarked (d := (c, i)) hm]; simp
    have ho : W.code.oddOver c = decide (u (c, 1) < u (c, 0)) := by
      rw [hstd c]
      simp only [target, circleFirst, if_neg (hr _), Nat.add_lt_add_iff_left]
    have hv : W'.code.oddOver (h.cross c) =
        (W.code.isOver (c, turnPlace m (1 - h.shift c)) != m) := by
      show W'.code.isOver (h.cross c, 1) = _
      rw [h.place_eq c 1, h.isOver_eq (c, _)]
      simp [hm]
    have hpar : ∀ i : ZMod 4,
        u (c, i) = if i = 1 ∨ i = 3 then u (c, 1) else u (c, 0) := fun i => by
      have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
      rcases key i with rfl | rfl | rfl | rfl
      · rfl
      · rfl
      · exact hu.opp (c, 0)
      · exact hu.opp (c, 1)
    have hopposite : ∀ (m : Bool) (r : ZMod 4),
        (turnPlace m (0 - r) = 1 ∨ turnPlace m (0 - r) = 3) ↔
          ¬ (turnPlace m (1 - r) = 1 ∨ turnPlace m (1 - r) = 3) := by decide
    have h0 := hM (c, 0)
    have h1 := hM (c, 1)
    have hne := hu.ne_of_crossing c
    simp only [circleFirst, if_neg (hr _), Nat.add_lt_add_iff_left]
    rw [hv, W.code.isOver_eq c, ho, hpar (turnPlace m (1 - h.shift c)),
      hpar (turnPlace m (0 - h.shift c))]
    simp only [hopposite m (h.shift c)]
    by_cases hj : turnPlace m (1 - h.shift c) = 1 ∨ turnPlace m (1 - h.shift c) = 3 <;>
      cases m <;> simp [hj] <;> (try simp only [← decide_not, decide_eq_decide]) <;> omega

/-- Turnings keep the number of components. -/
theorem numComponentsB_eq (h : Turning W W' m v π) :
    W'.code.numComponentsB = W.code.numComponentsB := by
  rw [← PD.card_component, ← PD.card_component]
  refine (Fintype.card_congr (Equiv.sumCongr (Quotient.congr h.dart fun x y => ?_)
    (finCongr h.loops_eq.symm))).symm
  exact ⟨fun e => Quotient.exact (Sum.inl_injective ((h.componentOf_dart_iff x y).2
      (congrArg Sum.inl (Quotient.sound e)))),
    fun e => Quotient.exact (Sum.inl_injective ((h.componentOf_dart_iff x y).1
      (congrArg Sum.inl (Quotient.sound e))))⟩

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- **A turning keeps the value of the diagram.** -/
theorem homflyValue_eq (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (h : Turning W W' m v π) :
    homflyValue a z δ W.diagram = homflyValue a z δ W'.diagram := by
  classical
  induction hn : W.code.numCrossings using Nat.strong_induction_on generalizing W W' with
  | _ n ih =>
  obtain ⟨t, ht⟩ := exists_isMarking W.diagram
  let M : ℕ := (Finset.univ.sup fun d => t (arrival W.ori d)) + 1
  let bad : (W.code.Dart → Bool) → Finset W.code.Crossing := fun o =>
    Finset.univ.filter fun c =>
    o (c, 1) ≠ target W.code (W.circleFirst (fun d => t (arrival W.ori d))
      (fun d => t (arrival W.ori d)) M) c
  suffices key : ∀ k (o : W.code.Dart → Bool) (ho : ∀ c i, o (c, i + 1) = !o (c, i))
      (hcirc : ∀ p, o (W.mark p, 1) = true) (X' : MarkedCode N),
      Turning (W.withOver o ho hcirc) X' m v π → (bad o).card = k →
      homflyValue a z δ (W.withOver o ho hcirc).diagram = homflyValue a z δ X'.diagram from
    key _ W.code.isOver W.code.isOver_rot W.circle_over W' h rfl
  intro k
  induction k with
  | zero =>
    intro o ho hcirc X' hX hk
    let X := W.withOver o ho hcirc
    let u : X.code.Dart → ℕ := fun d => t (arrival W.ori d)
    have ht' : IsMarking X.diagram t := ⟨ht.injective, ht.step, ht.separated⟩
    have hu : IsStacking X.code u := isStacking_of_isMarking X.ori ht'
    have hM : ∀ d, u d < M := fun d =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun d => t (arrival W.ori d)) (Finset.mem_univ d))
    have hw : IsStacking X.code fun d => if m then M - u d else u d := by
      cases m
      · exact hu
      · exact isStacking_sub_of_isMarking X.ori ht' fun d => (hM d).le
    have hstd : ∀ c, X.code.oddOver c = target X.code (X.circleFirst u u M) c := fun c => by
      by_contra hne
      refine Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hk) c ?_
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩
    have e1 := homflyValue_of_isStacking (a := a) hδ X.diagram X.code.isPlanar
      (isStacking_circleFirst hu hu hM) hstd
    have e2 := homflyValue_of_isStacking (a := a) hδ X'.diagram X'.code.isPlanar
      (hX.isStacking_comp_symm (isStacking_circleFirst hu hw hM))
      (hX.oddOver_eq_target hu hM hstd)
    rw [e1, e2]
    exact congrArg (fun r => δ ^ (r - 1)) hX.numComponentsB_eq.symm
  | succ k ihk =>
    intro o ho hcirc X' hX hk
    obtain ⟨c, hc⟩ := Finset.card_pos.1 (k.succ_pos.trans_eq hk.symm)
    replace hc := (Finset.mem_filter.1 hc).2
    have hcm : ¬ (W.withOver o ho hcirc).IsMarked c := by
      rintro ⟨p, rfl⟩
      refine hc ((hcirc p).trans ?_)
      have hlt : t (arrival W.ori (W.mark p, 1)) < M :=
        Nat.lt_succ_of_le (Finset.le_sup (f := fun d => t (arrival W.ori d)) (Finset.mem_univ _))
      simp only [target, circleFirst, W.region_mark, if_true,
        if_neg (by decide : (1 : ZMod 4) ≠ 0),
        if_neg (by decide : (1 : ZMod 4) ≠ 2), reduceCtorEq, if_false]
      exact (decide_eq_true (by omega)).symm
    have hcm' : ¬ X'.IsMarked (hX.cross c) := fun e => hcm ((hX.isMarked_cross c).1 e)
    have hsw := ihk (fun d => if d.1 = c then !o d else o d)
      (switched (W.withOver o ho hcirc).diagram c).1.isOver_rot
      ((W.withOver o ho hcirc).switchAt c hcm).circle_over
      (X'.switchAt (hX.cross c) hcm') (hX.switchAt c hcm hcm') (by
        rw [show bad (fun d => if d.1 = c then !o d else o d) = (bad o).erase c from ?_,
          Finset.card_erase_of_mem
            (show c ∈ bad o from Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩),
          hk]
        · rfl
        · ext x
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hx : x = c
          · subst hx
            rw [if_pos rfl]
            have hc' : o (x, 1) ≠ target W.code (W.circleFirst (fun d => t (arrival W.ori d))
              (fun d => t (arrival W.ori d)) M) x := hc
            revert hc'
            cases o (x, 1) <;> cases target W.code _ x <;> simp
          · simp [hx])
    have hlt : ((W.withOver o ho hcirc).smoothAt c hcm).code.numCrossings < n := by
      have h0 : 0 < W.code.numCrossings := c.pos
      show W.code.numCrossings - 1 < n
      omega
    have hsm := ih _ hlt (hX.smoothAt c hcm hcm') rfl
    have e1 := (invariantUpTo (a := a) hδ _).skein (W.withOver o ho hcirc).diagram
      (W.withOver o ho hcirc).code.isPlanar le_rfl c
    have e2 := (invariantUpTo (a := a) hδ _).skein X'.diagram X'.code.isPlanar le_rfl (hX.cross c)
    rw [e1, e2, hX.sign_cross hcm]
    exact congrArg₂ (· + ·) (congrArg _ hsw) (congrArg _ hsm)

/-- **Turned insides have against turned outsides the value of the codes.** -/
theorem value_eq_value (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {T T' U U' : MarkedCode N}
    (h : Turning T T' m v π) (h' : Turning U U' m v π) :
    value a z δ T' U' = value a z δ T U := by
  have hd : T'.Matches U' ↔ T.Matches U := by
    constructor
    · intro hM q
      obtain ⟨p, rfl⟩ := h.surjective_map q
      have := hM p
      rw [h.dir_eq, h'.dir_eq] at this
      revert this
      cases T.dir (π p) <;> cases U.dir (π p) <;> cases v <;> simp
    · intro hM p
      rw [h.dir_eq, h'.dir_eq, hM (π p)]
  by_cases hU : T.Matches U
  · rw [MarkedCode.value_eq hU, MarkedCode.value_eq (hd.2 hU)]
    exact ((h.glue h' hU (hd.2 hU)).homflyValue_eq hδ).symm
  · have hU' : ¬ T'.Matches U' := fun e => hU (hd.1 e)
    simp only [Matches] at hU hU'
    rw [value, value, dif_neg hU, dif_neg hU']

end Turning

/-! ### The turns of eight marked points -/

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- A turned inside has against the turned outside the value of the codes. -/
theorem value_turnBy (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (T U : MarkedCode 8) (t : Fin 3)
    (v : Bool) : value a z δ (T.turnBy t v) (U.turnBy t v) = value a z δ T U :=
  (T.turnByTurning t v).value_eq_value hδ (U.turnByTurning t v)

/-- The value against a turned outside is that of the turned inside. -/
theorem value_turnBy_right (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (T U : MarkedCode 8)
    (t : Fin 3) (v : Bool) : value a z δ T (U.turnBy t v) = value a z δ (T.turnBy t v) U := by
  rw [← value_turnBy hδ T (U.turnBy t v) t v]
  have hi : ∀ (t : Fin 3) (p : ZMod 8), turnPoint t (turnPoint t p) = p := by decide
  exact Turning.value_eq_value hδ (Turning.refl (T.turnBy t v))
    ((((U.turnByTurning t v).trans ((U.turnBy t v).turnByTurning t v)).copy
      (Bool.xor_self _) (Bool.xor_self v) (funext fun p => hi t p)))

end MarkedCode

end Mutation

end LinkPoly
