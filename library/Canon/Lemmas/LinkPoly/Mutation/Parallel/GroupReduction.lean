/-
Every inside is turn invariant for the absorbed functional, if layered ones of invariant type are.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Absorbed
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TwistStrands

/-!
# Reduction to layerings whose type a turn keeps

An inside with the directions of four groups reduces by the skein relation to layered insides
with any given order of its four arcs.  Some order and some twists of groups give a type that the
turn keeps, and twists of groups keep the invariance of the absorbed functional.  So if the turn
fixes the functionals of layered insides of such types, the absorbed functional is invariant on
all insides with those directions.

## Main statements

* `LinkPoly.Mutation.MarkedCode.exists_groupTwists`: layered twists at any set of groups.
* `LinkPoly.Mutation.MarkedCode.turnFixed_of_sameType`: the reduction.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent

/-- No group gives no exchange. -/
theorem groupSwap_false (q : ZMod 8) : groupSwap (fun _ => false) q = q :=
  if_neg (by simp)

/-- The exchanges of a set of groups and of one more group. -/
theorem groupSwap_update : ∀ (S : Fin 4 → Bool) (k : Fin 4), S k = false → ∀ q : ZMod 8,
    groupSwap S (Equiv.swap (groupMark k) (groupMark k + 1) q) =
      groupSwap (Function.update S k true) q := by
  decide +kernel

/-- The other mark of every group. -/
theorem groupSwap_true : ∀ p : ZMod 8, ∃ k, (p = groupMark k ∧
    groupSwap (fun _ => true) p = groupMark k + 1) ∨
      (p = groupMark k + 1 ∧ groupSwap (fun _ => true) p = groupMark k) := by
  decide

namespace MarkedCode

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R} {T : MarkedCode 8} {A B : Fin 4}
  {t : Fin 3} {v : Bool}

/-- The ranks at the exits are constant along changed over strands. -/
theorem isStrandFun_setOver {α : Type*} {X : MarkedCode 8} {f : X.code.Dart → α}
    (hf : X.IsStrandFun f) (o : X.code.Crossing → Bool) : (X.setOver true o).IsStrandFun f :=
  ⟨hf.edge, hf.opp⟩

/-- Ranks that are constant along strands layer the code whose crossings have the lower rank on
top. -/
theorem isLayering_setOver {X : MarkedCode 8} {r : X.code.Dart → ℕ} (hf : X.IsStrandFun r)
    (hinj : ∀ p p', X.dir p = true → X.dir p' = true → r (X.mark p, 0) = r (X.mark p', 0) → p = p') :
    (X.setOver true fun c => decide (r (c, 1) < r (c, 0))).IsLayering r := by
  refine ⟨isStrandFun_setOver hf _, fun d hd ho => ?_, hinj⟩
  obtain ⟨c, i⟩ := d
  have hc : X.OnSide true c := hd
  obtain ⟨h2, h3⟩ := hf.crossing_values hc
  have ho' : (decide (i = 1 ∨ i = 3) == decide (r (c, 1) < r (c, 0))) = true := by
    have e : X.overOf true (fun c => decide (r (c, 1) < r (c, 0))) (c, i) = true := ho
    rwa [overOf, if_pos hc] at e
  show r (c, i) ≤ r (c, i + 1)
  have key : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases key i with rfl | rfl | rfl | rfl
  · rw [zero_add]
    simp +decide at ho'
    exact ho'
  · rw [show (1 : ZMod 4) + 1 = 2 from rfl, h2]
    simp +decide at ho'
    omega
  · rw [show (2 : ZMod 4) + 1 = 3 from rfl, h2, h3]
    simp +decide at ho'
    exact ho'
  · rw [show (3 : ZMod 4) + 1 = 0 from rfl, h3]
    simp +decide at ho'
    omega

/-- **Layered twists at a set of groups**: invariance on them is invariance on the code. -/
theorem exists_groupTwists (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hT : Absorbs a z δ T A B)
    {τ : MarkedCode 8 → MarkedCode 8} (hτ : IsAdjointable a z δ T.dir τ)
    (hcomm : ∀ j, ∃ k, ∀ W : MarkedCode 8, W.dir = T.dir → ∀ (ov : Bool) (U : MarkedCode 8),
      value a z δ ((τ W).groupTwist k ov) U = value a z δ (τ (W.groupTwist j ov)) U)
    (S : Fin 4 → Bool) {W : MarkedCode 8} (hW : W.dir = T.dir) {r : W.code.Dart → ℕ}
    (hr : W.IsLayering r) :
    ∃ (W' : MarkedCode 8) (r' : W'.code.Dart → ℕ), W'.dir = T.dir ∧ W'.IsLayering r' ∧
      W'.markRank r' = W.markRank r ∘ groupSwap S ∧
      (TurnFixed a z δ T A B τ W' → TurnFixed a z δ T A B τ W) := by
  induction hn : (Finset.univ.filter fun k => S k = true).card generalizing S with
  | zero =>
    have hS : S = fun _ => false := funext fun k => by
      by_contra hk
      exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hn) k (by simpa using hk)
    exact ⟨W, r, hW, hr, funext fun q => by rw [Function.comp_apply, hS, groupSwap_false], id⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := Finset.card_pos.1
      (by omega : 0 < (Finset.univ.filter fun k => S k = true).card)
    have hk' := (Finset.mem_filter.1 hk).2
    have hn' : (Finset.univ.filter fun j => Function.update S k false j = true).card = n := by
      have : (Finset.univ.filter fun j => Function.update S k false j = true) =
          (Finset.univ.filter fun j => S j = true).erase k := by
        ext j
        by_cases hj : j = k
        · subst hj
          simp
        · simp [hj]
      rw [this, Finset.card_erase_of_mem hk, hn]
      rfl
    obtain ⟨W₁, r₁, hd₁, hl₁, hm₁, hi₁⟩ := ih _ hn'
    have hct := canTwist_groupMark hT.group hd₁ k
    let ov := decide (W₁.markRank r₁ (groupMark k) ≤ W₁.markRank r₁ (groupMark k + 1))
    obtain ⟨hl, hm⟩ := IsLayering.twist (p := groupMark k) ov hct hl₁
      (fun e => of_decide_eq_true e)
      (fun e => (Nat.lt_of_not_le (of_decide_eq_false e)).le)
    refine ⟨W₁.twist (groupMark k) ov hct, W₁.twistFun (groupMark k) r₁, ?_, hl, ?_,
      fun hfix => hi₁ ((turnFixed_groupTwist_iff hT hδ hτ hcomm hd₁ k ov).1 ?_)⟩
    · exact (funext fun q => dir_twist ov hct q).trans hd₁
    · funext q
      rw [hm, Function.comp_apply, hm₁, Function.comp_apply, Function.comp_apply,
        groupSwap_update _ k (Function.update_self ..), Function.update_idem,
        ← hk', Function.update_eq_self]
    · rwa [groupTwist_eq ov hct]

/-- A layered inside whose type the turn keeps is fixed, if the turn fixes its functional. -/
theorem turnFixed_of_value_eq (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hT : Absorbs a z δ T A B)
    {τ : MarkedCode 8 → MarkedCode 8} (hτ : IsAdjointable a z δ T.dir τ)
    (hcomm : ∀ j, ∃ k, ∀ W : MarkedCode 8, W.dir = T.dir → ∀ (ov : Bool) (U : MarkedCode 8),
      value a z δ ((τ W).groupTwist k ov) U = value a z δ (τ (W.groupTwist j ov)) U)
    {Z : MarkedCode 8} (hZ : Z.dir = T.dir)
    (e : ∀ U, value a z δ (τ Z) U = value a z δ Z U) : TurnFixed a z δ T A B τ Z := by
  refine ⟨absorbed_congr hT (hτ.dir_eq Z hZ) hZ e, ?_⟩
  rw [absorbed_turned_groupTwist hT hδ hτ hcomm hZ A]
  exact absorbed_congr hT ((dir_groupTwist _ A false).trans (hτ.dir_eq Z hZ))
    ((dir_groupTwist Z A false).trans hZ)
    ((hT.adjointable A false).value_congr (hτ.dir_eq Z hZ) hZ e)

/-- **All insides are fixed.**  If the turn fixes the functional of every layered inside with
ranks up to `3` whose type it keeps, the absorbed functional does not change under the turn. -/
theorem turnFixed_of_sameType (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hT : Absorbs a z δ T A B)
    (hdir : ∀ p, (T.dir (turnPoint t p) != v) = T.dir p)
    (hτ : IsAdjointable a z δ T.dir fun X => X.turnBy t v)
    (hK : ∀ (Z : MarkedCode 8) (r : Z.code.Dart → ℕ), Z.dir = T.dir → Z.IsLayering r →
      (∀ p, Z.markRank r p ≤ 3) →
      SameType (Z.markRank r) (fun p => turnRank t (Z.markRank r (turnPoint t p))) →
      ∀ U, value a z δ (Z.turnBy t v) U = value a z δ Z U)
    {X : MarkedCode 8} (hX : X.dir = T.dir) :
    TurnFixed a z δ T A B (fun X => X.turnBy t v) X := by
  induction hn : X.code.numCrossings using Nat.strong_induction_on generalizing X with
  | _ n ih =>
    subst hn
    have hcomm : ∀ j, ∃ k, ∀ W : MarkedCode 8, W.dir = T.dir → ∀ (ov : Bool) (U : MarkedCode 8),
        value a z δ ((W.turnBy t v).groupTwist k ov) U =
          value a z δ ((W.groupTwist j ov).turnBy t v) U :=
      value_turnBy_groupTwist hδ hT.group t v
    -- four points enter and four leave
    have hfour : (Finset.univ.filter fun p => T.dir p = true).card = 4 ∧
        (Finset.univ.filter fun p => T.dir p = false).card = 4 := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod 8)))
        (fun p => T.dir p = true)
      simp only [Bool.not_eq_true, Finset.card_univ, ZMod.card] at h
      have := card_entering_eq_card_leaving (T := T)
      omega
    -- numbers of the exits
    let idx : ZMod 8 → ℕ := fun q =>
      (Finset.univ.filter fun q' => T.dir q' = false ∧ q'.val < q.val).card
    have hexit : ∀ p, T.dir (X.exitPoint (X.mark p, 0)) = false := fun p => by
      rw [← hX]
      exact (exitPoint_spec (region_mark_zero (T := X) p) (onArc_mark p)).1
    have hidx : ∀ q q', T.dir q = false → q.val < q'.val → idx q < idx q' := fun q q' hq hlt =>
      Finset.card_lt_card ((Finset.ssubset_iff_of_subset (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨hx.1, hx.2.trans hlt⟩)).2 ⟨q, by simp [hq, hlt], by simp⟩)
    have hidx4 : ∀ q, T.dir q = false → idx q < 4 := fun q hq => by
      rw [← hfour.2]
      exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.1)).2 ⟨q, by simp [hq], by simp⟩)
    have hidxinj : ∀ q q', T.dir q = false → T.dir q' = false → idx q = idx q' → q = q' := by
      intro q q' hq hq' e
      rcases lt_trichotomy q.val q'.val with h | h | h
      · exact absurd e (hidx q q' hq h).ne
      · exact ZMod.val_injective 8 h
      · exact absurd e (hidx q' q hq' h).ne'
    let κ₀ : ZMod 8 → ℕ := fun p => idx (X.exitPoint (X.mark p, 0))
    obtain ⟨κ, hκlt, hκ, S, htype⟩ := exists_sameType_turn (dir := T.dir) (κ₀ := κ₀)
      (fun p => by
        obtain ⟨k, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := groupSwap_true p
        · rw [e2, e1, hT.group]
        · rw [e2, e1, hT.group])
      hfour.1 (fun p => hidx4 _ (hexit p))
      (fun p q hpq e => by
        have e' := hidxinj _ _ (hexit p) (hexit q) e
        cases hp : T.dir p
        · rwa [(toExit_mark (T := X) (by rw [hX]; exact hp)).2,
            (toExit_mark (T := X) (by rw [hX]; exact hpq ▸ hp)).2] at e'
        · exact exitPoint_injOn (T := X) (by rw [hX]; exact hp) (by rw [hX]; exact hpq ▸ hp) e')
      t (by
        cases v
        · exact Or.inl fun p => by simpa using hdir p
        · exact Or.inr fun p => by simpa using congrArg (!·) (hdir p))
    let r := X.rankOf κ 4
    let o : X.code.Crossing → Bool := fun c => decide (r (c, 1) < r (c, 0))
    have hmark : ∀ p, r (X.mark p, 0) = κ p := fun p => by
      show (if X.OnArc (X.mark p, 0) then κ (X.exitPoint (X.mark p, 0)) else 4) = κ p
      rw [if_pos (onArc_mark p), hκ]
      show idx (X.exitPoint (X.mark (X.exitPoint (X.mark p, 0)), 0)) = _
      rw [(toExit_mark (T := X) (by rw [hX]; exact hexit p)).2]
    have hlay : (X.setOver true o).IsLayering r :=
      isLayering_setOver (X.isStrandFun_rankOf κ 4) fun p p' hp hp' e => by
        rw [hmark, hmark, hκ] at e
        exact exitPoint_injOn hp hp' (hidxinj _ _ (hexit p) (hexit p') e)
    -- the layered form is fixed
    have hstd : TurnFixed a z δ T A B (fun X => X.turnBy t v) (X.setOver true o) := by
      obtain ⟨W, rW, hdW, hlW, hmW, hiW⟩ :=
        exists_groupTwists hδ hT hτ hcomm S (W := X.setOver true o) hX hlay
      have hm : W.markRank rW = κ ∘ groupSwap S :=
        hmW.trans (congrArg (· ∘ groupSwap S) (funext hmark))
      refine hiW (turnFixed_of_value_eq hδ hT hτ hcomm hdW (hK W rW hdW hlW (fun p => ?_) ?_))
      · rw [hm]
        exact Nat.le_of_lt_succ (hκlt _)
      · rw [hm]
        exact htype
    -- switches lead there
    have hswitch : ∀ m (o' : X.code.Crossing → Bool),
        (Finset.univ.filter fun c => X.OnSide true c ∧ o' c ≠ o c).card = m →
        TurnFixed a z δ T A B (fun X => X.turnBy t v) (X.setOver true o') := by
      intro m
      induction m with
      | zero =>
        intro o' hm
        have e : X.setOver true o' = X.setOver true o := by
          refine X.withOver_congr (funext fun d => ?_) _ _ _ _
          unfold overOf
          split_ifs with hd
          · congr 1
            by_contra hne
            exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hm) d.1
              (by simp [hd, hne])
          · rfl
        rw [e]
        exact hstd
      | succ m ihm =>
        intro o' hm
        obtain ⟨c, hcm⟩ := Finset.card_pos.1
          (by omega : 0 < (Finset.univ.filter fun c => X.OnSide true c ∧ o' c ≠ o c).card)
        have hc := (Finset.mem_filter.1 hcm).2
        have hm' : (Finset.univ.filter fun x => X.OnSide true x ∧
            Function.update o' c (!o' c) x ≠ o x).card = m := by
          have : (Finset.univ.filter fun x => X.OnSide true x ∧
              Function.update o' c (!o' c) x ≠ o x) =
              (Finset.univ.filter fun c => X.OnSide true c ∧ o' c ≠ o c).erase c := by
            ext x
            by_cases hx : x = c
            · subst hx
              simp [hc.2, Bool.eq_not_iff]
            · simp [hx]
          rw [this, Finset.card_erase_of_mem hcm, hm]
          rfl
        have hdsm : ((X.setOver true o').smoothAt c hc.1.1).dir = T.dir :=
          (funext fun p => (X.setOver true o').dir_smoothAt c hc.1.1 p).trans hX
        have hlt : ((X.setOver true o').smoothAt c hc.1.1).code.numCrossings <
            X.code.numCrossings := by
          show X.code.numCrossings - 1 < X.code.numCrossings
          have := c.pos
          omega
        exact turnFixed_comb (X := X.setOver true o')
          (Y := X.setOver true (Function.update o' c (!o' c)))
          (Z := (X.setOver true o').smoothAt c hc.1.1) hT hτ hX hX hdsm
          (fun U => value_setOver_update_left hδ U o' hc.1) (ihm _ hm')
          (ih _ hlt hdsm rfl)
    have := hswitch _ (fun c => X.code.oddOver c) rfl
    rwa [X.setOver_self fun c _ => rfl] at this

end MarkedCode

end Mutation

end LinkPoly
