/-
Multiples of functionals on outsides, and the reduction of layered insides to normal forms.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Normal

/-!
# Multiples and reductions to normal forms

An inside is a multiple of another one if a power of `δ` times its functional on the outsides is
a scalar times that of the other.  Changes of over strands keep this property if all smoothings
met on the way have it.  A layered inside is reduced to a normal form by changes at crossings of
strands of equal rank, after the closed strands have been moved below the arcs.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.IsMultiple`: one functional is a multiple of another.
* `LinkPoly.Mutation.MarkedCode.Agree`: two functionals differ only by their closed strands.

## Main statements

* `LinkPoly.Mutation.MarkedCode.IsMultiple.of_setOver`: changes of over strands keep multiples.
* `LinkPoly.Mutation.MarkedCode.IsMultiple.agreeAt`: one value decides a multiple.
* `LinkPoly.Mutation.MarkedCode.IsLayering.isMultiple`: layered insides are reduced to normal
  forms.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking)

variable {N : ℕ}

/-- Types are compared transitively. -/
theorem SameType.trans {κ κ' κ'' : ZMod N → ℕ} (h : SameType κ κ') (h' : SameType κ' κ'') :
    SameType κ κ'' :=
  ⟨fun p q => (h.pair p q).trans (h'.pair p q), fun p q p' q' e e' hi =>
    (h.order p q p' q' e e' hi).trans (h'.order p q p' q' ((h.pair p q).1 e) ((h.pair p' q').1 e')
      hi)⟩

/-- Types are compared symmetrically. -/
theorem SameType.symm {κ κ' : ZMod N → ℕ} (h : SameType κ κ') : SameType κ' κ :=
  ⟨fun p q => (h.pair p q).symm, fun p q p' q' e e' hi =>
    (h.order p q p' q' ((h.pair p q).2 e) ((h.pair p' q').2 e') hi).symm⟩

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

namespace MarkedCode

variable [NeZero N] {T T' T'' : MarkedCode N} {S S' : Set (MarkedCode N)}

/-- On the outsides in `S`, a power of `δ` times the functional of `T` is a scalar times that of
`T'`. -/
def IsMultiple (a : Rˣ) (z δ : R) (S : Set (MarkedCode N)) (T T' : MarkedCode N) : Prop :=
  ∃ (m : ℕ) (c : R), ∀ U ∈ S, δ ^ m * value a z δ T U = c * value a z δ T' U

/-- Every inside is a multiple of itself. -/
theorem IsMultiple.refl (T : MarkedCode N) : IsMultiple a z δ S T T :=
  ⟨0, 1, fun U _ => by rw [pow_zero]⟩

/-- Multiples of multiples. -/
theorem IsMultiple.trans (h : IsMultiple a z δ S T T') (h' : IsMultiple a z δ S T' T'') :
    IsMultiple a z δ S T T'' := by
  obtain ⟨m, c, hc⟩ := h
  obtain ⟨m', c', hc'⟩ := h'
  exact ⟨m' + m, c * c', fun U hU => by linear_combination δ ^ m' * hc U hU + c * hc' U hU⟩

/-- Multiples on more outsides are multiples on fewer. -/
theorem IsMultiple.mono (h : IsMultiple a z δ S T T') (hS : S' ⊆ S) :
    IsMultiple a z δ S' T T' := by
  obtain ⟨m, c, hc⟩ := h
  exact ⟨m, c, fun U hU => hc U (hS hU)⟩

/-- **Changing over strands along smoothings that are multiples.**  If every smoothing met on the
way is a multiple of `T'`, a change of the over strands inside keeps multiples of `T'`. -/
theorem IsMultiple.of_setOver (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {T' : MarkedCode N}
    {o o' : T.code.Crossing → Bool}
    (hsm : ∀ (o'' : T.code.Crossing → Bool) c (hc : T.OnSide true c), o c ≠ o' c →
      (∀ x, o'' x = o x ∨ o'' x = o' x) →
      IsMultiple a z δ S ((T.setOver true o'').smoothAt c hc.1) T')
    (h : IsMultiple a z δ S (T.setOver true o') T') :
    IsMultiple a z δ S (T.setOver true o) T' := by
  classical
  induction hn : (Finset.univ.filter fun c => T.OnSide true c ∧ o c ≠ o' c).card
    generalizing o with
  | zero =>
    have : T.setOver true o = T.setOver true o' := by
      refine T.withOver_congr (funext fun d => ?_) _ _ _ _
      unfold overOf
      split_ifs with hd
      · congr 1
        by_contra hne
        exact Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 hn) d.1 (by simp [hd, hne])
      · rfl
    rwa [this]
  | succ n ih =>
    obtain ⟨c, hcm⟩ := Finset.card_pos.1 (by omega : 0 <
      (Finset.univ.filter fun c => T.OnSide true c ∧ o c ≠ o' c).card)
    have hc := (Finset.mem_filter.1 hcm).2
    have hn' : (Finset.univ.filter fun x => T.OnSide true x ∧
        Function.update o c (!o c) x ≠ o' x).card = n := by
      have : (Finset.univ.filter fun x => T.OnSide true x ∧
          Function.update o c (!o c) x ≠ o' x) =
          (Finset.univ.filter fun c => T.OnSide true c ∧ o c ≠ o' c).erase c := by
        ext x
        by_cases hx : x = c
        · subst hx
          simp [hc.2, Bool.eq_not_iff]
        · simp [hx]
      rw [this, Finset.card_erase_of_mem hcm, hn]
      rfl
    have hle : ∀ x, Function.update o c (!o c) x = o x ∨ Function.update o c (!o c) x = o' x := by
      intro x
      by_cases hx : x = c
      · subst hx
        rw [Function.update_self]
        rcases hb : o x <;> rcases hb' : o' x <;> simp_all
      · exact Or.inl (Function.update_of_ne hx _ _)
    obtain ⟨m₁, c₁, h₁⟩ := ih (o := Function.update o c (!o c))
      (fun o'' x hx hne hall => hsm o'' x hx
        (by
          by_cases hxc : x = c
          · exact hxc ▸ hc.2
          · rwa [Function.update_of_ne hxc] at hne)
        fun y => (hall y).elim (fun e => (hle y).imp e.trans e.trans) Or.inr) hn'
    obtain ⟨m₂, c₂, h₂⟩ := hsm o c hc.1 hc.2 fun x => Or.inl rfl
    let cs : R := coeffSwitch a ((T.setOver true o).code.sign (T.setOver true o).ori c)
    let cm : R := coeffSmooth a z ((T.setOver true o).code.sign (T.setOver true o).ori c)
    refine ⟨m₁ + m₂, cs * δ ^ m₂ * c₁ + cm * δ ^ m₁ * c₂, fun U hU => ?_⟩
    rw [value_setOver_update_left hδ U o hc.1]
    linear_combination cs * δ ^ m₂ * h₁ U hU + cm * δ ^ m₁ * h₂ U hU

/-- The values of two insides on one outside differ by their closed strands. -/
def AgreeAt (a : Rˣ) (z δ : R) (U T T' : MarkedCode N) : Prop :=
  δ ^ T'.freeCount * value a z δ T U = δ ^ T.freeCount * value a z δ T' U

/-- The values of two insides differ by their closed strands. -/
def Agree (a : Rˣ) (z δ : R) (T T' : MarkedCode N) : Prop :=
  ∀ U, AgreeAt a z δ U T T'

variable {U : MarkedCode N}

/-- Agreement is symmetric. -/
theorem AgreeAt.symm (h : AgreeAt a z δ U T T') : AgreeAt a z δ U T' T :=
  Eq.symm h

/-- Agreement is transitive. -/
theorem AgreeAt.trans [IsDomain R] (hδ0 : δ ≠ 0) (h : AgreeAt a z δ U T T')
    (h' : AgreeAt a z δ U T' T'') : AgreeAt a z δ U T T'' := by
  unfold AgreeAt at *
  refine mul_left_cancel₀ (pow_ne_zero T'.freeCount hδ0) ?_
  linear_combination δ ^ T''.freeCount * h + δ ^ T.freeCount * h'

/-- Insides that agree on the outsides in `S` are multiples there. -/
theorem isMultiple_of_agreeAt (h : ∀ U ∈ S, AgreeAt a z δ U T T') : IsMultiple a z δ S T T' :=
  ⟨T'.freeCount, δ ^ T.freeCount, h⟩

/-- A multiple that agrees on one outside with a value that is not zero agrees. -/
theorem IsMultiple.agreeAt [IsDomain R] (hδ0 : δ ≠ 0) (h : IsMultiple a z δ S T T')
    {W : MarkedCode N} (hWS : W ∈ S) (hW : value a z δ T' W ≠ 0) (e : AgreeAt a z δ W T T')
    (hU : U ∈ S) : AgreeAt a z δ U T T' := by
  obtain ⟨m, c, hc⟩ := h
  unfold AgreeAt at *
  have hcm : δ ^ T'.freeCount * c = δ ^ T.freeCount * δ ^ m :=
    mul_right_cancel₀ hW (by linear_combination δ ^ m * e - δ ^ T'.freeCount * hc W hWS)
  refine mul_left_cancel₀ (pow_ne_zero m hδ0) ?_
  linear_combination δ ^ T'.freeCount * hc U hU + value a z δ T' U * hcm

/-! ### Layered insides -/

/-- Along the over strands of a layering the rank does not fall. -/
theorem IsLayering.oddOver_le {r : T.code.Dart → ℕ} (hr : T.IsLayering r) {c : T.code.Crossing}
    (hc : T.OnSide true c) :
    (T.code.oddOver c = true → r (c, 1) ≤ r (c, 0)) ∧
      (T.code.oddOver c = false → r (c, 0) ≤ r (c, 1)) := by
  constructor <;> intro ho
  · have h := hr.le_of_over (c, 1) hc (show T.code.isOver (c, 1) = true from ho)
    rwa [← (hr.toIsStrandFun.crossing_values hc).1]
  · refine hr.le_of_over (c, 0) hc ?_
    rw [T.code.isOver_eq, ho]
    rfl

/-- Over strands along which the rank does not fall give a layering. -/
theorem IsLayering.of_setOver {r : T.code.Dart → ℕ} {o : T.code.Crossing → Bool}
    (hf : T.IsStrandFun r)
    (hinj : ∀ p p', T.dir p = true → T.dir p' = true → r (T.mark p, 0) = r (T.mark p', 0) → p = p')
    (ho : ∀ c, T.OnSide true c →
      (o c = true → r (c, 1) ≤ r (c, 0)) ∧ (o c = false → r (c, 0) ≤ r (c, 1))) :
    (T.setOver true o).IsLayering r := by
  refine ⟨⟨hf.edge, hf.opp⟩, fun d hd hov => ?_, hinj⟩
  obtain ⟨c, i⟩ := d
  have hc : T.OnSide true c := hd
  obtain ⟨h2, h3⟩ := hf.crossing_values hc
  obtain ⟨hot, hof⟩ := ho c hc
  rw [(T.setOver true o).code.isOver_eq, oddOver_setOver T hc] at hov
  have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  show r (c, i) ≤ r (c, i + 1)
  rcases key i with rfl | rfl | rfl | rfl <;> cases hb : o c <;> rw [hb] at hov <;>
    simp +decide [hb] at hov hot hof <;>
    simp only [zero_add, show (1 : ZMod 4) + 1 = 2 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
      show (3 : ZMod 4) + 1 = 0 from rfl, h2, h3] <;> assumption

/-- A smoothing between strands of equal rank, for over strands along which the rank does not
fall, keeps the type. -/
theorem isLayering_smoothAt_setOver {r : T.code.Dart → ℕ} {o : T.code.Crossing → Bool}
    (hl : (T.setOver true o).IsLayering r) {c : T.code.Crossing} (hc : T.OnSide true c)
    (heq : r (c, 1) = r (c, 0)) :
    ∃ r' : ((T.setOver true o).smoothAt c hc.1).code.Dart → ℕ,
      ((T.setOver true o).smoothAt c hc.1).IsLayering r' ∧
        ((T.setOver true o).smoothAt c hc.1).markRank r' = T.markRank r := by
  obtain ⟨h2, h3⟩ :=
    hl.toIsStrandFun.crossing_values (show (T.setOver true o).OnSide true c from hc)
  have hsame : ∀ i, r (c, i) = r (c, 0) := by
    have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    intro i
    rcases key i with rfl | rfl | rfl | rfl
    · rfl
    · exact heq
    · exact h2
    · exact h3.trans heq
  exact ⟨_, hl.smoothAt (show (T.setOver true o).OnSide true c from hc) hsame⟩

open Classical in
/-- The number of exits whose arc has at least the rank of a closed strand. -/
noncomputable def lowCount (T : MarkedCode N) (r : T.code.Dart → ℕ) : ℕ :=
  (Finset.univ.filter fun p => T.dir p = false ∧
    ∃ d, T.region d = some true ∧ ¬ T.OnArc d ∧ r d ≤ T.markRank r p).card

/-- **Layered insides are multiples of normal forms.**  If every layered inside with fewer
crossings, the same directions and the same order of ranks at the marks is a multiple of `T'`,
and so is a normal form
with the numbers of the layering, then so is the layered inside. -/
theorem IsLayering.isMultiple (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {T' : MarkedCode N}
    {κ : ZMod N → ℕ} {φ : ZMod N → Bool} {f : T.code.Dart → ℕ} {o : T.code.Crossing → Bool}
    {r : T.code.Dart → ℕ} (hl : (T.setOver true o).IsLayering r)
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false →
      (κ q < κ q' ↔ T.markRank r q < T.markRank r q'))
    (hsmall : ∀ (X : MarkedCode N) (r' : X.code.Dart → ℕ),
      X.code.numCrossings < T.code.numCrossings → X.IsLayering r' → (∀ p, X.dir p = T.dir p) →
      (∀ p q, X.markRank r' p < X.markRank r' q ↔ T.markRank r p < T.markRank r q) →
      IsMultiple a z δ S X T')
    (hnorm : IsMultiple a z δ S (T.normalCode κ φ f) T') :
    IsMultiple a z δ S (T.setOver true o) T' := by
  classical
  induction hμ : T.lowCount r using Nat.strong_induction_on generalizing o r with
  | _ μ ih =>
    subst hμ
    have hf : T.IsStrandFun r := ⟨hl.toIsStrandFun.edge, hl.toIsStrandFun.opp⟩
    have hinj : ∀ p p', T.dir p = true → T.dir p' = true →
        r (T.mark p, 0) = r (T.mark p', 0) → p = p' := hl.injOn
    have ho : ∀ c, T.OnSide true c →
        (o c = true → r (c, 1) ≤ r (c, 0)) ∧ (o c = false → r (c, 0) ≤ r (c, 1)) := fun c hc => by
      have := hl.oddOver_le (c := c) hc
      rwa [oddOver_setOver T hc] at this
    -- a crossing inside joins darts inside
    have hreg : ∀ c i, T.OnSide true c → T.region (c, i) = some true :=
      fun c i hc => T.region_of_onSide (d := (c, i)) hc
    have harc : ∀ d, T.region d = some true → T.OnArc d →
        T.dir (T.exitPoint d) = false ∧ r d = T.markRank r (T.exitPoint d) := fun d h1 h2 =>
      ⟨(exitPoint_spec h1 h2).1, (hf.apply_exitPoint h1 h2).symm⟩
    have hsm : ∀ (r₁ : T.code.Dart → ℕ) (o₁ : T.code.Crossing → Bool),
        (∀ p, r₁ (T.mark p, 0) = r (T.mark p, 0)) → T.IsStrandFun r₁ →
        (∀ c, T.OnSide true c →
          ((o c = true → r₁ (c, 1) ≤ r₁ (c, 0)) ∧ (o c = false → r₁ (c, 0) ≤ r₁ (c, 1))) ∧
          ((o₁ c = true → r₁ (c, 1) ≤ r₁ (c, 0)) ∧ (o₁ c = false → r₁ (c, 0) ≤ r₁ (c, 1))) ∧
          (o c ≠ o₁ c → r₁ (c, 1) = r₁ (c, 0))) →
        IsMultiple a z δ S (T.setOver true o₁) T' → IsMultiple a z δ S (T.setOver true o) T' := by
      intro r₁ o₁ hmk hf₁ hall h
      refine IsMultiple.of_setOver hδ (fun o'' c hc hne hmix => ?_) h
      have hl'' : (T.setOver true o'').IsLayering r₁ :=
        IsLayering.of_setOver hf₁ (fun p p' h1 h2 e => hinj p p' h1 h2 (by rwa [← hmk, ← hmk]))
          fun x hx => by
            rcases hmix x with e | e <;> rw [e]
            exacts [(hall x hx).1, (hall x hx).2.1]
      obtain ⟨r', hr', e'⟩ := isLayering_smoothAt_setOver hl'' hc ((hall c hc).2.2 hne)
      refine hsmall _ r' ?_ hr' (fun p => (T.setOver true o'').dir_smoothAt c hc.1 p) ?_
      · have := numCrossings_smoothed_add_one (T.setOver true o'').diagram c
        change ((T.setOver true o'').smoothAt c hc.1).code.numCrossings + 1 = T.code.numCrossings
          at this
        omega
      · rw [e', show T.markRank r₁ = T.markRank r from funext hmk]
        exact fun _ _ => Iff.rfl
    by_cases hlow : ∃ p, T.dir p = false ∧
        ∃ d, T.region d = some true ∧ ¬ T.OnArc d ∧ r d ≤ T.markRank r p
    · -- the closed strands above some arc are moved below the first of them
      obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image
        (Finset.univ.filter fun p => T.dir p = false ∧
        ∃ d, T.region d = some true ∧ ¬ T.OnArc d ∧ r d ≤ T.markRank r p) (T.markRank r)
        (by obtain ⟨p, hp⟩ := hlow; exact ⟨p, by simpa using hp⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₀ hmin
      let k := T.markRank r p₀
      let F : T.code.Dart → Prop := fun d => ¬ T.OnArc d ∧ r d ≤ k
      have hFe : ∀ d, T.region d = some true → (F (T.code.edge d) ↔ F d) := fun d hd => by
        simp only [F, onArc_edge, hf.edge d hd]
      have hFo : ∀ d, T.OnSide true d.1 → (F (T.code.opp d) ↔ F d) := fun d hd => by
        simp only [F, onArc_opp, hf.opp d hd]
      have hFm : ∀ p, ¬ F (T.mark p, 0) := fun p h => h.1 (onArc_mark p)
      let r₁ : T.code.Dart → ℕ := fun d => if F d then k else r d
      let r₂ : T.code.Dart → ℕ := fun d => if F d then 2 * k + 1 else 2 * r d
      have hf₁ : T.IsStrandFun r₁ := ⟨fun d hd => by simp only [r₁, hFe d hd, hf.edge d hd],
        fun d hd => by simp only [r₁, hFo d hd, hf.opp d hd]⟩
      have hf₂ : T.IsStrandFun r₂ := ⟨fun d hd => by simp only [r₂, hFe d hd, hf.edge d hd],
        fun d hd => by simp only [r₂, hFo d hd, hf.opp d hd]⟩
      have h1m : ∀ p, r₁ (T.mark p, 0) = r (T.mark p, 0) := fun p => if_neg (hFm p)
      have h2m : ∀ p, T.markRank r₂ p = 2 * T.markRank r p := fun p => if_neg (hFm p)
      -- a strand that is not moved has a rank above `k` or below the moved ones
      have hout : ∀ x y, T.region x = some true → T.region y = some true → F y → ¬ F x →
          k < r x ∨ r x < r y ∨ (r x = k ∧ T.OnArc x) := by
        intro x y hx hy hFy hFx
        by_cases ha : T.OnArc x
        · obtain ⟨hq, e⟩ := harc x hx ha
          by_cases hle : r y ≤ r x
          · have : k ≤ T.markRank r (T.exitPoint x) :=
              hmin _ ⟨hq, y, hy, hFy.1, by rw [← e]; exact hle⟩
            rcases lt_or_eq_of_le this with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (Or.inr ⟨by omega, ha⟩)
          · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by by_contra hle; exact hFx ⟨ha, by omega⟩)
      let o₁ : T.code.Crossing → Bool := fun c =>
        if r₂ (c, 1) = r₂ (c, 0) then o c else decide (r₂ (c, 1) < r₂ (c, 0))
      have hall : ∀ c, T.OnSide true c →
          ((o c = true → r₁ (c, 1) ≤ r₁ (c, 0)) ∧ (o c = false → r₁ (c, 0) ≤ r₁ (c, 1))) ∧
          ((o₁ c = true → r₁ (c, 1) ≤ r₁ (c, 0)) ∧ (o₁ c = false → r₁ (c, 0) ≤ r₁ (c, 1))) ∧
          (o c ≠ o₁ c → r₁ (c, 1) = r₁ (c, 0)) := by
        intro c hc
        obtain ⟨hot, hof⟩ := ho c hc
        by_cases h1 : F (c, 1) <;> by_cases h0 : F (c, 0) <;>
          simp only [r₁, r₂, o₁, if_pos, if_neg, h1, h0, not_false_iff]
        · simp
        · have h := hout (c, 0) (c, 1) (hreg c 0 hc) (hreg c 1 hc) h1 h0
          have : r (c, 1) ≤ k := h1.2
          cases hb : o c <;> simp only [hb, reduceCtorEq, false_imp_iff, true_and, and_true,
            forall_const, ne_eq] at hot hof ⊢ <;> split_ifs <;>
            simp only [false_eq_decide_iff, true_eq_decide_iff, decide_eq_true_eq,
              decide_eq_false_iff_not,
              false_imp_iff, not_not,
              true_and, and_true, forall_const, not_true_eq_false] <;>
            omega
        · have h := hout (c, 1) (c, 0) (hreg c 1 hc) (hreg c 0 hc) h0 h1
          have : r (c, 0) ≤ k := h0.2
          cases hb : o c <;> simp only [hb, reduceCtorEq, false_imp_iff, true_and, and_true,
            forall_const, ne_eq] at hot hof ⊢ <;> split_ifs <;>
            simp only [false_eq_decide_iff, true_eq_decide_iff, decide_eq_true_eq,
              decide_eq_false_iff_not,
              false_imp_iff, not_not,
              true_and, and_true, forall_const, not_true_eq_false] <;>
            omega
        · cases hb : o c <;> simp only [hb, reduceCtorEq, false_imp_iff, true_and, and_true,
            forall_const, ne_eq] at hot hof ⊢ <;> split_ifs <;>
            simp only [false_eq_decide_iff, true_eq_decide_iff, decide_eq_true_eq,
              decide_eq_false_iff_not,
              false_imp_iff, not_not,
              true_and, and_true, forall_const, not_true_eq_false] <;>
            omega
      refine hsm r₁ o₁ h1m hf₁ hall (ih (T.lowCount r₂) ?_ ?_ (fun q q' hq hq' => ?_) ?_ rfl)
      · refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun p hp => ?_).2 ⟨p₀, ?_, ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          obtain ⟨hpd, d, hd, ha, hle⟩ := hp
          refine ⟨hpd, d, hd, ha, ?_⟩
          rw [h2m] at hle
          by_cases hF : F d <;> simp only [r₂, if_pos, if_neg, hF, not_false_iff] at hle
          · have : r d ≤ k := hF.2
            omega
          · omega
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact hp₀
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_exists]
          intro _ d hd ha hle
          rw [h2m] at hle
          by_cases hF : F d <;> simp only [r₂, if_pos, if_neg, hF, not_false_iff] at hle
          · omega
          · have : k < r d := by by_contra hle'; exact hF ⟨ha, by omega⟩
            omega
      · refine IsLayering.of_setOver hf₂ (fun p p' h1 h2 e => hinj p p' h1 h2 ?_) fun c _ => ?_
        · have e1 : T.markRank r₂ p = T.markRank r₂ p' := e
          rw [h2m, h2m] at e1
          exact Nat.eq_of_mul_eq_mul_left two_pos e1
        · by_cases e : r₂ (c, 1) = r₂ (c, 0)
          · exact ⟨fun _ => e.le, fun _ => e.ge⟩
          · simp only [o₁, if_neg e, decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
            exact ⟨le_of_lt, id⟩
      · rw [hκ q q' hq hq', h2m, h2m]
        omega
      · refine fun X r' hX hr' hd hT => hsmall X r' hX hr' hd fun p q => ?_
        rw [hT p q, h2m, h2m]
        omega
    · -- all closed strands lie below the arcs: only crossings of equal rank differ
      push Not at hlow
      let B := Finset.univ.sup r + 1
      have hB : ∀ d, r d < B := fun d => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ d))
      let r₁ : T.code.Dart → ℕ := fun d => if T.OnArc d then r d else B
      have hf₁ : T.IsStrandFun r₁ := ⟨fun d hd => by simp only [r₁, onArc_edge, hf.edge d hd],
        fun d hd => by simp only [r₁, onArc_opp, hf.opp d hd]⟩
      refine hsm r₁ _ (fun p => if_pos (onArc_mark p)) hf₁ (fun c hc => ?_) hnorm
      obtain ⟨hot, hof⟩ := ho c hc
      have hk : ∀ i, T.innerKey κ (T.blockStart φ) (T.place φ) f (c, i) =
          if T.OnArc (c, i) then stackKey 1 (κ (T.exitPoint (c, i)))
            ((1 : ZMod 4) - T.blockStart φ (T.exitPoint (c, i))).val (T.place φ (c, i))
          else stackKey 2 0 0 (f (c, i)) := fun i => by
        by_cases ha : T.OnArc (c, i)
        · rw [if_pos ha, innerKey_onSide (d := (c, i)) hc ha]
        · rw [if_neg ha, innerKey_free (by rw [hreg c i hc]; simp) ha]
      unfold keyOver
      rw [hk, hk]
      by_cases h1 : T.OnArc (c, 1) <;> by_cases h0 : T.OnArc (c, 0) <;>
        simp only [r₁, if_pos, if_neg, h1, h0, not_false_iff, stackKey_lt_iff, lt_irrefl, true_and,
          false_or, decide_eq_true_eq, decide_eq_false_iff_not]
      · obtain ⟨hq₁, e₁⟩ := harc _ (hreg c 1 hc) h1
        obtain ⟨hq₀, e₀⟩ := harc _ (hreg c 0 hc) h0
        have k10 := hκ _ _ hq₁ hq₀
        have k01 := hκ _ _ hq₀ hq₁
        refine ⟨ho c hc, ⟨fun h => by omega, fun h => by omega⟩, fun hne => ?_⟩
        by_contra hr
        refine hne ?_
        cases hb : o c
        · have := hof hb
          symm
          rw [decide_eq_false_iff_not]
          omega
        · have := hot hb
          symm
          rw [decide_eq_true_eq]
          omega
      · obtain ⟨hq₁, e₁⟩ := harc _ (hreg c 1 hc) h1
        have := hlow _ hq₁ _ (hreg c 0 hc) h0
        have := hB (c, 1)
        refine ⟨⟨fun _ => by omega, fun hb => ?_⟩, ⟨fun _ => by omega, fun h => by omega⟩,
          fun hne => absurd ?_ hne⟩
        · have := hof hb
          omega
        · cases hb : o c
          · have := hof hb
            omega
          · simp
      · obtain ⟨hq₀, e₀⟩ := harc _ (hreg c 0 hc) h0
        have := hlow _ hq₀ _ (hreg c 1 hc) h1
        have := hB (c, 0)
        refine ⟨⟨fun hb => ?_, fun _ => by omega⟩, ⟨fun h => by omega, fun _ => by omega⟩,
          fun hne => absurd ?_ hne⟩
        · have := hot hb
          omega
        · cases hb : o c
          · simp
          · have := hot hb
            omega
      · exact ⟨⟨fun _ => le_rfl, fun _ => le_rfl⟩, ⟨fun _ => le_rfl, fun _ => le_rfl⟩,
          fun _ => trivial⟩

end MarkedCode

end Mutation

end LinkPoly
