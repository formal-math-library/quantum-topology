/-
Shaped insides agree with the normal forms of their ranks, given agreement of smaller normal
forms.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Multiple

/-!
# Agreement of shaped insides with normal forms

Normal forms with one pairing and one order of the numbers of the exits are stacked on the
reflected target of each of them, and their values there differ by their closed strands only.  If
the normal forms with fewer crossings agree, every layered inside with fewer crossings is a
multiple of its normal form, and a shaped inside agrees with its normal form wherever the smaller
normal forms do.

## Main definitions

* `LinkPoly.Mutation.MarkedCode.HasPairing`: given directions and exits at the marks.
* `LinkPoly.Mutation.SmallAgree`: agreement of the normal forms with fewer crossings.

## Main statements

* `LinkPoly.Mutation.MarkedCode.IsLayering.isMultiple_normalCode`: layered insides are multiples
  of their normal forms.
* `LinkPoly.Mutation.MarkedCode.IsShaped.agreeAt_normalCode`: shaped insides agree with normal
  forms.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking)

variable {N : ℕ} [NeZero N]

namespace MarkedCode

/-- The directions and the exits of the strands from the marks. -/
structure HasPairing (T : MarkedCode N) (dir : ZMod N → Bool) (σ : ZMod N → ZMod N) : Prop where
  /-- The directions at the marks. -/
  dir_eq : ∀ p, T.dir p = dir p
  /-- The exits. -/
  exit_eq : ∀ p, T.exitPoint (T.mark p, 0) = σ p

/-- The directions and exits do not depend on the over strands. -/
theorem HasPairing.setOver {T : MarkedCode N} {dir : ZMod N → Bool} {σ : ZMod N → ZMod N}
    (h : T.HasPairing dir σ) (o : T.code.Crossing → Bool) :
    (T.setOver true o).HasPairing dir σ :=
  ⟨h.dir_eq, h.exit_eq⟩

end MarkedCode

open MarkedCode

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- Normal forms with fewer than `n` crossings, one pairing and one numbering agree. -/
def SmallAgree (N : ℕ) [NeZero N] (a : Rˣ) (z δ : R) (n : ℕ) : Prop :=
  ∀ (dir : ZMod N → Bool) (σ : ZMod N → ZMod N) (κ : ZMod N → ℕ) (T T' : MarkedCode N)
    (f : T.code.Dart → ℕ) (f' : T'.code.Dart → ℕ), T.code.numCrossings < n →
    T'.code.numCrossings < n → T.HasPairing dir σ → T'.HasPairing dir σ →
    (∀ q q', dir q = false → dir q' = false → κ q = κ q' → q = q') →
    IsStacking T.code f → IsStacking T'.code f' →
    Agree a z δ (T.normalCode κ (fun _ => false) f) (T'.normalCode κ (fun _ => false) f')

namespace MarkedCode

variable {T : MarkedCode N}

/-- A layered inside whose marks have the order of ranks of another one has its pairing. -/
theorem IsLayering.hasPairing {r : T.code.Dart → ℕ} (hr : T.IsLayering r) {X : MarkedCode N}
    {r' : X.code.Dart → ℕ} (hr' : X.IsLayering r') (hd : ∀ p, X.dir p = T.dir p)
    (ho : ∀ p q, X.markRank r' p < X.markRank r' q ↔ T.markRank r p < T.markRank r q) :
    X.HasPairing T.dir fun p => T.exitPoint (T.mark p, 0) := by
  refine ⟨hd, fun p => ?_⟩
  cases hp : T.dir p
  · exact (toExit_mark ((hd p).trans hp)).2.trans (toExit_mark hp).2.symm
  · have hq : T.dir (T.exitPoint (T.mark p, 0)) = false :=
      (exitPoint_spec (region_mark_zero p) (onArc_mark p)).1
    have e := (hr.markRank_eq_iff hp hq).2 rfl
    refine (hr'.markRank_eq_iff ((hd p).trans hp) ((hd _).trans hq)).1 ?_
    have h1 := ho p (T.exitPoint (T.mark p, 0))
    have h2 := ho (T.exitPoint (T.mark p, 0)) p
    omega

/-- The strand ranks do not depend on the over strands. -/
theorem rankOf_setOver (o : T.code.Crossing → Bool) (κ : ZMod N → ℕ) (top : ℕ)
    (d : T.code.Dart) : (T.setOver true o).rankOf κ top d = T.rankOf κ top d := by
  unfold rankOf
  rw [exitPoint_setOver]
  exact if_congr (onArc_setOver T true o d) rfl rfl

/-- The strand ranks of a shaped inside are a layering. -/
theorem IsShaped.isLayering {κ : ZMod N → ℕ} {s : ZMod N → ZMod 4} {g f : T.code.Dart → ℕ}
    (S : T.IsShaped κ s g f) {top : ℕ} (htop : ∀ q, κ q ≤ top) :
    T.IsLayering (T.rankOf κ top) := by
  refine ⟨isStrandFun_rankOf κ top, fun d hd hov => ?_, fun p p' hp hp' e => ?_⟩
  · obtain ⟨c, i⟩ := d
    have hc : T.OnSide true c := hd
    obtain ⟨h2, h3⟩ := (isStrandFun_rankOf (T := T) κ top).crossing_values hc
    have hk : ∀ j, T.innerKey κ s g f (c, j) = if T.OnArc (c, j) then
        stackKey 1 (κ (T.exitPoint (c, j))) ((1 : ZMod 4) - s (T.exitPoint (c, j))).val (g (c, j))
        else stackKey 2 0 0 (f (c, j)) := fun j => by
      by_cases ha : T.OnArc (c, j)
      · rw [if_pos ha, innerKey_onSide (d := (c, j)) hc ha]
      · rw [if_neg ha, innerKey_free (by rw [T.region_of_onSide (d := (c, j)) hc]; simp) ha]
    have hle : (T.code.oddOver c = true → T.rankOf κ top (c, 1) ≤ T.rankOf κ top (c, 0)) ∧
        (T.code.oddOver c = false → T.rankOf κ top (c, 0) ≤ T.rankOf κ top (c, 1)) := by
      have ho := S.over c hc
      unfold keyOver at ho
      rw [hk, hk] at ho
      rw [ho]
      unfold rankOf
      have := htop (T.exitPoint (c, 1))
      have := htop (T.exitPoint (c, 0))
      by_cases h1 : T.OnArc (c, 1) <;> by_cases h0 : T.OnArc (c, 0) <;>
        simp only [if_pos, if_neg, h1, h0, not_false_iff, stackKey_lt_iff, lt_irrefl, true_and,
          false_or, decide_eq_true_eq, decide_eq_false_iff_not] <;> omega
    rw [T.code.isOver_eq] at hov
    have key : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    show T.rankOf κ top (c, i) ≤ T.rankOf κ top (c, i + 1)
    rcases key i with rfl | rfl | rfl | rfl <;> cases hb : T.code.oddOver c <;>
      rw [hb] at hov hle <;> simp +decide at hov hle <;>
      simp only [zero_add, show (1 : ZMod 4) + 1 = 2 from rfl, show (2 : ZMod 4) + 1 = 3 from rfl,
        show (3 : ZMod 4) + 1 = 0 from rfl, h2, h3] <;> assumption
  · simp only [rankOf, onArc_mark, if_true] at e
    exact exitPoint_injOn hp hp' (S.injOn_rank _ _ (exitPoint_spec (region_mark_zero p)
      (onArc_mark p)).1 (exitPoint_spec (region_mark_zero p') (onArc_mark p')).1 e)

/-- **Layered insides are multiples of their normal forms.** -/
theorem IsLayering.isMultiple_normalCode (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {n : ℕ}
    (hn : SmallAgree N a z δ n) : ∀ (T : MarkedCode N) (r : T.code.Dart → ℕ),
      T.code.numCrossings < n + 1 → T.IsLayering r → ∀ (κ : ZMod N → ℕ) (f : T.code.Dart → ℕ),
      (∀ q q', T.dir q = false → T.dir q' = false →
        (κ q < κ q' ↔ T.markRank r q < T.markRank r q')) → IsStacking T.code f →
      (∀ X : MarkedCode N, X.code.numCrossings < T.code.numCrossings →
        X.HasPairing T.dir (fun p => T.exitPoint (T.mark p, 0)) → ∀ fX, IsStacking X.code fX →
        IsMultiple a z δ Set.univ (X.normalCode κ (fun _ => false) fX)
          (T.normalCode κ (fun _ => false) f)) →
      IsMultiple a z δ Set.univ T (T.normalCode κ (fun _ => false) f) := by
  intro T
  induction hm : T.code.numCrossings using Nat.strong_induction_on generalizing T with
  | _ m ih =>
    intro r hlt hr κ f hκ hf hnormal
    subst hm
    have hself : T.setOver true T.code.oddOver = T := T.setOver_self fun _ _ => rfl
    have hl : (T.setOver true T.code.oddOver).IsLayering r :=
      IsLayering.of_setOver hr.toIsStrandFun hr.injOn fun c hc => hr.oddOver_le hc
    refine (congrArg (fun Y => IsMultiple a z δ Set.univ Y _) hself).mp
      (hl.isMultiple hδ hκ (fun X r' hX hr' hd hord => ?_) (IsMultiple.refl _))
    have hpair := hr.hasPairing hr' hd hord
    obtain ⟨fX, hfX⟩ := KauffmanDescent.exists_isStacking X.code
    have hκX : ∀ q q', X.dir q = false → X.dir q' = false →
        (κ q < κ q' ↔ X.markRank r' q < X.markRank r' q') := fun q q' hq hq' => by
      rw [hκ q q' ((hd q).symm.trans hq) ((hd q').symm.trans hq'), hord]
    have hinj : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q' :=
      fun q q' hq hq' e => hr.injOn_leaving hq hq' (by
        have h1 := hκ q q' hq hq'
        have h2 := hκ q' q hq' hq
        omega)
    refine (ih X.code.numCrossings hX X rfl r' (by omega) hr' κ fX hκX hfX
      fun Y hY hYp fY hfY => isMultiple_of_agreeAt fun U _ => ?_).trans (hnormal X hX hpair fX hfX)
    have hYp' : Y.HasPairing T.dir fun p => T.exitPoint (T.mark p, 0) :=
      ⟨fun p => (hYp.dir_eq p).trans (hd p), fun p => (hYp.exit_eq p).trans (hpair.exit_eq p)⟩
    exact hn T.dir _ κ Y X fY fX (by omega) (by omega) hYp' hpair hinj hfY hfX U

/-- **Normal forms with one pairing are stacked on the reflected target of each of them.** -/
theorem isStacked_normalCode_fallTarget {X : MarkedCode N} {κ : ZMod N → ℕ}
    {f : T.code.Dart → ℕ} {fX : X.code.Dart → ℕ}
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q')
    (hf : IsStacking T.code f) (hfX : IsStacking X.code fX)
    (hX : X.HasPairing T.dir fun p => T.exitPoint (T.mark p, 0))
    (h : (X.normalCode κ (fun _ => false) fX).Matches (T.fallTarget κ f)) :
    IsStacked (T := X.normalCode κ (fun _ => false) fX) (U := T.fallTarget κ f) h κ
      (X.blockStart fun _ => false) (X.place fun _ => false) fX f := by
  have hexit : ∀ p, (T.fallTarget κ f).flip.exitPoint (T.mark p, 0) = T.exitPoint (T.mark p, 0) :=
    fun p => (exitPoint_fallTarget κ f (region_mark_zero p) (onArc_mark p)).2
  have hflip : IsStacking (T.fallTarget κ f).flip.code f :=
    isStacking_flip_flip _ ⟨hf.opp, hf.injective, hf.unimodal, hf.separated⟩
  refine isStacked_normalCode (T := X) (U := T.fallTarget κ f) (f' := f) h ?_ hfX hflip
    (fun p _ => Or.inl ((hX.exit_eq p).trans (hexit p).symm))
    (fun q₁ q₂ q' h₁ h₂ _ e _ hlt => ?_) (fun c hc => ?_)
  · intro q q' hq hq'
    exact hκ q q' ((hX.dir_eq q).symm.trans hq) ((hX.dir_eq q').symm.trans hq')
  · obtain ⟨p, hp, hpq⟩ := (exitPoint_bijOn (T := X)).surjOn h₁
    have hq21 := eq_of_exitComponent_eq (T := X.normalCode κ (fun _ => false) fX)
      (U := T.fallTarget κ f) h hp hpq
      (((hexit p).trans (hX.exit_eq p).symm).trans hpq) h₂ e
    rwa [hq21]
  · exact oddOver_fallTarget (T := T) (c := c) (fun _ => 0) hκ hf
      ⟨hc.1, by simpa using hc.2⟩

/-- A shaped inside and a normal form with one pairing agree on the reflected target. -/
theorem IsShaped.agreeAt_fallTarget (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    {o : T.code.Crossing → Bool} {κ : ZMod N → ℕ} {s : ZMod N → ZMod 4}
    {g f : T.code.Dart → ℕ} (S : (T.setOver true o).IsShaped κ s g f) {X : MarkedCode N}
    {fX : X.code.Dart → ℕ} (hfX : IsStacking X.code fX)
    (hX : X.HasPairing T.dir fun p => T.exitPoint (T.mark p, 0)) :
    AgreeAt a z δ (T.fallTarget κ f) (T.setOver true o)
      (X.normalCode κ (fun _ => false) fX) := by
  have hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q' := S.injOn_rank
  have hf : IsStacking T.code f :=
    ⟨S.stacking.opp, S.stacking.injective, S.stacking.unimodal, S.stacking.separated⟩
  have hm : (X.normalCode κ (fun _ => false) fX).Matches (T.fallTarget κ f) := fun p =>
    (hX.dir_eq p).trans (matches_fallTarget κ f p)
  have S' := isStacked_normalCode_fallTarget hκ hf hfX hX hm
  have hp : ∀ p, (T.setOver true o).exitPoint ((T.setOver true o).mark p, 0) =
      (X.normalCode κ (fun _ => false) fX).exitPoint
        ((X.normalCode κ (fun _ => false) fX).mark p, 0) := by
    intro p
    rw [exitPoint_setOver, exitPoint_setOver]
    exact (hX.exit_eq p).symm
  exact IsStacked.value_mul_pow (T := T.setOver true o)
    (T' := X.normalCode κ (fun _ => false) fX) hδ S.isStacked S' hp

/-- **A shaped inside agrees with its normal form** on every outside on which the smaller normal
forms agree with it. -/
theorem IsShaped.agreeAt_normalCode [IsDomain R] (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hδ0 : δ ≠ 0) {o : T.code.Crossing → Bool} {κ : ZMod N → ℕ} {s : ZMod N → ZMod 4}
    {g f : T.code.Dart → ℕ} (S : (T.setOver true o).IsShaped κ s g f) {n : ℕ}
    (hn : SmallAgree N a z δ n) (hTn : T.code.numCrossings ≤ n) {U : MarkedCode N}
    (hU : ∀ X : MarkedCode N, X.code.numCrossings < T.code.numCrossings →
      X.HasPairing T.dir (fun p => T.exitPoint (T.mark p, 0)) → ∀ fX, IsStacking X.code fX →
      AgreeAt a z δ U (X.normalCode κ (fun _ => false) fX)
        (T.normalCode κ (fun _ => false) f)) :
    AgreeAt a z δ U (T.setOver true o) (T.normalCode κ (fun _ => false) f) := by
  have hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q' := S.injOn_rank
  have hf : IsStacking T.code f :=
    ⟨S.stacking.opp, S.stacking.injective, S.stacking.unimodal, S.stacking.separated⟩
  have hT : T.HasPairing T.dir fun p => T.exitPoint (T.mark p, 0) := ⟨fun _ => rfl, fun _ => rfl⟩
  have hW : AgreeAt a z δ (T.fallTarget κ f) (T.setOver true o)
      (T.normalCode κ (fun _ => false) f) := S.agreeAt_fallTarget hδ hf hT
  let top := (Finset.univ.sup κ)
  have hl : (T.setOver true o).IsLayering (T.rankOf κ top) := by
    have h := S.isLayering (top := top) fun q => Finset.le_sup (Finset.mem_univ q)
    rwa [show (T.setOver true o).rankOf κ top = T.rankOf κ top from
      funext fun d => rankOf_setOver o κ top d] at h
  have hmr : ∀ q, T.dir q = false → T.markRank (T.rankOf κ top) q = κ q := fun q hq => by
    unfold markRank rankOf
    rw [if_pos (onArc_mark q), (toExit_mark hq).2]
  have hm : IsMultiple a z δ {U, T.fallTarget κ f} (T.setOver true o)
      (T.normalCode κ (fun _ => false) f) := by
    refine IsLayering.isMultiple hδ (r := T.rankOf κ top) ?_ (fun q q' hq hq' => ?_)
      (fun X r' hX hr' hd hord => ?_) (IsMultiple.refl _)
    · exact hl
    · rw [hmr q hq, hmr q' hq']
    · obtain ⟨fX, hfX⟩ := KauffmanDescent.exists_isStacking X.code
      have hord' : ∀ q q', X.dir q = false → X.dir q' = false →
          (κ q < κ q' ↔ X.markRank r' q < X.markRank r' q') := fun q q' hq hq' => by
        rw [hord, hmr q ((hd q).symm.trans hq), hmr q' ((hd q').symm.trans hq')]
      have hpair : X.HasPairing T.dir fun p => T.exitPoint (T.mark p, 0) :=
        hl.hasPairing hr' hd hord
      refine (((IsLayering.isMultiple_normalCode hδ hn X r' (by omega) hr' κ fX hord' hfX
        fun Y hY hYp fY hfY => isMultiple_of_agreeAt fun V _ => ?_).mono
        (Set.subset_univ _))).trans (isMultiple_of_agreeAt fun V hV => ?_)
      · exact hn T.dir _ κ Y X fY fX (by omega) (by omega)
          ⟨fun p => (hYp.dir_eq p).trans (hd p),
            fun p => (hYp.exit_eq p).trans (hpair.exit_eq p)⟩ hpair hκ hfY hfX V
      · rcases hV with rfl | rfl
        · exact hU X hX hpair fX hfX
        · exact (IsStacked.value_mul_pow hδ
            (isStacked_normalCode_fallTarget hκ hf hfX hpair fun p =>
              (hpair.dir_eq p).trans (matches_fallTarget κ f p))
            (isStacked_normalCode_fallTarget hκ hf hf hT fun p => matches_fallTarget κ f p)
            fun p => hpair.exit_eq p)
  refine hm.agreeAt hδ0 (W := T.fallTarget κ f) (Or.inr rfl) ?_ hW (Or.inl rfl)
  rw [IsStacked.value_eq_pow
    (isStacked_normalCode_fallTarget hκ hf hf hT fun p => matches_fallTarget κ f p) hδ]
  exact pow_ne_zero _ hδ0

end MarkedCode

end Mutation

end LinkPoly
