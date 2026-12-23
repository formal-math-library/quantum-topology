/-
Layered insides whose type a turn keeps have the functional of their turn.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Induction
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TurnInvariance
import Canon.Lemmas.LinkPoly.Mutation.Parallel.AtOne
import Canon.Lemmas.LinkPoly.Mutation.Parallel.TurnCheck

/-!
# Invariance of layered insides under turns

A layered inside is a multiple of the normal form with its pairing and order, so two layered
insides of one type are proportional.  A turn squares to the identity, so a layered inside whose
type the turn keeps is sent to itself or to its negative; where `a = 1` and `z = 0` both values
are powers of `δ`, so it is sent to itself.

## Main statements

* `LinkPoly.Mutation.MarkedCode.value_turnBy_eq_of_sameType`: invariance under a turn.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking)

namespace MarkedCode

variable {R : Type*} [CommRing R] [IsDomain R] {a : Rˣ} {z δ : R}

/-- Layered insides of one type are proportional, with a scalar on each side. -/
theorem IsLayering.exists_mul_value_eq {N : ℕ} [NeZero N] (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hδ0 : δ ≠ 0) {T T' : MarkedCode N} {r : T.code.Dart → ℕ} {r' : T'.code.Dart → ℕ}
    (hr : T.IsLayering r) (hr' : T'.IsLayering r') (hd : ∀ p, T'.dir p = T.dir p)
    (hst : SameType (T.markRank r) (T'.markRank r')) :
    ∃ (m m' : ℕ) (c c' : R) (X : MarkedCode N), ∀ U,
      δ ^ m * value a z δ T U = c * value a z δ X U ∧
        δ ^ m' * value a z δ T' U = c' * value a z δ X U := by
  let n := max T.code.numCrossings T'.code.numCrossings + 1
  have hn := smallAgree (N := N) (R := R) (a := a) (z := z) hδ hδ0 n
  let κ : ZMod N → ℕ := T.markRank r
  let κ' : ZMod N → ℕ := T'.markRank r'
  have hinj : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q' :=
    fun q q' hq hq' e => hr.injOn_leaving hq hq' e
  have hinj' : ∀ q q', T'.dir q = false → T'.dir q' = false → κ' q = κ' q' → q = q' :=
    fun q q' hq hq' e => hr'.injOn_leaving hq hq' e
  have hexit : ∀ p, T'.exitPoint (T'.mark p, 0) = T.exitPoint (T.mark p, 0) := fun p => by
    cases hp : T.dir p
    · exact (toExit_mark ((hd p).trans hp)).2.trans (toExit_mark hp).2.symm
    · have hq := (exitPoint_spec (region_mark_zero (T := T) p) (onArc_mark p)).1
      exact (hr'.markRank_eq_iff ((hd p).trans hp) ((hd _).trans hq)).1
        ((hst.pair _ _).1 ((hr.markRank_eq_iff hp hq).2 rfl))
  obtain ⟨f, hf⟩ := KauffmanDescent.exists_isStacking T.code
  obtain ⟨f', hf'⟩ := KauffmanDescent.exists_isStacking T'.code
  have hp : T.HasPairing T.dir fun p => T.exitPoint (T.mark p, 0) := ⟨fun _ => rfl, fun _ => rfl⟩
  have hp' : T'.HasPairing T.dir fun p => T.exitPoint (T.mark p, 0) := ⟨hd, hexit⟩
  have h1 : IsMultiple a z δ Set.univ T (T.normalCode κ (fun _ => false) f) := by
    refine IsLayering.isMultiple_normalCode hδ hn T r (by omega) hr κ f (fun _ _ _ _ => Iff.rfl) hf
      fun X hX hXp fX hfX => isMultiple_of_agreeAt fun V _ => ?_
    exact hn T.dir _ κ X T fX f (by omega) (by omega) hXp hp hinj hfX hf V
  have h2 : IsMultiple a z δ Set.univ T' (T'.normalCode κ' (fun _ => false) f') := by
    refine IsLayering.isMultiple_normalCode hδ hn T' r' (by omega) hr' κ' f'
      (fun _ _ _ _ => Iff.rfl) hf' fun X hX hXp fX hfX => isMultiple_of_agreeAt fun V _ => ?_
    exact hn T'.dir _ κ' X T' fX f' (by omega) (by omega) hXp
      ⟨fun _ => rfl, fun _ => rfl⟩ hinj' hfX hf' V
  have hκ' : ∀ q q', T'.dir q = false → T'.dir q' = false → κ q = κ q' → q = q' :=
    fun q q' hq hq' => hinj q q' ((hd q).symm.trans hq) ((hd q').symm.trans hq')
  have h3 : IsMultiple a z δ Set.univ T' (T'.normalCode κ (fun _ => false) f') := by
    obtain ⟨m, c, h⟩ := h2
    refine ⟨m, c, fun U hU => (h U hU).trans (congrArg (c * ·) ?_)⟩
    refine value_normalCode_eq_of_interlaced hδ hδ0 hinj' hκ' (fun p p' hp hp' hi => ?_) hf' U
    rw [hexit, hexit] at hi ⊢
    have hq := fun p => (exitPoint_spec (region_mark_zero (T := T) p) (onArc_mark p)).1
    have e : ∀ x, T'.dir x = true → T.markRank r x = κ (T.exitPoint (T.mark x, 0)) ∧
        T'.markRank r' x = κ' (T.exitPoint (T.mark x, 0)) := fun x hx =>
      ⟨(hr.markRank_eq_iff ((hd x).symm.trans hx) (hq x)).2 rfl,
        (hr'.markRank_eq_iff hx ((hd _).trans (hq x))).2 (hexit x)⟩
    have := hst.order p _ p' _ (e p hp).1 (e p' hp').1 hi
    rw [(e p hp).1, (e p hp).2, (e p' hp').1, (e p' hp').2] at this
    exact this.symm
  have h4 := h3.trans (isMultiple_of_agreeAt (T' := T.normalCode κ (fun _ => false) f) fun V _ =>
    hn T.dir _ κ T' T f' f (by omega) (by omega) hp' hp hinj hf' hf V)
  obtain ⟨m, c, hc⟩ := h1
  obtain ⟨m', c', hc'⟩ := h4
  exact ⟨m, m', c, c', _, fun U => ⟨hc U (Set.mem_univ U), hc' U (Set.mem_univ U)⟩⟩

variable {S : Type*} [CommRing S] [IsDomain S] {Z : MarkedCode 8} {t : Fin 3} {v : Bool}

/-- **A layered inside whose type a turn keeps has the functional of its turn.**  The ring map
`ε` fixes the sign. -/
theorem value_turnBy_eq_of_sameType (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hδ0 : δ ≠ 0)
    (ε : R →+* S) (ha : ε a = 1) (hz : ε z = 0) (hεδ : ε δ ≠ 0) (h2 : (2 : S) ≠ 0)
    {r : Z.code.Dart → ℕ} (hr : Z.IsLayering r) (hle : ∀ p, Z.markRank r p ≤ 3)
    (hdir : ∀ p, (Z.turnBy t v).dir p = Z.dir p)
    (hst : SameType (Z.markRank r) fun p => turnRank t (Z.markRank r (turnPoint t p)))
    (U : MarkedCode 8) : value a z δ (Z.turnBy t v) U = value a z δ Z U := by
  obtain ⟨r', hr', e'⟩ := exists_isLayering_turnBy Z t v hr hle
  have hst' : SameType (Z.markRank r) ((Z.turnBy t v).markRank r') := by
    rw [show (Z.turnBy t v).markRank r' = _ from funext e']
    exact hst
  obtain ⟨m, m', c, c', X, hX⟩ := hr.exists_mul_value_eq hδ hδ0 hr' hdir hst'
  let A : R := c * δ ^ m'
  let B : R := c' * δ ^ m
  have hAB : ∀ V, A * value a z δ (Z.turnBy t v) V = B * value a z δ Z V := fun V => by
    obtain ⟨h1, h1'⟩ := hX V
    linear_combination c * h1' - c' * h1
  -- turning twice
  have hswap : ∀ V, value a z δ (Z.turnBy t v) (V.turnBy t v) = value a z δ Z V ∧
      value a z δ Z (V.turnBy t v) = value a z δ (Z.turnBy t v) V := fun V =>
    ⟨value_turnBy hδ Z V t v, value_turnBy_right hδ Z V t v⟩
  have hBA : ∀ V, A * value a z δ Z V = B * value a z δ (Z.turnBy t v) V := fun V => by
    have := hAB (V.turnBy t v)
    rwa [(hswap V).1, (hswap V).2] at this
  -- the values at `a = 1`, `z = 0`
  have hexit : ∀ p, (Z.turnBy t v).exitPoint ((Z.turnBy t v).mark p, 0) =
      Z.exitPoint (Z.mark p, 0) := fun p => by
    cases hp : Z.dir p
    · exact (toExit_mark ((hdir p).trans hp)).2.trans (toExit_mark hp).2.symm
    · have hq := (exitPoint_spec (region_mark_zero (T := Z) p) (onArc_mark p)).1
      exact (hr'.markRank_eq_iff ((hdir p).trans hp) ((hdir _).trans hq)).1
        ((hst'.pair _ _).1 ((hr.markRank_eq_iff hp hq).2 rfl))
  have hε : ∀ V, Z.Matches V →
      ε (value a z δ (Z.turnBy t v) V) = ε (value a z δ Z V) ∧ ε (value a z δ Z V) ≠ 0 :=
    fun V hV => by
    have hV' : (Z.turnBy t v).Matches V := fun p => (hdir p).trans (hV p)
    have hk := numComponents_glue_add (T := Z.turnBy t v) (T' := Z) hV' hV hexit
    rw [freeCount_turnBy] at hk
    have e1 : ε (value a z δ Z V) = ε δ ^ ((Z.glue V hV).code.numComponentsB - 1) := by
      rw [value_eq hV]
      exact map_homflyValue hδ ε ha hz _ (Z.glue V hV).code.isPlanar
    refine ⟨?_, e1 ▸ pow_ne_zero _ hεδ⟩
    rw [e1, value_eq hV', show (Z.glue V hV).code.numComponentsB =
      ((Z.turnBy t v).glue V hV').code.numComponentsB by omega]
    exact map_homflyValue hδ ε ha hz _ ((Z.turnBy t v).glue V hV').code.isPlanar
  obtain ⟨f, hf⟩ := KauffmanDescent.exists_isStacking Z.code
  let W := Z.fallTarget (Z.markRank r) f
  obtain ⟨hεW, hne⟩ := hε W (matches_fallTarget _ f)
  have hW : value a z δ Z W ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  have hA : A ≠ 0 := fun h0 => by
    obtain ⟨h1, -⟩ := hX W
    rcases mul_eq_zero.1 h0 with hc | hd
    · rw [hc, zero_mul] at h1
      exact mul_ne_zero (pow_ne_zero _ hδ0) hW h1
    · exact pow_ne_zero _ hδ0 hd
  have hsq : (A - B) * (A + B) = 0 := by
    refine (mul_eq_zero.1 (?_ : (A - B) * (A + B) * value a z δ Z W = 0)).resolve_right hW
    linear_combination A * hBA W + B * hAB W
  rcases mul_eq_zero.1 hsq with h | h
  · refine mul_left_cancel₀ hA ?_
    rw [hAB, sub_eq_zero.1 h]
  · exfalso
    have e : A * (value a z δ (Z.turnBy t v) W + value a z δ Z W) = 0 := by
      linear_combination hAB W + value a z δ Z W * h
    have := congrArg ε ((mul_eq_zero.1 e).resolve_left hA)
    rw [map_add, hεW, map_zero, ← two_mul] at this
    exact mul_ne_zero h2 hne this

end MarkedCode

end Mutation

end LinkPoly
