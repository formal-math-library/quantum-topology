/-
The compatibility of the bracket and the cobracket of the gap formulas.
-/
import Canon.Lemmas.GoldmanTuraev.Bialgebra.SelfIntersection

/-!
# The cocycle identity

The cobracket of classes is a cocycle for the bracket.  The proof is on based elements: the action
of a class commutes with `μ` up to the action of the loops split off by the class itself.

## Main results

* `GoldmanTuraev.Gap.selfIntersection_classAction`: `μ` and the action of a class.
* `GoldmanTuraev.Gap.classCobracket_classBracket`: `δ[c, d] = c · δd - d · δc`.
-/

open FreeGroup (of)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} {K : Type*} [Field K]


/-- The bracket of classes is skew. -/
theorem classBracket_swap (c d : ConjClasses (FreeGroup (Fin n))) :
    classBracket K d c = -classBracket K c d := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
  obtain ⟨b, rfl⟩ := ConjClasses.mk_surjective d
  exact push_doubleBracket_swap a b

/-- The cobracket of classes has skew values. -/
theorem classCobracket_swap (c : ConjClasses (FreeGroup (Fin n))) :
    push K (fun p => (p.2, p.1)) (classCobracket K c) = -classCobracket K c := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
  simp only [classCobracket_mk, skewClasses, LinearMap.sub_apply, map_sub, push_push,
    Function.comp_def, neg_sub]

variable (K) in
/-- The action of a class on a class beside an element. -/
def markedAction (c : ConjClasses (FreeGroup (Fin n))) :
    (ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K) →ₗ[K]
      (ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K) :=
  spread K fun m => push K (fun q => (q, m.2)) (classBracket K c m.1) +
    push K (fun q => (m.1, q)) (classAction K c m.2)

variable (K) in
/-- The action of a class on pairs of classes. -/
def pairAction (c : ConjClasses (FreeGroup (Fin n))) :
    (ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K) →ₗ[K]
      (ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K) :=
  spread K fun p => push K (fun q => (q, p.2)) (classBracket K c p.1) +
    push K (fun q => (p.1, q)) (classBracket K c p.2)

variable [CharZero K]

/-- The join term is equivariant. -/
theorem markedAction_joinTerm (c : ConjClasses (FreeGroup (Fin n))) (g h : FreeGroup (Fin n)) :
    markedAction K c (joinTerm K g h) = spread K (fun q => joinTerm K q h) (classAction K c g) +
      spread K (fun q => joinTerm K g q) (classAction K c h) := by
  have e := congrArg (push K splitLoop) (classAction_doubleBracket (K := K) c g h)
  simp only [splitLoop_eq, map_add, push_spread, spread_add, push_push, Function.comp_def] at e
  simp only [markedAction, joinTerm, splitLoop_eq, classBracket_eq_classAction,
    classAction_mul, classAction_one_right, map_add, map_sub, map_neg, map_smul, map_zero,
    smul_add, smul_sub, spread_push, spread_single, spread_add, spread_sub, spread_neg,
    spread_smul, spread_single_eq_push, push_push, one_smul, Function.comp_def,
    zero_add, add_zero]
  linear_combination (norm := module) -e

variable (K) in
/-- The commutator of `μ` and the action of a class, less its value. -/
def cocycleDefect (c : ConjClasses (FreeGroup (Fin n))) (g : FreeGroup (Fin n)) :
    ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K :=
  spread K (selfIntersection K) (classAction K c g) - markedAction K c (selfIntersection K g) +
    spread K (fun p => push K (fun q => (p.1, q)) (classAction K p.2 g)) (classCobracket K c)

/-- It is a derivation. -/
theorem cocycleDefect_mul (c : ConjClasses (FreeGroup (Fin n))) (g h : FreeGroup (Fin n)) :
    cocycleDefect K c (g * h) =
      push K (loopR h) (cocycleDefect K c g) + push K (loopL g) (cocycleDefect K c h) := by
  have e := markedAction_joinTerm (K := K) c g h
  simp only [markedAction, spread_add] at e
  have c₁ := spread_push_comm (K := K) (fun (q : FreeGroup (Fin n))
      (m : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n)) => (m.1, m.2 * q))
    (classAction K c h) (selfIntersection K g)
  have c₂ := spread_push_comm (K := K) (fun (q : FreeGroup (Fin n))
      (m : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n)) => (m.1, q * m.2))
    (classAction K c g) (selfIntersection K h)
  simp only [cocycleDefect, markedAction, selfIntersection_mul, classAction_mul, loopL_eq,
    loopR_eq, map_add, map_sub, spread_push, push_spread, spread_add, push_push,
    Function.comp_def]
  linear_combination (norm := module) -e + c₁ + c₂

/-- Its value at a generator. -/
theorem cocycleDefect_of (c : ConjClasses (FreeGroup (Fin n))) (i : Fin n) :
    cocycleDefect K c (of i) = 0 := by
  obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective c
  have hU := congrArg (push K fun q => (q.1, q.2.2 * q.2.1))
    (selfIntersection_cross (K := K) a (of i))
  have hZ := congrArg (push K fun q => (ConjClasses.mk q.2, q.1))
    (selfIntersection_action (K := K) i a)
  have h0 := congrArg (push K fun q => (q, (1 : FreeGroup (Fin n))))
    ((classBracket_eq_classAction (K := K) (ConjClasses.mk a) (of i)).symm.trans
      (classBracket_of_right _ i))
  have hP : spread K (fun z => push K (fun w => (ConjClasses.mk w.1, w.2))
      (doubleBracket K z.2 z.1))
      (doubleBracket K (of i) a) =
        spread K (fun z => push K (fun w => (ConjClasses.mk w.2, w.1)) (doubleBracket K z.2 z.1))
          (doubleBracket K a (of i)) := by
    rw [spread_eq_of_swap _ a (of i), ← spread_neg]
    exact spread_congr (fun z => by rw [push_eq_of_swap _ z.2 z.1, neg_neg]) _
  simp only [crossTerm, crossValue, selfIntersection_of, classAction_mk, map_add, map_sub, map_neg,
    map_smul, map_zero, smul_add, smul_sub, spread_add, push_spread, push_push, push_single,
    Function.comp_def, mul_one, one_mul, sub_zero, conjClasses_mk_mul_comm (of i) a,
    hP] at hU hZ h0
  simp only [cocycleDefect, markedAction, classCobracket_eq_selfIntersection, classAction_mk,
    selfIntersection_of, selfIntersection_mul, joinTerm, splitLoop_eq, loopL_eq, loopR_eq, map_add,
    map_sub, map_neg, map_zero, smul_add, smul_sub, spread_push, spread_single,
    spread_add, spread_sub, spread_neg, spread_smul, spread_single_eq_push, push_push,
    doubleBracket_one_left, one_smul, Function.comp_def, sub_zero]
  linear_combination (norm := module) hU + hZ + (1 / 2 : K) • h0

/-- **`μ` and the action of a class.** -/
theorem selfIntersection_classAction (c : ConjClasses (FreeGroup (Fin n)))
    (g : FreeGroup (Fin n)) :
    spread K (selfIntersection K) (classAction K c g) =
      markedAction K c (selfIntersection K g) -
        spread K (fun p => push K (fun q => (p.1, q)) (classAction K p.2 g))
          (classCobracket K c) := by
  have h : cocycleDefect K c g = 0 := by
    have hR : ∀ m : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K,
        push K (loopR 1) m = m := fun m => push_id K _ (fun z => by simp [loopR]) m
    have hL : ∀ a : FreeGroup (Fin n), Function.Injective (push K (loopL a)) := fun a =>
      Finsupp.mapDomain_injective (M := K) fun p q hpq => by
        simpa [loopL, Prod.ext_iff] using hpq
    exact eq_zero_of_mul_rule (α := ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K)
      (cocycleDefect K c) (fun a => (push K (loopL a)).toAddMonoidHom)
      (fun a => (push K (loopR a)).toAddMonoidHom) (cocycleDefect_mul c) hR hL
      (cocycleDefect_of c) g
  rw [cocycleDefect] at h
  linear_combination (norm := module) h

/-- **The cocycle identity.** -/
theorem classCobracket_classBracket (c d : ConjClasses (FreeGroup (Fin n))) :
    spread K (classCobracket K) (classBracket K c d) =
      pairAction K c (classCobracket K d) - pairAction K d (classCobracket K c) := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective d
  have h := selfIntersection_classAction (K := K) c g
  have h₁ := congrArg (push K fun m => (m.1, ConjClasses.mk m.2)) h
  have h₂ := congrArg (push K fun m => (ConjClasses.mk m.2, m.1)) h
  have hd : ∀ p, classBracket K (ConjClasses.mk g) p = -classBracket K p (ConjClasses.mk g) :=
    fun p => classBracket_swap p (ConjClasses.mk g)
  have hs : ∀ f : ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →
      (ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) →₀ K),
      spread K f (classCobracket K c) =
        -spread K (fun p => f (p.2, p.1)) (classCobracket K c) := fun f => by
    have e := congrArg (spread K f) (classCobracket_swap (K := K) c)
    rw [spread_push, map_neg] at e
    rw [e, neg_neg]
  have hg : pairAction K (ConjClasses.mk g) (classCobracket K c) = spread K (fun p =>
      push K (fun q => (p.1, q)) (classBracket K (ConjClasses.mk g) p.2) -
        push K (fun q => (q, p.1)) (classBracket K (ConjClasses.mk g) p.2)) (
          classCobracket K c) := by
    rw [pairAction, spread_add, spread_sub,
      hs fun p => push K (fun q => (q, p.2)) (classBracket K (ConjClasses.mk g) p.1)]
    abel
  rw [hg, classCobracket_eq_selfIntersection g]
  simp only [hd]
  simp only [markedAction, map_sub, push_spread, spread_add, map_add, push_push,
    Function.comp_def] at h₁ h₂
  simp only [pairAction, classBracket_eq_classAction, classCobracket_eq_selfIntersection,
    classAction_one_right, map_add, map_sub, map_neg, map_zero, spread_push,
    spread_single, spread_add, spread_sub, spread_neg, spread_single_eq_push, push_push, one_smul,
    Function.comp_def]
  linear_combination (norm := module) -h₁ + h₂

end GoldmanTuraev.Gap

end
