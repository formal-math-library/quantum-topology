/-
The co-Jacobi identity for the cobracket of the gap formulas.
-/
import Canon.Lemmas.GoldmanTuraev.Bialgebra.SelfIntersection

/-!
# The co-Jacobi identity

On based elements the identity says that `(δ ⊗ 1) μ` is the antisymmetrisation of `(1 ⊗ μ) μ` in
the two loops, with the sign changed.  Its defect is a derivation, by the crossing of `μ` and the
double bracket, and vanishes on the generators.

## Main results

* `GoldmanTuraev.Gap.selfIntersection_coJacobi`: the based identity.
* `GoldmanTuraev.Gap.classCobracket_coJacobi`: the co-Jacobi identity.
-/

open FreeGroup (of)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ} {K : Type*} [Field K]


/-- Formal sums of two classes and an element. -/
abbrev TwiceMarked (K : Type*) [Field K] (n : ℕ) : Type _ :=
  ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n) →₀ K

variable (K) in
/-- Antisymmetrisation in the two classes. -/
def skewMarks : TwiceMarked K n →ₗ[K] TwiceMarked K n :=
  LinearMap.id - push K fun q => (q.2.1, q.1, q.2.2)

variable (K) in
/-- The based co-Jacobi expression. -/
def coJacobiator (g : FreeGroup (Fin n)) : TwiceMarked K n :=
  spread K (fun m => push K (fun p => (p.1, p.2, m.2)) (classCobracket K m.1))
      (selfIntersection K g) +
    skewMarks K (spread K (fun m => push K (fun q => (m.1, q.1, q.2)) (selfIntersection K m.2))
      (selfIntersection K g))

variable (K) in
/-- The cobracket applied twice, to the first loop the second time. -/
def cobracketTwice (c : ConjClasses (FreeGroup (Fin n))) :
    ConjClasses (FreeGroup (Fin n)) × ConjClasses (FreeGroup (Fin n)) ×
      ConjClasses (FreeGroup (Fin n)) →₀ K :=
  spread K (fun p => push K (fun q => (q.1, q.2, p.2)) (classCobracket K p.1)) (classCobracket K c)

variable [CharZero K]

/-- The based expression is a derivation. -/
theorem coJacobiator_mul (a b : FreeGroup (Fin n)) :
    coJacobiator K (a * b) =
      push K (fun q => (q.1, q.2.1, q.2.2 * b)) (coJacobiator K a) +
        push K (fun q => (q.1, q.2.1, a * q.2.2)) (coJacobiator K b) := by
  have e := congrArg (fun u => skewMarks K (push K (fun q => (q.1, ConjClasses.mk q.2.2, q.2.1)) u))
    (selfIntersection_cross (K := K) a b)
  have c₁ := spread_push_comm (K := K) (fun (m : ConjClasses (FreeGroup (Fin n)) ×
      FreeGroup (Fin n)) (q : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n)) =>
      (q.1, m.1, q.2 * m.2)) (selfIntersection K b) (selfIntersection K a)
  have c₂ := spread_push_comm (K := K) (fun (m : ConjClasses (FreeGroup (Fin n)) ×
      FreeGroup (Fin n)) (q : ConjClasses (FreeGroup (Fin n)) × FreeGroup (Fin n)) =>
      (m.1, q.1, q.2 * m.2)) (selfIntersection K b) (selfIntersection K a)
  simp only [crossTerm, crossValue, skewMarks, LinearMap.sub_apply, LinearMap.id_apply, map_add,
    map_sub, map_neg, map_smul, smul_add, smul_sub, spread_add, push_spread, push_push,
    push_single, Function.comp_def, conjClasses_mk_mul_comm b a] at e
  simp only [coJacobiator, skewMarks, LinearMap.sub_apply, LinearMap.id_apply,
    selfIntersection_mul, selfIntersection_one, joinTerm, classCobracket_eq_selfIntersection,
    splitLoop_eq, loopL_eq, loopR_eq, map_add, map_sub, map_neg, map_smul, map_zero, smul_add,
    smul_sub, smul_neg, smul_zero, spread_push, push_spread, spread_single, spread_add, spread_sub,
    spread_neg, spread_smul, spread_single_eq_push, push_push, push_single, one_smul,
    Function.comp_def]
  linear_combination (norm := module) e - c₁ + c₂

/-- **The based co-Jacobi identity.** -/
theorem selfIntersection_coJacobi (g : FreeGroup (Fin n)) : coJacobiator K g = 0 := by
  let L : FreeGroup (Fin n) → TwiceMarked K n →+ TwiceMarked K n :=
    fun a => (push K fun q => (q.1, q.2.1, a * q.2.2)).toAddMonoidHom
  let R : FreeGroup (Fin n) → TwiceMarked K n →+ TwiceMarked K n :=
    fun a => (push K fun q => (q.1, q.2.1, q.2.2 * a)).toAddMonoidHom
  have hR : ∀ m, R 1 m = m := fun m => push_id K _ (fun z => by simp) m
  have hL : ∀ a, Function.Injective (L a) := fun a =>
    Finsupp.mapDomain_injective (M := K) fun p q hpq => by simpa [Prod.ext_iff] using hpq
  exact eq_zero_of_mul_rule (α := TwiceMarked K n) (coJacobiator K) L R coJacobiator_mul hR hL
    (fun i => by simp [coJacobiator, selfIntersection_of]) g

/-- **The co-Jacobi identity.** -/
theorem classCobracket_coJacobi (c : ConjClasses (FreeGroup (Fin n))) :
    cobracketTwice K c + push K cycleEntries (cobracketTwice K c) +
      push K cycleEntries (push K cycleEntries (cobracketTwice K c)) = 0 := by
  obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
  have e := congrArg (push K fun q => (q.1, q.2.1, ConjClasses.mk q.2.2))
    (selfIntersection_coJacobi (K := K) g)
  have e₁ := congrArg (push K (cycleEntries (G := ConjClasses (FreeGroup (Fin n))))) e
  have e₂ := congrArg (push K (cycleEntries (G := ConjClasses (FreeGroup (Fin n))))) e₁
  simp only [coJacobiator, skewMarks, LinearMap.sub_apply, LinearMap.id_apply, map_add, map_sub,
    map_zero, push_spread, push_push, Function.comp_def, cycleEntries] at e e₁ e₂
  simp only [cobracketTwice, classCobracket_eq_selfIntersection, selfIntersection_one, map_add,
    map_sub, map_neg, map_zero, spread_push, push_spread, spread_single, spread_add, spread_sub,
    spread_neg, spread_single_eq_push, push_push, push_single, one_smul, Function.comp_def,
    cycleEntries]
  linear_combination (norm := module) -e - e₁ - e₂

end GoldmanTuraev.Gap

end
