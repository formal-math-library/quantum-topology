/-
The two forms of a classical theory, by brackets and by an action, are equivalent.
-/
import Canon.Lemmas.FurtherNotions.ClassicalObservables.LInfinity
import Canon.Lemmas.FurtherNotions.ClassicalObservables.MasterEquation

/-!
# Classical theories by brackets and by an action

A local L∞ algebra with an elliptic linear bracket, an invariant pairing and brackets of finite
order is a classical theory given by an action: the linear bracket is its differential and the
other brackets, paired with one more field, are its interaction. The Chevalley–Eilenberg
differential is the differential `Q + {I, -}` of the observables. This construction and the one in
the other direction are inverse to each other on the arrays that count.

## Main definitions

* `FurtherNotions.ClassicalObservables.toClassicalTheory`: the classical theory of the brackets.

## Main statements

* `FurtherNotions.ClassicalObservables.observableDifferential_toClassicalTheory`: the differentials of
  the observables agree.
* `FurtherNotions.ClassicalObservables.exists_classicalTheory`: the same as an existence statement.
* `FurtherNotions.ClassicalObservables.bracket_toClassicalTheory`: the brackets come back.
* `FurtherNotions.ClassicalObservables.interaction_toLInfinityTheory`: the interaction comes back.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set BVTheory

noncomputable section

universe u

namespace FurtherNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] {k : ℕ}

section Brackets

variable (T : LInfinityTheory n M) [T.HasFiniteOrder]

/-- **The classical theory of a local L∞ algebra** with invariant pairing and brackets of finite
order. -/
@[reducible]
def toClassicalTheory : ClassicalTheory n M where
  __ := freeTheory T
  interaction := interaction T
  interaction_eq_zero _ := interaction_eq_zero T
  isDistribution_interaction := isDistribution_interaction T
  isSymmetric_interaction := isSymmetric_interaction T
  isOfDegree_interaction := isOfDegree_interaction T
  isLocalFunctional_interaction := isLocalFunctional_interaction T
  master_equation m _ := master_equation T m

variable {T}

/-- **The two differentials of the observables agree.** -/
theorem observableDifferential_toClassicalTheory {U : Set M} {p : ℤ} {O : Jet T.bundle}
    (hO : IsClassicalObservable U p O) :
    (toClassicalTheory T).observableDifferential O = T.ceDifferential O := by
  funext m
  choose C _ hC hOC using hO.hasCompactSupportIn
  obtain ⟨ψ, hψ, hψc, h1⟩ := exists_cutoff (n := n)
    ((Finset.range (m + 2)).isCompact_biUnion fun j _ => hC j)
  have hs : ∀ j ≤ m + 1, distSupport (O j) ⊆ univ.pi fun _ => ⋃ i ∈ Finset.range (m + 2), C i :=
    fun j hj => (hOC j).trans (pi_mono fun _ _ =>
      subset_biUnion_of_mem (u := C) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))))
  rw [ClassicalTheory.observableDifferential_eq_poissonBracket (T := toClassicalTheory T) hψ hψc hO
    h1 hs, LInfinityTheory.ceDifferential_eq_poissonBracket hψ hψc h1 hO hs]
  show T.poissonBracket ((freeTheory T).linearTheory.cutoffPairing ψ + cutJet ψ (interaction T)) O m
    = T.poissonBracket (T.cutoffPairing ψ) O m
  rw [cutJet_interaction T hψ hψc, add_sub_cancel]

variable (T) in
/-- **Every local L∞ algebra with invariant pairing and brackets of finite order comes from a
classical theory** on the same fields with the same pairing, whose observables have the
Chevalley–Eilenberg differential. -/
theorem exists_classicalTheory :
    ∃ (C : ClassicalTheory n M) (h : C.toPairedBundle = T.toPairedBundle),
      ∀ (U : Set M) (p : ℤ) (O : Jet C.bundle), IsClassicalObservable U p O →
        C.IsObservableDifferential O (h ▸ T.ceDifferential (h ▸ O)) :=
  ⟨toClassicalTheory T, rfl, fun _ _ O hO => by
    have h := (toClassicalTheory T).isObservableDifferential_observableDifferential O
    rwa [observableDifferential_toClassicalTheory hO] at h⟩

/-- **The brackets of the classical theory of a local L∞ algebra** are the given ones. -/
theorem bracket_toClassicalTheory {u : Kernel T.bundle k} (hu : IsSmoothKernel u) :
    bracket (toClassicalTheory T) k u = T.bracket k u := by
  funext x
  obtain ⟨ψ, hψ, hψc, h1⟩ := exists_cutoff (n := n) (isCompact_singleton (x := x))
  have h := (interactionField_apply (T := toClassicalTheory T) hψ hψc (h1 x rfl) u).trans
    (hamiltonianField_cutInteraction (T := T) hψ hψc (h1 x rfl) hu)
  exact (congrArg (HAdd.hAdd _) h).trans (add_sub_cancel _ _)

end Brackets

/-- **The interaction of the local L∞ algebra of a classical theory** is the given one. -/
theorem interaction_toLInfinityTheory [SigmaCompactSpace M] (T : ClassicalTheory n M)
    {s : Kernel T.bundle k} (hs : IsTestKernel s) :
    interaction (toLInfinityTheory T) k s = T.interaction k s := by
  rcases lt_or_ge k 3 with hk | hk
  · rw [interaction_eq_zero _ hk, T.interaction_eq_zero k hk]
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hcast : ∀ {j : ℕ} (h : k + 1 = j),
      T.interaction j (castKernel h s) = T.interaction (k + 1) s := by
    rintro _ rfl
    rfl
  rw [interaction_apply _ (by omega) hs, actionTerm,
    show (toLInfinityTheory T).bracket k = interactionField T k from bracket_of_le T (by omega),
    pairingFunctional_interactionField T hs, neg_neg,
    T.isSymmetric_interaction _ _ _ (isTestKernel_castKernel (Nat.add_comm k 1) hs), hcast]

end FurtherNotions.ClassicalObservables
