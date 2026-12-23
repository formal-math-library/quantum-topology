/-
A classical theory as a local L∞ algebra with an invariant pairing.
-/
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Invariance
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Relations

/-!
# Classical theories as local L∞ algebras

A classical theory given by an action is one given by brackets: on the same fields with the same
pairing, the differential and the Hamiltonian field of the interaction are the brackets of a local
L∞ algebra.  The L∞ relations say that the differential of the observables squares to zero, which is
the master equation.  The Chevalley–Eilenberg differential of these brackets is the differential
`Q + {I, -}` of the observables.

## Main definitions

* `FurtherNotions.ClassicalObservables.toLInfinityTheory`: the local L∞ algebra.

## Main statements

* `FurtherNotions.ClassicalObservables.ceDifferential_toLInfinityTheory`: the differentials agree.
* `FurtherNotions.ClassicalObservables.exists_lInfinityTheory`: the same as an existence statement.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter BVTheory

noncomputable section

universe u

namespace FurtherNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] (T : ClassicalTheory n M)

/-- **The L∞ relations of a classical theory.** -/
theorem coderivationSquare_bracket {m : ℕ} {s : Kernel T.bundle m} (hs : IsSmoothKernel s) :
    coderivationSquare (bracket T) m s = 0 :=
  coderivationSquare_eq_zero_of_forall (isInsertion_bracket T) (fun d O hO => by
    rw [← observableDifferential_eq_coderivation hO, ← observableDifferential_eq_coderivation
      (ClassicalTheory.observableDifferential_mem isOpen_univ hO)]
    exact ClassicalTheory.observableDifferential_observableDifferential isOpen_univ hO) hs

/-- **A classical theory as a local L∞ algebra with invariant pairing.** -/
abbrev toLInfinityTheory [SigmaCompactSpace M] : LInfinityTheory n M where
  toPairedBundle := T.toPairedBundle
  bracket := bracket T
  bracket_zero := bracket_of_lt T (by norm_num)
  isPolyDifferentialOperator := isPolyDifferentialOperator_bracket T
  bracket_projectKernel k s hs := funext fun x => funext fun a => by
    have hB := isInsertion_bracket T k
    have h := (hB.isDistribution x a).apply_projectKernel s (hB.isAdmissible x a hs)
    rwa [evalFunctional, onSmooth_apply _ hs, onSmooth_apply _ hs.projectKernel] at h
  projectField_bracket k := (isInsertion_bracket T k).projectField_apply
  bracket_eq_zero k s hs x a h := by
    have hB := isInsertion_bracket T k
    have h0 := (hB.isOfDegree x a).apply_eq_zero (hB.isDistribution x a)
      (hB.isCompact_distSupport x a) hs fun y α hα => h y α (by omega)
    rwa [evalFunctional, onSmooth_apply _ hs] at h0
  bracket_reindex k := (isInsertion_bracket T k).apply_reindex
  coderivationSquare_eq_zero _ _ := coderivationSquare_bracket T
  isEllipticComplex := by
    rw [bracket_of_lt T (by norm_num)]
    exact T.isEllipticComplex
  isSymmetric_pairing := isSymmetric_pairingFunctional_bracket T

variable {T} {U : Set M} {p : ℤ} {O : Jet T.bundle}

/-- **The two differentials of the observables agree.** -/
theorem ceDifferential_toLInfinityTheory [SigmaCompactSpace M] (hO : IsClassicalObservable U p O) :
    (toLInfinityTheory T).ceDifferential O = T.observableDifferential O := by
  rw [LInfinityTheory.ceDifferential_eq_coderivation, observableDifferential_eq_coderivation hO]

variable (T) in
/-- **Every classical theory comes from a local L∞ algebra** on the same fields with the same
pairing, whose Chevalley–Eilenberg differential is the differential of the observables. -/
theorem exists_lInfinityTheory [SigmaCompactSpace M] :
    ∃ (L : LInfinityTheory n M) (h : L.toPairedBundle = T.toPairedBundle),
      ∀ (U : Set M) (p : ℤ) (O : Jet T.bundle), IsClassicalObservable U p O →
        T.IsObservableDifferential O (h ▸ L.ceDifferential (h ▸ O)) :=
  ⟨toLInfinityTheory T, rfl, fun _ _ O hO => by
    have h := T.isObservableDifferential_observableDifferential O
    rwa [← ceDifferential_toLInfinityTheory hO] at h⟩

end FurtherNotions.ClassicalObservables
