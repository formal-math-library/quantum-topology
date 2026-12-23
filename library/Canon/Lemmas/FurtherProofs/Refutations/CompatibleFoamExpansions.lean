import Canon.KashiwaraVergne.SolutionPair
import Canon.Lemmas.FurtherProofs.Refutations.OrientableFoamExpansions
import Canon.WFoam.Compatible.Map
import Canon.WFoam.ExpansionAut
import Canon.WFoam.HorizontalAssociator

/-!
# The printed claim on compatible expansions of w-foams

Theorem 4.27 of Bar-Natan and Dancso, *Finite type invariants of w-knotted objects II*, says which
expansions of the orientable w-foams are compatible with an expansion of the knotted trivalent
graphs, in terms of the bijection of Theorem 4.23 between the expansions and the solutions of the
Kashiwara–Vergne problem.

**The witness.** There is no such bijection, over any field of characteristic zero. A solution whose
Duflo function is not even is attached to no expansion, since a cap with a wen at its end is a cap
again (`FurtherProofs.exists_isSolution_forall_not_attached`).

For the operations that the proof of Theorem 4.23 uses and solutions normalised in degree one, the
theorem is true: `FurtherProofs.exists_compatible_expansion_normalised`.

## Main results

* `FurtherProofs.not_exists_compatible_expansion`: the theorem as printed, in our formal reading, has a counterexample in Lean.
-/

universe u

namespace FurtherProofs

open WFoamB

/-- **Theorem 4.27 of Bar-Natan–Dancso, as we read and formalise it, fails in Lean**: the bijection of Theorem 4.23 that it
uses does not exist. -/
theorem not_exists_compatible_expansion :
    ¬ ∀ (K : Type u) [Field K] [CharZero K],
      ∃ e : {Z : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
            IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
              ArrowSpace.IsVSmall K true Z} ≃
          {p : KV.tder K 2 × PowerSeries K // KV.IsSolutionPair p.1 p.2},
        (∀ Z, IsExpansionAut K true Z.1 (e Z).1.1) ∧
          ∀ Zu : ∀ α : sKTGSig.1, sKTG.Obj α → (Au K).Obj α, IsHomomorphicExpansionU K Zu →
            ∀ Φ : KV.Ass K (Fin 3), IsHorizontalChordAssociator Φ →
              IsHorizontalSeries K
                (Zu (Sigma.fst (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)
                  (Sigma.snd (α := sKTGSig.1) (β := sKTG.Obj) sKTG.rightAssociator)) Φ →
                IsNooseValue K Zu →
                  (∃ Zw : ∀ α : oSkeletonSig.1, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
                      IsHomomorphicExpansionO K Zw ∧ IsSquareCompatible K Zu Zw) ∧
                    ∀ Z, IsSquareCompatible K Zu Z.1 ↔
                      IsTwistSolution (e Z).1.1 ∧ IsAssociatorSolution Φ (e Z).1.1 := by
  intro h
  have : CharZero (ULift.{u} ℚ) := algebraRat.charZero _
  obtain ⟨e, he, -⟩ := h (ULift.{u} ℚ)
  obtain ⟨p, hL, ha, -, -, hno⟩ := exists_isSolution_forall_not_attached (ULift.{u} ℚ)
  obtain ⟨V, hV, hVL⟩ := he (e.symm ⟨p, hL.1, ha⟩)
  rw [e.apply_symm_apply] at hVL
  exact hno _ (e.symm ⟨p, hL.1, ha⟩).2 V hV hVL

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
