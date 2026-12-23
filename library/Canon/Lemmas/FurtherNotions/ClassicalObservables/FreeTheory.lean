/-
The free part of a classical theory given by brackets.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.TwoPoint
import Canon.Lemmas.FurtherNotions.ClassicalObservables.Interaction

/-!
# The free part of a theory given by brackets

The pairing of a local L∞ algebra is invariant, so the linear bracket is skew for it: alone it is a
free classical theory on the same fields.  The interaction is what the other brackets add to the
action, also when both are cut off.

## Main definitions

* `FurtherNotions.ClassicalObservables.freeTheory`: the free theory.

## Main statements

* `FurtherNotions.ClassicalObservables.pairing_linearBracket`: the linear bracket is skew.
* `FurtherNotions.ClassicalObservables.cutJet_interaction`: the cut-off interaction.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set BVTheory

noncomputable section

universe u

namespace FurtherNotions.ClassicalObservables

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [MeasurableSpace M] (T : LInfinityTheory n M) [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- **The linear bracket is skew for the pairing**: this is the invariance of the pairing. -/
theorem pairing_linearBracket (p : ℤ) {u v : M → Fin T.bundle.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ u) (huc : HasCompactSupport u)
    (hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ v) (hvc : HasCompactSupport v)
    (hp : ∀ x a, T.bundle.degree a ≠ p → u x a = 0) :
    pairingIntegral T.density T.pairing ((T.bracket 1).toFieldOp u) v =
      -((-1 : ℝ) ^ p * pairingIntegral T.density T.pairing u ((T.bracket 1).toFieldOp v)) := by
  have hB := T.isInsertion_bracket 1
  let L : (M → Fin T.bundle.size → ℝ) → Kernel T.bundle 1 := fun w y α => w (y 0) (α 0)
  have hL : ∀ {w : M → Fin T.bundle.size → ℝ},
      ContMDiff (𝓡 n) 𝓘(ℝ, Fin T.bundle.size → ℝ) ∞ w → IsSmoothKernel (L w) := fun hw =>
    contMDiff_pi_space.2 fun α => (contMDiff_pi_space.1 hw (α 0)).comp (contMDiff_pow_apply 0)
  have hs : IsTestKernel (insertField u (L v)) := isTestKernel_insertField hu huc ⟨hL hv,
    HasCompactSupport.comp_left (g := fun (r : Fin T.bundle.size → ℝ) (α : Fin 1 → _) => r (α 0))
      (hvc.comp_homeomorph (Homeomorph.funUnique (Fin 1) M)) rfl⟩
  have h := T.isSymmetric_pairing 1 (Equiv.swap 0 1) _ hs
  refine Eq.trans (integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_)) (h.symm.trans ?_)
  · rw [applyFirst_eq, show firstSlice ((fun _ : Fin (1 + 1) => x) ∘ Fin.natAdd 1)
      (Fin.append ![a] ![b] ∘ Fin.natAdd 1) (insertField u (L v)) = v x b • L u from
        funext fun y => funext fun α => mul_comm _ _, hB.map_smul _ (hL hu)]
    show _ = T.pairing x a b * (v x b * (T.bracket 1).toFieldOp u x a)
    ring
  · rw [pairingFunctional, pairingIntegral, ← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [applyFirst_eq, show firstSlice ((fun _ : Fin (1 + 1) => x) ∘ Fin.natAdd 1)
        (Fin.append ![a] ![b] ∘ Fin.natAdd 1) (reindex (Equiv.swap 0 1) (insertField u (L v))) =
          u x b • degreeTwist p (L v) from funext fun y => funext fun α => ?_,
        hB.map_smul _ ((hL hv).degreeTwist p)]
    · have h1 := (hB.isOfDegree x a).apply_degreeTwist p (hB.isDistribution x a)
        (hB.isCompact_distSupport x a) (hL hv)
      simp only [evalFunctional, onSmooth_apply _ (hL hv),
        onSmooth_apply _ ((hL hv).degreeTwist p)] at h1
      have ht : T.pairing x a b = -T.pairing x b a :=
        congrFun (congrFun (T.pairing_transpose x) b) a
      show T.pairing x a b * (u x b * T.bracket 1 (degreeTwist p (L v)) x a) =
        -((-1) ^ p * (u x b * T.pairing x b a * T.bracket 1 (L v) x a))
      rw [h1, ht]
      by_cases hb : T.bundle.degree b = p
      · by_cases hab : T.bundle.degree b + T.bundle.degree a = 1
        · rw [show 1 - T.bundle.degree a = p by omega, neg_one_zpow_congr (a := p * p) (b := p) (by
            push_cast
            generalize (p : ZMod 2) = i
            revert i
            decide)]
          ring
        · rw [T.pairing_eq_zero x b a hab]
          ring
      · rw [hp x b hb]
        ring
    · rw [firstSlice, reindex_swap_apply]
      show (-1 : ℝ) ^ (T.bundle.degree (α 0) * T.bundle.degree b) * (u x b * v (y 0) (α 0)) =
        u x b * ((-1 : ℝ) ^ (p * T.bundle.wordDegree α) * v (y 0) (α 0))
      rcases eq_or_ne (T.bundle.degree b) p with rfl | hb
      · rw [FieldBundle.wordDegree, Fin.sum_univ_one, mul_comm (T.bundle.degree b)]
        ring
      · rw [hp x b hb]
        ring

/-- The **free theory** of the linear bracket. -/
@[reducible]
def freeTheory : ClassicalTheory n M where
  toPairedBundle := T.toPairedBundle
  differential := (T.bracket 1).toFieldOp
  isEllipticComplex := T.isEllipticComplex
  pairing_differential _ _ _ := pairing_linearBracket T _
  interaction := 0
  interaction_eq_zero _ _ := rfl
  isDistribution_interaction k := (observableTerms T.bundle k univ 0).zero_mem.1
  isSymmetric_interaction _ _ _ _ := rfl
  isOfDegree_interaction _ _ _ _ := rfl
  isLocalFunctional_interaction _ := isLocalFunctional_zero
  master_equation m w _ := by simp [opDerivation, bracketId, crossId, castFunctional]

/-- Its linear bracket is that of the theory. -/
theorem linearBracket_freeTheory : (freeTheory T).linearBracket 1 = T.bracket 1 :=
  funext fun s => congrArg (T.bracket 1) (funext fun x => funext fun α => congrArg₂ s
    (funext fun i => congrArg x (Subsingleton.elim 0 i))
    (funext fun i => congrArg α (Subsingleton.elim 0 i)))

variable [BorelSpace M] {χ : M → ℝ}

/-- **The cut-off interaction** is what the brackets with at least two arguments add to the cut-off
action of the free theory. -/
theorem cutJet_interaction (hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ χ) (hχc : HasCompactSupport χ) :
    cutJet χ (interaction T) =
      T.cutoffPairing χ - (freeTheory T).linearTheory.cutoffPairing χ := by
  funext j s
  rw [Pi.sub_apply, Pi.sub_apply, cutJet]
  by_cases hs : IsSmoothKernel s
  swap
  · have h0 : ∀ {T : LInfinityTheory n M} {s : Kernel T.bundle j}, ¬IsSmoothKernel s →
        T.cutoffPairing χ j s = 0 := fun hs =>
      ((LInfinityTheory.cutoffPairing_mem hχ hχc).isDistribution j).apply_of_not_isAdmissible _
        fun h => hs h.1
    rw [mulFunctional, if_neg hs, h0 hs, h0 (T := (freeTheory T).linearTheory) hs, sub_zero]
  rw [mulFunctional_apply hs]
  rcases j with _ | k
  · simp [interaction, LInfinityTheory.cutoffPairing]
  rw [cutoffPairing_apply hχ hχc hs,
    cutoffPairing_apply (T := (freeTheory T).linearTheory) hχ hχc hs]
  rcases Nat.lt_or_ge k 2 with hk | hk
  · have e : T.bracket k = (freeTheory T).linearTheory.bracket k := by
      interval_cases k
      exacts [T.bracket_zero, (linearBracket_freeTheory T).symm]
    rw [interaction_eq_zero T (by omega), actionTerm, actionTerm, e]
    exact (sub_self _).symm
  · rw [interaction_apply T hk (hs.isTestKernel_mul_fun (contMDiff_powerCutoff hχ _)
      (isCompact_tsupport_powerCutoff hχc _)), eq_comm, sub_eq_self, actionTerm,
      show (freeTheory T).linearTheory.bracket k = 0 from
        (freeTheory T).linearBracket_of_ne (by omega)]
    simp [pairingFunctional, applyFirst]

end FurtherNotions.ClassicalObservables
