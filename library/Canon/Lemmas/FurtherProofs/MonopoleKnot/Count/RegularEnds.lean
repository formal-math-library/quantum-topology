/-
Families of Seiberg-Witten equations over ends with regular perturbations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.NeckSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths

/-!
# Families over regular ends

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver.hasRegularEnds`: if the perturbations of
  the ends are regular, families over these ends which keep the allowed pairs have regular ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularSlices.comp`,
  `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularEnds.comp`: other parameters.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum}
  {ε : κ → ℝ} {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] {W : S.Ends N ε} {P : S.Family Λ} {C : Λ → (M → PairSpace) → Φ}

/-- **Families over regular ends** have regular ends. -/
theorem IsOver.hasRegularEnds (h : P.IsOver W) (hN : ∀ k, (N k).IsRegular) (hA : P.KeepsAllowed W)
    (hM : ∀ (t : ℝ) (U : Set M), IsClopen U → U.Nonempty → ∃ x ∈ U, t < W.time x)
    (hC : S.theory.IsCondition C) : P.HasRegularEnds W C where
  toIsCylindrical := h.isCylindrical
  isRegular := hN
  keepsAllowed := hA
  exists_lt_time := hM
  isCondition := hC

/-- The perturbations are regular for parameters which depend on others, too. -/
theorem HasRegularSlices.comp (h : P.HasRegularSlices W C) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f)
    {C' : Λ' → (M → PairSpace) → Φ'} (hC : S.theory.IsCondition C') :
    (P.comp hf).HasRegularSlices W C' where
  posDef l := h.posDef (f l)
  hasEnds := ⟨h.hasEnds.isAdapted.imp fun _ hR k l => hR k (f l), h.hasEnds.isConstantFarOut⟩
  isPerturbation_or_disjoint := h.isPerturbation_or_disjoint
  isRegular := h.isRegular
  exists_lt_time := h.exists_lt_time
  isCondition := hC

/-- The ends are regular for parameters which depend on others, too. -/
theorem HasRegularEnds.comp (h : P.HasRegularEnds W C) {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f)
    {C' : Λ' → (M → PairSpace) → Φ'} (hC : S.theory.IsCondition C') :
    (P.comp hf).HasRegularEnds W C' where
  toHasRegularSlices := h.toHasRegularSlices.comp hf hC
  keepsAllowed l v x hv := h.keepsAllowed (f l) v x ⟨hv.isField, hv.equation_eq_zero, rfl⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Family
