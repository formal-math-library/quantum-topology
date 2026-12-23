/-
Families of Seiberg-Witten equations with cylindrical ends and necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.AddedForm

/-!
# Families with necks

Self-dual forms make the equations of a family regular if the perturbations of slices act on
disjoint necks.  Where these begin and end does not matter.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks P W`: such families with the ends `W`.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsOver.hasNecks`: families over given ends.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.comp`: other parameters.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasNecks.addForm`: further self-dual forms.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {Λ Λ' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : S.Family Λ}

/-- Far out on the ends `W` the equations of the family `P` are those of cylinders, and for each
parameter the perturbations of slices act on disjoint necks. -/
structure HasNecks (P : S.Family Λ) (W : S.Ends N ε) : Prop extends P.IsCylindrical W where
  exists_isNeckSystem (l : Λ) : ∃ (ι : Type) (t : ι → M → ℝ) (O : ι → Set M) (J : ι → Set ℝ),
    P.IsNeckSystem l {x | ∀ m, P.coefficient m l = 0 ∨ x ∉ (P.neckTerm m).support} t O J

/-- **Families over given ends** have necks. -/
theorem IsOver.hasNecks [SigmaCompactSpace M] [T2Space M] (h : P.IsOver W) : P.HasNecks W where
  toIsCylindrical := h.isCylindrical
  exists_isNeckSystem l := ⟨P.Index, h.exists_isNeckSystem l⟩

namespace HasNecks

variable (h : P.HasNecks W)
include h

/-- The family has necks for parameters which depend on others, too. -/
theorem comp {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f) : (P.comp hf).HasNecks W where
  posDef l := h.posDef (f l)
  hasEnds := ⟨h.hasEnds.isAdapted.imp fun _ hR k l => hR k (f l), h.hasEnds.isConstantFarOut⟩
  isPerturbation_or_disjoint := h.isPerturbation_or_disjoint
  exists_isNeckSystem l := by
    obtain ⟨ι, t, O, J, hO⟩ := h.exists_isNeckSystem (f l)
    exact ⟨ι, t, O, J, hO.isProductSystem, hO.metric_eq_one, hO.coefficient_eq_zero_or⟩

/-- The family has the same necks if a self-dual form is added. -/
theorem addForm {b : Λ → ℝ} (hb : ContDiff ℝ ∞ b) {η : M → PairSpace} (hη : S.IsForm η) :
    (P.addForm hb hη).HasNecks W where
  posDef := h.posDef
  hasEnds := h.hasEnds.addForm hb W.isEndSystem hη
  isPerturbation_or_disjoint := h.isPerturbation_or_disjoint
  exists_isNeckSystem l := by
    obtain ⟨ι, t, O, J, hO⟩ := h.exists_isNeckSystem l
    exact ⟨ι, t, O, J, hO.isProductSystem, hO.metric_eq_one, hO.coefficient_eq_zero_or⟩

end HasNecks

end FurtherProofs.MonopoleKnot.SpincBundle.Family
