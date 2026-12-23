/-
Families of monopole equations with one more self-dual form.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Family

/-!
# One more self-dual form

A self-dual form with compact support may be added to the perturbations of a family, with a
coefficient which depends on the parameter.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.addForm`: the new family.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.addForm_term`: its perturbations.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- A smooth self-dual form with compact support. -/
structure SpincBundle.IsForm (S : SpincBundle T) (η : M → PairSpace) : Prop where
  isSmooth : S.targets.IsSmooth η
  hasCompactSupport : HasCompactSupport η
  eq_zero (x : M) : (η x).fst 0 = 0 ∧ (η x).snd = 0

namespace SpincBundle.Family

variable {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : S.Family Λ)
  {b : Λ → ℝ} (hb : ContDiff ℝ ∞ b) {η : M → PairSpace} (hη : S.IsForm η)

/-- The family with the self-dual form `η` with the coefficient `b` as a further perturbation. -/
@[simps]
def addForm : S.Family Λ where
  metric := P.metric
  isSmoothFamily_metric := P.isSmoothFamily_metric
  core := P.core ∪ tsupport η
  isCompact_core := P.isCompact_core.union hη.hasCompactSupport
  metric_eq_one l _ hx := P.metric_eq_one l fun h => hx (.inl h)
  form l x := P.form l x + b l • η x
  contMDiffOn_form k := by
    have h1 : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞
        (fun z : Λ × M => b z.1 • S.targets.read k η z.2) (univ ×ˢ T.source k) :=
      (hb.contMDiff.comp contMDiff_fst).contMDiffOn.smul
        ((hη.isSmooth k).comp contMDiffOn_snd fun _ hz => hz.2)
    refine ((P.contMDiffOn_form k).add h1).congr fun z _ => ?_
    exact (map_add _ _ _).trans (congrArg _ (map_smul _ _ _))
  isForm l x := by
    have h1 := P.isForm l x
    have h2 := hη.eq_zero x
    constructor
    · exact (congrArg₂ (· + ·) h1.1 (congrArg (b l * ·) h2.1)).trans (by simp)
    · exact (congrArg₂ (· + ·) h1.2 (congrArg (b l • ·) h2.2)).trans (by simp)
  form_eq_zero l x hx := by
    rw [P.form_eq_zero l fun h => hx (.inl h),
      image_eq_zero_of_notMem_tsupport fun h => hx (.inr h), smul_zero, add_zero]
  Index := P.Index
  neckTerm := P.neckTerm
  coefficient := P.coefficient
  contDiff_coefficient := P.contDiff_coefficient
  support_subset m := (P.support_subset m).imp (fun h => h.trans subset_union_left) id
  isSeparated := P.isSeparated

/-- **The perturbations of the new family.** -/
theorem addForm_term (l : Λ) (v : M → PairSpace) (x : M) :
    (P.addForm hb hη).term l v x = P.term l v x + b l • η x :=
  add_right_comm _ _ _

end SpincBundle.Family

end FurtherProofs.MonopoleKnot
