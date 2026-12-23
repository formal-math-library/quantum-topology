/-
Families of metrics and perturbations of the Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic

/-!
# Families of metrics and perturbations

The Seiberg-Witten equations are perturbed on necks by the perturbations of the slices, and anywhere
by self-dual forms.  In a family only a compact part of the four-manifold changes with the
parameters, and where the metric changes there are at most forms.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.NeckTerm`: the perturbation of the slices of a neck with
  a weight.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family S Λ`: families with parameters in `Λ`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.problem C`: the problem with the conditions `C`.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsAdapted Φ`: far out on the ends the
  perturbations are those of the slices.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}

/-- The perturbation of the slices of a neck with a weight. -/
structure SpincBundle.NeckTerm (S : SpincBundle T) extends S.Neck where
  /-- The weight for each time. -/
  weight : ℝ → ℝ
  contDiff_weight : ContDiff ℝ ∞ weight
  tsupport_weight_subset : tsupport weight ⊆ times
  isClosed_image : IsClosed (map '' (tsupport weight ×ˢ univ))

/-- The part of the neck where the perturbation acts. -/
def SpincBundle.NeckTerm.support {S : SpincBundle T} (N : S.NeckTerm) : Set M :=
  N.map '' (tsupport N.weight ×ˢ univ)

/-- The perturbation vanishes off its support. -/
theorem SpincBundle.NeckTerm.term_eq_zero {S : SpincBundle T} (N : S.NeckTerm) (v : M → PairSpace)
    {x : M} (hx : x ∉ N.support) : N.term N.weight v x = 0 := by
  by_cases h : x ∈ N.map.target
  · have h1 : N.weight (N.map.symm x).1 = 0 := image_eq_zero_of_notMem_tsupport fun h1 =>
      hx ⟨_, ⟨h1, mem_univ _⟩, N.map.right_inv h⟩
    rw [Neck.term, if_pos h, h1, zero_smul]
  · exact if_neg h

/-- A smooth family of Riemannian metrics and of perturbations of the Seiberg-Witten equations, with
parameters in `Λ`. -/
structure SpincBundle.Family (S : SpincBundle T) (Λ : Type*) [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] where
  /-- The metrics. -/
  metric : Λ → T.Stretch
  isSmoothFamily_metric : MetricFrame.IsSmoothFamily metric
  /-- The part of the manifold which changes with the parameters. -/
  core : Set M
  isCompact_core : IsCompact core
  metric_eq_one (l : Λ) {x : M} : x ∉ core → (metric l).toFun x = 1
  /-- The self-dual forms. -/
  form : Λ → M → PairSpace
  contMDiffOn_form (k : T.Index) : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞
    (fun z : Λ × M => S.targets.read k (form z.1) z.2) (univ ×ˢ T.source k)
  isForm (l : Λ) (x : M) : (form l x).fst 0 = 0 ∧ (form l x).snd = 0
  form_eq_zero (l : Λ) {x : M} : x ∉ core → form l x = 0
  /-- The indices of the perturbations on necks. -/
  Index : Type
  [fintype : Fintype Index]
  /-- These perturbations. -/
  neckTerm : Index → S.NeckTerm
  /-- Their coefficients. -/
  coefficient : Index → Λ → ℝ
  contDiff_coefficient (m : Index) : ContDiff ℝ ∞ (coefficient m)
  /-- Off the core the perturbations do not change. -/
  support_subset (m : Index) : (neckTerm m).support ⊆ core ∨
    ∀ l l', coefficient m l = coefficient m l'
  /-- Where they act the metric is that of the neck. -/
  isSeparated (l : Λ) (x : M) : (∀ᶠ z in 𝓝 (l, x), (metric z.1).toFun z.2 = 1) ∨
    ∀ᶠ z in 𝓝 (l, x), ∀ m, coefficient m z.1 = 0 ∨ z.2 ∉ (neckTerm m).support

namespace SpincBundle.Family

variable {S : SpincBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : S.Family Λ)

instance : Fintype P.Index := P.fintype

/-- The term of the equation for the parameter `l`. -/
def term (l : Λ) (v : M → PairSpace) (x : M) : PairSpace :=
  P.form l x + ∑ m, P.coefficient m l • (P.neckTerm m).term (P.neckTerm m).weight v x

/-- The problem of a family with the conditions `C`. -/
@[simps]
def problem {Φ : Type*} (C : Λ → (M → PairSpace) → Φ) : Problem S.theory Λ Φ where
  metric := P.metric
  term := P.term
  condition := C

/-- Far out on the ends `Φ` the perturbations of the family are those of the slices. -/
def IsAdapted {κ : Type*} (Φ : κ → S.End) : Prop :=
  ∃ R, ∀ k l v t y, R < (Φ k).sign * t →
    P.term l v ((Φ k).map (t, y)) = (Φ k).term 1 v ((Φ k).map (t, y))

end SpincBundle.Family

end FurtherProofs.MonopoleKnot
