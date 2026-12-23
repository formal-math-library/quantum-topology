/-
Decaying solutions of the linearised equation whose forms cancel up to gauge.
-/
import Canon.Lemmas.GaugeAnalysis.AdmissiblePerturbedLinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.PureGauge

/-!
# Combinations of solutions

The decaying solutions of the linearised equation along a path of connections are a subspace.  A
combination of solutions vanishes if the forms of the solutions, taken up to infinitesimal gauge
transformations, cancel.

## Main definitions

* `solutions`: the decaying solutions.

## Main results

* `sum_smul_eq_zero`: combinations which are pure gauge.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Bifold

variable {S : Set M} {A : BifoldAtlas 3 I M S} {g : BifoldMetric A} {P : BifoldBundle A}

/-- The decaying sections are weighted sections. -/
theorem mem_weightedSections_of_mem_cylinderSections {u : FramePairPath A}
    (hu : u ∈ cylinderSections P) : u ∈ weightedSections P := by
  obtain ⟨h1, h2, δ, hδ, h3⟩ := hu
  refine ⟨h1, h2, ⟨δ, hδ, fun i C hC hCD k => ?_⟩, fun η hη i C hC hCD k => ?_⟩
  · obtain ⟨c, hc⟩ := h3 i C hC hCD k
    exact ⟨c, fun t _ => hc t (mem_univ t)⟩
  · obtain ⟨c, hc⟩ := h3 i C hC hCD k
    have h (t : ℝ) : c * Real.exp (-δ * |t|) ≤ |c| * Real.exp (η * |t|) :=
      mul_le_mul (le_abs_self c) (Real.exp_le_exp.2 (by nlinarith [abs_nonneg t]))
        (Real.exp_pos _).le (abs_nonneg c)
    exact ⟨|c|, fun t _ x hx => ⟨(hc t (mem_univ t) x hx).1.trans (h t), fun μ =>
      ((hc t (mem_univ t) x hx).2 μ).trans (h t)⟩⟩

variable [IsManifold I ∞ M] [T2Space M] {w : Set M} (ho : A.IsOriented) (ξ : UnitField g)
  (π : Perturbation A univ w) (L : SpinLift P (univ \ (S ∪ w))) {B : ℝ → FrameOneForm A}
  (hB : ∀ t, P.IsConnection (B t))

include ho hB in
set_option synthInstance.maxHeartbeats 200000 in
-- the nested product of function spaces makes the search for the scalar action long
/-- The linearised operator vanishes on the zero path. -/
theorem pathOperator_zero : pathOperator ξ π L B (fun _ => 0) 0 = 0 := by
  have h := pathOperator_linear π L ho ξ hB (fun _ => 0) (zero_mem_weightedSections (P := P))
    zero_mem_weightedSections 1
  rwa [one_smul, one_smul, add_zero, left_eq_add] at h

set_option synthInstance.maxHeartbeats 200000 in
-- the nested product of function spaces makes the search for the scalar action long
/-- The decaying solutions of the linearised equation along a path of connections. -/
def solutions : Submodule ℝ (FramePairPath A) where
  carrier := {u | u ∈ cylinderSections P ∧ pathOperator ξ π L B (fun _ => 0) u = 0}
  zero_mem' := ⟨zero_mem_cylinderSections P, pathOperator_zero ho ξ π L hB⟩
  add_mem' {u v} hu hv := by
    refine ⟨(decayingSections P).add_mem hu.1 hv.1, ?_⟩
    have h := pathOperator_linear π L ho ξ hB (fun _ => 0)
      (mem_weightedSections_of_mem_cylinderSections hu.1)
        (mem_weightedSections_of_mem_cylinderSections hv.1) 1
    rwa [one_smul, one_smul, hu.2, hv.2, add_zero] at h
  smul_mem' c u hu := by
    refine ⟨(decayingSections P).smul_mem c hu.1, ?_⟩
    have h := pathOperator_linear π L ho ξ hB (fun _ => 0) (zero_mem_weightedSections (P := P))
      (mem_weightedSections_of_mem_cylinderSections hu.1) c
    rw [zero_add, hu.2, pathOperator_zero ho ξ π L hB, zero_add] at h
    exact h.trans (smul_zero (A := FramePairPath A) c)

omit [IsManifold I ∞ M] [T2Space M] in
/-- The covariant derivative of a combination of sections. -/
theorem covDeriv_sum_smul {ι : Type*} [Fintype ι] (c : ι → ℝ) {η : ι → FrameZeroForm A}
    (B : FrameOneForm A) {i : A.Index} {r : Coord 3} (h : ∀ j, DifferentiableAt ℝ (η j i) r)
    (μ : Fin 3) : covDeriv B (fun i r => ∑ j, c j • η j i r) i r μ =
      ∑ j, c j • covDeriv B (η j) i r μ := by
  have h1 : fderiv ℝ (fun y => ∑ j, c j • η j i y) r = ∑ j, c j • fderiv ℝ (η j i) r :=
    (HasFDerivAt.fun_sum fun j _ => (h j).hasFDerivAt.const_smul (c j)).fderiv
  simp only [covDeriv, pderiv, h1, Finset.mul_sum, Finset.sum_mul, mul_smul_end3, smul_mul_end3,
    sum_apply, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rfl

end Bifold

variable {A : BifoldAtlas 3 I M (∅ : Set M)} {g : BifoldMetric A} {P : BifoldBundle A}
  [IsManifold I ∞ M] [T2Space M] {w : Set M} (ho : A.IsOriented) (ξ : UnitField g)
  (π : Perturbation A univ w) (L : SpinLift P (univ \ (∅ ∪ w))) {B : ℝ → FrameOneForm A}
  (hB : ∀ t, P.IsConnection (B t)) [I.Boundaryless] [CompactSpace M]
  (hA : ∀ i, Convex ℝ (A.domain i))

include ho hB hA in
/-- **Solutions which are combinations of pure gauge** vanish: the combination of the solutions is
determined by that of their forms up to infinitesimal gauge transformations. -/
theorem sum_smul_eq_zero {ι : Type*} [Fintype ι] {v : ι → FramePairPath A}
    {b : ι → ℝ → FrameOneForm A} (hv : ∀ j, v j ∈ cylinderSections P)
    (h0 : ∀ j, pathOperator ξ π L B (fun _ => 0) (v j) = 0)
    (hb : ∀ j, ∃ η : ℝ → FrameZeroForm A, (∀ t, P.IsZeroForm (η t)) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => η q.1 i q.2) (univ ×ˢ A.domain i)) ∧
      ∀ t i, ∀ r ∈ A.domain i, (v j t).1 i r = deriv (fun s => η s i r) t ∧
        ∀ μ, (v j t).2 i r μ = covDeriv (B t) (η t) i r μ + b j t i r μ)
    {c : ι → ℝ} (hc : ∀ t i, ∀ r ∈ A.domain i, ∀ μ, ∑ j, c j • b j t i r μ = 0) :
    ∑ j, c j • v j = 0 := by
  choose η h1 h2 h3 using hb
  have h4 : ∑ j, c j • v j ∈ solutions ho ξ π L hB :=
    sum_mem fun j _ => Submodule.smul_mem _ _ ⟨hv j, h0 j⟩
  have h5 (j t i) (r) (hr : r ∈ A.domain i) :
      DifferentiableAt ℝ (fun q : ℝ × Coord 3 => η j q.1 i q.2) (t, r) :=
    ((h2 j i).contDiffAt (prod_mem_nhds univ_mem ((A.isOpen_domain i).mem_nhds hr))
      ).differentiableAt (by simp)
  refine eq_zero_of_pureGauge g ho hA hB h4.1 h4.2 (η := fun t i r => ∑ j, c j • η j t i r)
    (fun t => ?_) (fun i => .sum fun j _ => (h2 j i).const_smul (c j)) fun t i r hr =>
      ⟨?_, fun μ => ?_⟩
  · have h6 : ∑ j, c j • ((η j t, 0) : FramePair A) ∈ pairForms P :=
      sum_mem fun j _ => Submodule.smul_mem _ _ ⟨h1 j t, (pairForms P).zero_mem.2⟩
    convert h6.1
    simp [Prod.fst_sum]
  · have h6 (j) : HasDerivAt (fun s => η j s i r) ((v j t).1 i r) t := by
      rw [(h3 j t i r hr).1]
      exact ((h5 j t i r hr).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t r))).differentiableAt.hasDerivAt
    rw [(HasDerivAt.fun_sum fun j _ => (h6 j).fun_const_smul (c j)).deriv]
    simp [Prod.fst_sum]
  · rw [covDeriv_sum_smul c (B t) fun j => (h5 j t i r hr).comp r (by fun_prop)]
    have h6 : ((∑ j, c j • v j) t).2 i r μ = ∑ j, c j • (v j t).2 i r μ := by simp [Prod.snd_sum]
    rw [h6, ← add_zero (∑ j, c j • covDeriv (B t) (η j t) i r μ), ← hc t i r hr μ,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [(h3 j t i r hr).2 μ, smul_add]

end FurtherProofs.InstantonKnot.Official
