/-
Cutting pairs down to the domains of the charts commutes with the other operations.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Conjugation
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Sections

/-!
# Pairs cut down to the domains of the charts

## Main results

* `GaugeAnalysis.TwistedOrientation.IsSmoothPair`: the components of a pair are smooth on the domains of
  the charts.
* `GaugeAnalysis.TwistedOrientation.restrictToCharts_add`: cutting down to the domains commutes with
  sums.
* `GaugeAnalysis.TwistedOrientation.restrictToCharts_smul`: cutting down to the domains commutes with
  multiples.
* `GaugeAnalysis.TwistedOrientation.restrictToCharts_sub`: cutting down to the domains commutes with
  differences.
* `GaugeAnalysis.TwistedOrientation.restrictToCharts_conjPair`: cutting down to the domains commutes
  with conjugation.
* `GaugeAnalysis.TwistedOrientation.pairI_conjPair`: the complex structure commutes with conjugation.
* `GaugeAnalysis.TwistedOrientation.pairI_restrictToCharts`: the complex structure commutes with cutting
  down to the domains.
* `GaugeAnalysis.TwistedOrientation.isSmoothPair_pairI`: the complex structure keeps smoothness.
* `GaugeAnalysis.TwistedOrientation.conjugateBy_apply`: the operator on pairs carried at one time is the
  conjugation of pairs.
* `GaugeAnalysis.TwistedOrientation.restrict_timeDerivative_conjugateBy`: the derivative in time of a
  conjugated section, on the domains.
-/

open scoped Manifold ContDiff Topology
open Set
open InstantonWeb FarTopology.Excision GaugeAnalysis.BifoldConnection

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

variable {n : ℕ} {μ : Fin n} {f : Coord n → End3} {x : Coord n}

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K : Set Y} {A : BifoldAtlas 3 I Y K}

/-- The components of a pair are smooth on the domains of the charts. -/
def IsSmoothPair (u : FramePair A) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (u.1 i) (A.domain i) ∧
    ∀ μ, ContDiffOn ℝ ∞ (fun x => u.2 i x μ) (A.domain i)

/-- Cutting down to the domains commutes with sums. -/
theorem restrictToCharts_add (u v : FramePair A) :
    restrictToCharts (u + v) = restrictToCharts u + restrictToCharts v := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  · simp only [restrictToCharts, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    split_ifs <;> simp

/-- Cutting down to the domains commutes with multiples. -/
theorem restrictToCharts_smul (c : ℝ) (u : FramePair A) :
    restrictToCharts (c • u) = c • restrictToCharts u := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  · simp only [restrictToCharts, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
    split_ifs <;> simp [smul_zero_end]

/-- Cutting down to the domains commutes with differences. -/
theorem restrictToCharts_sub (u v : FramePair A) :
    restrictToCharts (u - v) = restrictToCharts u - restrictToCharts v := by
  rw [eq_sub_iff_add_eq, ← restrictToCharts_add, sub_add_cancel]

/-- Cutting down to the domains commutes with conjugation. -/
theorem restrictToCharts_conjPair (τ : FrameZeroForm A) (u : FramePair A) :
    restrictToCharts (conjPair τ u) = conjPair τ (restrictToCharts u) := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  · simp only [restrictToCharts, conjPair]
    split_ifs <;> simp

variable {g : BifoldMetric A} (ξ : OrbifoldField g)

/-- The complex structure commutes with conjugation. -/
theorem pairI_conjPair (τ : FrameZeroForm A) (u : FramePair A) :
    ξ.pairI (conjPair τ u) = conjPair τ (ξ.pairI u) := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · simp only [OrbifoldField.pairI, conjPair, sum_smul_conj, mul_neg_end3, neg_mul_end3]
  · simp only [OrbifoldField.pairI, starTwo, conjPair, mul_add, add_mul, mul_sub, sub_mul,
      mul_smul_end3, smul_mul_end3, smul_sub_end3, Finset.mul_sum, Finset.sum_mul]

/-- The complex structure commutes with cutting down to the domains. -/
theorem pairI_restrictToCharts (u : FramePair A) :
    ξ.pairI (restrictToCharts u) = restrictToCharts (ξ.pairI u) := by
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  · simp only [OrbifoldField.pairI, starTwo, restrictToCharts]
    split_ifs <;> simp [smul_zero_end]

/-- The complex structure keeps smoothness. -/
theorem isSmoothPair_pairI {u : FramePair A} (hu : IsSmoothPair u) :
    IsSmoothPair (ξ.pairI u) := by
  have hfl : ∀ i μ, ContDiffOn ℝ ∞ (fun x => ξ.flat i x μ) (A.domain i) := fun i μ =>
    ContDiffOn.sum fun ν _ =>
      (g.contDiffOn_gram i μ ν).mul (contDiffOn_euclidean.1 (ξ.contDiffOn_toFun i) ν)
  refine fun i => ⟨?_, fun μ => ?_⟩
  · exact (ContDiffOn.sum fun μ _ =>
      (contDiffOn_euclidean.1 (ξ.contDiffOn_toFun i) μ).smul ((hu i).2 μ)).neg
  · exact ((hfl i μ).smul (hu i).1).add
      (((contDiffOn_sqrt_det g i).inv fun x hx => (sqrt_det_pos g hx).ne').smul
        (ContDiffOn.sum fun d _ => (g.contDiffOn_gram i μ d).smul
          (((hfl i (d + 1)).smul ((hu i).2 (d + 2))).sub
            ((hfl i (d + 2)).smul ((hu i).2 (d + 1))))))

variable {P : BifoldBundle A}

/-- The operator on pairs carried at one time is the conjugation of pairs. -/
theorem conjugateBy_apply (τ : FrameZeroForm A) (u : PairPaths A) (t : ℝ) :
    conjugateBy τ u t = conjPair τ (u t) :=
  rfl

/-- The derivative in time of a conjugated section, on the domains. -/
theorem restrict_timeDerivative_conjugateBy (τ : FrameZeroForm A) {p : PairPaths A}
    (hp : p ∈ orientingSections P) (t : ℝ) :
    restrictToCharts (timeDerivative (conjugateBy τ p) t) =
      conjPair τ (restrictToCharts (timeDerivative p t)) := by
  rw [← restrictToCharts_conjPair]
  have hd : ∀ {i x}, x ∈ A.domain i → DifferentiableAt ℝ (fun s => (p s).1 i x) t ∧
      ∀ μ, DifferentiableAt ℝ (fun s => (p s).2 i x μ) t := fun {i x} hx => by
    have hn := (isOpen_univ.prod (A.isOpen_domain i)).mem_nhds (mk_mem_prod (mem_univ t) hx)
    exact ⟨DifferentiableAt.comp (g := fun q : ℝ × Coord 3 => (p q.1).1 i q.2)
        (f := fun s => (s, x)) t
        (((hp.2.1 i).1.contDiffAt hn).differentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const x)),
      fun μ => DifferentiableAt.comp (g := fun q : ℝ × Coord 3 => (p q.1).2 i q.2 μ)
        (f := fun s => (s, x)) t
        ((((hp.2.1 i).2 μ).contDiffAt hn).differentiableAt (by simp))
        (differentiableAt_id.prodMk (differentiableAt_const x))⟩
  refine Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_) <;>
  simp only [restrictToCharts, timeDerivative, conjugateBy, conjPair] <;>
  split_ifs with hx <;> try rfl
  · rw [deriv_mul_const ((hd hx).1.const_mul _), deriv_const_mul _ (hd hx).1]
  · rw [deriv_mul_const (((hd hx).2 μ).const_mul _), deriv_const_mul _ ((hd hx).2 μ)]

end GaugeAnalysis.TwistedOrientation

end
