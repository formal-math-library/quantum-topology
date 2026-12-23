/-
The functions of official sections and one-forms depend linearly on them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Critical

/-!
# Linear dependence and derivatives in time

The function of a section or a one-form with values in the adjoint bundle depends linearly on it, so
the derivative of a path of one-forms is that of the path of functions.

## Main results

* `toForm_smul`, `toForm_sub`, `toSection_add`, `toSection_smul`, `toSection_neg`: linearity.
* `hasDerivAt_toForm`, `hasDerivAt_ofForm`: derivatives in time.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace Matrix
open Set Filter Manifold InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.ConvexCharts
open FarTopology.Excision FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] {A : BifoldAtlas n I M (∅ : Set M)}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}

/-- The sum of two sections. -/
theorem toSection_add (a b : FrameZeroForm A) : toSection (I := I) g ho hA (a + b) =
    toSection (I := I) g ho hA a + toSection (I := I) g ho hA b :=
  funext fun _ => map_add spinCLM _ _

/-- A multiple of a section. -/
theorem toSection_smul (c : ℝ) (b : FrameZeroForm A) :
    toSection (I := I) g ho hA (c • b) = c • toSection (I := I) g ho hA b :=
  funext fun _ => map_smul spinCLM c _

/-- The negative of a section. -/
theorem toSection_neg (b : FrameZeroForm A) :
    toSection (I := I) g ho hA (-b) = -toSection (I := I) g ho hA b :=
  funext fun _ => map_neg spinCLM _

/-- A multiple of a one-form. -/
theorem toForm_smul (c : ℝ) (b : FrameOneForm A) :
    toForm (I := I) g ho hA (c • b) = c • toForm (I := I) g ho hA b := by
  funext p
  refine PiLp.ext fun j => Eq.trans (congrArg spinCLM ?_) (map_smul spinCLM c _)
  simp only [formValue_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun μ _ => smul_comm _ c (b _ _ μ)

/-- The difference of two one-forms. -/
theorem toForm_sub (a b : FrameOneForm A) : toForm (I := I) g ho hA (a - b) =
    toForm (I := I) g ho hA a - toForm (I := I) g ho hA b := by
  rw [sub_eq_add_neg, toForm_add, ← neg_one_smul ℝ, toForm_smul, neg_one_smul, ← sub_eq_add_neg]

/-- **The derivative of a path of one-forms.** -/
theorem hasDerivAt_toForm {b : ℝ → FrameOneForm A} {b' : FrameOneForm A} {t : ℝ}
    (h : ∀ i, ∀ x ∈ A.domain i, ∀ μ, HasDerivAt (fun s => b s i x μ) (b' i x μ) t) (p : M) :
    HasDerivAt (fun s => toForm (I := I) g ho hA (b s) p) (toForm (I := I) g ho hA b' p) t := by
  have hx := (inv_spec (mem_baseChart (I := I) g ho hA p)).1
  have h1 (j : Fin n) : HasDerivAt (fun s => toForm (I := I) g ho hA (b s) p j)
      (toForm (I := I) g ho hA b' p j) t := by
    refine spinCLM.hasFDerivAt.comp_hasDerivAt t ?_
    simp only [formValue_apply]
    exact HasDerivAt.fun_sum fun μ _ => (h _ _ hx μ).fun_const_smul _
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℍ[ℝ]).symm.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 h1)

/-- **The derivative of the path of one-forms of a path of functions.** -/
theorem hasDerivAt_ofForm {a : ℝ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    {a' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {t : ℝ} (h : ∀ p, HasDerivAt (fun s => a s p) (a' p) t)
    (i : A.Index) (x : Coord n) (μ : Fin n) :
    HasDerivAt (fun s => ofForm (I := I) g ho hA P (a s) i x μ)
      (ofForm (I := I) g ho hA P a' i x μ) t := by
  unfold ofForm
  split_ifs
  · refine skewOf.hasFDerivAt.comp_hasDerivAt t ((chartTurn (I := I) g ho hA P i
      (A.chart i x)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t ?_)
    unfold vectorValue
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_const_smul _ ?_
    exact (PiLp.proj 2 (fun _ : Fin n => ℍ[ℝ]) j : _ →L[ℝ] ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt t (h _)
  · exact hasDerivAt_const _ _

end FurtherProofs.InstantonKnot.Official
