/-
The extended Hessian is symmetric on pairs with compact support in a chart.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Canon.Lemmas.Manifold.AngularForm.ParametricIntegral
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Divergence

/-!
# Green's identity in a chart

If one of two pairs of forms has, in an open part of a chart, its support in a compact subset,
then the unperturbed extended Hessian moves from one to the other in the integral of the product
over that subset.

## Main results

* `GaugeAnalysis.integral_pairDensity_freePart_symm`: the identity.
-/

open Filter Set InstantonWeb MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  {A : BifoldAtlas 3 I M S} {P : BifoldBundle A} {B : FrameOneForm A}

/-- The product of smooth fields of endomorphisms is smooth. -/
theorem contDiffOn_innerEnd {n : ℕ} {f h : Coord n → End3} {V : Set (Coord n)}
    (hf : ContDiffOn ℝ ∞ f V) (hh : ContDiffOn ℝ ∞ h V) :
    ContDiffOn ℝ ∞ (fun x => innerEnd (f x) (h x)) V := by
  simp only [innerEnd, div_eq_mul_inv]
  exact (ContDiffOn.sum fun k _ => (hf.clm_apply contDiffOn_const).inner ℝ
    (hh.clm_apply contDiffOn_const)).mul contDiffOn_const

/-- The flux of two pairs of forms is smooth in every chart. -/
theorem contDiffOn_greenFlux (g : BifoldMetric A) {u v : FramePair A} (hu : u ∈ pairForms P)
    (hv : v ∈ pairForms P) (i : A.Index) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (greenFlux g i u v μ) (A.domain i) :=
  (((contDiffOn_innerEnd (contDiffOn_raised hu.2 i μ) (hv.1.1 i)).sub
    (contDiffOn_innerEnd (hu.1.1 i) (contDiffOn_raised hv.2 i μ))).add
      (contDiffOn_innerEnd (hu.2.1 i (μ + 1)) (hv.2.1 i (μ + 2)))).sub
        (contDiffOn_innerEnd (hu.2.1 i (μ + 2)) (hv.2.1 i (μ + 1)))

/-- The density of the product of two pairs of forms is smooth in every chart. -/
theorem contDiffOn_pairDensity (g : BifoldMetric A) {u v : FramePair A} (hu : u ∈ pairForms P)
    (hv : v ∈ pairForms P) (i : A.Index) :
    ContDiffOn ℝ ∞ (pairDensity g i u v) (A.domain i) :=
  ((contDiffOn_sqrt_det g i).mul (contDiffOn_innerEnd (hu.1.1 i) (hv.1.1 i))).add
    ((contDiffOn_sqrt_det g i).mul (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ =>
      (contDiffOn_inv_gram g i μ ν).mul (contDiffOn_innerEnd (hu.2.1 i μ) (hv.2.1 i ν))))

/-- The flux vanishes where the second pair does. -/
theorem greenFlux_eq_zero (g : BifoldMetric A) (u : FramePair A) {v : FramePair A} {i : A.Index}
    {x : Coord 3} (h1 : v.1 i x = 0) (h2 : v.2 i x = 0) (μ : Fin 3) :
    greenFlux g i u v μ x = 0 := by
  simp [greenFlux, raised, h1, h2, innerEnd]

/-- **Green's identity in a chart.**  The extended Hessian is symmetric against a pair that is
supported, in an open part of the chart, in a compact set. -/
theorem integral_pairDensity_freePart_symm (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) {u v : FramePair A} (hu : u ∈ pairForms P) (hv : v ∈ pairForms P)
    {i : A.Index} {V K : Set (Coord 3)} (hV : IsOpen V) (hVd : V ⊆ A.domain i)
    (hK : IsCompact K) (hKV : K ⊆ V) (hv0 : ∀ x ∈ V \ K, v.1 i x = 0 ∧ v.2 i x = 0) :
    ∫ x in K, pairDensity g i (freePart g B u) v x =
      ∫ x in K, pairDensity g i u (freePart g B v) x := by
  set F : Fin 3 → Coord 3 → ℝ := fun μ => V.indicator (greenFlux g i u v μ)
  have hF0 : ∀ μ, ∀ x, x ∉ K → F μ x = 0 := fun μ x hx => by
    by_cases hxV : x ∈ V
    · exact (indicator_of_mem hxV _).trans
        (greenFlux_eq_zero g u (hv0 x ⟨hxV, hx⟩).1 (hv0 x ⟨hxV, hx⟩).2 μ)
    · exact indicator_of_notMem hxV _
  have hFV : ∀ μ, ∀ x ∈ V, F μ =ᶠ[𝓝 x] greenFlux g i u v μ := fun μ x hx =>
    eventually_of_mem (hV.mem_nhds hx) fun y hy => indicator_of_mem hy _
  have hFz : ∀ μ, ∀ x, x ∉ K → F μ =ᶠ[𝓝 x] fun _ => 0 := fun μ x hx =>
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hF0 μ y hy
  have hFs : ∀ μ, HasCompactSupport (F μ) := fun μ => HasCompactSupport.intro hK (hF0 μ)
  have hFd : ∀ μ, ContDiff ℝ 1 (F μ) := fun μ => contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ V
    · exact ((((contDiffOn_greenFlux g hu hv i μ).contDiffAt
        ((A.isOpen_domain i).mem_nhds (hVd hx))).of_le (by simp))).congr_of_eventuallyEq (hFV μ x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hFz μ x fun h => hx (hKV h))
  have hzero : ∫ x, ∑ μ, pderiv μ (F μ) x = 0 := by
    rw [integral_finsetSum _ fun μ _ => ?_]
    · exact Finset.sum_eq_zero fun μ _ =>
        AngularForm.integral_fderiv_apply_eq_zero (hFd μ) (hFs μ) _
    · exact (((hFd μ).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport ((hFs μ).fderiv_apply ℝ _)
  have hout : ∀ x ∉ K, ∑ μ, pderiv μ (F μ) x = 0 := fun x hx => Finset.sum_eq_zero fun μ _ => by
    rw [pderiv_congr (hFz μ x hx)]
    simp [pderiv]
  have hint : ∀ {a b : FramePair A}, a ∈ pairForms P → b ∈ pairForms P →
      IntegrableOn (pairDensity g i a b) K := fun ha hb =>
    ((contDiffOn_pairDensity g ha hb i).continuousOn.mono
      (hKV.trans hVd)).integrableOn_compact hK
  rw [← sub_eq_zero, ← integral_sub (hint (freePart_mem g hA hB hu) hv)
    (hint hu (freePart_mem g hA hB hv)), ← hzero,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  exact setIntegral_congr_fun hK.measurableSet fun x hx => by
    simp only [pairDensity_freePart_sub g hB hu hv (hVd (hKV hx))]
    exact Finset.sum_congr rfl fun μ _ => (pderiv_congr (hFV μ x (hKV hx))).symm

end GaugeAnalysis

end
