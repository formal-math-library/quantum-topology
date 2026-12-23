/-
The sum of two bundles in frames that need not be continuous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Deriv
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# The sum of two bundles

Pairs of sections of two metric bundles are the sections of their sum.  They are smooth if both
parts are, and are differentiated part by part.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.prod`: the sum.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isSmooth_prod`: smooth sections.
* `FurtherProofs.InstantonKnot.MetricBundle.deriv_prod`: their derivatives.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {f : M → V} {g : M → V'} {x : M}

private theorem contDiff_toLp : ContDiff ℝ ∞ (toLp 2 : V × V' → WithLp 2 (V × V')) :=
  (prodContinuousLinearEquiv 2 ℝ V V').symm.contDiff

private theorem frameDeriv_toLp {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
    (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) (hg : MDifferentiableAt I 𝓘(ℝ, V') g x) (i : ι) :
    frameDeriv e i (fun y => toLp 2 (f y, g y)) x =
      toLp 2 (frameDeriv e i f x, frameDeriv e i g x) := by
  have h : MDifferentiableAt I 𝓘(ℝ, WithLp 2 (V × V')) (fun y => toLp 2 (f y, g y)) x :=
    (contDiff_toLp.differentiable (by simp)).comp_mdifferentiableAt (hf.prodMk_space hg)
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact (frameDeriv_clm_apply e i (fstL 2 ℝ V V') h).symm
  · exact (frameDeriv_clm_apply e i (sndL 2 ℝ V V') h).symm

variable [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} [FiniteDimensional ℝ V']

/-- **The sum of two bundles.** -/
def prod (F : MetricBundle T V) (F' : MetricBundle T V') : MetricBundle T (WithLp 2 (V × V')) where
  turn k x := (F.turn k x).withLpProdCongr 2 (F'.turn k x)
  measurable_turn k p := by
    let : MeasurableSpace M := borel M
    let : MeasurableSpace V := borel V
    let : MeasurableSpace V' := borel V'
    have : BorelSpace V := ⟨rfl⟩
    have : BorelSpace V' := ⟨rfl⟩
    exact (prod_continuous_toLp 2 V V').borel_measurable.comp
      (BorelSpace.measurable_eq (α := V × V') ▸
        (F.measurable_turn k p.fst).prodMk (F'.measurable_turn k p.snd))
  contMDiffOn_turn k l p := contDiff_toLp.contMDiff.comp_contMDiffOn
    ((F.contMDiffOn_turn k l p.fst).prodMk_space (F'.contMDiffOn_turn k l p.snd))
  form k i x := ((F.form k i x).prodMap (F'.form k i x)).withLpMap 2
  contMDiffOn_form k i p := by
    refine (contDiff_toLp.contMDiff.comp_contMDiffOn
      ((F.contMDiffOn_form k i p.fst).prodMk_space (F'.contMDiffOn_form k i p.snd))).congr
        fun x _ => WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · exact (map_sum (fstL 2 ℝ V V') _ _).trans (Finset.sum_congr rfl fun j _ => rfl)
    · exact (map_sum (sndL 2 ℝ V V') _ _).trans (Finset.sum_congr rfl fun j _ => rfl)
  inner_form k i x p q := by
    have h := F.inner_form k i x p.fst q.fst
    have h' := F'.inner_form k i x p.snd q.snd
    simp only [prod_inner_apply]
    exact (add_add_add_comm _ _ _ _).trans ((congrArg₂ (· + ·) h h').trans (add_zero 0))
  turn_form k l i x p hk hl := by
    have h (F : MetricBundle T V) (p : V) : MDifferentiableAt I 𝓘(ℝ, V)
        (fun y => F.turn k y ((F.turn l y).symm p)) x := ((F.contMDiffOn_turn k l p).contMDiffAt
      (((T.isOpen_source k).inter (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩)).mdifferentiableAt
        (by simp)
    have h' (F : MetricBundle T V') (p : V') : MDifferentiableAt I 𝓘(ℝ, V')
        (fun y => F.turn k y ((F.turn l y).symm p)) x := ((F.contMDiffOn_turn k l p).contMDiffAt
      (((T.isOpen_source k).inter (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩)).mdifferentiableAt
        (by simp)
    refine Eq.trans ?_ (congrArg (· + _) (frameDeriv_toLp (h F p.fst) (h' F' p.snd) i).symm)
    exact WithLp.ofLp_injective 2 (Prod.ext (F.turn_form k l i x p.fst hk hl)
      (F'.turn_form k l i x p.snd hk hl))

variable {F : MetricBundle T V} {F' : MetricBundle T V'}

theorem isSmooth_prod {f : M → WithLp 2 (V × V')} :
    (F.prod F').IsSmooth f ↔ F.IsSmooth (fun x => (f x).fst) ∧ F'.IsSmooth fun x => (f x).snd :=
  ⟨fun h => ⟨fun k => (fstL 2 ℝ V V').contMDiff.comp_contMDiffOn (h k),
    fun k => (sndL 2 ℝ V V').contMDiff.comp_contMDiffOn (h k)⟩,
    fun h k => contDiff_toLp.contMDiff.comp_contMDiffOn ((h.1 k).prodMk_space (h.2 k))⟩

theorem isDiffAt_prod {f : M → WithLp 2 (V × V')} :
    (F.prod F').IsDiffAt f x ↔
      F.IsDiffAt (fun x => (f x).fst) x ∧ F'.IsDiffAt (fun x => (f x).snd) x :=
  ⟨fun h => ⟨(fstL 2 ℝ V V').differentiable.comp_mdifferentiableAt h,
    (sndL 2 ℝ V V').differentiable.comp_mdifferentiableAt h⟩,
    fun h => (contDiff_toLp.differentiable (by simp)).comp_mdifferentiableAt
      (h.1.prodMk_space h.2)⟩

/-- **The derivative of a pair of sections.** -/
theorem deriv_prod {f : M → WithLp 2 (V × V')} (hf : (F.prod F').IsDiffAt f x) (i : Fin n) :
    (F.prod F').deriv i f x =
      toLp 2 (F.deriv i (fun y => (f y).fst) x, F'.deriv i (fun y => (f y).snd) x) := by
  obtain ⟨h, h'⟩ := isDiffAt_prod.1 hf
  exact congrArg (fun v => ((F.prod F').turn (T.index x) x).symm (v + _)) (frameDeriv_toLp h h' i)

end FurtherProofs.InstantonKnot.MetricBundle
