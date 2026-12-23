/-
Sections of a product of two line bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Deriv
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineBundle

/-!
# Sections of a product of line bundles

A section of the product of two line bundles is a section of each of them along the factors of the
base, with the same derivatives.  The products of sections of the two bundles are sections.

## Main results

* `FurtherProofs.InstantonKnot.LineBundle.deriv_prod_castAdd`,
  `FurtherProofs.InstantonKnot.LineBundle.deriv_prod_natAdd`: the derivatives along the factors.
* `FurtherProofs.InstantonKnot.LineBundle.isSmooth_prod_mul`: products of sections.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.LineBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {m n : ℕ} {T : MetricFrame I M m}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T' : MetricFrame I' N n} (L : LineBundle T) (L' : LineBundle T')
  {f : M × N → ℂ}

private theorem read_prod (k : (T.prod T').Index) (f : M × N → ℂ) (p : M × N) :
    (L.prod L').toMetricBundle.read k f p =
      (L'.phase k.2 p.2 : Circle) * L.toMetricBundle.read k.1 (fun x => f (x, p.2)) p.1 ∧
    (L.prod L').toMetricBundle.read k f p =
      (L.phase k.1 p.1 : Circle) * L'.toMetricBundle.read k.2 (fun y => f (p.1, y)) p.2 := by
  simp only [MetricBundle.read, toMetricBundle, rotation_apply, prod, Circle.coe_mul]
  constructor <;> ring

/-- Along the first factor a smooth section is smooth. -/
theorem isSmooth_left (hf : (L.prod L').toMetricBundle.IsSmooth f) (y : N) :
    L.toMetricBundle.IsSmooth fun x => f (x, y) := fun k => by
  have hy := T'.mem_source_index y
  have h1 : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => ((L'.phase (T'.index y) y : Circle) : ℂ)⁻¹ *
      (L.prod L').toMetricBundle.read (k, T'.index y) f (x, y)) (T.source k) :=
    ((ContinuousLinearMap.mul ℝ ℂ _).contMDiff.comp_contMDiffOn
      ((hf (k, T'.index y)).comp (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        fun x hx => ⟨hx, hy⟩))
  refine h1.congr fun x _ => ?_
  rw [(L.read_prod L' (k, T'.index y) f (x, y)).1, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

/-- Along the second factor a smooth section is smooth. -/
theorem isSmooth_right (hf : (L.prod L').toMetricBundle.IsSmooth f) (x : M) :
    L'.toMetricBundle.IsSmooth fun y => f (x, y) := fun k => by
  have hx := T.mem_source_index x
  have h1 : ContMDiffOn I' 𝓘(ℝ, ℂ) ∞ (fun y => ((L.phase (T.index x) x : Circle) : ℂ)⁻¹ *
      (L.prod L').toMetricBundle.read (T.index x, k) f (x, y)) (T'.source k) :=
    ((ContinuousLinearMap.mul ℝ ℂ _).contMDiff.comp_contMDiffOn
      ((hf (T.index x, k)).comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
        fun y hy => ⟨hx, hy⟩))
  refine h1.congr fun y _ => ?_
  rw [(L.read_prod L' (T.index x, k) f (x, y)).2, inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]

/-- **Products of smooth sections** are smooth. -/
theorem isSmooth_prod_mul {g : M → ℂ} {h : N → ℂ} (hg : L.toMetricBundle.IsSmooth g)
    (hh : L'.toMetricBundle.IsSmooth h) :
    (L.prod L').toMetricBundle.IsSmooth fun p => g p.1 * h p.2 := fun k => by
  have h1 : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.1 * z.2 := contDiff_mul
  refine (h1.contMDiff.comp_contMDiffOn (((hg k.1).comp contMDiff_fst.contMDiffOn
    fun p hp => hp.1).prodMk_space ((hh k.2).comp contMDiff_snd.contMDiffOn
      fun p hp => hp.2))).congr fun p _ => ?_
  simp only [MetricBundle.read, toMetricBundle, rotation_apply, prod, Circle.coe_mul,
    Function.comp_apply]
  ring

/-- **The derivatives along the first factor.** -/
theorem deriv_prod_castAdd (hf : (L.prod L').toMetricBundle.IsSmooth f) (i : Fin m) (p : M × N) :
    (L.prod L').toMetricBundle.deriv (Fin.castAdd n i) f p =
      L.toMetricBundle.deriv i (fun x => f (x, p.2)) p.1 := by
  set k : (T.prod T').Index := (T.index p.1, T'.index p.2)
  have hk : p ∈ (T.prod T').source k := ⟨T.mem_source_index _, T'.mem_source_index _⟩
  have h1 := MetricBundle.turn_deriv hk (hf.isDiffAt p) (Fin.castAdd n i)
  have h2 := (L.isSmooth_left L' hf p.2).isDiffAt p.1
  have h3 := frameDeriv_productFrame_castAdd (e := T.frame) (e' := T'.frame)
    ((MetricBundle.isDiffAt_iff hk).1 (hf.isDiffAt p)) i
  have h4 := frameDeriv_clm_apply T.frame i (ContinuousLinearMap.mul ℝ ℂ
    (L'.phase k.2 p.2 : Circle)) ((MetricBundle.isDiffAt_iff hk.1).1 h2)
  apply ((L.prod L').toMetricBundle.turn k p).injective
  have h5 (z : ℂ) : (L.prod L').toMetricBundle.turn k p z =
      (L'.phase k.2 p.2 : Circle) * L.toMetricBundle.turn k.1 p.1 z :=
    (L.read_prod L' k (fun _ => z) p).1
  rw [h5 (L.toMetricBundle.deriv i _ _), MetricBundle.turn_deriv hk.1 h2, h1]
  have h6 : frameDeriv (T.prod T').frame (Fin.castAdd n i) ((L.prod L').toMetricBundle.read k f) p =
      (L'.phase k.2 p.2 : Circle) * frameDeriv T.frame i
        (L.toMetricBundle.read k.1 fun x => f (x, p.2)) p.1 := by
    refine h3.trans (Eq.trans (congrArg (fun g => frameDeriv T.frame i g p.1) ?_) h4)
    funext x
    exact (L.read_prod L' k f (x, p.2)).1
  rw [h6, (L.read_prod L' k f p).1]
  simp only [toMetricBundle, prod, Fin.append_left, LinearMap.smul_apply, LinearMap.mulLeft_apply,
    Complex.real_smul]
  ring

/-- **The derivatives along the second factor.** -/
theorem deriv_prod_natAdd (hf : (L.prod L').toMetricBundle.IsSmooth f) (i : Fin n) (p : M × N) :
    (L.prod L').toMetricBundle.deriv (Fin.natAdd m i) f p =
      L'.toMetricBundle.deriv i (fun y => f (p.1, y)) p.2 := by
  set k : (T.prod T').Index := (T.index p.1, T'.index p.2)
  have hk : p ∈ (T.prod T').source k := ⟨T.mem_source_index _, T'.mem_source_index _⟩
  have h1 := MetricBundle.turn_deriv hk (hf.isDiffAt p) (Fin.natAdd m i)
  have h2 := (L.isSmooth_right L' hf p.1).isDiffAt p.2
  have h3 := frameDeriv_productFrame_natAdd (e := T.frame) (e' := T'.frame)
    ((MetricBundle.isDiffAt_iff hk).1 (hf.isDiffAt p)) i
  have h4 := frameDeriv_clm_apply T'.frame i (ContinuousLinearMap.mul ℝ ℂ
    (L.phase k.1 p.1 : Circle)) ((MetricBundle.isDiffAt_iff hk.2).1 h2)
  apply ((L.prod L').toMetricBundle.turn k p).injective
  have h5 (z : ℂ) : (L.prod L').toMetricBundle.turn k p z =
      (L.phase k.1 p.1 : Circle) * L'.toMetricBundle.turn k.2 p.2 z :=
    (L.read_prod L' k (fun _ => z) p).2
  rw [h5 (L'.toMetricBundle.deriv i _ _), MetricBundle.turn_deriv hk.2 h2, h1]
  have h6 : frameDeriv (T.prod T').frame (Fin.natAdd m i) ((L.prod L').toMetricBundle.read k f) p =
      (L.phase k.1 p.1 : Circle) * frameDeriv T'.frame i
        (L'.toMetricBundle.read k.2 fun y => f (p.1, y)) p.2 := by
    refine h3.trans (Eq.trans (congrArg (fun g => frameDeriv T'.frame i g p.2) ?_) h4)
    funext y
    exact (L.read_prod L' k f (p.1, y)).2
  rw [h6, (L.read_prod L' k f p).2]
  simp only [toMetricBundle, prod, Fin.append_right, LinearMap.smul_apply, LinearMap.mulLeft_apply,
    Complex.real_smul]
  ring

end FurtherProofs.InstantonKnot.LineBundle
