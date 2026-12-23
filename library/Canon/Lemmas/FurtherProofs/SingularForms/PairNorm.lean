/-
The Sobolev norms of pairs over the three-sphere with a link.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.CriticalPoints
import Canon.Lemmas.FurtherNotions.ProductSolutions.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.SingularCobordism.SobolevNorm
import Canon.Lemmas.FurtherProofs.SingularForms.CylinderCobordism

/-!
# Sobolev norms over the three-sphere with a link

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  The Sobolev
norms of a pair of a function and a one-form over the complement of the link and an arc are those of
its section over the orbifold, up to constants.

## Main results

* `FurtherProofs.Orbifold.IsSphere.pairNormSq_le`,
  `FurtherProofs.Orbifold.IsSphere.lintegral_orderSize_le`: the norms of all orders.
* `FurtherProofs.Orbifold.IsSphere.pairNormSq_zero`: the norm in `L²`.
-/

open scoped Manifold ContDiff Quaternion ENNReal
open SingularInstanton MeasureTheory Set
open FurtherProofs.InstantonKnot (IsSmoothOver component consForm readPair readPath_productGram)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T}
  {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]}
  {f : X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])} {u : Pair}

/-- A section which does not depend on the time is a one-form over the cylinder. -/
private theorem isSmooth_consForm (hf : (F.prod F.forms).IsSmooth f) :
    F.cylinder.forms.IsSmooth fun p : ℝ × X => consForm 3 ℍ[ℝ] (f p.2) :=
  F.isParallel_consForm.isSmooth (f := fun p : ℝ × X => f p.2)
    (InstantonKnot.MetricBundle.IsSmooth.comp_snd hf)

private theorem orderSize_consForm (hf : (F.prod F.forms).IsSmooth f) (m : ℕ) (p : ℝ × X) :
    F.cylinder.forms.orderSize m (fun p => consForm 3 ℍ[ℝ] (f p.2)) p =
      (F.prod F.forms).orderSize m f p.2 := by
  rw [← MetricBundle.orderSize_cylinder _ m hf p]
  refine le_antisymm (F.isParallel_consForm.orderSize_le (f := fun p : ℝ × X => f p.2)
    (fun v => ((consForm 3 ℍ[ℝ]).norm_map v).le) m
      (InstantonKnot.MetricBundle.IsSmooth.comp_snd hf) p) ?_
  refine (congrArg (fun g => (F.prod F.forms).cylinder.orderSize m g p) (funext fun q =>
    ((consForm 3 ℍ[ℝ]).symm_apply_apply (f q.2)).symm)).trans_le ?_
  exact F.isParallel_consForm.symm.orderSize_le
    (fun v => ((consForm 3 ℍ[ℝ]).symm.norm_map v).le) m (isSmooth_consForm hf) p

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- The norm over the interval. -/
private theorem setLIntegral_eq [SFinite T.volume] (hf : (F.prod F.forms).IsSmooth f) (m : ℕ) :
    ∫⁻ p in {p : ℝ × X | (Prod.map id r p).1 ∈ Icc (0 : ℝ) 1}, F.cylinder.forms.orderSize m
      (fun p => consForm 3 ℍ[ℝ] (f p.2)) p ^ 2 ∂T.cylinder.volume =
        ∫⁻ x, (F.prod F.forms).orderSize m f x ^ 2 ∂T.volume := by
  have h1 : {p : ℝ × X | (Prod.map id r p).1 ∈ Icc (0 : ℝ) 1} = Icc 0 1 ×ˢ univ := by
    ext p
    simp
  have h2 := (MetricBundle.measurable_orderSize m hf).pow_const 2
  simp only [orderSize_consForm hf]
  rw [h1, T.volume_cylinder, ← Measure.prod_restrict]
  refine (lintegral_prod _ (h2.comp measurable_snd).aemeasurable).trans ?_
  simp

variable [SFinite T.volume] (h : IsSphere V G A₀ R F r) (hf : (F.prod F.forms).IsSmooth f)
  (e : ∀ x, r x ∈ V → f x = readPair R r u x)
include h hf e

omit [MeasurableSpace X] [BorelSpace X] [SFinite T.volume] in
/-- The components of the pair as a one-form over the cylinder. -/
private theorem isSmoothOver_component (μ : Fin 4) :
    IsSmoothOver (fun _ => V) (component (fun _ => u) μ) := by
  obtain ⟨h1, h2⟩ := h.smoothOn_ofSection hf
  have h3 {q : ℍ[ℝ]} (hq : q ∈ V) := h.ofSection_toSection (F := F) u hq
  rw [h.toSection_eq hf e] at h3
  exact μ.cases ((h1.comp contDiff_snd.contDiffOn fun _ hq => hq).congr
    fun _ hq => (h3 hq).1.symm) fun a => ((h2 a).comp contDiff_snd.contDiffOn
      fun _ hq => hq).congr fun _ hq => ((h3 hq).2 a).symm

/-- **The norms.** -/
theorem pairNormSq_le (m : ℕ) : pairNormSq V G A₀ m u ≤
    ∫⁻ x, (F.prod F.forms).orderSize m f x ^ 2 ∂T.volume := by
  rw [← setLIntegral_eq hf m (r := r)]
  exact (Supplements.isCobordism_cylinder h).sobolevNormSq_sep_le (isSmooth_consForm hf)
    (h.isSmoothOver_component hf e) (fun p hp => by rw [readPath_productGram, e _ hp]) m
      measurableSet_Icc

theorem lintegral_orderSize_le (m : ℕ) : ∫⁻ x, (F.prod F.forms).orderSize m f x ^ 2 ∂T.volume ≤
    (m + 1) * pairNormSq V G A₀ m u := by
  rw [← setLIntegral_eq hf m (r := r)]
  exact (Supplements.isCobordism_cylinder h).setLIntegral_orderSize_le (isSmooth_consForm hf)
    (h.isSmoothOver_component hf e) (fun p hp => by rw [readPath_productGram, e _ hp]) m
      measurableSet_Icc

theorem pairNormSq_zero : pairNormSq V G A₀ 0 u = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂T.volume :=
  le_antisymm (h.pairNormSq_le hf e 0) ((h.lintegral_orderSize_le hf e 0).trans_eq (by simp))

end FurtherProofs.Orbifold.IsSphere
