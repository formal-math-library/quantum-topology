/-
Sobolev norms of all orders over orbifolds are closable.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Torsion
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Equation
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.OrderSize

/-!
# Sobolev norms are closable

Let a sequence of smooth sections over an orbifold tend to zero in square mean, and let it be a
Cauchy sequence in the norm of class `L²_m`.  Then it tends to zero in this norm.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.tendsto_eLpNorm_orderSize`
-/

open scoped ENNReal Topology
open Filter MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- The covariant derivative of a difference. -/
private theorem gradient_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {w v : X → V} (hw : F.IsSmooth w)
    (hv : F.IsSmooth v) : F.gradient (w - v) = F.gradient w - F.gradient v := funext fun x => by
  have h1 := gradient_add (hw.isDiffAt x) ((hv.const_smul (-1)).isDiffAt x)
  rw [gradient_const_smul (hv.isDiffAt x)] at h1
  simpa [sub_eq_add_neg, Pi.sub_def, Pi.add_def, Pi.neg_def] using h1

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]
  [T2Space X]

/-- The limit of the covariant derivatives of sections which tend to zero. -/
private theorem tendsto_eLpNorm_gradient {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {w : ℕ → X → V}
    (hw : ∀ k, F.IsSmooth (w k)) (h0 : Tendsto (fun k => eLpNorm (w k) 2 T.volume) atTop (𝓝 0))
    (hf : ∀ k, eLpNorm (w k) 2 T.volume ≠ ⊤ ∧ eLpNorm (F.gradient (w k)) 2 T.volume ≠ ⊤)
    (h : Tendsto (fun k : ℕ × ℕ => eLpNorm (F.gradient (w k.1) - F.gradient (w k.2)) 2 T.volume)
      atTop (𝓝 0)) : Tendsto (fun k => eLpNorm (F.gradient (w k)) 2 T.volume) atTop (𝓝 0) := by
  have h1 (k : ℕ) : MemLp (F.gradient (w k)) 2 T.volume :=
    ⟨(hw k).stronglyMeasurable_gradient.aestronglyMeasurable, (hf k).2.lt_top⟩
  have h2 (k : ℕ) : MemLp (w k) 2 T.volume :=
    ⟨(hw k).stronglyMeasurable.aestronglyMeasurable, (hf k).1.lt_top⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (u := fun k => (h1 k).toLp _)
    (cauchySeq_iff_tendsto_dist_atTop_0.2 (by
      simp only [dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h))
  have h3 : Manifold.ConvergesInMean 2 T.volume (fun k => F.gradient (w k)) g :=
    ⟨h1, Lp.memLp g, by
      rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at hg
      refine hg.congr fun k => eLpNorm_congr_ae ?_
      filter_upwards [(h1 k).coeFn_toLp] with x hx
      rw [Pi.sub_apply, Pi.sub_apply, hx]⟩
  have h4 : F.IsLocalJet 0 g := ⟨w, hw, Manifold.ConvergesInMean.convergesLocally
    ⟨h2, MemLp.zero, by simpa using h0⟩, fun i =>
      (h3.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i)).convergesLocally⟩
  have h6 := h3.2.2
  refine h6.congr fun k => eLpNorm_congr_ae ?_
  filter_upwards [h4.ae_eq isSmooth_zero.isLocalJet] with x hx
  have h7 : F.gradient 0 x = 0 := gradient_eq_zero_of_notMem_tsupport (by simp [tsupport])
  rw [Pi.sub_apply, show g x = 0 from hx.trans h7, sub_zero]

/-- **The norm of class `L²_m` is closable.** -/
theorem tendsto_eLpNorm_orderSize (m : ℕ) {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {w : ℕ → X → V}
    (hw : ∀ k, F.IsSmooth (w k)) (hf : ∀ k, eLpNorm (F.orderSize m (w k)) 2 T.volume ≠ ⊤)
    (h0 : Tendsto (fun k => eLpNorm (w k) 2 T.volume) atTop (𝓝 0))
    (h : Tendsto (fun k : ℕ × ℕ => eLpNorm (F.orderSize m (w k.1 - w k.2)) 2 T.volume) atTop
      (𝓝 0)) : Tendsto (fun k => eLpNorm (F.orderSize m (w k)) 2 T.volume) atTop (𝓝 0) := by
  induction m generalizing V with
  | zero => exact h0
  | succ m ih =>
    have h1 (f : X → V) : eLpNorm f 2 T.volume ≤ eLpNorm (F.orderSize (m + 1) f) 2 T.volume :=
      eLpNorm_mono_enorm fun x => le_self_add
    have h2 (f : X → V) : eLpNorm (F.forms.orderSize m (F.gradient f)) 2 T.volume ≤
        eLpNorm (F.orderSize (m + 1) f) 2 T.volume := eLpNorm_mono_enorm fun x => le_add_self
    have h3 (f : X → V) : eLpNorm (F.gradient f) 2 T.volume ≤
        eLpNorm (F.orderSize (m + 1) f) 2 T.volume := (eLpNorm_mono_enorm fun x =>
          F.forms.enorm_le_orderSize m (F.gradient f) x).trans (h2 f)
    have hs (k : ℕ × ℕ) := gradient_sub (hw k.1) (hw k.2)
    have h4 := ih (fun k => isSmooth_gradient (hw k)) (fun k => ne_top_of_le_ne_top (hf k) (h2 _))
      (tendsto_eLpNorm_gradient hw h0 (fun k => ⟨ne_top_of_le_ne_top (hf k) (h1 _),
        ne_top_of_le_ne_top (hf k) (h3 _)⟩) (tendsto_of_tendsto_of_tendsto_of_le_of_le
          tendsto_const_nhds h (fun _ => zero_le) fun k => hs k ▸ h3 _))
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
        fun k => hs k ▸ h2 _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h0.add h4) (fun _ => zero_le) fun k => ?_
    exact (eLpNorm_add_le (hw k).stronglyMeasurable.enorm.aestronglyMeasurable
      (measurable_orderSize m (isSmooth_gradient (hw k))).aestronglyMeasurable one_le_two).trans
        (add_le_add_left (eLpNorm_enorm _).le _)

end FurtherProofs.Orbifold.MetricBundle
