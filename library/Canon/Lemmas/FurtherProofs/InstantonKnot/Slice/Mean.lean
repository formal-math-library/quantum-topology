/-
Rules for limits in the mean.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.LocalJet
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TailAverages
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Limits in the mean

Limits in the mean are unique, preserve closed conditions on the values, and are compatible with
products: with a bounded function, and with a bounded sequence whose convex combinations converge.

## Main results

* `FurtherProofs.InstantonKnot.convergesInMean_top_bilin`: products with a bounded function.
* `FurtherProofs.InstantonKnot.convergesInMean_tailSum_bilin`: products with a bounded sequence.
* `FurtherProofs.InstantonKnot.convergesInMean_piLp`: limits of forms.
-/

open scoped Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP

namespace FurtherProofs.InstantonKnot

variable {X V : Type*} [MeasurableSpace X] {ν : Measure X} [NormedAddCommGroup V]

/-- Limits in the mean are unique, also with different exponents. -/
theorem ae_eq_of_convergesInMean {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0) {F : ℕ → X → V}
    {f g : X → V} (hf : ConvergesInMean p ν F f) (hg : ConvergesInMean q ν F g) : f =ᵐ[ν] g :=
  tendstoInMeasure_ae_unique
    (tendstoInMeasure_of_tendsto_eLpNorm hp (fun k => (hf.1 k).1) hf.2.1.1 hf.2.2)
    (tendstoInMeasure_of_tendsto_eLpNorm hq (fun k => (hg.1 k).1) hg.2.1.1 hg.2.2)

/-- A limit in the mean of functions with values in a closed set has values in this set. -/
theorem ae_mem_of_convergesInMean {p : ℝ≥0∞} (hp : p ≠ 0) {F : ℕ → X → V} {f : X → V}
    (h : ConvergesInMean p ν F f) {S : Set V} (hS : IsClosed S) (hF : ∀ k x, F k x ∈ S) :
    ∀ᵐ x ∂ν, f x ∈ S := by
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp (fun k => (h.1 k).1) h.2.1.1
    h.2.2).exists_seq_tendsto_ae
  filter_upwards [hφ] with x hx
  exact hS.mem_of_tendsto hx (Eventually.of_forall fun k => hF _ x)

/-- Convergence in the mean of functions which vanish outside a set. -/
theorem _root_.Manifold.ConvergesInMean.of_restrict {p : ℝ≥0∞} {K : Set X}
    (hK : MeasurableSet K) {v : ℕ → X → V} {f : X → V} (h : ConvergesInMean p (ν.restrict K) v f)
    (hv : ∀ k, ∀ x ∉ K, v k x = 0) (hf : ∀ x ∉ K, f x = 0) : ConvergesInMean p ν v f := by
  have h1 : ∀ {a : X → V}, (∀ x ∉ K, a x = 0) → K.indicator a = a := fun ha =>
    indicator_eq_self.2 fun x hx => by_contra fun h => hx (ha x h)
  have h2 : ∀ {a : X → V}, (∀ x ∉ K, a x = 0) → MemLp a p (ν.restrict K) → MemLp a p ν :=
    fun {a} ha hm => by rwa [← h1 ha, memLp_indicator_iff_restrict hK]
  refine ⟨fun k => h2 (hv k) (h.1 k), h2 hf h.2.1, h.2.2.congr fun k => ?_⟩
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK, h1 fun x hx => by
    rw [Pi.sub_apply, hv k x hx, hf x hx, sub_zero]]

/-- A sequence of forms converges if its components do. -/
theorem convergesInMean_piLp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a : ℕ → X → PiLp 2 fun _ : Fin n => V} {b : X → PiLp 2 fun _ : Fin n => V}
    (h : ∀ i, ConvergesInMean p ν (fun k x => a k x i) fun x => b x i) :
    ConvergesInMean p ν a b := by
  refine ⟨fun k => memLp_piLp_iff.2 fun i => (h i).1 k, memLp_piLp_iff.2 fun i => (h i).2.1, ?_⟩
  have h1 : Tendsto (fun k => ∑ i, eLpNorm ((fun x => a k x i) - fun x => b x i) p ν) atTop
      (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => (h i).2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
    fun k => ?_
  refine le_trans (eLpNorm_mono_real (g := ∑ i, fun x => ‖a k x i - b x i‖) fun x => ?_)
    ((eLpNorm_sum_le (fun i _ => (((h i).1 k).sub (h i).2.1).1.norm) Fact.out).trans
      (Finset.sum_le_sum fun i _ => (eLpNorm_norm _).le))
  rw [PiLp.norm_eq_of_L2, Finset.sum_apply]
  exact (Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _)).trans_eq
    (Real.sqrt_sq (Finset.sum_nonneg fun i _ => norm_nonneg _))

variable {V' W : Type*} [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Products with an essentially bounded function preserve convergence in the mean. -/
theorem convergesInMean_top_bilin (B : V →L[ℝ] V' →L[ℝ] W) {a : X → V}
    (ha : MemLp a ∞ ν) {p : ℝ≥0∞} {F : ℕ → X → V'} {f : X → V'} (hF : ConvergesInMean p ν F f) :
    ConvergesInMean p ν (fun k x => B (a x) (F k x)) fun x => B (a x) (f x) := by
  have hle : ∀ {g : X → V'}, AEStronglyMeasurable g ν →
      eLpNorm (fun x => B (a x) (g x)) p ν ≤ ‖B‖ₑ * eLpNorm a ∞ ν * eLpNorm g p ν := fun hg =>
    eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (r := p) (p := ∞) (q := p) ha.1 hg
      (fun v w => B v w) ‖B‖₊ (ae_of_all _ fun x => B.le_opNorm₂ _ _)
  have hC : ‖B‖ₑ * eLpNorm a ∞ ν ≠ ⊤ := ENNReal.mul_ne_top enorm_ne_top ha.2.ne
  have hm : ∀ {g : X → V'}, MemLp g p ν → MemLp (fun x => B (a x) (g x)) p ν := fun hg =>
    ⟨B.aestronglyMeasurable_comp₂ ha.1 hg.1,
      (hle hg.1).trans_lt (ENNReal.mul_lt_top hC.lt_top hg.2)⟩
  refine ⟨fun k => hm (hF.1 k), hm hF.2.1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul hF.2.2 (Or.inr hC)) (fun _ => zero_le) fun k => ?_
  refine le_trans (le_of_eq (congrArg (eLpNorm · p ν) (funext fun x => ?_)))
    (hle ((hF.1 k).sub hF.2.1).1)
  simp

/-- The products of a sequence which converges in the mean with a bounded sequence whose convex
combinations converge. -/
theorem convergesInMean_tailSum_bilin (B : V →L[ℝ] V' →L[ℝ] W) {u : ℕ → X → V} {v : X → V}
    (hu : ConvergesInMean 2 ν u v) {b : ℕ → X → V'} {p : X → V'} (hb : ∀ k, MemLp (b k) 2 ν)
    {R : ℝ≥0} (hR : ∀ k, eLpNorm (b k) 2 ν ≤ R) {w : ℕ → ℕ →₀ ℝ} (hw : ∀ n, IsTailWeight n (w n))
    (hp : ConvergesInMean 2 ν (fun n x => (w n).sum fun k a => a • b k x) p) :
    ConvergesInMean 1 ν (fun n x => (w n).sum fun k a => a • B (u k x) (b k x))
      fun x => B (v x) (p x) := by
  have hle : ∀ k, eLpNorm (fun x => B (u k x - v x) (b k x)) 1 ν ≤
      ‖B‖ₑ * eLpNorm (u k - v) 2 ν * R := fun k => by
    refine (eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (r := 1) (p := 2) (q := 2) ((hu.1 k).sub
      hu.2.1).1 (hb k).1 (fun a c => B a c) ‖B‖₊ (ae_of_all _ fun x => B.le_opNorm₂ _ _)).trans ?_
    gcongr
    · rfl
    · exact hR k
  have hnull : ConvergesInMean 1 ν (fun k x => B (u k x - v x) (b k x)) 0 := by
    refine ⟨fun k => ⟨B.aestronglyMeasurable_comp₂ ((hu.1 k).sub hu.2.1).1 (hb k).1,
      (hle k).trans_lt ?_⟩, MemLp.zero, ?_⟩
    · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top enorm_lt_top ((hu.1 k).sub hu.2.1).2)
        ENNReal.coe_lt_top
    · simp only [sub_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hle
      simpa using ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul hu.2.2
        (Or.inr enorm_ne_top)) (Or.inr (ENNReal.coe_ne_top (r := R)))
  refine ((convergesInMean_tailSum hnull hw).add (convergesInMean_one_bilin B (.const hu.2.1)
    hp)).congr (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => by simp)
  simp only [Finsupp.sum, map_sum, map_smul, map_sub, _root_.sub_apply, Pi.add_apply,
    ← Finset.sum_add_distrib, ← smul_add, sub_add_cancel]

end FurtherProofs.InstantonKnot
