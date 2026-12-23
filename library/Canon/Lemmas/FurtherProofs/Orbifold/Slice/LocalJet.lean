/-
Sections of class `L²_1` on the compact sets of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LocalJet
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CompactVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable

/-!
# Sections of local class `L²_1`

A section of a metric bundle is of class `L²_1` on compact sets if it is a limit of smooth sections
in `L²` on all compact sets, together with the covariant derivatives.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet F f g`: the section `f` is of local class
  `L²_1`, and its covariant derivative is the form `g`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.of_convergesLocally`: the class is closed.
* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.of_bounded`: it is enough that the
  derivatives converge in `L¹` if they are bounded in `L²`.
* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.comp_proj`: the section on the manifold.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set MeasureTheory Filter FurtherProofs.PropertyP
open FurtherProofs.InstantonKnot (ae_eq_of_convergesInMean exists_tailSum_convergesInMean_forall)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The components of a sum with weights. -/
private theorem map_finsuppSum_proj {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (w : ℕ →₀ ℝ) (b : ℕ → PiLp 2 fun _ : Fin n => V) (i : Fin n) :
    (w.sum fun k c => c • b k) i = w.sum fun k c => c • b k i :=
  map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i) _ _

namespace MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  [MeasurableSpace X] [BorelSpace X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

omit [InnerProductSpace ℝ V] in
/-- Sequences which converge in the mean on a set of the orbifold do so on a set over it. -/
theorem _root_.FurtherProofs.Orbifold.MetricFrame.convergesInMean_comp_proj {K : Set X}
    {L : Set (Cover I X)} {C : ℝ≥0} {p : ℝ≥0∞} {u : ℕ → X → V} {v : X → V} (hC : 1 ≤ C)
    (h : (T.cover.volume.restrict L).map proj ≤ (C : ℝ≥0∞) • T.volume.restrict K) (hp : 1 ≤ p)
    (hu : Manifold.ConvergesInMean p (T.volume.restrict K) u v) :
    Manifold.ConvergesInMean p (T.cover.volume.restrict L) (fun k => u k ∘ proj) (v ∘ proj) := by
  obtain ⟨h1, h2, h3⟩ := hu
  refine ⟨fun k => MetricFrame.memLp_comp_proj hC h hp (h1 k),
    MetricFrame.memLp_comp_proj hC h hp h2, ?_⟩
  have h4 := ENNReal.Tendsto.const_mul h3 (Or.inr (ENNReal.coe_ne_top (r := C)))
  rw [mul_zero] at h4
  have h5 (k : ℕ) := MetricFrame.eLpNorm_comp_proj_le (g := u k - v) hC h hp ((h1 k).sub h2).1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h4 (fun _ => zero_le) h5

/-- The section `f` is of class `L²_1` on compact sets, with covariant derivative `g`. -/
def IsLocalJet (F : MetricBundle T V) (f : X → V) (g : X → PiLp 2 fun _ : Fin n => V) : Prop :=
  ∃ w : ℕ → X → V, (∀ k, F.IsSmooth (w k)) ∧ ConvergesLocally 2 T.volume w f ∧
    ∀ i, ConvergesLocally 2 T.volume (fun k => F.deriv i (w k)) fun x => g x i

variable {F : MetricBundle T V} {f f' : X → V} {g g' : X → PiLp 2 fun _ : Fin n => V}

/-- Smooth sections. -/
theorem IsSmooth.isLocalJet [I.Boundaryless] [FiniteDimensional ℝ V] [T2Space X]
    (hf : F.IsSmooth f) : F.IsLocalJet f fun x => WithLp.toLp 2 fun i => F.deriv i f x :=
  ⟨fun _ => f, fun _ => hf, fun _ hK => .const (hf.memLp_restrict 2 hK),
    fun i _ hK => .const (hf.memLp_deriv_restrict 2 i hK)⟩

namespace IsLocalJet

theorem congr (h : F.IsLocalJet f g) (hf : f =ᵐ[T.volume] f') (hg : g =ᵐ[T.volume] g') :
    F.IsLocalJet f' g' := by
  obtain ⟨w, hw, h1, h2⟩ := h
  exact ⟨w, hw, fun K hK => (h1 K hK).congr (fun _ => ae_eq_refl _) (ae_restrict_of_ae hf),
    fun i K hK => (h2 i K hK).congr (fun _ => ae_eq_refl _)
      (ae_restrict_of_ae (hg.mono fun x hx => congrArg (fun v => v i) hx))⟩

theorem memLp (h : F.IsLocalJet f g) {K : Set X} (hK : IsCompact K) :
    MemLp f 2 (T.volume.restrict K) := by
  obtain ⟨w, -, h1, -⟩ := h
  exact (h1 K hK).2.1

theorem memLp_deriv (h : F.IsLocalJet f g) {K : Set X} (hK : IsCompact K) :
    MemLp g 2 (T.volume.restrict K) := by
  obtain ⟨w, -, -, h2⟩ := h
  exact memLp_piLp_iff.2 fun i => (h2 i K hK).2.1

omit [InnerProductSpace ℝ V] in
/-- A sequence which is near a convergent one on larger and larger compact sets. -/
private theorem convergesLocally_of_near (K : CompactExhaustion X) {u w : ℕ → X → V}
    (hu : ConvergesLocally 2 T.volume u f)
    (hw : ∀ k (L : Set X), IsCompact L → MemLp (w k) 2 (T.volume.restrict L))
    (h : ∀ k : ℕ, eLpNorm (w k - u k) 2 (T.volume.restrict (K k)) ≤ (k + 1 : ℝ≥0∞)⁻¹) :
    ConvergesLocally 2 T.volume w f := fun L hL => by
  obtain ⟨h1, h2, h3⟩ := hu L hL
  refine ⟨fun k => hw k L hL, h2, ?_⟩
  obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hL
  have hlim : Tendsto (fun k : ℕ => (k + 1 : ℝ≥0∞)⁻¹ + eLpNorm (u k - f) 2 (T.volume.restrict L))
      atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  have hLk : L ⊆ K k := hN.trans (K.subset hk)
  have h4 := eLpNorm_add_le (p := 2) ((hw k L hL).sub (h1 k)).1 ((h1 k).sub h2).1 one_le_two
  rw [sub_add_sub_cancel] at h4
  exact h4.trans (add_le_add ((eLpNorm_mono_measure _ (Measure.restrict_mono hLk le_rfl)).trans
    (h k)) le_rfl)

/-- **The class is closed.** -/
theorem of_convergesLocally [I.Boundaryless] [T2Space X]
    {u : ℕ → X → V} {a : ℕ → X → PiLp 2 fun _ : Fin n => V} (h : ∀ k, F.IsLocalJet (u k) (a k))
    (hu : ConvergesLocally 2 T.volume u f)
    (ha : ∀ i, ConvergesLocally 2 T.volume (fun k x => a k x i) fun x => g x i) :
    F.IsLocalJet f g := by
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  have : SigmaCompactSpace X := sigmaCompactSpace_quotient I X
  let K : CompactExhaustion X := default
  have hstep : ∀ k : ℕ, ∃ w : X → V, F.IsSmooth w ∧
      (∀ L : Set X, IsCompact L → MemLp w 2 (T.volume.restrict L) ∧
        ∀ i, MemLp (F.deriv i w) 2 (T.volume.restrict L)) ∧
      eLpNorm (w - u k) 2 (T.volume.restrict (K k)) ≤ (k + 1 : ℝ≥0∞)⁻¹ ∧
      ∀ i, eLpNorm (F.deriv i w - fun x => a k x i) 2 (T.volume.restrict (K k)) ≤
        (k + 1 : ℝ≥0∞)⁻¹ := fun k => by
    obtain ⟨w, hw, h1, h2⟩ := h k
    have hpos : (0 : ℝ≥0∞) < (k + 1 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.2 (by simp)
    obtain ⟨m, hm1, hm2⟩ := (((h1 _ (K.isCompact k)).2.2.eventually (ge_mem_nhds hpos)).and
      (eventually_all.2 fun i => (h2 i _ (K.isCompact k)).2.2.eventually (ge_mem_nhds hpos))).exists
    exact ⟨w m, hw m, fun L hL => ⟨(h1 L hL).1 m, fun i => (h2 i L hL).1 m⟩, hm1, hm2⟩
  choose w hw hwL hw1 hw2 using hstep
  exact ⟨w, hw, convergesLocally_of_near K hu (fun k L hL => (hwL k L hL).1) hw1, fun i =>
    convergesLocally_of_near K (ha i) (fun k L hL => (hwL k L hL).2 i) fun k => hw2 k i⟩

/-- Sums of sections. -/
theorem add (h : F.IsLocalJet f g) (h' : F.IsLocalJet f' g') :
    F.IsLocalJet (fun x => f x + f' x) fun x => g x + g' x := by
  obtain ⟨w, hw, h1, h2⟩ := h
  obtain ⟨w', hw', h1', h2'⟩ := h'
  refine ⟨fun k x => w k x + w' k x, fun k => (hw k).add (hw' k), fun K hK =>
    (h1 K hK).add (h1' K hK), fun i K hK => ?_⟩
  refine ((h2 i K hK).add (h2' i K hK)).congr (fun k => ae_of_all _ fun x => ?_) (ae_eq_refl _)
  exact (deriv_add ((hw k).isDiffAt x) ((hw' k).isDiffAt x)).symm

variable [FiniteDimensional ℝ V]

/-- Multiples of sections. -/
theorem const_smul (h : F.IsLocalJet f g) (c : ℝ) :
    F.IsLocalJet (fun x => c • f x) fun x => c • g x := by
  obtain ⟨w, hw, h1, h2⟩ := h
  refine ⟨fun k x => c • w k x, fun k => (hw k).const_smul c, fun K hK =>
    (h1 K hK).clm (c • ContinuousLinearMap.id ℝ V), fun i K hK => ?_⟩
  refine ((h2 i K hK).clm (c • ContinuousLinearMap.id ℝ V)).congr
    (fun k => ae_of_all _ fun x => ?_) (ae_eq_refl _)
  exact (deriv_const_smul ((hw k).isDiffAt x) c).symm

variable {u : ℕ → X → V} {a : ℕ → X → PiLp 2 fun _ : Fin n => V}
  (h : ∀ k, F.IsLocalJet (u k) (a k))
include h

/-- Sums with weights. -/
theorem finsuppSum (w : ℕ →₀ ℝ) :
    F.IsLocalJet (fun x => w.sum fun k c => c • u k x) fun x => w.sum fun k c => c • a k x := by
  unfold Finsupp.sum
  induction w.support using Finset.induction_on with
  | empty =>
    exact ((h 0).const_smul 0).congr (ae_of_all _ fun x => by simp) (ae_of_all _ fun x => by simp)
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact ((h k).const_smul _).add ih

/-- **Weak limits**: it is enough that the derivatives converge in `L¹` on compact sets, if they are
bounded in `L²`. -/
theorem of_bounded [I.Boundaryless] [T2Space X]
    (hu : ConvergesLocally 2 T.volume u f)
    (ha : ∀ i, ConvergesLocally 1 T.volume (fun k x => a k x i) fun x => g x i)
    (hb : ∀ K : Set X, IsCompact K → ∃ C : ℝ≥0, ∀ k, eLpNorm (a k) 2 (T.volume.restrict K) ≤ C) :
    F.IsLocalJet f g := by
  have : LocallyCompactSpace X := locallyCompactSpace_quotient I X
  have : SigmaCompactSpace X := sigmaCompactSpace_quotient I X
  let K : CompactExhaustion X := default
  choose R hR using fun j => hb (K j) (K.isCompact j)
  obtain ⟨w, p, hw, hp⟩ := exists_tailSum_convergesInMean_forall
    (ν := fun j => T.volume.restrict (K j)) (fun j k => (h k).memLp_deriv (K.isCompact j)) hR
  have hpg : ∀ j, p j =ᵐ[T.volume.restrict (K j)] g := fun j => by
    have h1 : ∀ i, ∀ᵐ x ∂T.volume.restrict (K j), p j x i = g x i := fun i =>
      ae_eq_of_convergesInMean two_ne_zero one_ne_zero
        ((hp j).clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i))
        ((convergesInMean_tailSum (ha i _ (K.isCompact j)) hw).congr
          (fun k => ae_of_all _ fun x => (map_finsuppSum_proj (w k) (fun m => a m x) i).symm)
          (ae_eq_refl _))
    filter_upwards [ae_all_iff.2 h1] with x hx
    exact PiLp.ext hx
  refine of_convergesLocally (fun k => finsuppSum h (w k))
    (fun L hL => convergesInMean_tailSum (hu L hL) hw) fun i L hL => ?_
  obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hL
  have h1 := ((hp N).congr (fun _ => ae_eq_refl _) (hpg N)).clm
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i)
  exact ⟨fun k => (h1.1 k).mono_measure (Measure.restrict_mono hN le_rfl),
    h1.2.1.mono_measure (Measure.restrict_mono hN le_rfl),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1.2.2 (fun _ => zero_le)
      fun k => eLpNorm_mono_measure _ (Measure.restrict_mono hN le_rfl)⟩

omit h in
/-- **Sections of local class `L²_1` on the manifold.** -/
theorem comp_proj [I.Boundaryless] (h : F.IsLocalJet f g) :
    F.cover.IsLocalJet (f ∘ proj) (g ∘ proj) := by
  obtain ⟨w, hw, h1, h2⟩ := h
  have key {u : ℕ → X → V} {v : X → V} (h : ConvergesLocally 2 T.volume u v) :
      ConvergesLocally 2 T.cover.volume (fun k => u k ∘ proj) (v ∘ proj) := fun L hL => by
    obtain ⟨C, hC1, hC⟩ := T.exists_map_restrict_le hL
    exact MetricFrame.convergesInMean_comp_proj hC1 hC one_le_two (h _ (hL.image continuous_proj))
  refine ⟨fun k => w k ∘ proj, hw, key h1, fun i => ?_⟩
  simp only [← (hw _).deriv_comp_proj]
  exact key (h2 i)

end IsLocalJet

end MetricBundle

end FurtherProofs.Orbifold
