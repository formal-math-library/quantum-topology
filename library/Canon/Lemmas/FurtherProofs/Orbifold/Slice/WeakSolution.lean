/-
Weak solutions of systems of first order between metric bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Difference
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.WeakSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Green
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Push

/-!
# Weak solutions of systems of first order over orbifolds

The equation `∑ i, γ i (∇ i f) = h`, with a parallel symbol `γ`, has a weak form in which all
derivatives fall on a test section.  It passes to limits in the mean of order one on compact sets.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsWeakSolution F' γ f h`: the weak form.

## Main results

* `FurtherProofs.Orbifold.IsParallelSymbol.isWeakSolution`: smooth sections.
* `FurtherProofs.Orbifold.MetricBundle.IsWeakSolution.of_convergesLocally`: limits.
* `FurtherProofs.Orbifold.MetricBundle.IsWeakSolution.comp_proj`: weak solutions on the manifold.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (tendsto_integral_bilin)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {γ : Fin n → V →L[ℝ] W} {F : MetricBundle T V} {F' : MetricBundle T W} {f f' : X → V}
  {h h' : X → W}

/-- The section `f` solves the equation `∑ i, γ i (∇ i f) = h` in the weak sense. -/
def MetricBundle.IsWeakSolution (F' : MetricBundle T W) (γ : Fin n → V →L[ℝ] W) (f : X → V)
    (h : X → W) : Prop :=
  ∀ ψ : X → W, F'.IsSmooth ψ → HasCompactSupport ψ →
    ∫ x, ⟪h x, ψ x⟫ ∂T.volume = -∫ x, ∑ i, ⟪γ i (f x), F'.deriv i ψ x⟫ ∂T.volume

/-- **Smooth sections.** -/
theorem IsParallelSymbol.isWeakSolution [I.Boundaryless] [T2Space X] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] (hγ : IsParallelSymbol F F' γ) (hf : F.IsSmooth f) :
    F'.IsWeakSolution γ f fun x => ∑ i, γ i (F.deriv i f x) :=
  fun ψ hψ hc => by
    simp only [hγ.integral_inner hf hψ (.inr hc), inner_sum,
      ContinuousLinearMap.adjoint_inner_right]

namespace MetricBundle

/-- Sections which agree almost everywhere. -/
theorem IsWeakSolution.congr (hfh : F'.IsWeakSolution γ f h) (hf : f =ᵐ[T.volume] f')
    (hh : h =ᵐ[T.volume] h') : F'.IsWeakSolution γ f' h' := fun ψ hψ hc => by
  refine Eq.trans (integral_congr_ae ?_) ((hfh ψ hψ hc).trans (congrArg _ (integral_congr_ae ?_)))
  · filter_upwards [hh] with x hx
    rw [hx]
  · filter_upwards [hf] with x hx
    rw [hx]

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- The weak form as an equation between integrals against test functions. -/
theorem isWeakSolution_iff : F'.IsWeakSolution γ f h ↔
    ∀ ψ : X → W, F'.IsSmooth ψ → HasCompactSupport ψ →
      ∫ x, innerSL ℝ (ψ x) (h x) ∂T.volume = -∫ x, innerSL ℝ
        (∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i ψ x)) (f x) ∂T.volume := by
  simp only [IsWeakSolution, innerSL_apply_apply, sum_inner,
    ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

variable [T2Space X] [I.Boundaryless]

/-- The test functions are essentially bounded and have compact support. -/
private theorem memLp_adjoint {ψ : X → W} (hψ : F'.IsSmooth ψ) (hc : HasCompactSupport ψ)
    (γ : Fin n → V →L[ℝ] W) :
    MemLp (fun x => ∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i ψ x)) ∞ T.volume ∧
      HasCompactSupport fun x => ∑ i, ContinuousLinearMap.adjoint (γ i) (F'.deriv i ψ x) :=
  ⟨memLp_finsetSum _ fun i _ => (ContinuousLinearMap.adjoint (γ i)).comp_memLp'
    (hψ.memLp_deriv ∞ hc i), HasCompactSupport.intro hc fun x hx => by
      simp [deriv_eq_zero_of_notMem_tsupport _ hx]⟩

namespace IsWeakSolution

/-- **Weak solutions pass to limits** in the mean on compact sets. -/
theorem of_convergesLocally {u : ℕ → X → V} {k : ℕ → X → W}
    (huk : ∀ m, F'.IsWeakSolution γ (u m) (k m)) (hu : ConvergesLocally 1 T.volume u f)
    (hk : ConvergesLocally 1 T.volume k h) : F'.IsWeakSolution γ f h := by
  refine isWeakSolution_iff.2 fun ψ hψ hc => ?_
  obtain ⟨h1, h2⟩ := memLp_adjoint hψ hc γ
  exact tendsto_nhds_unique (tendsto_integral_bilin (innerSL ℝ) (hψ.memLp ∞ hc) hc hk).2.2
    ((tendsto_integral_bilin (innerSL ℝ) h1 h2 hu).2.2.neg.congr fun m =>
      (isWeakSolution_iff.1 (huk m) ψ hψ hc).symm)

/-- The difference of two weak solutions. -/
theorem sub (hfh : F'.IsWeakSolution γ f h) (hfh' : F'.IsWeakSolution γ f' h')
    (hf : ∀ K : Set X, IsCompact K → MemLp f 1 (T.volume.restrict K))
    (hf' : ∀ K : Set X, IsCompact K → MemLp f' 1 (T.volume.restrict K))
    (hh : ∀ K : Set X, IsCompact K → MemLp h 1 (T.volume.restrict K))
    (hh' : ∀ K : Set X, IsCompact K → MemLp h' 1 (T.volume.restrict K)) :
    F'.IsWeakSolution γ (fun x => f x - f' x) fun x => h x - h' x := by
  refine isWeakSolution_iff.2 fun ψ hψ hc => ?_
  obtain ⟨h1, h2⟩ := memLp_adjoint hψ hc γ
  have h3 : ∀ {g : X → W}, (∀ K : Set X, IsCompact K → MemLp g 1 (T.volume.restrict K)) →
      Integrable (fun x => innerSL ℝ (ψ x) (g x)) T.volume := fun hg =>
    (tendsto_integral_bilin (innerSL ℝ) (hψ.memLp ∞ hc) hc fun K hK => .const (hg K hK)).1
  have h4 : ∀ {g : X → V}, (∀ K : Set X, IsCompact K → MemLp g 1 (T.volume.restrict K)) →
      Integrable (fun x => innerSL ℝ (∑ i, ContinuousLinearMap.adjoint (γ i)
        (F'.deriv i ψ x)) (g x)) T.volume := fun hg =>
    (tendsto_integral_bilin (innerSL ℝ) h1 h2 fun K hK => .const (hg K hK)).1
  have h5 := isWeakSolution_iff.1 hfh ψ hψ hc
  have h6 := isWeakSolution_iff.1 hfh' ψ hψ hc
  simp only [(innerSL ℝ _).map_sub]
  rw [integral_sub (h3 hh) (h3 hh'), integral_sub (h4 hf) (h4 hf'), h5, h6]
  ring

end IsWeakSolution

/-- Integrals of products with sections over the manifold, which are sums over the fibres. -/
private theorem integral_inner_of_sum {O : Set (Cover I X)} {a : Finset (Move I X)}
    (hO : IsUniformized O a) {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {A : Cover I X → Z} {B z : X → Z} (hA : MemLp A ∞ T.cover.volume) (hAc : HasCompactSupport A)
    (hAO : tsupport A ⊆ O) (hB : MemLp B ∞ T.volume) (hBc : HasCompactSupport B)
    (hBO : ∀ x ∉ proj '' O, B x = 0)
    (hAB : ∀ u ∈ O, u ∈ regular → B (proj u) = ∑ m ∈ a, A (move m u))
    (hz : ∀ K : Set X, IsCompact K → MemLp z 1 (T.volume.restrict K)) :
    Integrable (fun y => innerSL ℝ (A y) (z (proj y))) T.cover.volume ∧
      ∫ x, innerSL ℝ (B x) (z x) ∂T.volume = ∫ y, innerSL ℝ (A y) (z (proj y)) ∂T.cover.volume := by
  have h1 := (tendsto_integral_bilin (innerSL ℝ) hA hAc fun L hL =>
    .const (MetricFrame.memLp_comp_proj_of_isCompact le_rfl hz L hL)).1
  refine ⟨h1, MetricFrame.integral_eq_of_sum hO
    (tendsto_integral_bilin (innerSL ℝ) hB hBc fun K hK => .const (hz K hK)).1.1 h1 ?_
    (fun x hx => ?_) fun u hu => ?_⟩
  · filter_upwards [ae_restrict_mem hO.isOpen.measurableSet,
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 T.volume_cover_compl_regular)]
      with u hu hu'
    rw [hAB u hu (not_not.1 hu'), map_sum, sum_apply]
    exact Finset.sum_congr rfl fun m hm => by rw [proj_move m (hO.subset_source hm hu)]
  · rw [hBO x hx, map_zero, zero_apply]
  · rw [image_eq_zero_of_notMem_tsupport fun h => hu (hAO h), map_zero, zero_apply]

variable (hfh : F'.IsWeakSolution γ f h)
  (hf : ∀ K : Set X, IsCompact K → MemLp f 1 (T.volume.restrict K))
  (hh : ∀ K : Set X, IsCompact K → MemLp h 1 (T.volume.restrict K))
include hfh hf hh

/-- Test sections with small support on the manifold. -/
private theorem integral_eq_of_isUniformized {O : Set (Cover I X)} {a : Finset (Move I X)}
    (hO : IsUniformized O a) {ψ : Cover I X → W} (hψ : F'.cover.IsSmooth ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ O) :
    Integrable (fun y => innerSL ℝ (ψ y) (h (proj y))) T.cover.volume ∧
      Integrable (fun y => innerSL ℝ (∑ i, ContinuousLinearMap.adjoint (γ i)
        (F'.cover.deriv i ψ y)) (f (proj y))) T.cover.volume ∧
      ∫ y, innerSL ℝ (ψ y) (h (proj y)) ∂T.cover.volume =
        -∫ y, innerSL ℝ (∑ i, ContinuousLinearMap.adjoint (γ i)
          (F'.cover.deriv i ψ y)) (f (proj y)) ∂T.cover.volume := by
  obtain ⟨φ, hφ, hφs, hφψ⟩ := F'.exists_push hO hψ hc hs
  have h1 : tsupport φ ⊆ proj '' tsupport ψ :=
    closure_minimal (hφs.trans (image_mono (subset_tsupport _)))
      (hc.isCompact.image continuous_proj).isClosed
  have h2 : HasCompactSupport φ :=
    (hc.isCompact.image continuous_proj).of_isClosed_subset (isClosed_tsupport _) h1
  have h3 (x : X) (hx : x ∉ proj '' O) : x ∉ tsupport φ := fun hx' => hx (image_mono hs (h1 hx'))
  set A : Cover I X → V := fun y => ∑ i, ContinuousLinearMap.adjoint (γ i) (F'.cover.deriv i ψ y)
  have h4 (y : Cover I X) (hy : y ∉ tsupport ψ) : A y = 0 := by
    simp [A, InstantonKnot.MetricBundle.deriv_eq_zero_of_notMem_tsupport _ hy]
  have hAψ : tsupport A ⊆ tsupport ψ :=
    closure_minimal (fun y hy => by_contra fun hy' => hy (h4 y hy')) hc.isCompact.isClosed
  have hA : MemLp A ∞ T.cover.volume := memLp_finsetSum _ fun i _ =>
    (ContinuousLinearMap.adjoint (γ i)).comp_memLp'
      (InstantonKnot.MetricBundle.IsSmooth.memLp_deriv hψ ∞ hc i)
  obtain ⟨h5, h6⟩ := memLp_adjoint hφ h2 γ
  have h7 := integral_inner_of_sum hO (InstantonKnot.MetricBundle.IsSmooth.memLp hψ ∞ hc) hc hs
    (hφ.memLp ∞ h2) h2 (fun x hx => image_eq_zero_of_notMem_tsupport (h3 x hx))
    (fun u hu hu' => (hφψ u hu hu').1) hh
  have h8 := integral_inner_of_sum hO hA (HasCompactSupport.intro hc h4) (hAψ.trans hs) h5 h6
    (fun x hx => by simp [deriv_eq_zero_of_notMem_tsupport _ (h3 x hx)])
    (fun u hu hu' => by
      simp only [A, (hφψ u hu hu').2, map_sum]
      exact Finset.sum_comm) hf
  exact ⟨h7.1, h8.1,
    h7.2.symm.trans ((isWeakSolution_iff.1 hfh φ hφ h2).trans (congrArg Neg.neg h8.2))⟩

/-- **Weak solutions on the manifold** over the orbifold. -/
theorem IsWeakSolution.comp_proj : F'.cover.IsWeakSolution γ (f ∘ proj) (h ∘ proj) := by
  refine InstantonKnot.MetricBundle.isWeakSolution_iff.2 fun ψ hψ hc => ?_
  choose O a hy hO using fun y : Cover I X => exists_isUniformized y
  obtain ⟨t, -, ht⟩ := hc.isCompact.elim_nhds_subcover O fun p _ => (hO p).isOpen.mem_nhds (hy p)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hc.isCompact.isClosed
    (fun p : t => O p) (fun p => (hO p).isOpen)
    (ht.trans (iUnion₂_subset fun p hp => subset_iUnion_of_subset ⟨p, hp⟩ Subset.rfl))
  have h1 (p : t) : F'.cover.IsSmooth fun y => ρ p y • ψ y :=
    InstantonKnot.MetricBundle.IsSmooth.smul (ρ p).contMDiff hψ
  have h2 (p : t) := integral_eq_of_isUniformized hfh hf hh (hO p) (h1 p) hc.smul_left
    ((tsupport_smul_subset_left _ _).trans (hρ p))
  have h3 : ψ = fun y => ∑ p, ρ p y • ψ y := funext fun y => by
    rw [← Finset.sum_smul]
    by_cases hy : y ∈ tsupport ψ
    · rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hy, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hy, smul_zero]
  have h4 (i : Fin n) (y : Cover I X) : F'.cover.deriv i ψ y =
      ∑ p, F'.cover.deriv i (fun y => ρ p y • ψ y) y := by
    conv_lhs => rw [h3]
    exact (InstantonKnot.MetricBundle.deriv_finsetSum Finset.univ
      fun p _ => (h1 p).isDiffAt y).2 i
  have h5 (y : Cover I X) : innerSL ℝ (ψ y) ((h ∘ proj) y) =
      ∑ p, innerSL ℝ (ρ p y • ψ y) (h (proj y)) := by
    conv_lhs => rw [h3]
    rw [map_sum, sum_apply]
    rfl
  have h6 (y : Cover I X) : innerSL ℝ (∑ i, ContinuousLinearMap.adjoint (γ i)
      (F'.cover.deriv i ψ y)) ((f ∘ proj) y) =
        ∑ p, innerSL ℝ (∑ i, ContinuousLinearMap.adjoint (γ i)
          (F'.cover.deriv i (fun y => ρ p y • ψ y) y)) (f (proj y)) := by
    simp only [h4, map_sum, sum_apply]
    exact Finset.sum_comm
  simp only [h5, h6]
  rw [integral_finsetSum _ fun p _ => (h2 p).1, integral_finsetSum _ fun p _ => (h2 p).2.1,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun p _ => (h2 p).2.2

end MetricBundle

end FurtherProofs.Orbifold
