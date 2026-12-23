/-
Parallel sections of local class `L²_1` over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Parallel
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Equation
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets

/-!
# Parallel sections over orbifolds are smooth

A section of local class `L²_1` over an orbifold whose covariant derivative vanishes is smooth,
since it is so on the manifold.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_seq_convergesInMean`,
  `FurtherProofs.Orbifold.MetricBundle.isLocalJet_jet`: sections of class `L²_1` are limits
  of smooth sections.
* `FurtherProofs.Orbifold.MetricBundle.injective_jetValue`: they determine their covariant
  derivatives.
* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.exists_parallel`: parallel sections.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {f : M → V}

/-- Sections of class `L²_1` are limits in square mean of smooth sections with compact support,
together with the covariant derivatives. -/
theorem exists_seq_convergesInMean (J : F.jets) : ∃ w : ℕ → M → V, (∀ m, F.IsSmooth (w m)) ∧
    (∀ m, HasCompactSupport (w m)) ∧ ConvergesInMean 2 T.volume w (F.jetValue J) ∧
      ConvergesInMean 2 T.volume (fun m => F.gradient (w m)) (F.jetGradient J) := by
  obtain ⟨K, hK, hlim⟩ := mem_closure_iff_seq_limit.1 J.2
  choose w hw hKw using hK
  have hconv {W : Type _} [NormedAddCommGroup W] {u : ℕ → Lp W 2 T.volume} {g : Lp W 2 T.volume}
      {v : ℕ → M → W} (h : Tendsto u atTop (𝓝 g)) (hv : ∀ m, u m =ᵐ[T.volume] v m) :
      ConvergesInMean 2 T.volume v g := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'] at h
    exact ConvergesInMean.congr ⟨fun m => Lp.memLp (u m), Lp.memLp g, h⟩ hv (ae_eq_refl _)
  exact ⟨w, fun m => (hKw m).isSmooth, hw,
    hconv (((WithLp.fstL 2 ℝ _ _).continuous.tendsto J.1).comp hlim) fun m => (hKw m).fst_ae_eq,
    hconv (((WithLp.sndL 2 ℝ _ _).continuous.tendsto J.1).comp hlim) fun m => (hKw m).snd_ae_eq⟩

/-- Sections of class `L²_1` are so on compact sets. -/
theorem isLocalJet_jet (J : F.jets) : F.IsLocalJet (F.jetValue J) (F.jetGradient J) := by
  obtain ⟨w, hw, -, h1, h2⟩ := F.exists_seq_convergesInMean J
  exact ⟨w, hw, h1.convergesLocally, fun i =>
    (h2.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => V) i)).convergesLocally⟩

/-- **A section of class `L²_1` determines its covariant derivative.** -/
theorem injective_jetValue [I.Boundaryless] (F : MetricBundle T V) :
    Function.Injective F.jetValue := by
  refine (injective_iff_map_eq_zero F.jetValue).2 fun J hJ => ?_
  have h1 : F.jetValue J =ᵐ[T.volume] F.jetValue 0 := by rw [hJ, map_zero]
  exact Subtype.ext (jetSpace_ext h1
    (((isLocalJet_jet J).congr h1 (ae_eq_refl _)).ae_eq (isLocalJet_jet 0)))

/-- **Parallel sections are smooth.** -/
theorem IsLocalJet.exists_parallel [I.Boundaryless] [T2Space M] (h : F.IsLocalJet f 0) :
    ∃ w, F.IsSmooth w ∧ f =ᵐ[T.volume] w ∧ F.gradient w = 0 := by
  obtain ⟨v, hv, hfv, h0⟩ := InstantonKnot.MetricBundle.IsLocalJet.exists_parallel h.comp_proj
  obtain ⟨w, hw, hfw⟩ := exists_isSmooth_of_forall_memLoc (F := F) (f := f) fun m =>
    InstantonKnot.MetricBundle.MemLoc.congr_ae (hv.memLoc m) hfv.symm
  have h1 : w ∘ proj = v := funext fun y => InstantonKnot.MetricBundle.eqOn_of_ae_eq isOpen_univ
    (fun y _ => InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hw y) (fun y _ => hv.isSmoothAt y)
    (by filter_upwards [T.ae_volume_iff.1 hfw, hfv] with y h1 h2 _ using h1.symm.trans h2)
    (mem_univ y)
  refine ⟨w, hw, hfw, funext fun x => ?_⟩
  rw [gradient, h1, h0]
  rfl

end FurtherProofs.Orbifold.MetricBundle
