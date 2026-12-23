/-
The space of smooth functions on a finite-dimensional space, with the topology of locally uniform
convergence of all derivatives.
-/
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.JetFamily
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Multilinear.FiniteDimensional
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Smooth functions as a Polish space

Smooth real functions on a finite-dimensional space, with all derivatives converging uniformly on
compact sets, form a second countable completely metrizable space, so a Baire space, on which the
derivatives are continuous in the function and the point together.

## Main results

* `GaugeAnalysis.ReebGeneric.SmoothFun.instBaireSpace`.
* `GaugeAnalysis.ReebGeneric.SmoothFun.hasJets_coe`.
* `GaugeAnalysis.ReebGeneric.SmoothFun.continuous_add_sum_smul`: finite-dimensional affine slices.
-/

open Filter Function Topology TopologicalSpace Module
open scoped ContDiff

noncomputable section

namespace GaugeAnalysis.ReebGeneric

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth real functions on `E`. -/
def SmoothFun : Type := {G : E → ℝ // ContDiff ℝ ∞ G}

variable {E}

namespace SmoothFun

instance : CoeFun (SmoothFun E) fun _ => E → ℝ := ⟨fun G => G.1⟩

theorem smooth (G : SmoothFun E) : ContDiff ℝ ∞ (G : E → ℝ) := G.2

/-- All derivatives of a smooth function, as continuous maps. -/
def jets (G : SmoothFun E) : ∀ n : ℕ, C(E, E [×n]→L[ℝ] ℝ) := fun n =>
  ⟨iteratedFDeriv ℝ n G, G.smooth.continuous_iteratedFDeriv (mod_cast le_top)⟩

instance : TopologicalSpace (SmoothFun E) := TopologicalSpace.induced jets inferInstance

theorem isInducing_jets : IsInducing (jets (E := E)) := ⟨rfl⟩

theorem jets_injective : Injective (jets (E := E)) := fun G H h => by
  refine Subtype.ext (funext fun x => ?_)
  have h0 := congrArg (fun f => f x 0) (congrFun h 0)
  simpa [jets] using h0

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Real multilinear forms on a finite-dimensional space make a second countable space. -/
theorem secondCountable_multilinear [FiniteDimensional ℝ E] (n : ℕ) :
    SecondCountableTopology (E [×n]→L[ℝ] ℝ) := by
  have h : FiniteDimensional ℝ (E [×n]→L[ℝ] ℝ) :=
    FiniteDimensional.of_injective ContinuousMultilinearMap.toMultilinearMapLinear
      ContinuousMultilinearMap.toMultilinearMap_injective
  have := FiniteDimensional.proper ℝ (E [×n]→L[ℝ] ℝ)
  exact secondCountable_of_proper

theorem isClosed_range_jets : IsClosed (Set.range (jets (E := E))) := by
  let S : Set (∀ n : ℕ, C(E, E [×n]→L[ℝ] ℝ)) := {F | ∀ n x, HasFDerivAt (F n)
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ (F (n + 1) x)) x}
  have := FiniteDimensional.proper ℝ E
  have := fun n => secondCountable_multilinear (E := E) n
  have hS : IsClosed S := by
    refine isSeqClosed_iff_isClosed.1 fun F G hF hG n x => ?_
    have hn : ∀ m, Tendsto (fun i => F i m) atTop (𝓝 (G m)) := fun m =>
      ((continuous_apply m).tendsto G).comp hG
    have hu := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 (hn (n + 1))
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ
    refine hasFDerivAt_of_tendstoLocallyUniformlyOn (f := fun i => ⇑(F i n))
      (f' := fun i y => L (F i (n + 1) y)) (g' := fun y => L (G (n + 1) y)) isOpen_univ
      (L.isometry.lipschitz.uniformContinuous.comp_tendstoLocallyUniformly hu
        |>.tendstoLocallyUniformlyOn)
      (fun i y _ => hF i n y) (fun y _ => ?_) (Set.mem_univ x)
    exact ((ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 (hn n)).tendsto_comp
      (G n).continuous.continuousAt tendsto_const_nhds)
  convert hS
  refine Set.Subset.antisymm ?_ fun F hF => ?_
  · rintro _ ⟨G, rfl⟩ n x
    have hd := (G.smooth.differentiable_iteratedFDeriv (m := n) (mod_cast ENat.natCast_lt_top n)) x
    have e := hd.hasFDerivAt
    rw [fderiv_iteratedFDeriv] at e
    exact e
  · let f : E → ℝ := fun x => F 0 x 0
    have hit : ∀ n, iteratedFDeriv ℝ n f = F n := by
      intro n
      induction n with
      | zero =>
        funext x
        ext m
        simp [f, Subsingleton.elim m 0]
      | succ n ih =>
        funext x
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (hF n x).fderiv]
        exact (continuousMultilinearCurryLeftEquiv ℝ _ ℝ).symm_apply_apply _
    have hf : ContDiff ℝ ∞ f := contDiff_of_differentiable_iteratedFDeriv fun m _ => by
      rw [hit m]
      exact fun x => (hF m x).differentiableAt
    exact ⟨⟨f, hf⟩, funext fun n => ContinuousMap.ext fun x => congrFun (hit n) x⟩

theorem isClosedEmbedding_jets : IsClosedEmbedding (jets (E := E)) :=
  ⟨⟨isInducing_jets, jets_injective⟩, isClosed_range_jets⟩

instance : IsCompletelyPseudoMetrizableSpace (SmoothFun E) :=
  have := FiniteDimensional.proper ℝ E
  have : ∀ n, IsCompletelyPseudoMetrizableSpace C(E, E [×n]→L[ℝ] ℝ) := fun n =>
    @IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable C(E, E [×n]→L[ℝ] ℝ)
      ContinuousMap.compactConvergenceUniformSpace inferInstance inferInstance
  (isClosedEmbedding_jets (E := E)).IsCompletelyPseudoMetrizableSpace

instance instBaireSpace : BaireSpace (SmoothFun E) := inferInstance

instance : SecondCountableTopology (SmoothFun E) :=
  have := FiniteDimensional.proper ℝ E
  have := fun n => secondCountable_multilinear (E := E) n
  (isInducing_jets (E := E)).secondCountableTopology

omit [FiniteDimensional ℝ E] in
theorem continuous_iteratedFDeriv [LocallyCompactSpace E] (n : ℕ) :
    Continuous fun q : SmoothFun E × E => iteratedFDeriv ℝ n q.1 q.2 :=
  continuous_eval.comp
    ((((continuous_apply n).comp isInducing_jets.continuous).comp continuous_fst).prodMk
      continuous_snd)

/-- The derivatives of a smooth function are continuous in the function and the point. -/
theorem hasJets_coe (n : ℕ) : HasJets n fun (G : SmoothFun E) => (G : E → ℝ) := by
  have := FiniteDimensional.proper ℝ E
  have hk : ∀ (n m : ℕ), HasJets n fun (G : SmoothFun E) => iteratedFDeriv ℝ m G := by
    intro n
    induction n with
    | zero => exact fun m => continuous_iteratedFDeriv m
    | succ n ih =>
      intro m
      refine ⟨continuous_iteratedFDeriv m, fun G =>
        G.smooth.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top m), ?_⟩
      simp only [fderiv_iteratedFDeriv]
      exact (ih (m + 1)).outerCLM (G := E →L[ℝ] E [×m]→L[ℝ] ℝ)
        ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E)
            ℝ).toContinuousLinearEquiv :
          (E [×(m + 1)]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E [×m]→L[ℝ] ℝ))
  have h := (hk n 0).outerCLM (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E) ℝ 0)
  simpa using h

/-- The slice through `G` spanned by `H`. -/
def slice {m : ℕ} (H : Fin m → SmoothFun E) (G : SmoothFun E) (c : Fin m → ℝ) : SmoothFun E :=
  ⟨fun x => G x + ∑ i, c i * H i x,
    G.smooth.add (ContDiff.sum fun i _ => contDiff_const.mul (H i).smooth)⟩

omit [FiniteDimensional ℝ E] in
@[simp]
theorem slice_apply {m : ℕ} (H : Fin m → SmoothFun E) (G : SmoothFun E) (c : Fin m → ℝ) (x : E) :
    slice H G c x = G x + ∑ i, c i * H i x := rfl

omit [FiniteDimensional ℝ E] in
theorem slice_zero {m : ℕ} (H : Fin m → SmoothFun E) (G : SmoothFun E) : slice H G 0 = G :=
  Subtype.ext (funext fun x => by simp [slice])

omit [FiniteDimensional ℝ E] in
theorem continuous_add_sum_smul {m : ℕ} (H : Fin m → SmoothFun E) :
    Continuous fun q : SmoothFun E × (Fin m → ℝ) => slice H q.1 q.2 := by
  refine isInducing_jets.continuous_iff.2 (continuous_pi fun n => ?_)
  have e : (fun q : SmoothFun E × (Fin m → ℝ) => jets (slice H q.1 q.2) n) =
      fun q => jets q.1 n + ∑ i, q.2 i • jets (H i) n := by
    funext q
    ext1 x
    have hn : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
    simp only [jets, slice, ContinuousMap.coe_mk, ContinuousMap.add_apply, ContinuousMap.sum_apply,
      ContinuousMap.smul_apply]
    rw [fun_iteratedFDeriv_add_apply ((q.1.smooth.of_le hn).contDiffAt)
      ((ContDiff.sum fun i _ => contDiff_const.mul ((H i).smooth.of_le hn)).contDiffAt),
      iteratedFDeriv_sum fun i _ => contDiff_const.mul ((H i).smooth.of_le hn)]
    simp only [Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    exact iteratedFDeriv_const_smul_apply' (a := q.2 i) ((H i).smooth.of_le hn).contDiffAt
  show Continuous fun q : SmoothFun E × (Fin m → ℝ) => jets (slice H q.1 q.2) n
  rw [e]
  exact (((continuous_apply n).comp isInducing_jets.continuous).comp continuous_fst).add
    (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_snd).smul continuous_const)

end SmoothFun

end GaugeAnalysis.ReebGeneric
