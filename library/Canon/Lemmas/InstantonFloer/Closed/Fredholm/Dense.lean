/-
Smooth sections with compact support over the cylinder are dense in its Sobolev spaces.
-/
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Norms
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Pairs
import Canon.Lemmas.InstantonFloer.Closed.Fredholm.Solutions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareCongr

/-!
# Sections with compact support over the cylinder

Let sections over the cylinder be square integrable after an exponential weight.  Their norm is that
of class `L²` with this weight, and those with compact support are dense in the spaces of class
`L²_1` and `L²`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.norm_value_sq`: the norm.
* `FarTopology.InstantonClosed.Cylinder.dense_compactSections`: density in class `L²_1`.
* `FarTopology.InstantonClosed.Cylinder.denseRange_compactSections`: density in class `L²`.
-/

open Set MeasureTheory UniformSpace InstantonFloer.Closed
open FurtherProofs.InstantonKnot
open scoped Manifold ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- Smooth sections over the cylinder are smooth functions. -/
theorem contMDiff_of_isSmooth {w : ℝ × M → pairsIn imaginary (valuesIn 3 imaginary)}
    (hw : (framedBundle e).imaginaryPairs.cylinder.IsSmooth w) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, pairsIn imaginary (valuesIn 3 imaginary)) ∞ w := by
  have h : (framedBundle e).imaginaryPairs.cylinder.read () w = w :=
    funext fun p => turn_framedBundle e p.2 (w p)
  exact contMDiffOn_univ.1 (h ▸ hw ())

/-- Sections with compact support are decaying sections. -/
theorem compactSections_le : compactSections e ≤ sectionsSubmodule e := fun _ hu =>
  (Set.ext_iff.1 coe_sectionsSubmodule _).2 hu.1

/-- Sections with compact support are multiplied by functions of the time. -/
theorem smul_mem_compactSections [CompactSpace M] {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    {u : PairPath M} (hu : u ∈ compactSections e) : (fun t => θ t • u t) ∈ compactSections e := by
  have h1 : HasCompactSupport fun t => θ t • u t := hu.2.mono fun t ht h0 => ht (by simp [h0])
  exact ⟨mem_sections_of_hasCompactSupport ⟨isSmoothPairPath_smul ⟨hu.1.1, hu.1.2.1⟩ hθ, fun t x =>
    ⟨by simp [(hu.1.2.2.1 t x).1], fun a => by simp [(hu.1.2.2.1 t x).2 a]⟩⟩ h1, h1⟩

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] {φ : ℝ → ℝ}
  (hφ : ContDiff ℝ ∞ φ) {U : Submodule ℝ (PairPath M)} {hU : U ≤ smoothPaths M}
  (h : IsSquareSpace (pathsCongr (pairSections e) (pathField e hU)) φ)

/-- The norm of a section over the cylinder. -/
theorem norm_value_sq {u : U} (hu : (fun t => Real.exp (φ t) • (u : PairPath M) t) ∈ sections e) :
    ‖(h.weakSpaces hφ).value u‖ ^ 2 = l2Sq e 0 0 fun t => Real.exp (φ t) • (u : PairPath M) t := by
  rw [h.norm_value_sq, l2Sq_zero_eq (isBddPairPath_of_mem hu)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have h1 : (isBddPairPath_of_mem hu).fieldPath t = Real.exp (φ t) • pathField e hU u t :=
    toPair_injective (by rw [IsBddPairPath.toPair_fieldPath, map_smul, toPair_pathField])
  beta_reduce
  rw [h1, ← (pairSections e).norm_map, map_smul]
  rfl

/-- Smooth sections with compact support over the cylinder are paths of pairs. -/
private theorem path_mem_compactSections
    {w : ℝ × M → pairsIn imaginary (valuesIn 3 imaginary)} (hs : HasCompactSupport w)
    (hw : (framedBundle e).imaginaryPairs.cylinder.IsSmooth w) :
    (fun t => toPair ((pairSections e).symm (hw.path t))) ∈ compactSections e := by
  have hk (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × M => (pairValue.symm (w p)).1 k := by
    let L : pairsIn imaginary (valuesIn 3 imaginary) →L[ℝ] ℍ[ℝ] :=
      PiLp.proj 2 (fun _ : Fin 4 => ℍ[ℝ]) k ∘L imaginaryValues.subtypeL ∘L
        pairValue.symm.toContinuousLinearEquiv
    exact L.contMDiff.comp (contMDiff_of_isSmooth hw)
  have h1 : HasCompactSupport fun t => toPair ((pairSections e).symm (hw.path t)) :=
    .intro (hs.isCompact.image continuous_fst) fun t ht => by
      have h : hw.path t = 0 := DFunLike.ext _ _ fun x =>
        image_eq_zero_of_notMem_tsupport fun h => ht ⟨(t, x), h, rfl⟩
      exact (congrArg (fun s => toPair ((pairSections e).symm s)) h).trans (by simp)
  exact ⟨mem_sections_of_hasCompactSupport ⟨⟨hk 0, fun a => hk a.succ⟩, fun t x =>
    ⟨(pairValue.symm (w (t, x))).2 0, fun a => (pairValue.symm (w (t, x))).2 a.succ⟩⟩ h1, h1⟩

variable (hc : compactSections e ≤ U)

/-- Smooth sections with compact support over the cylinder are paths of pairs. -/
theorem exists_compactSection {J : (framedBundle e).imaginaryPairs.cylinder.jets}
    {w : ℝ × M → pairsIn imaginary (valuesIn 3 imaginary)} (hs : HasCompactSupport w)
    (hJ : (framedBundle e).imaginaryPairs.cylinder.IsJet J.1 w) :
    ∃ u : compactSections e, (h.weakSpaces hφ).incl J =
      (h.weakSpaces hφ).value (Submodule.inclusion hc u) := by
  have hw := hJ.isSmooth
  have hv := smul_mem_compactSections hφ.neg.exp (path_mem_compactSections hs hw)
  let v : compactSections e := ⟨_, hv⟩
  refine ⟨v, (framedBundle e).imaginaryPairs.sliceEquiv.injective (Lp.ext ?_)⟩
  refine (hw.coeFn_sliceEquiv hJ.fst_ae_eq).trans (.trans (.of_forall fun t => ?_)
    (h.coeFn_sliceEquiv_value hφ _).symm)
  have h1 : hw.path t = Real.exp (φ t) • pathsCongr (pairSections e) (pathField e hU)
      (Submodule.inclusion hc v) t := by
    refine ((pairSections e).apply_symm_apply _).symm.trans ((congrArg (pairSections e)
      (toPair_injective (a₂ := Real.exp (φ t) • pathField e hU (Submodule.inclusion hc v) t)
        ?_)).trans (map_smul (pairSections e) _ _))
    rw [map_smul, toPair_pathField]
    exact ((smul_smul _ _ _).trans (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul])).symm
  beta_reduce
  rw [h1, Completion.coe_smul]

/-- The sections with compact support are dense in the sections of class `L²_1`. -/
theorem dense_compactSections : Dense {x | ∃ u : compactSections e, (h.weakSpaces hφ).incl x =
    (h.weakSpaces hφ).value (Submodule.inclusion hc u)} := fun J =>
  MetricBundle.jets_induction (P := fun J => J ∈ closure _) isClosed_closure
    (fun _ _ hw hJ => subset_closure (exists_compactSection hφ h hc hw hJ)) J

/-- The sections with compact support are dense in the square integrable sections. -/
theorem denseRange_compactSections : DenseRange fun u : compactSections e =>
    (h.weakSpaces hφ).value (Submodule.inclusion hc u) := by
  have h1 := (MetricBundle.denseRange_jetValue (framedBundle e).imaginaryPairs.cylinder).dense_image
    (framedBundle e).imaginaryPairs.cylinder.jetValue.continuous (dense_compactSections hφ h hc)
  refine h1.mono ?_
  rintro _ ⟨x, ⟨u, hu⟩, rfl⟩
  exact ⟨u, hu.symm⟩

end FarTopology.InstantonClosed.Cylinder
