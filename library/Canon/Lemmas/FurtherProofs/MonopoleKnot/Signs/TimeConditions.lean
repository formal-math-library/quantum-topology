/-
Linearised monopole equations with conditions on the variations at one time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.JetPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.Labels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.PointPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Kernel

/-!
# Conditions at one time

The linearised monopole equations along a trajectory of index `k` become an isomorphism with `k`
conditions on the variations at one time, if no solution satisfies all of them.  If the conditions
are invariant under gauge transformations, they separate the decaying variations modulo gauge.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.atTime D t`: fields over the cylinder at the time `t`.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isInvertible_withForms`: the isomorphism.
* `FurtherProofs.MonopoleKnot.SliceDatum.separatesVariations`: the decaying variations.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory UniformSpace MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- Gauge directions along a trajectory which solve the linearised flow equation belong to one
function. -/
private theorem exists_forall_eq_orbitDirection {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {x y : MonopoleFloer.Field Y} {z w : ℝ → MonopoleFloer.Field Y} (hz : IsFlowLine he u q x y z)
    (hx : x.2 ≠ 0) {F : ℝ → Y → ℝ} (hF : FarTopology.InstantonClosed.IsSmoothFamily F)
    (hw : ∀ t, w t = orbitDirection he u (z t) (F t)) (h0 : pairFlow he u q z w = 0) :
    ∃ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ t, w t = orbitDirection he u (z t) g := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  have h1 (t : ℝ) (p : Y) : deriv (fun s => F s p) t = 0 := by
    refine congrFun (eq_zero_of_orbitDirection_eq_zero (he := he) hu0
      (hz.spinor_ne_zero hu hu0 hq hx t) (FarTopology.InstantonClosed.contMDiff_slice
        (FarTopology.InstantonClosed.contMDiff_timeDeriv hF) t) ?_) p
    rw [← pairFlow_orbitDirection hu hu0 hq hz.smooth hz.flow hF t, ← funext hw, h0]
    rfl
  have h2 (t : ℝ) : F t = F 0 := funext fun p => is_const_of_deriv_eq_zero
    (fun s => ((hF.comp (contMDiff_id.prodMk contMDiff_const)).contDiff.differentiable (by simp) s))
      (fun s => h1 s p) t 0
  exact ⟨F 0, FarTopology.InstantonClosed.contMDiff_slice hF 0, fun t => by rw [hw, h2]⟩

/-- A Fredholm operator of index `k` with `k` conditions which vanish on no vector of its kernel. -/
private theorem isInvertible_withForms_of_index_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ} {L : E →L[ℝ] F} {ℓ : E →L[ℝ] Fin k → ℝ} (hL : L.IsFredholm)
    (hi : L.toLinearMap.index = k) (h : ∀ x, L x = 0 → ℓ x = 0 → x = 0) :
    (withForms L ℓ).IsInvertible := by
  obtain ⟨p, q, R, hR, hRi⟩ := exists_corner_eq hL
  have h1 := index_corner hRi
  rw [hR, hi, Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  obtain rfl : q = p + k := by omega
  exact isInvertible_withForms (Z := Unit) (L := fun _ => L) (ℓ := fun _ => ℓ) (z₀ := ())
    continuous_const (fun _ => hL) hRi hR (fun _ => h) ()

namespace SliceDatum

variable (D : SliceDatum)

/-- The section over the slice at the time `t` of a field over the cylinder. -/
def atTime (t : ℝ) : D.spinc.pairs.jets →L[ℝ] Completion (SmoothSection D.pairs) :=
  BoundedContinuousFunction.evalCLM ℝ t ∘L D.pairs.slicePath ∘L D.pairJets.toContinuousLinearMap

variable {D} {c : ℝ → D.Slice → ℝ} {κ : ℝ → MonopoleFloer.Field D.Slice}
  {J : D.spinc.pairs.jets}

/-- Smooth fields at the time `t`. -/
theorem atTime_eq (hJ : D.spinc.pairs.IsJet J.1 (D.pathEquiv (c, κ))) {t : ℝ}
    {v : FrameFields D.isLocalFrameOn SpinorPair} (hv : extendedSection.symm ⇑v = (c t, κ t)) :
    D.atTime t J = (D.sectionEquiv v : Completion (SmoothSection D.pairs)) := by
  refine ((isJet_pairJets hJ).slicePath_apply t).trans (congrArg _ (DFunLike.ext _ _ fun y => ?_))
  exact congrArg (fun w => D.toSection w y) hv.symm

private theorem eq_zero_of_isJet_zero {u : ℝ × D.Slice → PairSpace}
    (h : D.spinc.pairs.IsJet (0 : D.spinc.pairs.jets).1 u) : u = 0 := by
  have h1 : (fun p => ‖u p‖) =ᵐ[D.metric.cylinder.volume] 0 := by
    filter_upwards [h.fst_ae_eq, Lp.coeFn_zero PairSpace 2 D.metric.cylinder.volume] with p h1 h2
    rw [← h1]
    exact (congrArg norm h2).trans norm_zero
  exact funext fun p => norm_eq_zero.1 (congrFun ((Continuous.ae_eq_iff_eq
    D.metric.cylinder.volume h.isSmooth.continuous_norm continuous_zero).1 h1) p)

variable {x y : MonopoleFloer.Field D.Slice} {z : ℝ → MonopoleFloer.Field D.Slice} {k : ℕ}
  {Λ : Completion (SmoothSection D.pairs) →L[ℝ] Fin k → ℝ} {t : ℝ} (hD : D.HasRegularLines)
  (hx : D.IsGenerator x) (hy : D.IsGenerator y)
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x y z)
  (hΛ : ∀ J, D.operator (D.pathEquiv (0, z)) J = 0 → Λ (D.atTime t J) = 0 → J = 0)

include hD hx hy hz hΛ

/-- **Conditions which vanish on no solution** make the linearised equations an isomorphism. -/
theorem isInvertible_withForms (hk : D.flow x y = k) :
    (withForms (D.operator (D.pathEquiv (0, z))) (Λ ∘L D.atTime t)).IsInvertible := by
  have hx' := hD.isNondegenerate hx.1
  have hy' := hD.isNondegenerate hy.1
  have h1 := isFredholm_operator hx' hy' (isAsymptotic_flowLine hz hx' hy')
  exact isInvertible_withForms_of_index_eq h1.1 (h1.2.trans hk) hΛ

/-- **Conditions which separate the solutions** and vanish on gauge directions separate the decaying
variations modulo gauge. -/
theorem separatesVariations (h0 : ∀ (v : FrameFields D.isLocalFrameOn SpinorPair)
      (g : D.Slice → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g →
        (extendedSection.symm ⇑v).2 = orbitDirection D.isLocalFrameOn D.field (z t) g →
          Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)) = 0) :
    SeparatesVariations D.isLocalFrameOn D.field D.perturbation x y z t fun v =>
      Λ (D.sectionEquiv v : Completion (SmoothSection D.pairs)) := by
  refine ⟨h0, fun w hw hw0 v hv hΛv => ?_⟩
  obtain ⟨J, c, κ, F, hF, hJ, hJ0, hwκ⟩ := exists_operator_eq_zero hD hx hy hz hw hw0
  have hs := isSmooth_path.1 hJ.isSmooth
  let v' : FrameFields D.isLocalFrameOn SpinorPair := .mk _ (extendedSection (c t, κ t))
    (contMDiff_extendedSection ⟨hs.1.comp (contMDiff_const.prodMk contMDiff_id),
      isSmoothField_slice hs.2 t⟩)
  have hv' : extendedSection.symm ⇑v' = (c t, κ t) := extendedSection.symm_apply_apply _
  have h1 : Λ (D.sectionEquiv (v - v') : Completion (SmoothSection D.pairs)) = 0 := by
    refine h0 _ (F t) (FarTopology.InstantonClosed.contMDiff_slice hF t) ?_
    rw [FrameFields.coe_sub, map_sub, Prod.snd_sub, hv, hv', hwκ, add_sub_cancel_left]
  rw [map_sub, Completion.coe_sub, map_sub, hΛv, zero_sub, neg_eq_zero, ← atTime_eq hJ hv'] at h1
  have h2 := (eq_zero_of_isJet_zero (hΛ J hJ0 h1 ▸ hJ)).trans D.pathEquiv_zero.symm
  have h3 : κ = 0 := congrArg Prod.snd (D.pathEquiv.injective h2)
  refine exists_forall_eq_orbitDirection D.contMDiff_field D.field_ne_zero D.isTame hz
    hx.spinor_ne_zero hF (fun t => ?_) hw0
  rw [hwκ, h3]
  exact zero_add _

end SliceDatum

end FurtherProofs.MonopoleKnot
