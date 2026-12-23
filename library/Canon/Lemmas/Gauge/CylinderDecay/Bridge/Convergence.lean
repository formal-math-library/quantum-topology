/-
Exponential convergence on a half cylinder from estimates in coordinate systems.
-/
import Canon.Lemmas.Analysis.ExponentialDecayTransfer
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Bundle
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Exponential convergence from estimates in coordinates

A connection in temporal gauge on a half cylinder converges exponentially fast if all derivatives
of the components of its difference from the limit decay exponentially, at one rate, on the
compact sets of finitely many coordinate systems that cover the three-manifold.

In a chart and a trivialisation the difference is a sum of linear maps that depend smoothly on the
point alone, applied to those components after a change of coordinates; both operations keep
exponential bounds on all derivatives.

## Main results

* `Gauge.CylinderDecay.formInChartB_sub_eq_sum`: the difference of two connections in a chart.
* `Gauge.CylinderDecay.Charts.convergesExponentially_of_components`: exponential convergence.
-/

open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator
open Filter Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.CylinderDecay

universe u w

/-- A change of the place followed by linear maps that depend on the place alone keeps a bound. -/
theorem decayBound_transport {E F Y V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Set E} (hQ : IsOpen Q) {Q' : Set F}
    (hQ' : IsOpen Q') {σ : E → F} (hσ : ContDiffOn ℝ ∞ σ Q) (hmaps : MapsTo σ Q Q')
    {Φ : E → Y →L[ℝ] V} (hΦ : ContDiffOn ℝ ∞ Φ Q) {g : ℝ × F → Y}
    (hg : ContDiffOn ℝ ∞ g (Ioi 0 ×ˢ Q')) {r : ℝ} (hb : ∀ n, SmoothDecay.DecayBound Q' n r g)
    (m : ℕ) : SmoothDecay.DecayBound Q m r (fun p : ℝ × E => Φ p.2 (g (p.1, σ p.2))) :=
  SmoothDecay.DecayBound.bilinear hQ (ContinuousLinearMap.id ℝ (Y →L[ℝ] V))
    (hΦ.comp contDiffOn_snd fun _ hp => hp.2)
    (hg.comp (contDiffOn_fst.prodMk (hσ.comp contDiffOn_snd fun _ hp => hp.2))
      fun _ hp => ⟨hp.1, hmaps hp.2⟩)
    (fun j _ => SmoothDecay.decayBound_comp_snd hQ hΦ j)
    fun _ _ => SmoothDecay.DecayBound.comp_place hQ hQ' hg (fun n _ => hb n) hσ hmaps

section Bridge

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle.{w} (𝓡 3) M G}

/-- The part of a component of a one-form in a chart and trivialisation that comes from the
component `l` in a coordinate system and another trivialisation. -/
def chartTransport (L : LieFrame G) (ψ : OpenPartialHomeomorph M Coord) (i k : P.ι) (x₀ : M)
    (l : Fin 3) (z : EuclideanSpace ℝ (Fin 3)) :
    Fib →L[ℝ] (EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := 𝔸)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 3)) 𝔸 (ContinuousLinearMap.proj l ∘L
      fderiv ℝ (fun y => ψ ((extChartAt (𝓡 3) x₀).symm y)) z) ∘L
    ContinuousLinearMap.mulLeftRight ℝ 𝔸 (P.transition i k ((extChartAt (𝓡 3) x₀).symm z))
      (P.transition k i ((extChartAt (𝓡 3) x₀).symm z)) ∘L L.toAlg

/-- The transition from coordinates to a chart is smooth. -/
theorem contDiffOn_chartTransport (L : LieFrame G) {ψ : OpenPartialHomeomorph M Coord}
    (h : IsSmoothSystem ψ) (i k : P.ι) (x₀ : M) (l : Fin 3) {W : Set (EuclideanSpace ℝ (Fin 3))}
    (hW : IsOpen W)
    (hWt : W ⊆ (extChartAt (𝓡 3) x₀).target)
    (hWs : ∀ z ∈ W, (extChartAt (𝓡 3) x₀).symm z ∈ ψ.source ∩ (P.baseSet i ∩ P.baseSet k)) :
    ContDiffOn ℝ ∞ (chartTransport L ψ i k x₀ l) W := by
  have hφ := (contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) x₀).mono hWt
  have hσ : ContDiffOn ℝ ∞ (fun y => ψ ((extChartAt (𝓡 3) x₀).symm y)) W :=
    contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn.comp hφ fun z hz => (hWs z hz).1)
  have hT : ∀ a b, (∀ z ∈ W, (extChartAt (𝓡 3) x₀).symm z ∈ P.baseSet a ∩ P.baseSet b) →
      ContDiffOn ℝ ∞ (fun z => P.transition a b ((extChartAt (𝓡 3) x₀).symm z)) W := fun a b hab =>
    contMDiffOn_iff_contDiffOn.1 ((P.contMDiffOn_transition a b).comp hφ hab)
  refine contDiffOn_const.clm_comp ((contDiff_const.clm_apply contDiff_id).comp_contDiffOn
    ((contDiffOn_const.clm_comp (hσ.fderiv_of_isOpen hW le_rfl))) |>.clm_comp ?_)
  refine ContDiffOn.clm_comp ?_ contDiffOn_const
  exact (((ContinuousLinearMap.mulLeftRight ℝ 𝔸).contDiff.comp_contDiffOn
    (hT i k fun z hz => (hWs z hz).2)).clm_apply
      (hT k i fun z hz => ⟨(hWs z hz).2.2, (hWs z hz).2.1⟩))

/-- The difference of two connections in a chart, from the components in coordinates. -/
theorem formInChartB_sub_eq_sum (L : LieFrame G) {ψ : OpenPartialHomeomorph M Coord}
    (h : IsSmoothSystem ψ) (A ρ : P.Connection) {i k : P.ι} {x₀ : M} {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt (𝓡 3) x₀).target) (hs : (extChartAt (𝓡 3) x₀).symm z ∈ ψ.source)
    (hi : (extChartAt (𝓡 3) x₀).symm z ∈ P.baseSet i)
    (hk : (extChartAt (𝓡 3) x₀).symm z ∈ P.baseSet k) :
    Manifold.formInChartB (𝓡 3) x₀ (A.form i) z - Manifold.formInChartB (𝓡 3) x₀ (ρ.form i) z =
      ∑ l, chartTransport L ψ i k x₀ l z
        (localForm L ψ (A.form k) l (ψ ((extChartAt (𝓡 3) x₀).symm z)) -
          localForm L ψ (ρ.form k) l (ψ ((extChartAt (𝓡 3) x₀).symm z))) := by
  set p := (extChartAt (𝓡 3) x₀).symm z with hp
  have hps : p ∈ (extChartAt (𝓡 3) x₀).source := (extChartAt (𝓡 3) x₀).map_target hz
  have hpc : p ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source := by
    rwa [← extChartAt_source (I := 𝓡 3)]
  ext v
  set u : TangentSpace (𝓡 3) p := tangentCoordChange (𝓡 3) x₀ p p (v 0) with hu
  -- The differential of the coordinates on the transported vector.
  have hd : (show Coord from mfderiv (𝓡 3) 𝓘(ℝ, Coord) ψ p u) =
      fderiv ℝ (fun y => ψ ((extChartAt (𝓡 3) x₀).symm y)) z (v 0) := by
    set σ : EuclideanSpace ℝ (Fin 3) → Coord := fun y => ψ ((extChartAt (𝓡 3) x₀).symm y) with hσ
    have hzp : extChartAt (𝓡 3) x₀ p = z := (extChartAt (𝓡 3) x₀).right_inv hz
    have hσd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, Coord) σ z :=
      (h.mdifferentiableAt hs).comp z (((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞)
        x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hz)).mdifferentiableAt (by simp))
    have hev : (σ ∘ extChartAt (𝓡 3) x₀) =ᶠ[𝓝 p] ψ := by
      filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hps] with q hq
      exact congrArg ψ ((extChartAt (𝓡 3) x₀).left_inv hq)
    have hc := mfderiv_comp p (hzp.symm ▸ hσd) (mdifferentiableAt_extChartAt (I := 𝓡 3) hpc)
    rw [hev.mfderiv_eq, Manifold.mfderiv_extChartAt_eq_tangentCoordChange hpc,
      mfderiv_eq_fderiv, hzp] at hc
    refine (ContinuousLinearMap.ext_iff.1 hc u).trans (congrArg (fderiv ℝ σ z) ?_)
    exact (tangentCoordChange_comp (I := 𝓡 3) ⟨⟨hps, mem_extChartAt_source p⟩, hps⟩).trans
      (tangentCoordChange_self (I := 𝓡 3) hps)
  have hv : v = ![v 0] := funext fun j => by fin_cases j; rfl
  have hval : ∀ η : (q : M) → TangentSpace (𝓡 3) q [⋀^Fin 1]→L[ℝ] 𝔸,
      Manifold.formInChartB (𝓡 3) x₀ η z v = η p ![u] := fun η => by
    rw [Manifold.formInChart_apply]
    exact congrArg (η p) (funext fun j => by fin_cases j; rfl)
  rw [ContinuousAlternatingMap.sub_apply, hval, hval, A.compatible k i p ⟨hk, hi⟩ u,
    ρ.compatible k i p ⟨hk, hi⟩ u,
    add_sub_add_right_eq_sub, h.apply_eq_sum_coordOneForm _ hs, h.apply_eq_sum_coordOneForm _ hs,
    ContinuousAlternatingMap.sum_apply, ← sub_mul, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hk' : ψ.symm (ψ p) ∈ P.baseSet k := by rwa [ψ.left_inv hs]
  rw [← toAlg_localForm L A hk', ← toAlg_localForm L ρ hk', ← smul_sub, ← map_sub, hd,
    mul_smul_comm, smul_mul_assoc]
  rfl

variable {ι : Type} [Fintype ι]

/-- **Exponential convergence from estimates in coordinates.** -/
theorem Charts.convergesExponentially_of_components (C : Charts o P.baseSet ι) (L : LieFrame G)
    {A : MatrixBundle.HalfCylinderConnection P} {ρ : P.Connection}
    (hA : ∀ i t x, A.temporal i t x = 0) {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ γ l (m : ℕ), ∀ K ⊆ (C.ψ γ).target, IsCompact K → ∃ B : ℝ, ∀ t ≥ (1 : ℝ), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (fun p : ℝ × Coord =>
          localForm L (C.ψ γ) ((A.spatial p.1).form (C.index γ)) l p.2 -
            localForm L (C.ψ γ) (ρ.form (C.index γ)) l p.2) (t, x)‖ ≤ B * Real.exp (-δ * t)) :
    A.ConvergesExponentially ρ := by
  refine ⟨δ, hδ, fun i x₀ m K hK hKD => ?_⟩
  have hopen : IsOpen (P.chartDomain i x₀) :=
    (continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      (P.isOpen_baseSet i)
  set F : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] 𝔸 := fun p =>
    Manifold.formInChartB (𝓡 3) x₀ ((A.spatial p.1).form i) p.2 -
      Manifold.formInChartB (𝓡 3) x₀ (ρ.form i) p.2 with hF
  have hFs : ContDiffOn ℝ ∞ F (Ici 0 ×ˢ P.chartDomain i x₀) :=
    (A.smoothOn_spatial i x₀).sub ((ρ.smoothOn i x₀).comp contDiffOn_snd fun p hp => hp.2)
  have hFb : SmoothDecay.DecayBound (P.chartDomain i x₀) m δ F := by
    refine SmoothDecay.decayBound_of_local fun z hz => ?_
    obtain ⟨γ, hγ⟩ := C.exists_mem_source ((extChartAt (𝓡 3) x₀).symm z)
    set W : Set (EuclideanSpace ℝ (Fin 3)) := P.chartDomain i x₀ ∩
      (extChartAt (𝓡 3) x₀).symm ⁻¹' (C.ψ γ).source with hWdef
    have hW : IsOpen W := ((continuousOn_extChartAt_symm x₀).mono
      inter_subset_left).isOpen_inter_preimage hopen (C.ψ γ).open_source
    refine ⟨W, hW, ⟨hz, hγ⟩, ?_⟩
    have hWk : ∀ y ∈ W, (extChartAt (𝓡 3) x₀).symm y ∈ P.baseSet (C.index γ) := fun y hy =>
      C.source_subset γ hy.2
    set σ : EuclideanSpace ℝ (Fin 3) → Coord := fun y =>
      C.ψ γ ((extChartAt (𝓡 3) x₀).symm y) with hσdef
    have hσ : ContDiffOn ℝ ∞ σ W :=
      contMDiffOn_iff_contDiffOn.1 ((C.smooth γ).contMDiffOn.comp
        ((contMDiffOn_extChartAt_symm (I := 𝓡 3) (n := ∞) x₀).mono fun y hy => hy.1.1)
        fun y hy => hy.2)
    have hσt : MapsTo σ W (C.ψ γ).target := fun y hy => (C.ψ γ).map_source hy.2
    set D : Fin 3 → ℝ × Coord → Fib := fun l p =>
      localForm L (C.ψ γ) ((A.spatial p.1).form (C.index γ)) l p.2 -
        localForm L (C.ψ γ) (ρ.form (C.index γ)) l p.2 with hDdef
    have hD : ∀ l, ContDiffOn ℝ ∞ (D l) (Ioi 0 ×ˢ (C.ψ γ).target) := fun l =>
      ((contDiffOn_localForm_spatial L (C.smooth γ) A _ (C.source_subset γ) l).mono
        (prod_mono Ioi_subset_Ici_self subset_rfl)).sub
        (((contDiffOn_localForm L (C.smooth γ) ρ _ l).mono fun y hy =>
          ⟨hy, C.source_subset γ ((C.ψ γ).map_target hy)⟩).comp contDiffOn_snd fun p hp => hp.2)
    have hΦ : ∀ l, ContDiffOn ℝ ∞ (chartTransport L (C.ψ γ) i (C.index γ) x₀ l) W := fun l =>
      contDiffOn_chartTransport L (C.smooth γ) i _ x₀ l hW (fun y hy => hy.1.1)
        fun y hy => ⟨hy.2, hy.1.2, hWk y hy⟩
    have hΦ' : ∀ l, ContDiffOn ℝ ∞
        (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => chartTransport L (C.ψ γ) i (C.index γ) x₀ l p.2)
        (Ioi 0 ×ˢ W) :=
      fun l => (hΦ l).comp contDiffOn_snd fun p hp => hp.2
    have hDσ : ∀ l, ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => D l (p.1, σ p.2))
        (Ioi 0 ×ˢ W) :=
      fun l => (hD l).comp (contDiffOn_fst.prodMk (hσ.comp contDiffOn_snd fun p hp => hp.2))
        fun p hp => ⟨hp.1, hσt hp.2⟩
    refine (SmoothDecay.DecayBound.sum hW Finset.univ
      (f := fun l p => chartTransport L (C.ψ γ) i (C.index γ) x₀ l p.2 (D l (p.1, σ p.2)))
      (fun l _ => ?_) fun l _ => (hΦ' l).clm_apply (hDσ l)).congr hW fun p hp =>
        formInChartB_sub_eq_sum L (C.smooth γ) (A.spatial p.1) ρ hp.2.1.1 hp.2.2 hp.2.1.2
          (hWk _ hp.2)
    exact decayBound_transport hW (C.ψ γ).open_target hσ hσt (hΦ l) (hD l) (fun n => hb γ l n) m
  obtain ⟨B, hB⟩ := SmoothDecay.exists_bound_Ici hopen hFs hFb hK hKD
  refine ⟨max B 0, fun t ht z hz => ⟨(hB t ht z hz).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), ?_⟩⟩
  have h0 : (fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
      A.temporal i p.1 ((extChartAt (𝓡 3) x₀).symm p.2)) =
      fun _ => 0 := funext fun p => hA i _ _
  rw [h0, iteratedFDerivWithin_fun_zero, Pi.zero_apply, norm_zero]
  positivity

end Bridge

end Gauge.CylinderDecay

end
