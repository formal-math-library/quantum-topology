/-
An anti-self-dual connection in temporal gauge is a flow of the coordinate model.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Bundle
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Energy
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.HodgeStar
import Canon.Lemmas.Gauge.CylinderDecay.TimeDeriv

/-!
# The flow of an anti-self-dual connection

In coordinate systems with the weights of a metric, the components of an anti-self-dual connection
of finite energy in temporal gauge form a flow of the coordinate model.

## Main results

* `Gauge.CylinderDecay.contDiffOn_curv_path`: the curvature of a smooth path is smooth in time and
  space.
* `Gauge.CylinderDecay.coord_curvature`: the components of the curvature are those of the model.
* `Gauge.CylinderDecay.IsPresentation.isFlow_localForm`: the components form a flow.
-/

open Set Filter Bundle MeasureTheory
open scoped Manifold ContDiff Topology
open scoped Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Gauge.CylinderDecay

open MatrixBundle

/-- The curvature of a path of connection forms smooth in time and space is smooth in both. -/
theorem contDiffOn_curv_path {b : ℝ → Fin 3 → Coord → Fib} {Q : Set Coord} (hQ : IsOpen Q)
    (hb : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => b p.1 i p.2) (Ioi 0 ×ˢ Q)) (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun p : ℝ × Coord => curv (b p.1) i p.2) (Ioi 0 ×ˢ Q) := by
  have hd : ∀ j k, ContDiffOn ℝ ∞ (fun p : ℝ × Coord => pd j (b p.1 k) p.2) (Ioi 0 ×ˢ Q) :=
    fun j k => (((hb k).fderiv_of_isOpen (isOpen_Ioi.prod hQ) le_rfl).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (Pi.single j 1 : Coord))))).congr fun p hp =>
        pd_slice (F := fun t => b t k) hQ (hb k) hp.1 hp.2 j
  exact ((hd _ _).sub (hd _ _)).add ((br.contDiff.comp_contDiffOn (hb _)).clm_apply (hb _))

section Bundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle.{w} (𝓡 3) M G}

/-- The components of the curvature in coordinates are the curvature of the components. -/
theorem coord_curvature (L : LieFrame G) {ψ : OpenPartialHomeomorph M Coord}
    (h : IsSmoothSystem ψ) (A : P.Connection) {k : P.ι} {x : Coord} (hx : x ∈ ψ.target)
    (hk : ψ.symm x ∈ P.baseSet k) (i : Fin 3) :
    L.coord (A.curvature k (ψ.symm x) ![coordFrame ψ x (i + 1), coordFrame ψ x (i + 2)]) =
      curv (localForm L ψ (A.form k)) i x := by
  rw [← L.coord_toAlg (curv (localForm L ψ (A.form k)) i x), toAlg_curv_localForm L h A hx hk,
    coordForm_apply]
  congr 2
  funext j
  fin_cases j <;> rfl

end Bundle

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {𝕜 : Type*} [RCLike 𝕜] {N : ℕ} [NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜)]
  [CompleteSpace (Matrix (Fin N) (Fin N) 𝕜)]
  {G : Submonoid (Matrix (Fin N) (Fin N) 𝕜)} [Fact (G ≤ Matrix.unitaryGroup (Fin N) 𝕜)]
  {P : MatrixBundle.{w} (𝓡 3) M G}
  (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type} [Fintype ι] {C : Charts o P.baseSet ι}
  {L : LieFrame G}

/-- **The components of an anti-self-dual connection of finite energy in temporal gauge form a
flow of the model.** -/
theorem IsPresentation.isFlow_localForm {Y : Model ι} (hY : IsPresentation Y C L)
    (hN : ∀ γ, ∀ x ∈ Y.Q γ, Y.N γ x = coordWeight g (C.ψ γ) x)
    {A : HalfCylinderConnection P} (h0 : ∀ i t x, A.temporal i t x = 0)
    (hA : A.IsAntiSelfDual g o) (hE : A.energy g < ⊤) :
    Y.IsFlow fun t γ => localForm L (C.ψ γ) ((A.spatial t).form (C.index γ)) := by
  have hs : ∀ γ j, ContDiffOn ℝ ∞
      (fun p : ℝ × Coord => localForm L (C.ψ γ) ((A.spatial p.1).form (C.index γ)) j p.2)
      (Ioi 0 ×ˢ (C.ψ γ).target) := fun γ j =>
    (contDiffOn_localForm_spatial L (C.smooth γ) A _ (C.source_subset γ) j).mono
      (prod_mono Ioi_subset_Ici_self subset_rfl)
  have hc : ∀ t γ j, ∀ x ∈ (C.ψ γ).target,
      L.coord ((A.spatial t).curvature (C.index γ) ((C.ψ γ).symm x)
          ![coordFrame (C.ψ γ) x (j + 1), coordFrame (C.ψ γ) x (j + 2)]) =
        curv (localForm L (C.ψ γ) ((A.spatial t).form (C.index γ))) j x := fun t γ j x hx =>
    coord_curvature L (C.smooth γ) _ hx (C.source_subset γ ((C.ψ γ).map_target hx)) j
  refine ⟨fun γ j => hY.Q_eq γ ▸ hs γ j, fun t _ => hY.isConn_localForm L (A.spatial t),
    fun t ht γ j x hx => ?_, fun γ K hK hKc => ?_⟩
  · rw [weight, hN γ x hx]
    rw [hY.Q_eq] at hx
    have hk := C.source_subset γ ((C.ψ γ).map_target hx)
    rw [← hc t γ j x hx, ← sum_coordWeight_smul_deriv_form g hA (h0 _) (C.smooth γ) (C.positive γ)
      L.coord ht hx hk j]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [velocity, localForm, coordOneForm_apply]
  · rw [hY.Q_eq] at hK
    obtain ⟨c, hc'⟩ := exists_norm_apply_le L.coord
    have hm : MeasurableSet (Ici (1 : ℝ) ×ˢ K) := measurableSet_Ici.prod hKc.measurableSet
    have heq : EqOn
        (fun p : ℝ × Coord => ∑ j : Fin 3, ‖L.coord ((A.spatial p.1).curvature (C.index γ)
          ((C.ψ γ).symm p.2)
          ![coordFrame (C.ψ γ) p.2 (j + 1), coordFrame (C.ψ γ) p.2 (j + 2)])‖ ^ 2)
        (fun p : ℝ × Coord =>
          ∑ j, ‖curv (localForm L (C.ψ γ) ((A.spatial p.1).form (C.index γ))) j p.2‖ ^ 2)
        (Ici 1 ×ˢ K) := fun p hp =>
      Finset.sum_congr rfl fun j _ => by rw [hc p.1 γ j p.2 (hK hp.2)]
    refine (integrableOn_sum_norm_sq_curvature g (C.smooth γ) hE hc' (C.source_subset γ) hKc hK
      (ContinuousOn.congr ?_ heq)).congr_fun heq hm
    refine continuousOn_finsetSum _ fun j _ => ContinuousOn.pow (ContinuousOn.norm ?_) 2
    have hcurv := contDiffOn_curv_path
      (b := fun t => localForm L (C.ψ γ) ((A.spatial t).form (C.index γ))) (C.ψ γ).open_target
      (hs γ) j
    exact hcurv.continuousOn.mono (prod_mono (Ici_subset_Ioi.2 zero_lt_one) hK)

end Gauge.CylinderDecay

end
