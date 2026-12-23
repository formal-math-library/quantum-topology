/-
Holonomy in the lift of a bundle as transport in a frame of the lift.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.CurveTransport
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LiftForms

/-!
# Holonomy in a frame of the lift

In a frame of the lift of a bundle over an open set, parallel transport of a connection in the
lift is the transport of a connection of the trivial bundle.

## Main results

* `FurtherProofs.InstantonKnot.alongCurve_form`: the velocity value in a piece.
* `FurtherProofs.InstantonKnot.isSpinHolonomy_iff`: holonomy as transport.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb GaugeAnalysis
open FarTopology.Excision
open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame alongCurve)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] starModule_quaternion_real

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {U : Opens M} {L : SpinLift P U}
  (σ : LiftFrame L) {B : FrameOneForm A}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The coefficients in a frame are linear in the vector. -/
theorem frameCoefficients_sum (B : FrameOneForm A) (p : L.pieces) (x : Coord 3) (k : Fin 3 → ℝ)
    (v : Fin 3 → Coord 3) :
    ∑ a, k a • frameCoefficients σ B p x (v a) = frameCoefficients σ B p x (∑ a, k a • v a) := by
  simp only [frameCoefficients, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, smul_add,
    Finset.sum_add_distrib, mul_smul_comm, smul_mul_assoc]

/-- The value of a connection on the velocity of a curve, from a lift of the curve to a piece. -/
theorem alongCurve_form (hB : P.IsConnection B) {c : ℝ → U} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) c t) (p : L.pieces) {γ : ℝ → Coord 3}
    (hγ : DifferentiableAt ℝ γ t)
    (hl : ∀ᶠ r in 𝓝 t, γ r ∈ p.1.2 ∧ A.chart p.1.1 (γ r) = c r) :
    alongCurve (openFrame e U) (σ.form e B) c t = frameCoefficients σ B p (γ t) (deriv γ t) := by
  obtain ⟨hp, hpc⟩ := hl.self_of_nhds
  have hreg := ((L.isOpen_piece p.1 p.2).2 _ hp).1
  simp only [alongCurve, form_eq e σ hB p hp hpc]
  rw [frameCoefficients_sum]
  congr 1
  -- the velocity of the curve in the manifold
  have hv : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart p.1.1) (γ t) (deriv γ t) := by
    have h1 : Subtype.val ∘ c =ᶠ[𝓝 t] A.chart p.1.1 ∘ γ := hl.mono fun r hr => hr.2.symm
    have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 3)
    rw [mfderiv_comp t ((contMDiff_subtype_val (n := ∞) (c t)).mdifferentiableAt (by simp)) hc,
      mfderiv_comp t ((A.contMDiffAt_chart _ _ hreg.1 hreg.2).mdifferentiableAt (by simp))
        hγ.mdifferentiableAt, Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h2
    have h3 := congrArg (fun T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => T 1) h2
    exact h3
  have hs : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) =
      ∑ a, (openFrame e U).isFrame.coeff a (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) •
        (e.toFun a (A.chart p.1.1 (γ t)) : EuclideanSpace ℝ (Fin 3)) := by
    rw [hpc]
    exact (openFrame e U).isFrame.coeff_sum_eq
      (fun u => (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) (mem_univ (c t))
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] Coord 3 :=
    (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (A.chart p.1.1) (γ t)).inverse
  have hT : ∀ (k : Fin 3 → ℝ) (w : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      ∑ a, k a • T (w a) = T (∑ a, k a • w a) := fun k w => by simp only [map_sum, map_smul]
  exact ((hT _ _).trans (congrArg T (hs.symm.trans hv))).trans (components_mfderiv hreg (deriv γ t))

/-- **Transport in a frame of the lift is transport in the lift.** -/
theorem isTransport_curveTransport (hB : P.IsConnection B) {c : ℝ → U}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) (a b : ℝ) (s : ℍ[ℝ]) :
    (spinFrames L).IsTransport (spinPotential L B) (fun t => (c t : M)) a b fun t p x =>
      σ.toFun p x * curveTransport (openFrame e U) (σ.form e B) c t * s := by
  have hA := isConnection_form e σ hB
  refine ⟨fun t _ p q x hx y hy hpx hqy => ?_, fun a' b' p γ _ _ hγ hl => ⟨?_, fun t ht => ?_⟩⟩
  · simp only [← σ.lift_mul p.1 p.2 q.1 q.2 x hx y hy (hpx.trans hqy.symm), mul_assoc]
    rfl
  · exact (((σ.contDiffOn_toFun p.1 p.2).continuousOn.comp hγ.continuousOn fun t ht =>
      (hl t ht).1).mul (continuous_curveTransport _ hc hA).continuousOn).mul continuousOn_const
  have hnh : Icc a' b' ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hγt : DifferentiableAt ℝ γ t := (hγ.contDiffAt hnh).differentiableAt (by simp)
  have hpt := (hl t (Ioo_subset_Icc_self ht)).1
  have hσ : HasDerivAt (fun r => σ.toFun p (γ r)) (fderiv ℝ (σ.toFun p) (γ t) (deriv γ t)) t :=
    ((((σ.contDiffOn_toFun p.1 p.2).contDiffAt ((L.isOpen_piece p.1 p.2).1.mem_nhds hpt)
      ).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t hγt.hasDerivAt
  refine ((hσ.mul (hasDerivAt_curveTransport _ hc hA t)).mul_const s).congr_deriv ?_
  rw [alongCurve_form e σ hB ((hc t).mdifferentiableAt (by simp)) p hγt
    (eventually_of_mem hnh hl), frameCoefficients]
  have hs := (ParallelFrame.unit_mul_star (σ.norm_eq_one p.1 p.2 _ hpt)).1
  set q := σ.toFun p (γ t)
  set d := fderiv ℝ (σ.toFun p) (γ t) (deriv γ t)
  set X := spinPotential L B p (γ t) (deriv γ t)
  set T := curveTransport (openFrame e U) (σ.form e B) c t
  calc (d * T + q * (-(star q * X * q + star q * d) * T)) * s
      = d * T * s - q * star q * X * q * T * s - q * star q * d * T * s := by noncomm_ring
    _ = -X * (q * T * s) := by rw [hs]; noncomm_ring

/-- **The holonomy in the lift is the transport in the frame.** -/
theorem isSpinHolonomy_iff {c : ℝ → U} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c)
    (hper : c (2 * Real.pi) = c 0) {p : A.Index × Set (Coord 3)} (hp : p ∈ L.pieces) {x : Coord 3}
    (hx : x ∈ p.2) (h0 : A.chart p.1 x = c 0) (hB : P.IsConnection B) (v : ℍ[ℝ]) :
    IsSpinHolonomy L B (fun t => (c t : M)) p x v ↔ v = σ.toFun p x *
      curveTransport (openFrame e U) (σ.form e B) c (2 * Real.pi) * star (σ.toFun p x) := by
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hA := isConnection_form e σ hB
  have hs := (ParallelFrame.unit_mul_star (σ.norm_eq_one p hp x hx)).1
  have hend : (spinFrames L).IsEndpoint (spinPotential L B) (fun t => (c t : M)) 0 (2 * Real.pi)
      ⟨p, hp⟩ x (σ.toFun p x *
        curveTransport (openFrame e U) (σ.form e B) c (2 * Real.pi) * star (σ.toFun p x)) :=
    ⟨_, isTransport_curveTransport e σ hB hc 0 (2 * Real.pi) (star (σ.toFun p x)), by
      simp only [curveTransport_zero _ hc hA, mul_one, hs], rfl⟩
  rw [GaugeAnalysis.isSpinHolonomy_iff hp]
  refine ⟨fun h => FrameSystem.IsEndpoint.unique h hend (isPotential_spinPotential L hB)
    (contMDiff_subtype_val.comp hc) hπ (congrArg Subtype.val hper) (fun t _ => ?_) hx h0,
    fun h => h ▸ hend⟩
  obtain ⟨q, hq, y, hy, hqy⟩ := L.exists_piece (c t) (c t).2
  exact ⟨⟨q, hq⟩, y, hy, hqy⟩

end FurtherProofs.InstantonKnot
