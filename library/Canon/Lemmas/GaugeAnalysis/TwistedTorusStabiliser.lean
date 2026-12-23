/-
On the twisted three-torus automorphisms of determinant one of flat marked connections are trivial.
-/
import Canon.TopologicalTheories.Excision.SignClass
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame
import Canon.Lemmas.GaugeAnalysis.Irreducible.Stabiliser
import Canon.Lemmas.GaugeAnalysis.TwistedTorusLink
import Canon.Lemmas.InstantonFloer.TorusAxis
import Canon.Lemmas.Manifold.TorusFrame

/-!
# Automorphisms of determinant one on the twisted three-torus

The circle dual to the twisted bundle crosses the torus where the third coordinate is an integer
once.  So a marked connection without curvature has no automorphism of determinant one but the
identity, whereas the group enlarged by the classes of all tori has one.

## Main results

* `GaugeAnalysis.TwistedTorus.isTransverseCurve_dualCircle`: the circle is transverse to that torus.
* `GaugeAnalysis.TwistedTorus.isIso_self_eq_one_of_mem_criticalSet`: the triviality.
* `GaugeAnalysis.TwistedTorus.eq_one_of_isTwistedIso_bot`: the trivial group of classes acts freely.
-/

open scoped Manifold ContDiff Topology Real
open Set
open InstantonWeb InstantonWeb.FlatModel
open InstantonFloer.Admissible.TorusModel (Torus atlas metric jacobian_lift)
open Manifold.FlatTorus (proj proj_lift torusPhase torusPhase_proj contDiff_torusPhase
  norm_torusPhase)

noncomputable section

namespace GaugeAnalysis.TwistedTorus

/-- The character of the third coordinate. -/
def thirdPhase : Torus → ℂ := torusPhase (Pi.single 2 1)

/-- It is smooth. -/
theorem contMDiff_thirdPhase : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ thirdPhase :=
  Manifold.FlatTorus.contMDiff_iff_contDiff_comp_proj _ |>.2 (contDiff_torusPhase _)

/-- It is one exactly where the third coordinate is an integer. -/
theorem thirdPhase_proj_eq_one (x : Coord 3) :
    thirdPhase (proj x) = 1 ↔ ∃ n : ℤ, x 2 = n := by
  have e : ∑ j, ((Pi.single 2 1 : Fin 3 → ℤ) j : ℂ) * (x j : ℂ) = (x 2 : ℂ) := by
    simp [Pi.single_apply]
  rw [thirdPhase, torusPhase_proj, e, Complex.exp_eq_one_iff]
  refine exists_congr fun n => ⟨fun h => ?_, fun h => by rw [h]; push_cast; ring⟩
  have := mul_left_cancel₀ Complex.two_pi_I_ne_zero (h.trans (mul_comm _ _))
  exact_mod_cast this

/-- Its angular form is one on the third coordinate direction. -/
theorem angularForm_thirdPhase (z : Coord 3) :
    Manifold.angularForm (𝓡 3) thirdPhase (proj z)
      (fun _ => EuclideanSpace.single 2 (1 : ℝ)) = 1 := by
  show (2 * π)⁻¹ * (starRingEnd ℂ (thirdPhase (proj z)) *
    (show Coord 3 →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) thirdPhase (proj z))
      (EuclideanSpace.single 2 1)).im = 1
  rw [Manifold.FlatTorus.mfderiv_proj_eq_fderiv]
  show (2 * π)⁻¹ * (starRingEnd ℂ (thirdPhase (proj z)) *
    fderiv ℝ (thirdPhase ∘ proj) z (EuclideanSpace.single 2 1)).im = 1
  rw [← Manifold.FlatTorus.frameDeriv_torusFrame_proj, thirdPhase,
    Manifold.FlatTorus.frameDeriv_torusPhase, mul_left_comm, mul_comm (starRingEnd ℂ _),
    Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_torusPhase]
  simp
  field_simp

/-- Its angular form vanishes nowhere. -/
theorem angularForm_thirdPhase_ne_zero (m : Torus) :
    Manifold.angularForm (𝓡 3) thirdPhase m ≠ 0 := fun h => by
  obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective m
  have h1 := angularForm_thirdPhase z
  rw [h] at h1
  exact zero_ne_one h1

/-- The circle meets the torus where the third coordinate is an integer in one point. -/
theorem dualCircle_inter_thirdPhase :
    dualCircle ∩ {m | thirdPhase m = 1} = {proj (0 : Coord 3)} := by
  ext q
  obtain ⟨z, rfl⟩ := Manifold.FlatTorus.proj_surjective q
  rw [mem_inter_iff, mem_dualCircle_proj, mem_ofPred_eq, thirdPhase_proj_eq_one,
    mem_singleton_iff, eq_comm, Manifold.FlatTorus.proj_eq_proj_iff]
  simp [Fin.forall_fin_succ, and_assoc]

/-- The circle is a closed curve transverse to the torus where the third coordinate is an
integer. -/
theorem isTransverseCurve_dualCircle :
    InstantonFloer.Admissible.IsTransverseCurve (𝓡 3) thirdPhase dualCircle := by
  open InstantonFloer.TorusAxis in
  refine ⟨1, fun _ => ⟨circle 2 0, (isSmoothEmbedding_circle 2 0).contMDiff⟩,
    fun _ => (isSmoothEmbedding_circle 2 0).isEmbedding,
    fun a b h => absurd (Subsingleton.elim a b) h, ?_, fun _ t => ?_⟩
  · rw [iUnion_const]
    show dualCircle = range (circle 2 0)
    rw [range_circle]
    ext q
    conv_lhs => rw [← proj_lift q, mem_dualCircle_proj]
    conv_rhs => rw [← proj_lift q]
    have key : ∀ r : ℝ, ((r : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) ↔
        ∃ n : ℤ, r = n := fun r => by
      rw [show ((0 : ℝ) : AddCircle (1 : ℝ)) = 0 from rfl, AddCircle.coe_eq_zero_iff]
      simp [eq_comm]
    constructor
    · rintro ⟨h0, h1⟩ i hi
      fin_cases i
      · exact (key _).2 h0
      · exact (key _).2 h1
      · exact absurd rfl hi
    · intro h
      exact ⟨(key _).1 (h 0 (by decide)), (key _).1 (h 1 (by decide))⟩
  · have e : (fun s : ℝ => circle 2 0 (Circle.exp s)) = curve 2 0 :=
      funext (Manifold.circleDescent_exp (periodic_curve 2 0))
    have hv : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (curve 2 0) t (1 : ℝ) =
        (1 / (2 * π)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      have hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (line 2 0) t :=
        ((contDiff_line 2 0).contMDiff t).mdifferentiableAt (by simp)
      have hp : MDifferentiableAt (𝓡 3) (𝓡 3) (proj : Coord 3 → Torus) (line 2 0 t) :=
        (Manifold.FlatTorus.contMDiff_proj 1 _).mdifferentiableAt one_ne_zero
      rw [show curve 2 0 = (proj : Coord 3 → Torus) ∘ line 2 0 from rfl, mfderiv_comp t hp hl,
        Manifold.FlatTorus.mfderiv_proj, mfderiv_eq_fderiv]
      show fderiv ℝ (line 2 0) t 1 = _
      rw [(hasDerivAt_line 2 0 t).hasFDerivAt.fderiv]
      simp
    have hv' : ∀ f : ℝ → Torus, f = curve 2 0 →
        (show Coord 3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t (1 : ℝ)) =
          (1 / (2 * π)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      rintro f rfl
      exact hv
    have hform : ∀ (q : Torus) (v : Coord 3), q = proj (line 2 0 t) →
        v = (1 / (2 * π)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) →
        Manifold.angularForm (𝓡 3) thirdPhase q (fun _ => v) ≠ 0 := by
      rintro q v rfl rfl
      refine ne_of_eq_of_ne ((Manifold.angularForm (𝓡 3) thirdPhase _).map_smul_univ
        (fun _ => 1 / (2 * π)) fun _ => EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ?_
      rw [angularForm_thirdPhase]
      simp [Real.pi_ne_zero]
    refine ⟨fun h => ?_, fun _ => hform _ _ (congrFun e t) (hv' _ e)⟩
    have h0 : (1 / (2 * π)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = 0 :=
      (hv' _ e).symm.trans h
    simpa [Real.pi_ne_zero] using congrArg (fun v => v 2) h0

/-- The flat charts preserve orientation. -/
theorem isOriented_atlas : atlas.IsOriented := fun _ _ _ _ hl r hr => by
  rw [jacobian_lift hl hr, Matrix.det_one]
  norm_num

/-- The circle crosses that torus once. -/
theorem ncard_dualCircle_inter : (dualCircle ∩ {m | thirdPhase m = 1}).ncard = 1 := by
  rw [dualCircle_inter_thirdPhase, ncard_singleton]

/-- A critical marked connection without perturbation has no automorphism of determinant one but
the identity. -/
theorem isIso_self_eq_one_of_mem_criticalSet (c : MarkedConnection atlas (univ : Set Torus)
      dualCircle) {τ : FrameZeroForm atlas}
    (hc : c.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c.spin)
    (hτ : c.IsIso c τ) (i : atlas.Index) {x : Coord 3} (hx : x ∈ atlas.domain i) :
    τ i x = 1 := by
  have : ConnectedSpace Torus := InstantonFloer.TorusAxis.connectedSpace
  exact GaugeAnalysis.isIso_self_eq_one isOriented_atlas contMDiff_thirdPhase (norm_torusPhase _)
    (fun m _ => angularForm_thirdPhase_ne_zero m) isTransverseCurve_dualCircle
    (ncard_dualCircle_inter ▸ odd_one)
    (fun j y hy => FarTopology.Excision.ParallelFrame.curvature_eq_zero metric c.spin hc hy) hτ i x
    hx

/-- For the trivial group of classes an automorphism of a critical marked connection without
perturbation is the identity. -/
theorem eq_one_of_isTwistedIso_bot (c : MarkedConnection atlas (univ : Set Torus) dualCircle)
    {τ : FrameZeroForm atlas}
    (hc : c.form ∈ criticalForms metric ([] : Perturbation atlas univ dualCircle) c.spin)
    (hτ : FarTopology.Excision.IsTwistedIso ⊥ c c τ) (i : atlas.Index) {x : Coord 3}
    (hx : x ∈ atlas.domain i) : τ i x = 1 := by
  obtain ⟨h1, h2, s, hs, h3⟩ := hτ
  obtain rfl := AddSubgroup.mem_bot.1 hs
  refine isIso_self_eq_one_of_mem_criticalSet c hc ⟨h1, h2, (h3 _ ?_ subset_rfl).2
    fun _ _ _ => rfl⟩ i hx
  rw [empty_union]
  exact isOpen_univ.sdiff isClosed_dualCircle

end GaugeAnalysis.TwistedTorus

end
