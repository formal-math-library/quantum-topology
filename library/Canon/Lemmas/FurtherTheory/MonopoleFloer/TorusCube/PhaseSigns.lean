/-
Constant gauge transformations and signs of trajectories on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.CarriedSigns
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Borders
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Phases

/-!
# Phases and signs

A complex number of norm one carries a path of constant data and the borders along it to others with
the same sign.

## Main definition

* `TorusCube.phaseBorder z b`: the border carried along by the phase `z`.

## Main result

* `TorusCube.isGluingSign_phaseBorder_iff`: **the signs**.
-/

open scoped Manifold Quaternion RealInnerProductSpace
open MonopoleFloer Manifold Manifold.FlatTorus SeibergWitten
open FurtherProofs.MonopoleKnot
open Supplements (IsGluingSign)
open SingularInstanton (Border)

noncomputable section

namespace FurtherTheory.TorusCube

/-- The phases act by the product. -/
theorem phase_mul_phase (z w : ℂ) : phase z * phase w = phase (z * w) := by
  ext <;> simp [phase, unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

/-- The phase `1` is trivial. -/
theorem phase_one : phase 1 = 1 := by simp [phase]

/-- The border `b` carried along by the phase `z`. -/
def phaseBorder (z : ℂ) (b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) :
    Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)) :=
  b.transport (gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) fun _ => z)
    (gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) fun _ => z⁻¹)

variable {ν : Fin 3 → ℝ} {β : ℝ} {z w : ℂ}
  {b f g : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}

/-- Phases act by the product. -/
theorem phaseBorder_phaseBorder (z w : ℂ)
    (b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) :
    phaseBorder z (phaseBorder w b) = phaseBorder (w * z) b := by
  have h (z w : ℂ) (v : ExtendedPath (FlatTorus 3)) :
      gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) (fun _ => z)
        (gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) (fun _ => w) v) =
      gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0)
        (fun _ => w * z) v :=
    funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y =>
      spinorSMul_spinorSMul (direction_sq_add_sq_add_sq _ _ (torusFrame_ne_zero 0 y)) _ _ _))
  obtain ⟨m, n, ψ, Q, M⟩ := b
  simp only [phaseBorder, Border.transport, h, mul_inv, mul_comm]
  rfl

/-- The phase `1` acts trivially. -/
theorem phaseBorder_one (b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))) :
    phaseBorder 1 b = b := by
  have h (v : ExtendedPath (FlatTorus 3)) :
      gaugePath (e := torusFrame (d := 3)) isLocalFrameOn_torus (torusFrame 0) (fun _ => 1) v = v :=
    funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y => by simp [gaugePath, spinorSMul]))
  obtain ⟨m, n, ψ, Q, M⟩ := b
  simp only [phaseBorder, Border.transport, h, inv_one]
  rfl

/-- Phases carry the borders made of constants to each other. -/
theorem phaseBorder_cubeBorder (hz : ‖z‖ = 1) {N K : ℕ} (χ : Fin N → ℝ → ℝ) (p : ℝ → ℍ[ℝ])
    (v : Fin K → (Fin 3 → ℝ) × ℍ[ℝ]) : phaseBorder z (cubeBorder χ p v) =
      cubeBorder χ (fun t => p t * phase z) fun i => ((v i).1, (v i).2 * phase z) := by
  have h (z : ℂ) (y : FlatTorus 3) (q : ℍ[ℝ]) :
      spinorSMul (direction isLocalFrameOn_torus (torusFrame 0) y) z q = q * phase z := by
    simp [spinorSMul, direction_torus, phase, unitI]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz ▸ one_ne_zero)
  have h1 (q r : ℍ[ℝ]) : inner ℝ q (r * phase z⁻¹) = inner ℝ (q * phase z) r := by
    rw [← inner_mul_phase hz, mul_assoc, phase_mul_phase, inv_mul_cancel₀ hz0, phase_one, mul_one]
  refine congrArg (fun x => (⟨N, K, x⟩ : Border _ _)) (Prod.ext ?_ (Prod.ext ?_ rfl))
  · exact funext fun j => funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y =>
      (h z y _).trans (smul_mul_assoc _ _ _)))
  · exact funext fun u => funext fun i => congrArg (_ + ·)
      ((congrArg (inner ℝ _) (h z⁻¹ 0 _)).trans (h1 _ _))

/-- **Phases carry the signs along** a path to those along the image. -/
theorem isGluingSign_phaseBorder_iff {m : ℝ → Fin 3 → ℝ} {p : ℝ → ℍ[ℝ]} (hp : ∀ t, ‖p t‖ = 1)
    (hz : ‖z‖ = 1) {σ : ℤ} :
    IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => cubePoint (m t) 0 (p t * phase z)) (phaseBorder z b) (phaseBorder z f)
        (phaseBorder z g) σ ↔
      IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => cubePoint (m t) 0 (p t)) b f g σ := by
  have hu := torusFrame_ne_zero (d := 3) 0
  have hn := contMDiff_direction isLocalFrameOn_torus _ (contMDiff_torusFrame 0) hu
  have hg := const_mem_gaugeGroup (Y := FlatTorus 3) hz
  obtain ⟨φ, h1, h2⟩ := exists_linearEquiv_gaugePath (e := torusFrame (d := 3))
    (he := isLocalFrameOn_torus) hu hg
  have h : CarriesPath isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) φ
      (fun t => cubePoint (m t) 0 (p t)) fun t => cubePoint (m t) 0 (p t * phase z) := by
    refine ⟨fun v => ⟨fun hv => ?_, fun hv => ?_⟩, fun l => ⟨fun hl => ?_, fun hl => ?_⟩,
      fun c v => by rw [h1]; rfl, fun v => ?_, fun c s v hv => ?_⟩
    · rw [← φ.symm_apply_apply v, h2]
      exact gaugePath_mem_slowPaths hn hu (inv_mem_gaugeGroup hg) hv
    · exact h1 ▸ gaugePath_mem_slowPaths hn hu hg hv
    · have h3 := comp_gaugePath_mem_evalForms (he := isLocalFrameOn_torus) hu hg hl
      simpa [← h1] using h3
    · exact h2 ▸ comp_gaugePath_mem_evalForms hu (inv_mem_gaugeGroup hg) hl
    · rw [h1]
      refine funext fun t => Prod.ext rfl (Prod.ext rfl (funext fun y => ?_))
      have h3 := direction_sq_add_sq_add_sq isLocalFrameOn_torus _ (hu y)
      simp only [gaugePath, extendedI, spinorSMul_spinorSMul h3, mul_comm]
    · rw [h1]
      exact (pathOperator_gaugePath (fun t => hp (t + c)) hz s hv).symm
  simp only [phaseBorder, ← h1, ← h2]
  exact h.isGluingSign_iff

end FurtherTheory.TorusCube
