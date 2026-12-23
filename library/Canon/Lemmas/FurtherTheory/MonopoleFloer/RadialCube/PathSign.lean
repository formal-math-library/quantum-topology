/-
An irreducible trajectory on the flat three-torus has one sign.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.OneSign
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.RadialPath
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.PathSigns

/-!
# One sign for the irreducible trajectory

## Main result

* `RadialCube.exists_forall_isGluingSign`: the sign depends neither on the beginning of the time
  nor on the border with one equation.
-/

open scoped Manifold ContDiff Quaternion
open MonopoleFloer Set Module Manifold Manifold.FlatTorus SeibergWitten UniformSpace
open FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot
open FarTopology.InstantonClosed.Cylinder
open FarTopology.InstantonClosed (FrameFields)
open Supplements (IsGluingSign)
open SpectralFlow (SolvableOperator)
open SingularInstanton (Border)
open FurtherTheory.TorusCube

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.RadialCube

variable {θ : ℝ} {m : Fin 3 → ℝ} {p : ℍ[ℝ]}
  {f g : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))} (hθ : 0 < θ)
  (h1 : θ ≤ 1 / 64) (hm : ∀ k, m k ^ 2 = 1) (hp : ‖p‖ = 1) (hs : unitI * p * unitI = -p)
include hθ h1 hm hp hs

/-- The sign of the path, of its translates and of all borders which are positive on the velocity,
for any measurable space. -/
private theorem exists_sign [i : MeasurableSpace (FlatTorus 3)] [BorelSpace (FlatTorus 3)]
    (hf : f.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0)
      (radialCube (offset θ) (coupling θ)) (cubePoint m 0 p)) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)))
    (hg : g.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0)
      (radialCube (offset θ) (coupling θ)) (cubePoint m (finalRadius θ) p))
        (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)))
    (hv : velocity (radialPath θ m p) ∈ weightedPaths (FlatTorus 3) ∧
      pathOperator isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))
        (radialPath θ m p) (fun _ => 0) (velocity (radialPath θ m p)) = 0) :
    ∃ ε : ℤ, ∀ (τ : ℝ) {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))},
      b.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ)) (fun t => radialPath θ m p (t + τ)) fun _ => 0)
          (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) →
      b.m = 0 → HasPositiveValues b (fun _ : Fin 1 => shift (-τ) (velocity (radialPath θ m p))) →
      ∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ)) (fun t => radialPath θ m p (t + τ)) b f g σ ↔
          σ = ε := by
  obtain rfl : i = borel _ := BorelSpace.measurable_eq
  have hs' : unitI * p * unitI = (-1 : ℝ) • p := hs.trans (neg_one_smul ℝ p).symm
  have hb := radialTime_bounds hθ
  have hn := contMDiff_direction datum.isLocalFrameOn datum.field datum.contMDiff_field
    datum.field_ne_zero
  have hT := solvableOperator_of_frame datum.contMDiff_field datum.field_ne_zero (hn := hn)
  obtain ⟨K, hK, N', hN', h2, h3⟩ := exists_haveOperators_datum (β := offset θ) (κ := coupling θ)
    (m := m) (hT := hT) (fun a => (hb a).1) hp hs' (isConverging_radialTime hθ)
  obtain ⟨k', B, hB, hB'⟩ := exists_isSquareTerm hK hN' isConverging_switchTime
  have hR : finalRadius θ ^ 2 = 8 * θ * (1 + 2 * θ) := Real.sq_sqrt (by positivity)
  obtain ⟨ε, hε⟩ := SliceDatum.exists_forall_isGluingSign_iff h2 h3 hB hB' (fun τ x y =>
    eq_zero_of_isWeakEigenvector_datum (r := finalRadius θ) (fun k hk => by simpa [hk] using hm k)
      (Real.sqrt_nonneg _) hp hs' (by
        rw [hR, offset, coupling]
        intro h
        field_simp at h
        linarith) (by linarith [radius_bound hθ h1, Real.pi_pos]) (h2 ⊤) fun v w => by
      rw [← Completion.inner_coe (K ⊤ v), ← Completion.inner_coe v, ← hB',
        ContinuousLinearMap.adjoint_inner_right, hB.apply_coe]
      simp [switchTime]) hf hg (v := fun _ : Fin 1 => velocity (radialPath θ m p))
        (fun _ => hv.1) (fun _ => hv.2) zero_le_one 0
  exact ⟨ε, fun τ b h4 h5 h6 => hε τ h4 h5 h6 fun j => (Fin.cast h5 j).elim0⟩

/-- **The irreducible trajectory has one sign**, for all borders with one equation. -/
theorem exists_forall_isGluingSign
    (hf : f.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0)
      (radialCube (offset θ) (coupling θ)) (cubePoint m 0 p)) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)))
    (hg : g.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0)
      (radialCube (offset θ) (coupling θ)) (cubePoint m (finalRadius θ) p))
        (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3))) :
    ∃ ε : ℤ, ∀ (τ : ℝ) {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))},
      IsRigidBorder isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))
        (fun t => radialPath θ m p (t + τ)) b → b.m = 0 →
      ∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ)) (fun t => radialPath θ m p (t + τ)) b f g σ ↔
          σ = ε := by
  obtain ⟨ε, hε⟩ := exists_sign hθ h1 hm hp hs hf hg (velocity_radialPath_mem (m := m) hθ hp hs)
  refine ⟨ε, fun τ b ⟨h2, hn, hQ⟩ h3 => hε τ h2 h3 ⟨hn, ?_⟩⟩
  rw [Matrix.det_fin_one]
  have h4 := hQ (Fin.cast hn.symm 0)
  rwa [← shift_velocity_radialPath] at h4

end FurtherTheory.RadialCube
