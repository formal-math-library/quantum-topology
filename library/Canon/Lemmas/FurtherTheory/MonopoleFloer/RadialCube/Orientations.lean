/-
Orientations of the critical points of a flow with irreducible trajectories on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.RadialCube.Gap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedPath

/-!
# Orientations of the critical classes

## Main results

* `RadialCube.exists_isFraming_endOperator`: the operator of a critical point has a framing.
* `RadialCube.exists_isRepresentedBy_and_isFraming`: the critical classes can be oriented.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Module Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open UniformSpace
open FurtherProofs FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed.Cylinder
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)
open SingularInstanton (Border)
open FurtherTheory.TorusCube

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.RadialCube

section Framing

variable {β κ s r : ℝ} {m : Fin 3 → ℝ} {p : ℍ[ℝ]} (hm : ∀ k, m k ≠ 0) (hr : 0 ≤ r) (hp : ‖p‖ = 1)
  (hs : unitI * p * unitI = s • p) (h0 : s + (β + 3 * κ * r ^ 2) ≠ 0)
  (hrπ : 3 + r ^ 2 < 2 * Real.pi)
include hm hr hp hs h0 hrπ

/-- The operator of a critical point has a framing, for the measurable space of the slice. -/
private theorem exists_isFraming_datum :
    ∃ b : Border (ExtendedPath datum.Slice) (ExtendedPath datum.Slice),
      b.IsFraming (endOperator datum.isLocalFrameOn datum.field (radialCube β κ)
        (cubePoint m r p)) (weightedPaths datum.Slice) (weightedPaths datum.Slice)
          (evalForms datum.Slice) := by
  have hn := contMDiff_direction datum.isLocalFrameOn datum.field datum.contMDiff_field
    datum.field_ne_zero
  have hT := solvableOperator_of_frame datum.contMDiff_field datum.field_ne_zero (hn := hn)
  obtain ⟨K, hK, N, hN, h1, h2⟩ := exists_haveOperators_datum (β := β) (κ := κ) (m := m) (hT := hT)
    (fun _ => hr) hp hs (IsConverging.const r)
  obtain ⟨K', h⟩ := add_mem hK (smul_mem_convergingTerms isConverging_switchTime (sub_mem hN hK))
  obtain ⟨-, -, B, -, -, -, -, h3, h4⟩ := h.exists_isOrderZero
  refine SliceDatum.exists_isFraming h (fun τ x y => eq_zero_of_isWeakEigenvector_datum hm hr hp hs
    h0 hrπ (h1 ⊤) fun v w => ?_) fun t v => h1.deform h2 _ t v
  rw [← Completion.inner_coe (K ⊤ v), ← Completion.inner_coe v, ← h4, h3]
  simp [InstantonKnot.switchTime]

/-- **The operator of a critical point has a framing.** -/
theorem exists_isFraming_endOperator [i : MeasurableSpace (FlatTorus 3)]
    [BorelSpace (FlatTorus 3)] :
    ∃ b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)),
      b.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (radialCube β κ)
        (cubePoint m r p)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
          (evalForms (FlatTorus 3)) := by
  obtain rfl : i = borel _ := BorelSpace.measurable_eq
  exact exists_isFraming_datum hm hr hp hs h0 hrπ

end Framing

variable {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1 / 64)
include h0 h1

/-- The final radius is small. -/
theorem radius_bound : 3 + 8 * θ * (1 + 2 * θ) < Real.pi := by
  nlinarith [Real.pi_gt_d4]

/-- **The critical points**: their radii are small, and their radial parts are non-degenerate. -/
theorem exists_of_isCriticalPoint {c : BlownUp (FlatTorus 3)}
    (hc : IsCriticalPoint isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ))
      c) : ∃ (m : Fin 3 → ℝ) (r s : ℝ) (p : ℍ[ℝ]), (∀ k, m k ^ 2 = 1) ∧ 0 ≤ r ∧ ‖p‖ = 1 ∧
        unitI * p * unitI = s • p ∧ (r = 0 ∨ s = -1 ∧ r ^ 2 = 8 * θ * (1 + 2 * θ)) ∧
          s + (offset θ + 3 * coupling θ * r ^ 2) ≠ 0 ∧ c = cubePoint m r p := by
  obtain ⟨m, r, s, p, hm, hr, hp, hs, hrs, rfl⟩ := isCriticalPoint_radialCube_iff.1 hc
  have hs2 := sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hp ▸ one_ne_zero)) hs
  have hκ : 0 < coupling θ := by
    rw [coupling]
    positivity
  have h2 : r = 0 ∨ s = -1 ∧ r ^ 2 = 8 * θ * (1 + 2 * θ) := by
    refine (mul_eq_zero.1 hrs).symm.imp id fun h => ?_
    have h3 : 0 ≤ coupling θ * r ^ 2 := by positivity
    have h4 : s = -1 := (mul_self_eq_one_iff.1 ((sq s).symm.trans hs2)).resolve_left fun h4 => by
      rw [h4, offset] at h
      linarith
    refine ⟨h4, ?_⟩
    rw [h4, offset, coupling] at h
    field_simp at h
    linarith
  refine ⟨m, r, s, p, hm, hr, hp, hs, h2, ?_, rfl⟩
  rcases h2 with rfl | ⟨rfl, h2⟩
  · rcases mul_self_eq_one_iff.1 ((sq s).symm.trans hs2) with rfl | rfl <;> rw [offset]
    · intro h
      linarith
    · intro h
      linarith
  · rw [h2, offset, coupling]
    intro h
    field_simp at h
    linarith

/-- **The critical classes can be oriented.** -/
theorem exists_isRepresentedBy_and_isFraming :
    ∃ (c : CriticalClass isLocalFrameOn_torus (torusFrame 0) (radialCube (offset θ) (coupling θ)) →
        BlownUp (FlatTorus 3))
      (f : CriticalClass isLocalFrameOn_torus (torusFrame 0)
        (radialCube (offset θ) (coupling θ)) →
          Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))),
      ∀ a, a.IsRepresentedBy isLocalFrameOn_torus (torusFrame 0)
          (radialCube (offset θ) (coupling θ)) (c a) ∧
        (f a).IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0)
          (radialCube (offset θ) (coupling θ)) (c a)) (weightedPaths _) (weightedPaths _)
            (evalForms _) := by
  have h (a : CriticalClass isLocalFrameOn_torus (torusFrame 0)
      (radialCube (offset θ) (coupling θ))) : ∃ c, a.IsRepresentedBy isLocalFrameOn_torus
        (torusFrame 0) (radialCube (offset θ) (coupling θ)) c :=
    Quot.inductionOn a fun c => ⟨c.1, c.2, rfl⟩
  choose c hc using h
  have h (a : CriticalClass isLocalFrameOn_torus (torusFrame 0)
      (radialCube (offset θ) (coupling θ))) :
      ∃ b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3)),
        b.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0)
          (radialCube (offset θ) (coupling θ)) (c a)) (weightedPaths _) (weightedPaths _)
            (evalForms _) := by
    obtain ⟨m, r, s, p, hm, hr, hp, hs, h2, h3, h4⟩ := exists_of_isCriticalPoint h0 h1 (hc a).choose
    rw [h4]
    refine exists_isFraming_endOperator (fun k hk => by simpa [hk] using hm k) hr hp hs h3 ?_
    have h5 := radius_bound h0 h1
    rcases h2 with rfl | ⟨-, h2⟩
    · nlinarith [Real.pi_gt_three]
    · linarith [Real.pi_pos]
  choose f hf using h
  exact ⟨c, f, fun a => ⟨hc a, hf a⟩⟩

end FurtherTheory.RadialCube
