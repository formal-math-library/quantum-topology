/-
The trajectories between the sixteen critical classes on the flat three-torus have one sign each.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.OneSign
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Normals
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.OrientedPaths
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.VertexGap

/-!
# One sign for each trajectory

The sign of a trajectory along an edge of the cube does not depend on its beginning in time nor on
the border, as long as this orients the solutions and completes the operator in the right way.  The
same holds for the trajectories between the eigenspaces.

## Main results

* `TorusCube.exists_forall_isGluingSign_rigid`: borders with one equation along an edge.
* `TorusCube.exists_forall_isGluingSign_normal`: borders with two equations, from an unstable to
  a stable class.
* `TorusCube.exists_forall_isGluingSign_plane`: the trajectories between the eigenspaces.
-/

open scoped Manifold ContDiff Quaternion
open MonopoleFloer Set Module Manifold Manifold.FlatTorus SeibergWitten UniformSpace
open FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot
open FarTopology.InstantonClosed.Cylinder
open FarTopology.InstantonClosed (FrameFields)
open Supplements (IsGluingSign)
open SpectralFlow (SolvableOperator)
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherTheory.TorusCube

variable {ν : Fin 3 → ℝ} {β s : ℝ}
  {f g : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}

section Paths

variable {m : EReal → Fin 3 → ℝ} {p : EReal → ℍ[ℝ]} (hm : IsConverging m) (hp : IsConverging p)
  (h1 : ∀ a, ‖p a‖ = 1) (hm0 : ∀ k, m ⊤ k ≠ 0) (hs : unitI * p ⊤ * unitI = s • p ⊤)
  (h0 : s + ν ⬝ᵥ m ⊤ + β ≠ 0)
include hm hp h1 hm0 hs h0

/-- **The sign of a path of constant data**, of its translates and of all borders which orient given
solutions. -/
private theorem exists_forall_isGluingSign [i : MeasurableSpace (FlatTorus 3)]
    [BorelSpace (FlatTorus 3)]
    (hf : f.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (m ⊥) 0 (p ⊥))) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    (hg : g.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (cubePoint (m ⊤) 0 (p ⊤))) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
        (evalForms (FlatTorus 3)))
    {k : ℕ} {v : Fin k → ExtendedPath (FlatTorus 3)} (hv : ∀ j, v j ∈ weightedPaths (FlatTorus 3) ∧
      pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t : ℝ => cubePoint (m t) 0 (p t)) (fun _ => 0) (v j) = 0)
    {N : ℕ} (hN : N ≤ 1) (ψ : ExtendedPath (FlatTorus 3)) :
    ∃ ε : ℤ, ∀ (τ : ℝ) {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))},
      b.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t : ℝ => cubePoint (m (t + τ)) 0 (p (t + τ))) fun _ => 0) (weightedPaths (FlatTorus 3))
          (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) → b.m = N →
      (∃ h : b.n = k, 0 < (Matrix.of fun i j : Fin k =>
        b.Q (shift (-τ) (v j)) (Fin.cast h.symm i)).det) →
      (∀ j, ∃ r : ℝ, 0 < r ∧ ∃ u ∈ weightedPaths (FlatTorus 3),
        pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
          (fun t : ℝ => cubePoint (m t) 0 (p t)) (fun _ => 0) u = shift τ (b.ψ j) - r • ψ) →
      ∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t : ℝ => cubePoint (m (t + τ)) 0 (p (t + τ))) b f g σ ↔ σ = ε := by
  obtain rfl : i = borel _ := BorelSpace.measurable_eq
  have hn := contMDiff_direction datum.isLocalFrameOn datum.field datum.contMDiff_field
    datum.field_ne_zero
  have hT := solvableOperator_of_frame datum.contMDiff_field datum.field_ne_zero (hn := hn)
  obtain ⟨K, hK, N', hN', h2, h3⟩ :=
    exists_haveOperators_datum (ν := ν) (β := β) (hT := hT) hm hp h1
  obtain ⟨k', B, hB, hB'⟩ := exists_isSquareTerm hK hN' isConverging_switchTime
  exact SliceDatum.exists_forall_isGluingSign_iff h2 h3 hB hB' (fun τ x y =>
    eq_zero_of_isWeakEigenvector_datum hm0 (h1 ⊤) hs h0 (h2 ⊤) fun v w => by
      rw [← Completion.inner_coe (K ⊤ v), ← Completion.inner_coe v, ← hB',
        ContinuousLinearMap.adjoint_inner_right, hB.apply_coe]
      simp [switchTime]) hf hg (fun j => (hv j).1) (fun j => (hv j).2) hN ψ

end Paths

/-- One obstructing vector along a path, if there are any. -/
private theorem exists_isObstructingVector (γ : ℝ → BlownUp (FlatTorus 3)) :
    ∃ ψ, ∀ {ψ'}, IsObstructingVector γ ψ' → IsObstructingVector γ ψ := by
  by_cases h : ∃ ψ, IsObstructingVector γ ψ
  exacts [⟨h.choose, fun _ => h.choose_spec⟩, ⟨0, fun h' => (h ⟨_, h'⟩).elim⟩]

section Edge

variable {m : Fin 3 → ℝ} {k : Fin 3} {p : ℍ[ℝ]} (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1)
  (hs : unitI * p * unitI = s • p)
  (hf : f.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
    (cubePoint (Function.update m k (-1)) 0 p)) (weightedPaths (FlatTorus 3))
      (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)))
  (hg : g.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
    (cubePoint (Function.update m k 1) 0 p)) (weightedPaths (FlatTorus 3))
      (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)))
include hm hp hs hf hg

private theorem exists_forall_isGluingSign_edge (h0 : s + ν ⬝ᵥ Function.update m k 1 + β ≠ 0)
    {K : ℕ} {v : Fin K → ExtendedPath (FlatTorus 3)} (hv : ∀ j, v j ∈ weightedPaths (FlatTorus 3) ∧
      pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (crossPath m k p)
        (fun _ => 0) (v j) = 0)
    {N : ℕ} (hN : N ≤ 1) (ψ : ExtendedPath (FlatTorus 3)) :
    ∃ ε : ℤ, ∀ (τ : ℝ) {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))},
      b.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => crossPath m k p (t + τ)) fun _ => 0) (weightedPaths (FlatTorus 3))
          (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) → b.m = N →
      (∃ h : b.n = K, 0 < (Matrix.of fun i j : Fin K =>
        b.Q (shift (-τ) (v j)) (Fin.cast h.symm i)).det) →
      (∀ j, ∃ r : ℝ, 0 < r ∧ ∃ u ∈ weightedPaths (FlatTorus 3),
        pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (crossPath m k p)
          (fun _ => 0) u = shift τ (b.ψ j) - r • ψ) →
      ∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => crossPath m k p (t + τ)) b f g σ ↔ σ = ε :=
  exists_forall_isGluingSign (m := fun a => Function.update m k (crossTime a))
    (p := fun _ => p) (isConverging_comp isConverging_crossTime (contDiff_update ∞ m k)) (.const _)
    (fun _ => hp) (fun j hj => by
      have h1 : Function.update m k 1 j = 0 := hj
      by_cases h : j = k
      · simp [h] at h1
      · simpa [show m j = 0 by simpa [h] using h1] using hm j) hs h0 hf hg hv hN ψ

/-- **A trajectory along an edge has one sign**, for all borders with one equation and with as many
obstructing vectors as are needed. -/
theorem exists_forall_isGluingSign_rigid {N : ℕ}
    (hN : NeedsUnknowns N (s + ν ⬝ᵥ Function.update m k (-1) + β)
      (s + ν ⬝ᵥ Function.update m k 1 + β)) :
    ∃ ε : ℤ, ∀ (τ : ℝ) {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))},
      IsRigidBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => crossPath m k p (t + τ)) b → b.m = N →
      (∀ j, IsObstructingVector (fun t => crossPath m k p (t + τ)) (b.ψ j)) →
      ∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => crossPath m k p (t + τ)) b f g σ ↔ σ = ε := by
  have hv := velocity_crossPath_mem (ν := ν) (β := β) (m := m) (k := k) hp 0
  simp only [add_zero] at hv
  have h0 : s + ν ⬝ᵥ Function.update m k 1 + β ≠ 0 := by
    rcases hN with ⟨-, h⟩ | ⟨-, -, h⟩
    exacts [right_ne_zero_of_mul h.ne', h.ne]
  obtain ⟨ψ, hψ⟩ := exists_isObstructingVector (crossPath m k p)
  obtain ⟨ε, hε⟩ := exists_forall_isGluingSign_edge hm hp hs hf hg h0
    (v := ![velocity (crossPath m k p)]) (fun j => by fin_cases j; exact hv) (N := N)
    (by rcases hN with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) ψ
  refine ⟨ε, fun τ b h1 h2 h3 => hε τ h1.1 h2 (det_pos_of_isRigidBorder h1) fun j => ?_⟩
  rcases hN with ⟨rfl, -⟩ | ⟨-, h4, h5⟩
  · exact (Fin.cast h2 j).elim0
  · obtain ⟨n, F⟩ := exists_isMovingFrame hp hs
    obtain ⟨h, hr⟩ := exists_hasRatesAt_cross ν m β s k
    have h6 := isObstructingVector_shift (h3 j)
    exact F.exists_sub_obstructing hr h4 h5 h6 (hψ h6)

/-- **From an unstable to a stable class** it has one sign, for all borders which are positive on
the velocity followed by a solution that points out of the blow-up. -/
theorem exists_forall_isGluingSign_normal (h0 : s + ν ⬝ᵥ Function.update m k (-1) + β < 0)
    (h1 : 0 < s + ν ⬝ᵥ Function.update m k 1 + β) :
    ∃ ε : ℤ, ∀ (τ : ℝ) {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))},
      b.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => crossPath m k p (t + τ)) fun _ => 0) (weightedPaths (FlatTorus 3))
          (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) → b.m = 0 →
      (∃ w ∈ weightedPaths (FlatTorus 3), pathOperator isLocalFrameOn_torus (torusFrame 0)
          (cubePerturbation ν β) (fun t => crossPath m k p (t + τ)) (fun _ => 0) w = 0 ∧
        (toTangent (torusFrame (d := 3)) (crossPath m k p (0 + τ)) (w 0).2).2.1 < 0 ∧
        ∃ h : b.n = 2, 0 < (Matrix.of fun i j : Fin 2 =>
          b.Q ((![velocity fun t => crossPath m k p (t + τ), w] : Fin 2 → _) j)
            (Fin.cast h.symm i)).det) →
      ∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => crossPath m k p (t + τ)) b f g σ ↔ σ = ε := by
  obtain ⟨h, hr⟩ := exists_hasRatesAt_cross ν m β s k
  have hv := velocity_crossPath_mem (ν := ν) (β := β) (m := m) (k := k) hp 0
  have hn := normal_mem hp hs hr h0 h1 0
  simp only [add_zero] at hv hn
  obtain ⟨ε, hε⟩ := exists_forall_isGluingSign_edge hm hp hs hf hg h1.ne'
    (v := ![velocity (crossPath m k p), constantPath fun t => -h t • (0, 0, p)])
    (fun j => by fin_cases j; exacts [hv, hn]) zero_le_one 0
  exact ⟨ε, fun τ b h2 h3 ⟨w, hw, hw0, ho, hb⟩ => hε τ h2 h3
    (det_pos_of_normal hp hs hr h0 h1 τ h2 hw hw0 ho hb) fun j => (Fin.cast h3 j).elim0⟩

end Edge

section Turn

variable {m : Fin 3 → ℝ} {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y)
  (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hm : ∀ j, m j ^ 2 = 1)
  (hf : f.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
    (cubePoint m 0 x)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
      (evalForms (FlatTorus 3)))
  (hg : g.IsFraming (endOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
    (cubePoint m 0 y)) (weightedPaths (FlatTorus 3)) (weightedPaths (FlatTorus 3))
      (evalForms (FlatTorus 3)))
include ex ey hx hy hm hf hg

/-- **A trajectory between the eigenspaces has one sign**, for all borders with as many obstructing
vectors as are needed which orient the solutions as the section does. -/
theorem exists_forall_isGluingSign_plane {N : ℕ}
    (hN : NeedsUnknowns N (1 + ν ⬝ᵥ m + β) (-1 + ν ⬝ᵥ m + β)) :
    ∃ ε : ℤ, ∀ {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))},
      IsPlaneBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (valueSection (x - y)) (turnPath m x y) b → b.m = N →
      (∀ j, IsObstructingVector (turnPath m x y) (b.ψ j)) →
      ∀ σ, IsGluingSign isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (turnPath m x y) b f g σ ↔ σ = ε := by
  by_cases h : ∃ b, IsPlaneBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
    (valueSection (x - y)) (turnPath m x y) b
  swap
  · exact ⟨0, fun {b} h1 => (h ⟨b, h1⟩).elim⟩
  obtain ⟨b₀, -, -, w, hw, -, ho⟩ := h
  rw [sectionDeriv_turnPath ex ey hx hy, sectionDeriv_turnPath ex ey hx hy] at ho
  have h0 : -1 + ν ⬝ᵥ m + β ≠ 0 := by
    rcases hN with ⟨-, h⟩ | ⟨-, -, h⟩
    exacts [right_ne_zero_of_mul h.ne', h.ne]
  obtain ⟨ψ, hψ⟩ := exists_isObstructingVector (turnPath m x y)
  obtain ⟨ε, hε⟩ := exists_forall_isGluingSign (ν := ν) (β := β) (s := -1) (v := w)
    (m := fun _ => m) (p := turnTime x y) (.const _) (isConverging_turnTime x y)
    (EReal.rec hx (norm_turnSpinor ex ey hx hy) hy)
    (fun j hj => by simpa [show m j = 0 from hj] using hm j) (ey.trans (neg_one_smul ℝ y).symm)
    h0 hf hg hw (N := N) (by rcases hN with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp) ψ
  refine ⟨ε, fun {b} h4 h5 h6 σ => ?_⟩
  have h7 := hε 0 (b := b)
  have h8 (v : ExtendedPath (FlatTorus 3)) : shift 0 v = v := funext fun t => by simp [shift]
  simp only [neg_zero, EReal.coe_zero, add_zero, h8] at h7
  refine h7 h4.1 h5 (det_pos_of_isPlaneBorder ex ey hx hy hw ho h4) (fun j => ?_) σ
  rcases hN with ⟨rfl, -⟩ | ⟨-, h9, h10⟩
  · exact (Fin.cast h5 j).elim0
  · obtain ⟨h, hr⟩ := exists_hasRatesAt_turn ν m β
    exact (isMovingFrame_turnSpinor ex ey hx hy).exists_sub_obstructing (m := fun _ => m) hr h9 h10
      (h6 j) (hψ (h6 j))

end Turn

end FurtherTheory.TorusCube
