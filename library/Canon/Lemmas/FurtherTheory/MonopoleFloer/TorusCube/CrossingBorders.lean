/-
The borders that orient the rigid reducible trajectories of the flow with sixteen critical classes
on the flat three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Borders
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Crossing

/-!
# Borders along the edges of the cube

## Main results

* `TorusCube.isRigidBorder_crossPath`: the borders with one equation.
* `TorusCube.exists_isRigidBorder_crossPath`, `TorusCube.exists_isCompleted_crossPath`: they exist.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter
open SingularInstanton (Border)

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν m : Fin 3 → ℝ} {β s : ℝ} {k : Fin 3} {p : ℍ[ℝ]}

/-- A unit vector in the other eigenspace completes the frame. -/
theorem exists_isMovingFrame (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p) :
    ∃ n : ℍ[ℝ], IsMovingFrame (fun _ => p) (fun _ => n) (fun _ => s) fun _ => 0 := by
  have hs2 := sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hp ▸ one_ne_zero)) hs
  have hJ : unitI * imQ (Pi.single 1 1) = -(imQ (Pi.single 1 1) * unitI) := by
    ext <;> simp [unitI, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  set n := imQ (Pi.single 1 1) * p with hn
  have hn1 : unitI * n * unitI = -(s • n) := by
    rw [hn, ← mul_assoc, hJ, neg_mul, neg_mul, mul_assoc _ unitI p, mul_assoc, hs, mul_smul_comm]
  have h0 (q : ℍ[ℝ]) (hq : unitI * q * unitI = s • q) : ⟪q, n⟫ = 0 := by
    have h1 := inner_unitI_mul_mul q n
    rw [hn1, hq, inner_neg_right, real_inner_smul_right, real_inner_smul_left] at h1
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs2
    exact (mul_eq_zero.1 (self_eq_neg.1 h1.symm)).resolve_left hs0
  refine ⟨n, ⟨contDiff_const, contDiff_const, contDiff_const⟩, fun _ => ⟨hp, ?_⟩,
    fun _ => ⟨h0 p hs, h0 _ ?_⟩, fun _ => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩
  · rw [hn, norm_mul, norm_imQ_single, hp, one_mul]
  · rw [← mul_assoc, hs, smul_mul_assoc]
  · rw [hs, zero_smul, add_zero]
  · rw [hn1, zero_smul, zero_sub]
  · simpa using hasDerivAt_const t p
  · simpa using hasDerivAt_const t n

variable (ν m β s k) in
/-- The coefficient of the normal equation along an edge. -/
theorem exists_hasRatesAt_cross : ∃ h, HasRatesAt
    (fun t => s + ν ⬝ᵥ Function.update m k (crossForm t) + β) h
      (s + ν ⬝ᵥ Function.update m k (-1) + β) (s + ν ⬝ᵥ Function.update m k 1 + β) := by
  have h (c : ℝ) : s + ν ⬝ᵥ Function.update m k c + β =
      s + ν ⬝ᵥ Function.update m k 0 + β + ν k * c := by
    have h1 : Function.update m k c = Function.update m k 0 + Pi.single k c := by
      funext j
      by_cases hj : j = k
      · subst hj
        simp
      · simp [hj]
    rw [h1, dotProduct_add, dotProduct_single]
    ring
  obtain ⟨H, hH⟩ : ∃ H, HasRatesAt _ H _ _ :=
    ⟨_, hasRatesAt_crossForm (s + ν ⬝ᵥ Function.update m k 0 + β) (ν k / 2)⟩
  refine ⟨H, ?_⟩
  rw [h (-1), h 1, funext fun t => h (crossForm t)]
  convert hH using 1
  · exact funext fun t => by ring
  · ring
  · ring

/-- The velocity of a path of constant data in the boundary of the blow-up. -/
theorem velocity_cubePoint (m : ℝ → Fin 3 → ℝ) (p : ℝ → ℍ[ℝ]) (t : ℝ) :
    velocity (fun t => cubePoint (m t) 0 (p t)) t =
      (0, (fun _ j => deriv (fun t => m t j) t, fun _ => deriv p t)) := by
  simp [velocity, tangentTimeDeriv, coordinates, cubePoint]

variable (m k p) in
/-- The velocity along an edge, at time zero. -/
theorem velocity_crossPath : velocity (crossPath m k p) 0 = (0, (fun _ => Pi.single k 2, 0)) := by
  refine (velocity_cubePoint (fun t => Function.update m k (crossForm t)) (fun _ => p) 0).trans ?_
  refine congrArg (Prod.mk 0) (Prod.ext (funext fun _ => funext fun j => ?_) (funext fun _ => ?_))
  · by_cases hj : j = k
    · subst hj
      simp [(hasDerivAt_crossForm 0).deriv, crossForm_zero]
    · simp [hj]
  · simp

section Edge

variable (hm : ∀ j, m j ^ 2 = 1) (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p)
include hm hp hs

/-- **The borders along an edge**: the component of the form that changes its sign, and the radius
where it is free. -/
theorem isFraming_crossPath {N K : ℕ} {χ : Fin N → ℝ → ℝ} (hχ : ∀ j, IsSlow (χ j)) {E : Prop}
    (h : IsSolved (fun t => s + ν ⬝ᵥ Function.update m k (crossForm t) + β) χ E)
    {w : Fin K → (Fin 3 → ℝ) × ℍ[ℝ]}
    (hw : ∀ y : Fin K → ℝ, ∃ b c : ℝ, ∀ a : (Fin 3 → ℝ) × ℍ[ℝ],
      (a.1 k = b ∧ (E → ⟪p, a.2⟫ = c)) ↔ ∀ i, (w i).1 ⬝ᵥ a.1 + ⟪(w i).2, a.2⟫ = y i) :
    (cubeBorder χ (fun _ => p) w).IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation ν β) (crossPath m k p) fun _ => 0) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)) := by
  obtain ⟨n, F⟩ := exists_isMovingFrame hp hs
  have hs2 := sq_eq_one_of_unitI (norm_ne_zero_iff.1 (hp ▸ one_ne_zero)) hs
  refine F.isFraming (.const p) (E₁ := (· = k)) (E₂ := False) (fun j => ?_) ?_ h hχ fun y => ?_
  · by_cases hj : j = k
    · subst hj
      have h1 := (hasRatesAt_crossForm 0 2).isSolved_initial (E := j = j) (by norm_num)
        (by norm_num) rfl
      norm_num at h1
      simpa using h1
    · have h1 := (hasRatesAt_crossForm (4 * m j) 0).isSolved (E := j = k) (by
        have := hm j
        nlinarith) hj
      simpa [hj] using h1
  · have h1 := (hasRatesAt_crossForm (-2 * s) 0).isSolved (E := False) (by nlinarith) id
    simpa using h1
  · obtain ⟨b, c, hbc⟩ := hw y
    refine ⟨(fun _ => b, c • p), fun a => ?_⟩
    rw [← hbc a]
    simp [real_inner_smul_right, hp]

/-- The border with one equation, for the component of the form that changes its sign. -/
theorem isRigidBorder_crossPath {N : ℕ} {χ : Fin N → ℝ → ℝ} (hχ : ∀ j, IsSlow (χ j))
    (h : IsSolved (fun t => s + ν ⬝ᵥ Function.update m k (crossForm t) + β) χ False) :
    IsRigidBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β) (crossPath m k p)
      (cubeBorder χ (fun _ => p) ![(Pi.single k 1, 0)]) := by
  refine ⟨isFraming_crossPath hm hp hs hχ h fun y => ⟨y 0, 0, fun a => ?_⟩, rfl,
    fun (i : Fin 1) => ?_⟩
  · simp
  · rw [Subsingleton.elim i 0]
    show 0 < Pi.single k 1 ⬝ᵥ (velocity (crossPath m k p) 0).2.1 0 +
      ⟪(0 : ℍ[ℝ]), (velocity (crossPath m k p) 0).2.2 0⟫
    rw [velocity_crossPath]
    simp

/-- **Borders for the rigid trajectories** between two stable or two unstable classes. -/
theorem exists_isRigidBorder_crossPath (h : 0 < (s + ν ⬝ᵥ Function.update m k (-1) + β) *
    (s + ν ⬝ᵥ Function.update m k 1 + β)) :
    ∃ b, IsRigidBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (crossPath m k p) b ∧ b.m = 0 := by
  obtain ⟨_, hr⟩ := exists_hasRatesAt_cross ν m β s k
  exact ⟨_, isRigidBorder_crossPath hm hp hs (fun j => j.elim0) (hr.isSolved h id), rfl⟩

/-- **Borders for the rigid trajectories** from a stable to an unstable class. -/
theorem exists_isCompleted_crossPath (h0 : 0 < s + ν ⬝ᵥ Function.update m k (-1) + β)
    (h1 : s + ν ⬝ᵥ Function.update m k 1 + β < 0) :
    ∃ b, IsRigidBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (crossPath m k p) b ∧ b.m = 1 ∧ ∀ j, IsObstructingVector (crossPath m k p) (b.ψ j) := by
  obtain ⟨_, hr⟩ := exists_hasRatesAt_cross ν m β s k
  obtain ⟨χ, hχ, hc, h2, h3⟩ := exists_cutoff
  have hs' := isSlow_of_hasCompactSupport hχ hc
  exact ⟨_, isRigidBorder_crossPath hm hp hs (χ := ![χ]) (fun j => by simpa using hs')
    (hr.isSolved_unknown h0 h1 id hs' h2 h3), isCompleted_cubeBorder hχ hc h2 h3 _ _ _⟩

end Edge

end FurtherTheory.TorusCube
