/-
The solutions of the linearised equation that the borders of trajectories orient, on the flat
three-torus.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.OrientedSolutions
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.CrossingBorders
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Rates
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.TurningBorders

/-!
# Oriented solutions

All borders of one kind along a trajectory are positive on the same solutions of the linearised
equation, and the unknowns that complete obstructed borders differ by positive factors.

## Main results

* `TorusCube.det_pos_of_isRigidBorder`: borders with one equation along an edge.
* `TorusCube.det_pos_of_normal`: borders with two equations, from an unstable to a stable class.
* `TorusCube.det_pos_of_isPlaneBorder`: borders with two equations between the eigenspaces.
* `TorusCube.IsMovingFrame.exists_sub_obstructing`: the unknowns.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open MonopoleFloer Manifold Manifold.FlatTorus MeasureTheory SeibergWitten
open FurtherProofs.MonopoleKnot
open SingularInstanton (Border)

noncomputable section

namespace FurtherTheory.TorusCube

variable {ν m : Fin 3 → ℝ} {β s : ℝ} {k : Fin 3} {p : ℍ[ℝ]}

private theorem isLinearMap_cubeOperator (ν : Fin 3 → ℝ) (β : ℝ) (m : ℝ → Fin 3 → ℝ)
    {p : ℝ → ℍ[ℝ]} (hp : ∀ t, ‖p t‖ = 1) :
    IsLinearMap ℝ fun u : slowPaths (FlatTorus 3) 0 => cubeOperator ν β m p u :=
  isLinearMap_pathOperator (contMDiff_torusFrame 0) (torusFrame_ne_zero 0) fun t v =>
    haveOperators_cube (hn := contMDiff_direction _ _ (contMDiff_torusFrame 0)
      (torusFrame_ne_zero 0)) (m := fun a => m a.toReal) (p := fun a => p a.toReal)
        (fun _ => hp _) t v

/-- The velocity of `tanh 2t` is slow. -/
private theorem isSlow_crossVelocity (τ : ℝ) :
    IsSlow fun t => (flowUnstable (t + τ) * flowStable (t + τ)) ^ 2 := by
  have h1 := ((hasRatesAt_crossForm 0 2).comp_add τ).isSlow_self (by norm_num) (by norm_num)
  refine h1.of_le (((contDiff_flowUnstable.mul contDiff_flowStable).pow 2).comp
    (contDiff_id.add contDiff_const)) 1 fun t => ?_
  generalize t + τ = t
  have h2 : flowUnstable t * flowStable t = (flowNorm t ^ 2)⁻¹ := by
    rw [flowUnstable, flowStable, div_mul_div_comm, ← Real.exp_add]
    simp [sq]
  have h3 : Real.exp (-(0 * t + 2 * (2 * Real.log (flowNorm t)))) = ((flowNorm t ^ 2)⁻¹) ^ 2 := by
    rw [zero_mul, zero_add, ← mul_assoc, Real.exp_neg, ← inv_pow, ← pow_mul]
    norm_num
    rw [show (4 : ℝ) * Real.log (flowNorm t) = Real.log (flowNorm t) * (4 : ℕ) by
      push_cast; ring, Real.exp_mul, Real.exp_log (flowNorm_pos t)]
    simp
  rw [h2, h3, one_mul]

/-- The velocity of the translates of the path along an edge. -/
private theorem velocity_crossPath_add (m : Fin 3 → ℝ) (k : Fin 3) (p : ℍ[ℝ]) (τ : ℝ) :
    velocity (fun t => crossPath m k p (t + τ)) = constantPath fun t =>
      (flowUnstable (t + τ) * flowStable (t + τ)) ^ 2 • (0, Pi.single k 8, 0) := by
  funext t
  refine (velocity_cubePoint (fun t => Function.update m k (crossForm (t + τ))) (fun _ => p)
    t).trans (Prod.ext (funext fun _ => (smul_zero _).symm)
      (Prod.ext (funext fun _ => funext fun j => ?_) (funext fun _ => ?_)))
  · by_cases hj : j = k
    · subst hj
      refine Eq.trans ?_ (congrArg (_ * ·) (Pi.single_eq_same (M := fun _ => ℝ) j 8)).symm
      simp only [Function.update_self]
      refine (((hasDerivAt_crossForm (t + τ)).comp_add_const t τ).deriv).trans ?_
      have h1 := flowUnstable_sq_add (t + τ)
      rw [crossForm]
      linear_combination -2 * (flowUnstable (t + τ) ^ 2 + flowStable (t + τ) ^ 2 + 1) * h1
    · simp [hj, constantPath_apply]
  · simp [constantPath_apply]

/-- The velocity of a translate is the translate of the velocity. -/
theorem shift_velocity_crossPath (m : Fin 3 → ℝ) (k : Fin 3) (p : ℍ[ℝ]) (τ : ℝ) :
    shift (-τ) (velocity (crossPath m k p)) = velocity fun t => crossPath m k p (t + τ) := by
  have h := velocity_crossPath_add m k p 0
  simp only [add_zero] at h
  rw [velocity_crossPath_add, h]
  funext t
  simp [shift, constantPath]

/-- The velocity solves the linearised equation. -/
theorem velocity_crossPath_mem (hp : ‖p‖ = 1) (τ : ℝ) :
    velocity (fun t => crossPath m k p (t + τ)) ∈ weightedPaths (FlatTorus 3) ∧
      pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => crossPath m k p (t + τ)) (fun _ => 0)
          (velocity fun t => crossPath m k p (t + τ)) = 0 := by
  have h1 := isSlow_crossVelocity τ
  have hx : IsSlow fun t => (flowUnstable (t + τ) * flowStable (t + τ)) ^ 2 •
      ((0, Pi.single k 8, 0) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :=
    h1.of_le (h1.contDiff.smul contDiff_const)
      ‖((0, Pi.single k 8, 0) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ])‖ fun t => by rw [norm_smul, mul_comm]
  rw [velocity_crossPath_add]
  refine ⟨constantPath_mem hx, (cubeOperator_constantPath (fun _ => hp) hx.contDiff).trans
    ((congrArg constantPath (funext fun t => ?_)).trans (map_zero _))⟩
  rw [(((hasDerivAt_crossVelocity (t + τ)).comp_add_const t τ).smul_const _).deriv]
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
  · simp [constantHessian]
  · by_cases hj : j = k
    · subst hj
      simp [constantHessian]
      ring
    · simp [constantHessian, hj]
  · simp [constantHessian]

/-- A rigid border is positive on the translate of the velocity. -/
theorem det_pos_of_isRigidBorder {τ : ℝ}
    {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (h : IsRigidBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t => crossPath m k p (t + τ)) b) :
    ∃ h : b.n = 1, 0 < (Matrix.of fun i j : Fin 1 => b.Q (shift (-τ)
      ((![velocity (crossPath m k p)] : Fin 1 → _) j)) (Fin.cast h.symm i)).det := by
  obtain ⟨-, hn, hQ⟩ := h
  refine ⟨hn, ?_⟩
  rw [Matrix.det_fin_one]
  have h1 := hQ (Fin.cast hn.symm 0)
  rwa [← shift_velocity_crossPath] at h1

section Normal

variable (hp : ‖p‖ = 1) (hs : unitI * p * unitI = s • p) {h : ℝ → ℝ} {a b : ℝ}
  (hr : HasRatesAt (fun t => s + ν ⬝ᵥ Function.update m k (crossForm t) + β) h a b)
  (h0 : a < 0) (h1 : 0 < b) (τ : ℝ)
include hp hs hr h0 h1

/-- Minus the positive solution of the normal equation, as a variation. -/
theorem normal_mem : constantPath (fun t => -h (t + τ) • (0, 0, p)) ∈
      weightedPaths (FlatTorus 3) ∧
    pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t => crossPath m k p (t + τ)) (fun _ => 0)
        (constantPath fun t => -h (t + τ) • (0, 0, p)) = 0 := by
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hr' := hr.comp_add τ
  have h2 := hr'.isSlow_self h0 h1
  have hx : IsSlow fun t => -h (t + τ) • ((0, 0, p) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :=
    h2.of_le (h2.contDiff.neg.smul contDiff_const) 1 fun t => by simp [norm_smul, Prod.norm_def, hp]
  refine ⟨constantPath_mem hx, (cubeOperator_constantPath (fun _ => hp) hx.contDiff).trans
    ((congrArg constantPath (funext fun t => ?_)).trans (map_zero _))⟩
  rw [((hr'.hasDerivAt t).fun_neg.smul_const _).deriv]
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
  · simp [constantHessian, real_inner_smul_right, real_inner_comm, inner_self_mul_unitI]
  · simp [constantHessian]
  · simp only [constantHessian, hs, real_inner_smul_right, real_inner_smul_left, hpp,
      mul_smul_comm, smul_mul_assoc, Prod.snd_add, Prod.smul_snd, Prod.smul_fst, smul_zero,
      zero_smul]
    change _ = (0 : ℍ[ℝ])
    module

/-- **All borders from an unstable to a stable class** orient the solutions in the same way: they
are positive on the velocity followed by a solution `w` that points out of the blow-up. -/
theorem det_pos_of_normal {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (hf : b.IsFraming (pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t => crossPath m k p (t + τ)) fun _ => 0) (weightedPaths (FlatTorus 3))
        (weightedPaths (FlatTorus 3)) (evalForms (FlatTorus 3)))
    {w : ExtendedPath (FlatTorus 3)} (hw : w ∈ weightedPaths (FlatTorus 3))
    (hw0 : pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (fun t => crossPath m k p (t + τ)) (fun _ => 0) w = 0)
    (ho : (toTangent (torusFrame (d := 3)) (crossPath m k p (0 + τ)) (w 0).2).2.1 < 0)
    (hp' : ∃ h : b.n = 2, 0 < (Matrix.of fun i j : Fin 2 =>
      b.Q ((![velocity fun t => crossPath m k p (t + τ), w] : Fin 2 → _) j)
        (Fin.cast h.symm i)).det) :
    ∃ h' : b.n = 2, 0 < (Matrix.of fun i j : Fin 2 => b.Q (shift (-τ)
      ((![velocity (crossPath m k p), constantPath fun t => -h t • (0, 0, p)] : Fin 2 → _) j))
        (Fin.cast h'.symm i)).det := by
  have hv := velocity_crossPath_mem (ν := ν) (β := β) (m := m) (k := k) hp τ
  have hn := normal_mem hp hs hr h0 h1 τ
  have hw' (j : Fin 2) : (![velocity fun t => crossPath m k p (t + τ), w] : Fin 2 → _) j ∈
        slowPaths (FlatTorus 3) 0 ∧
      pathOperator isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
        (fun t => crossPath m k p (t + τ)) (fun _ => 0)
          ((![velocity fun t => crossPath m k p (t + τ), w] : Fin 2 → _) j) = 0 := by
    fin_cases j
    exacts [hv, ⟨hw, hw0⟩]
  obtain ⟨c, hc⟩ := exists_eq_sum_of_det_pos (T0 := slowPaths (FlatTorus 3) 0) hf
    (isLinearMap_cubeOperator ν β _ fun _ => hp) hw' hp' hn.1 hn.2
  refine det_pos_of_eq_sum (U0 := slowPaths (FlatTorus 3) 0) (T0 := slowPaths (FlatTorus 3) 0) hf
    (fun j => (hw' j).1) hp' (A := !![1, c 0; 0, c 1]) ?_ fun j => ?_
  · have h2 (y : FlatTorus 3) : -h τ • p = c 1 • (w 0).2.2 y := by
      have h3 := congrFun (congrArg (fun u : ExtendedPath (FlatTorus 3) => (u 0).2.2) hc) y
      rw [velocity_crossPath_add] at h3
      simpa [Fin.sum_univ_two, constantPath_apply] using h3
    have h3 : c 1 * ∫ y, ⟪p, (w 0).2.2 y⟫ ∂frameVolume (torusFrame (d := 3)) = -h τ := by
      rw [← integral_const_mul]
      simp only [← real_inner_smul_right, ← h2]
      simp [real_inner_smul_right, hp, frameVolume_torusFrame_eq_haar]
    have h4 : ∫ y, ⟪p, (w 0).2.2 y⟫ ∂frameVolume (torusFrame (d := 3)) < 0 := ho
    have h5 := hr.pos τ
    rw [Matrix.det_fin_two_of, one_mul, mul_zero, sub_zero]
    nlinarith
  · fin_cases j
    · simp [shift_velocity_crossPath]
    · refine Eq.trans ?_ (hc.trans (by simp [Fin.sum_univ_two]))
      funext t
      simp [shift, constantPath]

end Normal

section Turn

variable {x y : ℍ[ℝ]} (ex : unitI * x * unitI = x) (ey : unitI * y * unitI = -y) (hx : ‖x‖ = 1)
  (hy : ‖y‖ = 1)
include ex ey hx hy

/-- The derivative of the section at the path between the eigenspaces. -/
theorem sectionDeriv_turnPath (m : Fin 3 → ℝ) (u : ExtendedPath (FlatTorus 3)) :
    sectionDeriv (valueSection (x - y)) (turnPath m x y)
      (fun t => toTangent (torusFrame (d := 3)) (turnPath m x y t) (u t).2) =
        pairing (x - y) ((u 0).2.2 0) := by
  obtain ⟨hX, hY⟩ := pairing_sub ex ey hx hy
  have h : pairing (x - y) (turnSpinor x y 0) = 0 := by
    simp [turnSpinor, hX, hY, flowUnstable, flowStable]
  rw [sectionDeriv_valueSection]
  refine (map_sub (pairing (x - y)) _ _).trans ?_
  rw [map_smul]
  refine (congrArg (_ - _ • ·) h).trans ?_
  rw [smul_zero, sub_zero]

/-- **All borders for a trajectory between the eigenspaces** orient the solutions in the same
way. -/
theorem det_pos_of_isPlaneBorder {w : Fin 2 → ExtendedPath (FlatTorus 3)}
    (hw : ∀ j, w j ∈ weightedPaths (FlatTorus 3) ∧ pathOperator isLocalFrameOn_torus (torusFrame 0)
      (cubePerturbation ν β) (turnPath m x y) (fun _ => 0) (w j) = 0)
    (ho : 0 < (starRingEnd ℂ (pairing (x - y) ((w 0 0).2.2 0)) *
      pairing (x - y) ((w 1 0).2.2 0)).im)
    {b : Border (ExtendedPath (FlatTorus 3)) (ExtendedPath (FlatTorus 3))}
    (hB : IsPlaneBorder isLocalFrameOn_torus (torusFrame 0) (cubePerturbation ν β)
      (valueSection (x - y)) (turnPath m x y) b) :
    ∃ h : b.n = 2, 0 < (Matrix.of fun i j : Fin 2 => b.Q (w j) (Fin.cast h.symm i)).det := by
  obtain ⟨hf, h2, v, hv, hp', ho'⟩ := hB
  choose A hA using fun j => exists_eq_sum_of_det_pos (T0 := slowPaths (FlatTorus 3) 0) hf
    (isLinearMap_cubeOperator ν β (fun _ => m) (norm_turnSpinor ex ey hx hy)) hv ⟨h2, hp'⟩
      (hw j).1 (hw j).2
  refine det_pos_of_eq_sum (U0 := slowPaths (FlatTorus 3) 0) (T0 := slowPaths (FlatTorus 3) 0) hf
    (fun j => (hv j).1) ⟨h2, hp'⟩ (A := Matrix.of fun i j => A j i) ?_ hA
  have h3 (j : Fin 2) : pairing (x - y) ((w j 0).2.2 0) =
      A j 0 • pairing (x - y) ((v 0 0).2.2 0) + A j 1 • pairing (x - y) ((v 1 0).2.2 0) := by
    rw [← map_smul, ← map_smul, ← map_add]
    have h4 := congrFun (congrArg (fun u : ExtendedPath (FlatTorus 3) => (u 0).2.2) (hA j)) 0
    exact congrArg _ (by simpa [Fin.sum_univ_two] using h4)
  rw [sectionDeriv_turnPath ex ey hx hy, sectionDeriv_turnPath ex ey hx hy] at ho'
  rw [h3, h3] at ho
  rw [Matrix.det_fin_two]
  generalize pairing (x - y) ((v 0 0).2.2 0) = a at ho ho'
  generalize pairing (x - y) ((v 1 0).2.2 0) = b at ho ho'
  have h5 : (starRingEnd ℂ (A 0 0 • a + A 0 1 • b) * (A 1 0 • a + A 1 1 • b)).im =
      (A 0 0 * A 1 1 - A 1 0 * A 0 1) * (starRingEnd ℂ a * b).im := by
    simp
    ring
  rw [h5] at ho
  exact (pos_iff_pos_of_mul_pos ho).2 ho'

end Turn

/-- The obstructing vectors of a translate are the translates of those of the path. -/
theorem isObstructingVector_shift {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {γ : ℝ → BlownUp Y} {τ : ℝ}
    {ψ : ExtendedPath Y} (h : IsObstructingVector (fun t => γ (t + τ)) ψ) :
    IsObstructingVector γ (shift τ ψ) := by
  obtain ⟨χ, c1, c2, c3, c4, rfl⟩ := h
  refine ⟨fun t => χ (t - τ), c1.comp (contDiff_id.sub contDiff_const),
    c2.comp_homeomorph (Homeomorph.subRight τ), fun t => c3 _,
    fun h => c4 (funext fun t => by simpa using congrFun h (t + τ)), funext fun t => ?_⟩
  simp [shift]

namespace IsMovingFrame

variable {m : ℝ → Fin 3 → ℝ} {p n : ℝ → ℍ[ℝ]} {l μ : ℝ → ℝ} (F : IsMovingFrame p n l μ)
include F

/-- The equation of a normal variation. -/
private theorem cubeOperator_smul {f z : ℝ → ℝ} (hz : ContDiff ℝ ∞ z)
    (h : ∀ t, HasDerivAt z (f t - (l t + ν ⬝ᵥ m t + β) * z t) t) :
    cubeOperator ν β m p (constantPath fun t => z t • (0, 0, p t)) =
      constantPath fun t => f t • (0, 0, p t) := by
  have hs : ContDiff ℝ ∞ fun t => z t • ((0, 0, p t) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) :=
    hz.smul (contDiff_const.prodMk (contDiff_const.prodMk F.contDiff.1))
  refine (cubeOperator_constantPath (fun t => (F.norm_eq_one t).1) hs).trans
    (congrArg constantPath (funext fun t => ?_))
  have h1 : HasDerivAt (fun t => ((0, 0, p t) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ])) (0, 0, -(μ t • n t)) t :=
    (hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (F.hasDerivAt t).1)
  rw [((h t).fun_smul h1).deriv]
  have hpp : ⟪p t, p t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, (F.norm_eq_one t).1, one_pow]
  refine Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_)
  · simp [constantHessian, real_inner_smul_right, real_inner_comm, inner_self_mul_unitI]
  · simp [constantHessian]
  · simp only [constantHessian, (F.unitI_mul_mul t).1, real_inner_smul_right, real_inner_smul_left,
      hpp, mul_smul_comm, smul_mul_assoc, Prod.snd_add, Prod.smul_snd, Prod.smul_fst, smul_zero,
      zero_smul, inner_add_right, (F.inner_eq_zero t).1]
    module

/-- **Two positive obstructing vectors** along a path differ by a positive factor, up to a value of
the operator. -/
theorem exists_sub_obstructing {h : ℝ → ℝ} {a b : ℝ}
    (hr : HasRatesAt (fun t => l t + ν ⬝ᵥ m t + β) h a b) (ha : 0 < a) (hb : b < 0)
    {ψ ψ' : ExtendedPath (FlatTorus 3)}
    (h1 : IsObstructingVector (fun t => cubePoint (m t) 0 (p t)) ψ)
    (h2 : IsObstructingVector (fun t => cubePoint (m t) 0 (p t)) ψ') :
    ∃ r : ℝ, 0 < r ∧ ∃ u ∈ weightedPaths (FlatTorus 3), cubeOperator ν β m p u = ψ - r • ψ' := by
  obtain ⟨χ, s1, c1, p1, n1, rfl⟩ := h1
  obtain ⟨χ', s2, c2, p2, n2, rfl⟩ := h2
  obtain ⟨r, z, hr', hz, hz'⟩ := hr.exists_sub p2 ha hb (isSlow_of_hasCompactSupport s2 c2) n2
    (isSlow_of_hasCompactSupport s1 c1) p1 n1
  refine ⟨r, hr', _, constantPath_mem (x := fun t => -z t • (0, 0, p t)) ?_, ?_⟩
  · exact hz.of_le (hz.contDiff.neg.smul (contDiff_const.prodMk
      (contDiff_const.prodMk F.contDiff.1))) 1 fun t => by
        simp [norm_smul, Prod.norm_def, (F.norm_eq_one t).1]
  · refine (F.cubeOperator_smul hz.contDiff.neg (f := fun t => -(χ t - r * χ' t)) fun t =>
      (hz' t).fun_neg.congr_deriv (by ring)).trans (funext fun t => Prod.ext (funext fun y => ?_)
        (Prod.ext (funext fun y => ?_) (funext fun y => ?_)))
    · simp [constantPath_apply]
    · simp [constantPath_apply]
    · show -(χ t - r * χ' t) • p t = -χ t • p t - r • (-χ' t • p t)
      module

end IsMovingFrame

end FurtherTheory.TorusCube
