/-
The kernel of the linearised equation while a component of the form changes its sign and the spinor
turns.
-/
import Canon.Lemmas.FurtherTheory.MonopoleFloer.TorusCube.Normals

/-!
# The kernel of a square

While one component of the one-form changes its sign and the spinor turns, the linearised equation
of the constants has three independent slow solutions.

## Main result

* `TorusCube.IsMovingFrame.exists_kernel`: the three solutions.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MonopoleFloer Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten Filter

noncomputable section

namespace FurtherTheory.TorusCube

namespace IsMovingFrame

variable {p n : ℝ → ℍ[ℝ]} {l μ : ℝ → ℝ} (F : IsMovingFrame p n l μ) {ν : Fin 3 → ℝ} {β : ℝ}
  {m : ℝ → Fin 3 → ℝ}
include F

/-- **Variations of the radius** satisfy the normal equation. -/
theorem deriv_smul_add {z g : ℝ → ℝ} {t : ℝ}
    (h : HasDerivAt z (g t - (l t + ν ⬝ᵥ m t + β) * z t) t) :
    deriv (fun t => ((0, 0, z t • p t) : ℝ × (Fin 3 → ℝ) × ℍ[ℝ])) t +
      constantHessian ν β (m t) (p t) (0, 0, z t • p t) = (0, 0, g t • p t) := by
  have h1 := (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : Fin 3 → ℝ)).prodMk
    (h.smul (F.hasDerivAt t).1))
  have h2 : ⟪p t, p t⟫ = 1 := by rw [real_inner_self_eq_norm_sq, (F.norm_eq_one t).1, one_pow]
  have h3 : ⟪p t, unitI * p t * unitI⟫ = l t := by
    rw [(F.unitI_mul_mul t).1, inner_add_right, real_inner_smul_right, real_inner_smul_right, h2,
      (F.inner_eq_zero t).1]
    ring
  refine (congrArg (· + _) h1.deriv).trans (Prod.ext ?_ (Prod.ext (funext fun j => ?_) ?_))
  · simp [constantHessian, real_inner_smul_right, real_inner_comm, inner_self_mul_unitI]
  · simp [constantHessian]
  · simp only [constantHessian, h2, h3, real_inner_smul_right, real_inner_smul_left, mul_smul_comm,
      smul_mul_assoc, Prod.snd_add]
    rw [(F.unitI_mul_mul t).1]
    module

/-- **The kernel of a square**: the spinor moves across its path and along it, and the form
moves. -/
theorem exists_kernel {k : Fin 3} {h h' : ℝ → ℝ} {a a' b b' : ℝ} {N : ℕ} {χ : Fin N → ℝ → ℝ}
    (h1 : ∀ j, IsSolved (fun t => 4 * m t j) ![] (j = k))
    (hk : HasRatesAt (fun t => 4 * m t k) h a b) (h2 : IsSolved (fun t => -2 * l t) ![] True)
    (hn : HasRatesAt (fun t => -2 * l t) h' a' b')
    {E : Prop} (h3 : IsSolved (fun t => l t + ν ⬝ᵥ m t + β) χ E) (hμ : ∀ t, 0 < μ t) :
    ∃ z : Fin 3 → ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ],
      (∀ i, IsSlow (z i) ∧ ∀ t, deriv (z i) t + constantHessian ν β (m t) (p t) (z i t) = 0 ∧
        ⟪p t, (z i t).2.2⟫ = 0) ∧
      ∀ t, (0 < (z 0 t).1 ∧ (z 0 t).2.1 = 0 ∧
          ∃ d > (0 : ℝ), ∃ c : ℝ, (z 0 t).2.2 = d • (n t * unitI) + c • (p t * unitI)) ∧
        ((z 1 t).1 = 0 ∧ (z 1 t).2.1 = 0 ∧ ∃ c > (0 : ℝ), (z 1 t).2.2 = c • n t) ∧
        (z 2 t).1 = 0 ∧ 0 < (z 2 t).2.1 k ∧ (z 2 t).2.2 = 0 := by
  have hconst (c : ℝ) (hc : c ≠ 0) : IsSolved (fun _ => c) ![] False := by
    have h := (hasRatesAt_crossForm c 0).isSolved (E := False) (by simpa using mul_self_pos.2 hc) id
    simpa using h
  have hconst' (c : ℝ) : ∃ h, HasRatesAt (fun _ => c) h c c :=
    ⟨_, by simpa using hasRatesAt_crossForm c 0⟩
  have sp := F.contDiff.1
  have sn := F.contDiff.2.1
  have hI : ‖unitI‖ = 1 := norm_imQ_single 0
  have np (t : ℝ) := (F.norm_eq_one t).1
  have nn (t : ℝ) := (F.norm_eq_one t).2
  have hpi (t : ℝ) : ‖p t * unitI‖ = 1 := by rw [norm_mul, np, hI, one_mul]
  have hni (t : ℝ) : ‖n t * unitI‖ = 1 := by rw [norm_mul, nn, hI, one_mul]
  have hs1 {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hx : IsSlow x) : IsSlow fun t => (x t).1 :=
    hx.of_le (contDiff_fst.comp hx.contDiff) 1 fun t => (norm_fst_le _).trans_eq (one_mul _).symm
  have hs2 {x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]} (hx : IsSlow x) (k : Fin 3) :
      IsSlow fun t => (x t).2.1 k :=
    hx.of_le (contDiff_pi.1 (contDiff_fst.comp (contDiff_snd.comp hx.contDiff)) k) 1 fun t =>
      (norm_le_pi_norm _ k).trans (((norm_fst_le _).trans (norm_snd_le _)).trans_eq
        (one_mul _).symm)
  have key (x : ℝ → ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) (hx : IsSlow x)
      (ex : ∀ t, deriv x t + constantHessian ν β (m t) (p t) (x t) = 0) :
      (∀ j, (j = k → (x 0).2.1 j = 0) → ∀ t, (x t).2.1 j = 0) ∧
      (0 < (x 0).2.1 k → ∀ t, 0 < (x t).2.1 k) ∧
      (⟪n 0, (x 0).2.2⟫ = 0 → ∀ t, ⟪n t, (x t).2.2⟫ = 0) ∧
      (0 < ⟪n 0, (x 0).2.2⟫ → ∀ t, 0 < ⟪n t, (x t).2.2⟫) ∧
      (⟪n 0 * unitI, (x 0).2.2⟫ = 0 →
        ∀ t, ⟪n t * unitI, (x t).2.2⟫ = 0 ∧ (x t).1 = 0 ∧ ⟪p t * unitI, (x t).2.2⟫ = 0) ∧
      (0 < ⟪n 0 * unitI, (x 0).2.2⟫ → ∀ t, 0 < ⟪n t * unitI, (x t).2.2⟫ ∧ 0 < (x t).1) := by
    have e (t : ℝ) := F.hasDerivAt_coordinates
      (hx.contDiff.differentiable (by simp) t).hasDerivAt (ex t)
    have i3 := isSlow_inner hx (sn.mul contDiff_const) hni
    have ipi := isSlow_inner hx (sp.mul contDiff_const) hpi
    have e3 (t : ℝ) := (e t).2.2.2.1.congr_deriv (show _ = -(-2 * l t * ⟪n t * unitI, (x t).2.2⟫) by
      simp)
    refine ⟨fun j hj t => ?_, fun h t => ?_, fun h t => ?_, fun h t => ?_, fun h t => ?_,
      fun h t => ?_⟩
    · exact congrFun ((h1 j).eq_zero (hs2 hx j) (fun t => by simpa using (e t).1 j) hj) t
    · exact hk.pos_of_pos (x := fun t => (x t).2.1 k) (fun t => by simpa using (e t).1 k) h t
    · exact congrFun (h2.eq_zero (isSlow_inner hx sn nn) (fun t => by simpa using (e t).2.2.1)
        fun _ => h) t
    · exact hn.pos_of_pos (x := fun t => ⟪n t, (x t).2.2⟫)
        (fun t => by simpa using (e t).2.2.1) h t
    · have h4 (t : ℝ) : ⟪n t * unitI, (x t).2.2⟫ = 0 := congrFun (h2.eq_zero i3 e3 fun _ => h) t
      have h5 := congrFun ((hconst (-1) (by norm_num)).eq_zero ((hs1 hx).add ipi)
        (fun t => by simpa [h4] using (e t).2.2.2.2.1) False.elim) t
      have h6 := congrFun ((hconst 1 one_ne_zero).eq_zero ((hs1 hx).sub ipi)
        (fun t => by simpa [h4] using (e t).2.2.2.2.2) False.elim) t
      simp only [Pi.zero_apply] at h5 h6
      exact ⟨h4 t, by linarith, by linarith⟩
    · have h4 := hn.pos_of_pos (x := fun t => ⟪n t * unitI, (x t).2.2⟫) e3 h
      have h5 (t : ℝ) : 0 < 2 * μ t * ⟪n t * unitI, (x t).2.2⟫ :=
        mul_pos (mul_pos two_pos (hμ t)) (h4 t)
      obtain ⟨_, r1⟩ := hconst' (-1)
      obtain ⟨_, r2⟩ := hconst' 1
      have hu := (hs1 hx).add ipi
      have h6 := (r1.sign_of_pos (hu.of_le hu.contDiff.neg 1 fun t => by rw [norm_neg, one_mul]) h5
        (fun t => (e t).2.2.2.2.1.fun_neg.congr_deriv (by simp; ring)) t).2 (by norm_num)
      have h7 := (r2.sign_of_pos ((hs1 hx).sub ipi) h5 (fun t =>
        (e t).2.2.2.2.2.congr_deriv (by simp)) t).1 one_pos
      exact ⟨h4 t, by linarith⟩
  have o (t : ℝ) := orthonormal_iff_ite.1 (F.orthonormal t)
  simp only [Fin.forall_fin_succ, Fin.succ_zero_eq_one] at o
  simp [np, nn, hI] at o
  have hx (y : ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) := F.exists_solution h1 h2 h3 (y := y)
  obtain ⟨z₀, hz₀, e₀, i₀, j₀, k2⟩ := hx (0, 0, n 0 * unitI) fun _ => by simp [o]
  obtain ⟨z₁, hz₁, e₁, i₁, j₁, l2⟩ := hx (0, 0, n 0) fun _ => by simp [o]
  obtain ⟨z₂, hz₂, e₂, i₂, j₂, m3⟩ := hx (0, Pi.single k 1, 0) fun _ => inner_zero_right _
  obtain ⟨k1, -, k3, -, -, k4⟩ := key z₀ hz₀ e₀
  obtain ⟨l1, -, -, l3, l4, -⟩ := key z₁ hz₁ e₁
  obtain ⟨m1, m2, m4, -, m5, -⟩ := key z₂ hz₂ e₂
  simp [o, nn, hI] at i₀ j₀ i₁ j₁ i₂ j₂
  refine ⟨![z₀, z₁, z₂], fun i => ?_, fun t => ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · fin_cases i
    exacts [⟨hz₀, fun t => ⟨e₀ t, k2 t⟩⟩, ⟨hz₁, fun t => ⟨e₁ t, l2 t⟩⟩,
      ⟨hz₂, fun t => ⟨e₂ t, m3 t⟩⟩]
  · exact (k4 (by rw [j₀.2]; exact one_pos) t).2
  · exact funext fun j => k1 j (fun hj => by simp [i₀, hj]) t
  · refine ⟨_, (k4 (by rw [j₀.2]; exact one_pos) t).1, ⟪p t * unitI, (z₀ t).2.2⟫,
      F.ext t fun i => ?_⟩
    fin_cases i
    all_goals simp [inner_add_right, real_inner_smul_right, o, np, nn, hI]
    · exact k2 t
    · exact k3 j₀.1 t
  · exact (l4 j₁.2 t).2.1
  · exact funext fun j => l1 j (fun hj => by simp [i₁, hj]) t
  · refine ⟨_, l3 (by rw [j₁.1]; exact one_pos) t, F.ext t fun i => ?_⟩
    fin_cases i
    all_goals simp [real_inner_smul_right, o, nn]
    · exact l2 t
    · exact (l4 j₁.2 t).2.2
    · exact (l4 j₁.2 t).1
  · exact (m5 j₂.2 t).2.1
  · exact m2 (by rw [i₂]; exact one_pos) t
  · refine F.ext t fun i => ?_
    fin_cases i
    all_goals simp
    · exact m3 t
    · exact (m5 j₂.2 t).2.2
    · exact m4 j₂.1 t
    · exact (m5 j₂.2 t).1

end IsMovingFrame

end FurtherTheory.TorusCube
