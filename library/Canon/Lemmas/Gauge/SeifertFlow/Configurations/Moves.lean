/-
Moving configurations of two lines between frames.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Extension
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Reading

/-!
# Moves of configurations

A form on the manifold reads affinely in a fixed frame, so a slide of the fibre components is a
straight segment of forms. Whole turns along the fibre show a configuration of the lines `n` as
one of `n - k α` with fibre components `c + k`, and an exchange at a single cusp as one in which
the two lines are exchanged there; neither changes the form on the manifold.

## Main results

* `Gauge.SeifertFlow.HasReading.segment`: affinity.
* `Gauge.SeifertFlow.HasReading.mul_phase`, `Gauge.SeifertFlow.HasReading.mul_plane`: the moves.
* `Gauge.SeifertFlow.exists_exchange`: the exchange at one cusp.
-/

open Set Metric Filter Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

noncomputable section

namespace Gauge.SeifertFlow

variable {α β : Fin 3 → ℤ} {n : Fin 3 → Fin 2 → ℤ} {c : Fin 2 → ℝ}

/-- A permutation matrix carries a configuration to the permuted configuration. -/
theorem gaugeForm_star_permMatrix (σ : Equiv.Perm (Fin 2))
    {D : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {S : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
    {p : ℝ × ℂ} (hS : S =ᶠ[𝓝 p] fun _ => σ.permMatrix ℂ) (hD : D p = lineForm α β n c p) :
    gaugeForm (fun q => star (S q)) D p =
      lineForm α β (fun i => n i ∘ σ.symm) (c ∘ σ.symm) p := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hS' : (fun q => star (S q)) =ᶠ[𝓝 p] fun _ => star (σ.permMatrix ℂ) := hS.fun_comp star
  rw [gaugeForm_apply, hS'.fderiv_eq, hS.eq_of_nhds, hD]
  simp only [star_star, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, zero_mul, sub_zero,
    Function.comp_def, lineForm_apply, imagDiag_apply]
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  ext i j
  simp [Matrix.diagonal_apply]

/-- The coordinate at the `i`-th cusp. -/
def cuspCoord (i : Fin 3) : ℂ → ℂ :=
  ![fun z => 4 / z, fun z => 4 * z, fun z => 4 * (z - 1)] i

/-- The coordinate has the absolute value `cuspRadius`. -/
theorem norm_cuspCoord (i : Fin 3) (z : ℂ) : ‖cuspCoord i z‖ = cuspRadius i z := by
  fin_cases i <;> simp [cuspCoord, cuspRadius]

/-- The coordinate is smooth without zeros on the plane without `0` and `1`. -/
theorem contDiffAt_cuspCoord (i : Fin 3) {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    ContDiffAt ℝ ∞ (cuspCoord i) z ∧ cuspCoord i z ≠ 0 := by
  fin_cases i
  · exact ⟨(contDiffAt_const (c := (4 : ℂ))).mul (contDiffAt_id.inv h0) |>.congr_of_eventuallyEq
      (.of_forall fun y => by simp [cuspCoord, div_eq_mul_inv]), by simp [cuspCoord, h0]⟩
  · exact ⟨contDiffAt_const.mul contDiffAt_id, by simp [cuspCoord, h0]⟩
  · exact ⟨contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const),
      by simp [cuspCoord, sub_ne_zero.2 h1]⟩

/-- **The exchange at one cusp**: a smooth unitary map of the plane which is the exchange of the
two lines near the cusp `i₀` and the identity near the other two. -/
theorem exists_exchange (i₀ : Fin 3) :
    ∃ S : ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffOn ℝ ∞ S {0, 1}ᶜ ∧
      (∀ z ∈ ({0, 1} : Set ℂ)ᶜ, S z ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      ∀ i, ∃ r : ℝ, 0 < r ∧ ∀ ξ, ξ ≠ 0 → ‖ξ‖ < r → S (cusp i ξ) =
        (if i = i₀ then Equiv.swap 0 1 else 1 : Equiv.Perm (Fin 2)).permMatrix ℂ := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; Complex.I, 0]
  have hJ : J ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [J, Matrix.det_fin_two]
  obtain ⟨T, hT, hTm, hTin, hTout⟩ := exists_cutoff_specialUnitary one_pos
    (f := fun _ => J) contDiffOn_const fun _ _ => hJ
  let χ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ψ : ℂ → Fin 2 → ℝ := fun ξ _ => -(Real.pi / 2) * χ ξ
  refine ⟨fun z => phase (ψ (cuspCoord i₀ z)) * T (cuspCoord i₀ z), fun z hz => ?_,
    fun z hz => ?_, fun i => ⟨1 / 4, by norm_num, fun ξ h0 hξ => ?_⟩⟩
  · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    obtain ⟨hc, hne⟩ := contDiffAt_cuspCoord i₀ hz.1 hz.2
    refine ContDiffAt.contDiffWithinAt (ContDiffAt.mul ?_
      ((hT.contDiffAt (isOpen_compl_singleton.mem_nhds hne)).comp z hc))
    exact (contDiff_phase.comp (contDiff_pi.2 fun _ =>
      contDiff_const.mul χ.contDiff)).contDiffAt.comp z hc
  · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
    exact mul_mem (phase_mem_unitaryGroup _)
      (hTm _ (contDiffAt_cuspCoord i₀ hz.1 hz.2).2).1
  · obtain ⟨hz0, hz1⟩ := cusp_ne h0 (by linarith) i
    simp only
    split_ifs with hi
    · subst hi
      have hn : ‖cuspCoord i (cusp i ξ)‖ < 1 / 4 := by
        rwa [norm_cuspCoord, cuspRadius_cusp]
      rw [hTin _ (contDiffAt_cuspCoord i hz0 hz1).2 hn]
      have hp : phase (ψ (cuspCoord i (cusp i ξ))) = (-Complex.I) • (1 : Matrix _ _ ℂ) := by
        rw [Matrix.smul_one_eq_diagonal]
        simp only [phase, ψ, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hn.le), mul_one]
        congr 1
        funext j
        rw [show ((-(Real.pi / 2) : ℝ) : ℂ) = -((Real.pi : ℂ) / 2) by push_cast; ring,
          Complex.exp_mul_I]
        simp
      rw [hp]
      ext k l
      fin_cases k <;> fin_cases l <;> simp [J, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
    · have hr : 1 ≤ ‖cuspCoord i₀ (cusp i ξ)‖ := by
        rw [norm_cuspCoord]
        exact one_le_cuspRadius hz0 (by rw [cuspRadius_cusp]; linarith) (Ne.symm hi)
      rw [hTout _ (by linarith), mul_one]
      have hψ : ψ (cuspCoord i₀ (cusp i ξ)) = 0 := by
        funext j
        simp [ψ, χ.zero_of_le_dist (x := cuspCoord i₀ (cusp i ξ))
          (by rw [dist_zero_right]; change (1 / 2 : ℝ) ≤ _; linarith)]
      rw [hψ, phase_zero]
      simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {a b : Fin 3 → ℤ}
  {B : Manifold3.SeifertBlocks o α β a b} {g : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}
  {D D' : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}
  {A A' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}

/-- **Affinity.** Straight segments of forms in a frame are straight segments of forms on the
manifold. -/
theorem HasReading.segment (hA : HasReading B g D A) (hA' : HasReading B g D' A') (t : ℝ) :
    HasReading B g (D + t • (D' - D)) (A + t • (A' - A)) := fun p hp v => by
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply, gaugeForm_apply,
    _root_.add_apply, _root_.smul_apply, _root_.sub_apply, hA p hp v, hA' p hp v, mul_add,
    mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc]
  module

/-- **Shifts.** In the frame turned `k` times along the fibre a configuration of the lines `n` is
the configuration of `n - k α` with the fibre components `c + k`. -/
theorem HasReading.mul_phase (hA : HasReading B g (lineForm α β n c) A)
    (h : IsPantsFrame α β a b n g) (k : Fin 2 → ℤ) :
    HasReading B (fun p => g p * phase fun j => (k j : ℝ) * p.1)
      (lineForm α β (fun i j => n i j - k j * α i) (c + fun j => (k j : ℝ))) A := fun p hp v => by
  have hg : DifferentiableAt ℝ g p := (h.contDiffOn.contDiffAt ((isOpen_univ.prod
    ((finite_singleton _).insert _).isClosed.isOpen_compl).mem_nhds
      ⟨mem_univ _, hp⟩)).differentiableAt (by simp)
  set x : ℝ × ℂ → Fin 2 → ℝ := fun q j => (k j : ℝ) * q.1
  have hx : HasFDerivAt x ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight fun j => (k j : ℝ)) p := by
    refine ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight
      fun j => (k j : ℝ)).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun q => ?_)
    funext j
    simp [x, mul_comm]
  rw [hA p hp v, gaugeForm_mul (h := fun q => phase (x q)) hg
    ((hasFDerivAt_phase _).comp p hx).differentiableAt _
    (Matrix.mem_unitaryGroup_iff.1 (phase_mem_unitaryGroup _))]
  set y : ℝ × ℂ →L[ℝ] Fin 2 → ℝ := ((ContinuousLinearMap.fst ℝ ℝ ℂ) +
      (connectionForm α β p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).smulRight
        (c + fun j => (k j : ℝ)) +
    (linePart β (fun i j => n i j - k j * α i) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  refine congrArg (fun L : ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
    (gaugeForm_congr .rfl ?_).symm
  rw [gaugeForm_phase hx.differentiableAt (y := y) rfl, hx.fderiv]
  refine ContinuousLinearMap.ext fun w => ?_
  rw [ContinuousLinearMap.comp_apply, _root_.sub_apply, map_sub,
    show imagDiag (y w) = lineForm α β (fun i j => n i j - k j * α i)
      (c + fun j => (k j : ℝ)) p w from rfl, lineForm_shift, add_sub_assoc, add_eq_left,
    sub_eq_zero]
  congr 1
  funext j
  simp [mul_comm]

/-- **Exchanges.** In the frame moved by a unitary map of the plane the form is moved back. -/
theorem HasReading.mul_plane (hA : HasReading B g D A) (h : IsPantsFrame α β a b n g)
    {S : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hS : ContDiffOn ℝ ∞ S {0, 1}ᶜ)
    (hu : ∀ z ∈ ({0, 1} : Set ℂ)ᶜ, S z ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    HasReading B (fun p => g p * S p.2) (gaugeForm (fun p => star (S p.2)) D) A := fun p hp v => by
  have hP : IsOpen ({0, 1} : Set ℂ)ᶜ := ((finite_singleton _).insert _).isClosed.isOpen_compl
  have hg : DifferentiableAt ℝ g p := (h.contDiffOn.contDiffAt ((isOpen_univ.prod hP).mem_nhds
      ⟨mem_univ _, hp⟩)).differentiableAt (by simp)
  have hSp : DifferentiableAt ℝ (fun q : ℝ × ℂ => S q.2) p :=
    ((hS.contDiffAt (hP.mem_nhds hp)).differentiableAt (by simp)).comp p differentiableAt_snd
  have hone : (fun q : ℝ × ℂ => S q.2 * star (S q.2)) =ᶠ[𝓝 p] fun _ => 1 := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hP.mem_nhds hp)] with q hq
    exact Matrix.mem_unitaryGroup_iff.1 (hu _ hq)
  rw [hA p hp v, gaugeForm_mul (h := fun q => S q.2) hg hSp _
    (Matrix.mem_unitaryGroup_iff.1 (hu _ hp))]
  refine congrArg (fun L : ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
    (gaugeForm_congr .rfl ?_).symm
  rw [← gaugeForm_mul (g := fun q : ℝ × ℂ => S q.2) (h := fun q => star (S q.2)) hSp hSp.star _
    (by rw [star_star]; exact Matrix.mem_unitaryGroup_iff'.1 (hu _ hp)),
    gaugeForm_congr hone (D' := D) rfl]
  refine ContinuousLinearMap.ext fun w => ?_
  simp [gaugeForm_apply]

end Gauge.SeifertFlow

end
