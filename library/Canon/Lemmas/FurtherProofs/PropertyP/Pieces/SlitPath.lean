/-
A path from the matrix of the end of a slit sum to the rotation of a plane.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SlitEnd

/-!
# The path of matrices at the end of a slit sum

The coordinate fields at the end of a slit sum are given by a matrix in the frame.  It makes a
double turn around the end, and a double turn is homotopic to a constant rotation.  So the matrix is
homotopic to the rotation of a plane, up to a constant rotation.

## Main results

* `FurtherProofs.PropertyP.exists_slitMatrix_path`: the path for the double turn.
* `FurtherProofs.PropertyP.exists_slitPath`
-/

open scoped ContDiff Quaternion Matrix
open Set Metric

noncomputable section

namespace FurtherProofs.PropertyP

/-- A quaternion whose squared norm is `1` has norm `1`. -/
private theorem norm_eq_one_of_normSq_eq_one {q : ℍ[ℝ]} (h : Quaternion.normSq q = 1) :
    ‖q‖ = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg q]

/-- The derivative of the square is a double turn, up to a constant rotation and a stretching of
the coordinates. -/
theorem slitMatrix_sq {w : ℂ} (hw : w ≠ 0) : slitMatrix (w ^ 2) =
    Matrix.diagonal ![2, (‖w‖ ^ 2)⁻¹, (‖w‖ ^ 2)⁻¹, 4 * Real.pi] *
      (!![-1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0] * pairTurn (star (w : ℍ[ℝ])) w) := by
  have h1 : ‖w‖ ^ 2 = w.re * w.re + w.im * w.im := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h2 : ‖w‖ ^ 2 ≠ 0 := by simpa using hw
  have h3 : (‖w‖ ^ 2)⁻¹ * (w.re * w.re + w.im * w.im) = 1 := by rw [← h1, inv_mul_cancel₀ h2]
  generalize (‖w‖ ^ 2)⁻¹ = r at h3 ⊢
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slitMatrix, pairTurn, leftMatrix, rightMatrix, Matrix.mul_apply, Fin.sum_univ_four, sq,
      -mul_eq_zero, -zero_eq_mul] <;> linarith

private theorem contDiffOn_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
    {A B : E → Matrix (Fin 4) (Fin 4) ℝ} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun x => A x i j) s)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun x => B x i j) s) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => (A x * B x) i j) s := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun k _ => (hA i k).mul (hB k j)

/-- **A double turn is homotopic to a constant rotation.** -/
theorem exists_slitMatrix_path : ∃ Q : ℝ × ℂ → Matrix (Fin 4) (Fin 4) ℝ,
    ∃ C ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ,
      (∀ i j, ContDiffOn ℝ ∞ (fun p => Q p i j) {p | p.2 ≠ 0}) ∧
      (∀ p, p.2 ≠ 0 → 0 < (Q p).det) ∧ (∀ w, w ≠ 0 → Q (0, w) = slitMatrix (w ^ 2)) ∧
      ∀ w, Q (1, w) = C := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := !![-1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, -1, 0, 0]
  have hP : P ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_four]
    · simp [P, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  let d : ℂ → Fin 4 → ℝ := fun w => ![2, (‖w‖ ^ 2)⁻¹, (‖w‖ ^ 2)⁻¹, 4 * Real.pi]
  have hd {w : ℂ} (hw : w ≠ 0) (i : Fin 4) : 0 < d w i := by
    fin_cases i <;> simp [d, hw, Real.pi_pos]
  let J : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have hJ : ‖J‖ = 1 := norm_eq_one_of_normSq_eq_one (by
    rw [Quaternion.normSq_def']
    simp [J])
  let u : ℝ × ℂ → ℍ[ℝ] := fun p => (1 - p.1) • star (p.2 : ℍ[ℝ]) + p.1 • J
  let v : ℝ × ℂ → ℍ[ℝ] := fun p => (1 - p.1) • (p.2 : ℍ[ℝ]) + p.1 • J
  refine ⟨fun p => Matrix.diagonal (fun i => d p.2 i ^ (1 - p.1)) * (P * pairTurn (u p) (v p)),
    P * pairTurn J J, mul_mem hP (pairTurn_mem hJ hJ), contDiffOn_mul (fun i j => ?_)
      (contDiffOn_mul (fun i j => contDiffOn_const) fun i j => ?_), fun p hp => ?_, fun w hw => ?_,
        fun w => ?_⟩
  · simp only [Matrix.diagonal_apply]
    split_ifs
    · refine ContDiffOn.rpow ?_ (contDiff_const.sub contDiff_fst).contDiffOn
        fun p hp => (hd hp i).ne'
      have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (‖p.2‖ ^ 2)⁻¹) {p | p.2 ≠ 0} :=
        ((contDiff_norm_sq ℝ).comp contDiff_snd).contDiffOn.inv fun p hp => by simpa using hp
      fin_cases i
      exacts [contDiffOn_const, h1, h1, contDiffOn_const]
    · exact contDiffOn_const
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (p.2 : ℍ[ℝ]) :=
      Quaternion.ofComplex.toLinearMap.toContinuousLinearMap.contDiff.comp contDiff_snd
    have h2 := LinearTransport.contDiff_quaternion_star.comp h1
    exact ((contDiff_pairTurn i j).comp
      ((by fun_prop : ContDiff ℝ ∞ u).prodMk (by fun_prop : ContDiff ℝ ∞ v))).contDiffOn
  · have h1 : ∀ {q : ℍ[ℝ]}, q.imJ = 0 → (q = 0 → p.2 = 0) → 0 < ‖(1 - p.1) • q + p.1 • J‖ := by
      intro q hq hq0
      refine norm_pos_iff.2 fun h0 => hp (hq0 ?_)
      have h2 := congrArg (fun q : ℍ[ℝ] => q.imJ) h0
      have h3 : J.imJ = 1 := rfl
      simp [hq, h3] at h2
      simpa [h2] using h0
    have h2 := h1 (q := (p.2 : ℍ[ℝ])) rfl fun h => Complex.ext (congrArg (·.re) h)
      (congrArg (·.imI) h)
    have h3 := h1 (q := star (p.2 : ℍ[ℝ])) (by simp) fun h => Complex.ext
      (congrArg (·.re) (star_eq_zero.1 h)) (congrArg (·.imI) (star_eq_zero.1 h))
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      (Matrix.mem_specialOrthogonalGroup_iff.1 hP).2, one_mul, det_pairTurn]
    exact mul_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hd hp i) _)
      (mul_pos (pow_pos h3 4) (pow_pos h2 4))
  · simp [u, v, slitMatrix_sq hw, d, P]
  · simp [u, v]

/-- **The path of matrices.**  The matrix of the coordinate fields at the end of a slit sum is
homotopic to the rotation of a plane, up to a constant rotation, and the homotopy has the periods of
the end. -/
theorem exists_slitPath {δ : ℝ} (hδ : 0 < δ) {A : (Fin 2 → ℝ) × ℂ → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun p => A p i j) {p | ‖p.2‖ < δ})
    (hdet : ∀ p : (Fin 2 → ℝ) × ℂ, ‖p.2‖ < δ → 0 < (A p).det)
    (hper : ∀ (i : Fin 2) (u : Fin 2 → ℝ) (z : ℂ), ‖z‖ < δ →
      A (u + Pi.single i (1 / 2), z) = A (u, z)) :
    ∃ γ : ℝ × ℝ × (Fin 3 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ,
      ∃ C ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∃ θ : (Fin 3 → ℝ) → ℝ,
        (∀ i j, ContDiffOn ℝ ∞ (fun p => γ p i j) {p | 0 < p.2.1}) ∧
        (∀ p, 0 < p.2.1 → 0 < (γ p).det) ∧
        (∀ r t x i, 0 < t → γ (r, t, x + Pi.single i (![1 / 2, 1 / 2, 1] i)) = γ (r, t, x)) ∧
        (∀ p : ℝ × (Fin 3 → ℝ), 0 < p.1 → γ (0, p) = slitMatrix (slitRoot δ p ^ 2) *
          A (slitSquare δ p) * planeTurn (-(2 * Real.pi * p.2 2))) ∧
        ∀ t x, 0 < t → γ (1, t, x) = C * planeTurn (θ x) := by
  obtain ⟨Q, C, hC, hQ, hQdet, hQ0, hQ1⟩ := exists_slitMatrix_path
  let b := OpenPartialHomeomorph.univBall (0 : ℂ) δ
  have hb (z : ℂ) : ‖b z‖ < δ := by
    have h := b.map_source (x := z) (by simp [b])
    simpa [b, OpenPartialHomeomorph.univBall_target _ hδ] using h
  let M : (Fin 2 → ℝ) × ℂ → Matrix (Fin 4) (Fin 4) ℝ := fun p => A ((1 / 2 : ℝ) • p.1, b p.2)
  have hM (i j : Fin 4) : ContDiff ℝ ∞ fun p => M p i j := by
    refine contDiffOn_univ.1 ((hA i j).comp (t := {p | ‖p.2‖ < δ}) (s := univ)
      (g := fun p => A p i j) (f := fun p : (Fin 2 → ℝ) × ℂ => ((1 / 2 : ℝ) • p.1, b p.2)) ?_
      fun p _ => hb _)
    exact ((contDiff_fst.const_smul _).prodMk
      (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).contDiffOn
  have hMper (i : Fin 2) : Function.Periodic M (Pi.single i 1, 0) := fun p => by
    have h := hper i ((1 / 2 : ℝ) • p.1) (b p.2) (hb _)
    simpa [M, smul_add, ← Pi.single_smul] using h
  obtain ⟨ε, α, hα, hαdet, hα0, hα1, hαper⟩ :=
    exists_planeTurn_path hM (fun p => hdet _ (hb _)) hMper
  let s : ℝ × (Fin 3 → ℝ) → (Fin 2 → ℝ) × ℂ := fun p =>
    (fun i => 2 * p.2 i.castSucc, b.symm (slitRoot δ p ^ 2))
  refine ⟨fun p => Q (p.1, slitRoot δ p.2) * α (1 - p.1, s p.2) *
    planeTurn (-(2 * Real.pi * p.2.2 2)), C, hC, fun x => torusAngle ε (fun i => 2 * x i.castSucc) -
      2 * Real.pi * x 2, fun i j => ?_, fun p hp => ?_, fun r t x i ht => ?_, fun p hp => ?_,
        fun t x ht => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × (Fin 3 → ℝ) => slitRoot δ p.2 :=
      contDiff_slitRoot.comp contDiff_snd
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × (Fin 3 → ℝ) => s p.2) {p | 0 < p.2.1} := by
      refine ContDiffOn.prodMk (by fun_prop) ?_
      refine (OpenPartialHomeomorph.contDiffOn_univBall_symm (c := (0 : ℂ)) (r := δ)).comp
        (h1.pow 2).contDiffOn fun p hp => ?_
      exact mem_ball_zero_iff.2 (norm_slitSquare hδ hp)
    refine contDiffOn_mul (contDiffOn_mul (fun i j => ?_) fun i j => ?_) (fun i j => ?_) i j
    · exact (hQ i j).comp (contDiff_fst.prodMk h1).contDiffOn fun p _ => slitRoot_ne_zero hδ
    · exact (hα i j).comp_contDiffOn ((contDiff_const.sub contDiff_fst).contDiffOn.prodMk h2)
    · exact ((contDiff_planeTurn i j).comp (by fun_prop : ContDiff ℝ ∞
        fun p : ℝ × ℝ × (Fin 3 → ℝ) => -(2 * Real.pi * p.2.2 2))).contDiffOn
  · rw [Matrix.det_mul, Matrix.det_mul, det_planeTurn, mul_one]
    exact mul_pos (hQdet _ (slitRoot_ne_zero hδ)) (hαdet _)
  · have key : ∀ y : Fin 3 → ℝ, (∃ n : ℤ, y 2 = x 2 + n) →
        (∀ z, α (1 - r, fun i => 2 * y i.castSucc, z) = α (1 - r, fun i => 2 * x i.castSucc, z)) →
        Q (r, slitRoot δ (t, y)) * α (1 - r, s (t, y)) * planeTurn (-(2 * Real.pi * y 2)) =
          Q (r, slitRoot δ (t, x)) * α (1 - r, s (t, x)) * planeTurn (-(2 * Real.pi * x 2)) := by
      rintro y ⟨n, hn⟩ hy
      have h1 : slitRoot δ (t, y) = slitRoot δ (t, x) := (slitRoot_eq_iff hδ).2 ⟨rfl, n, hn⟩
      have h2 : planeTurn (-(2 * Real.pi * y 2)) = planeTurn (-(2 * Real.pi * x 2)) := by
        have h3 := slitRoot_eq (δ := δ) (p := (t, y))
        rw [h1] at h3
        exact planeTurn_eq_of_exp_eq (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
          (norm_ne_zero_iff.2 (slitRoot_ne_zero hδ))) (h3.symm.trans slitRoot_eq))
      simp only [s, h1, h2, hy]
    have h1 (j : Fin 2) (z : ℂ) :
        α (1 - r, fun k => 2 * (x + Pi.single j.castSucc (1 / 2) : Fin 3 → ℝ) k.castSucc, z) =
          α (1 - r, fun i => 2 * x i.castSucc, z) := by
      refine Eq.trans ?_ (hαper (1 - r) j (fun i => 2 * x i.castSucc, z))
      congr 3
      · ext k
        simp [Pi.single_apply, mul_add]
      · simp
    fin_cases i
    · exact key _ ⟨0, by simp⟩ (h1 0)
    · exact key _ ⟨0, by simp⟩ (h1 1)
    · refine key _ ⟨1, by simp⟩ fun z => ?_
      congr 3
      ext k
      fin_cases k <;> simp
  · have h1 : M (s p) = A (slitSquare δ p) := by
      have h2 : b (b.symm (slitRoot δ p ^ 2)) = slitRoot δ p ^ 2 := b.right_inv (by
        rw [OpenPartialHomeomorph.univBall_target _ hδ, mem_ball_zero_iff]
        exact norm_slitSquare hδ hp)
      simp only [M, s, h2, slitSquare]
      congr 2
      ext
      simp
    simp only [hQ0 _ (slitRoot_ne_zero hδ), sub_zero, hα1, h1]
  · simp only [sub_self, hα0, hQ1, mul_assoc, planeTurn_mul, s]
    rfl

end FurtherProofs.PropertyP
