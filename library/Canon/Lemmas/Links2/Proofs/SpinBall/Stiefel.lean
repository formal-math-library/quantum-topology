import Canon.AlgebraicTopology.Bordism.MadsenTillmann.Stable
import Canon.Other.Proofs.Lemmas.Manifold.SpinBall.PairCover

/-!
# Orthonormal pairs of imaginary quaternions and the Stiefel manifold

The imaginary quaternions are the coordinate space `ℝ³`, so a pair of orthonormal imaginary
quaternions, a point of `Canon.SpinBall.Pair`, is an orthonormal 2-frame of `ℝ³`, a point of the
official Stiefel manifold `Matrix.stiefel (Fin 3) 2`.

## Main result

* `Published2.Links.SpinBall.pairHomeomorph`: the homeomorphism that takes a pair to the matrix
  whose two columns are its coordinates.
-/

open Matrix Quaternion

noncomputable section

namespace Published2.Links.SpinBall

/-- The matrix whose columns are the imaginary coordinates of two quaternions. -/
def columns (p : ℍ[ℝ] × ℍ[ℝ]) : Matrix (Fin 3) (Fin 2) ℝ :=
  !![p.1.imI, p.2.imI; p.1.imJ, p.2.imJ; p.1.imK, p.2.imK]

/-- The two imaginary quaternions with given coordinates. -/
def quaternions (A : Matrix (Fin 3) (Fin 2) ℝ) : ℍ[ℝ] × ℍ[ℝ] :=
  (⟨0, A 0 0, A 1 0, A 2 0⟩, ⟨0, A 0 1, A 1 1, A 2 1⟩)

/-- The coordinates determine the imaginary quaternions. -/
theorem columns_quaternions (A : Matrix (Fin 3) (Fin 2) ℝ) : columns (quaternions A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Two quaternions are an orthonormal pair of imaginary ones exactly if they are imaginary and
their coordinates form an orthonormal frame. -/
theorem isPair_iff (p : ℍ[ℝ] × ℍ[ℝ]) :
    Canon.SpinBall.IsPair p ↔ p.1.re = 0 ∧ p.2.re = 0 ∧ columns p ∈ stiefel (Fin 3) 2 := by
  obtain ⟨u, v⟩ := p
  have h : columns (u, v) ∈ stiefel (Fin 3) 2 ↔
      (u.imI * u.imI + u.imJ * u.imJ + u.imK * u.imK = 1 ∧
          u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK = 0) ∧
        v.imI * u.imI + v.imJ * u.imJ + v.imK * u.imK = 0 ∧
          v.imI * v.imI + v.imJ * v.imJ + v.imK * v.imK = 1 := by
    rw [stiefel, Set.mem_ofPred_eq, ← Matrix.ext_iff]
    simp [Fin.forall_fin_two, columns, mul_apply, Fin.sum_univ_three]
  rw [h, Canon.SpinBall.IsPair, normSq_def', normSq_def', re_mul]
  refine and_congr_right fun (hu : u.re = 0) => and_congr_right fun (hv : v.re = 0) => ?_
  simp only [re_star, imI_star, imJ_star, imK_star, hu, hv]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The space of orthonormal pairs of imaginary quaternions is the Stiefel manifold of orthonormal
2-frames of `ℝ³`, by taking coordinates. -/
def pairHomeomorph : Canon.SpinBall.Pair ≃ₜ stiefel (Fin 3) 2 where
  toFun p := ⟨columns p.1, ((isPair_iff p.1).1 p.2).2.2⟩
  invFun A := ⟨quaternions A.1, (isPair_iff _).2 ⟨rfl, rfl, by
    rw [columns_quaternions]; exact A.2⟩⟩
  left_inv p := by
    obtain ⟨h1, h2, -⟩ := (isPair_iff p.1).1 p.2
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext <;> simp [quaternions, columns, h1]
    · ext <;> simp [quaternions, columns, h2]
  right_inv A := Subtype.ext (columns_quaternions A.1)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have h1 := continuous_fst.comp (continuous_subtype_val (p := Canon.SpinBall.IsPair))
    have h2 := continuous_snd.comp (continuous_subtype_val (p := Canon.SpinBall.IsPair))
    fin_cases i <;> fin_cases j
    · exact continuous_imI.comp h1
    · exact continuous_imI.comp h2
    · exact continuous_imJ.comp h1
    · exact continuous_imJ.comp h2
    · exact continuous_imK.comp h1
    · exact continuous_imK.comp h2
  continuous_invFun := by
    have h (f g l : stiefel (Fin 3) 2 → ℝ) (hf : Continuous f) (hg : Continuous g)
        (hl : Continuous l) : Continuous (Y := ℍ[ℝ]) fun A => ⟨0, f A, g A, l A⟩ := by
      have e : (fun A => ⟨0, f A, g A, l A⟩ : stiefel (Fin 3) 2 → ℍ[ℝ]) = fun A =>
          f A • (⟨0, 1, 0, 0⟩ : ℍ[ℝ]) + g A • (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) +
            l A • (⟨0, 0, 0, 1⟩ : ℍ[ℝ]) := by
        funext A
        ext <;> simp
      rw [e]
      exact ((hf.smul continuous_const).add (hg.smul continuous_const)).add
        (hl.smul continuous_const)
    have c (i : Fin 3) (j : Fin 2) : Continuous fun A : stiefel (Fin 3) 2 => A.1 i j :=
      (continuous_id.matrix_elem i j).comp continuous_subtype_val
    have h2 : Continuous (Y := ℍ[ℝ] × ℍ[ℝ]) fun A : stiefel (Fin 3) 2 => quaternions A.1 :=
      (h _ _ _ (c 0 0) (c 1 0) (c 2 0)).prodMk (h _ _ _ (c 0 1) (c 1 1) (c 2 1))
    exact h2.subtype_mk _

end Published2.Links.SpinBall

end
