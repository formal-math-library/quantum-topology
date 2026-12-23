import Canon.Lemmas.JonesRep.Cable.SectorSevenNineTwo
import Canon.Lemmas.JonesRep.Cable.FaceSpectrum
import Canon.Lemmas.JonesRep.Cable.SpectrumRec
import Canon.Lemmas.JonesRep.Cable.LamPhase

/-!
# The step from three to four cables of two strands at `r = 9`

In the induction on the number of cables, for the coarse model of the cables of two strands at
`r = 9`, two points of the step from three to four cables are not covered by the general
argument: the sector `7` has no block of three walks, and the sectors `3` and `5` have the same
dimension and differ by blocks of dimension one. `Canon/Lemmas/JonesRep/Cable/SectorSevenNineTwo`
and `Canon/Lemmas/JonesRep/Cable/SeparateNineTwo` treat them for a face model on this graph,
under conditions on its local matrices. This file verifies these conditions for the coarse model
from the scalars `lam 9 2 j` by which the crossing acts on two cables.

* `JonesRep.Cable.lam_nine_two_pairwise_ne`: the three scalars are pairwise different, and
  the square of the second or third is not the product of the other two;
* `JonesRep.Cable.lastBlock_nine_two`: they are the entries of the diagonal first generator;
* `JonesRep.Cable.mem_sectorImage_lastBlock_seven`: the sector `7` at four steps;
* `JonesRep.Cable.exists_mem_su_lastBlock`: the separation of the sectors `3` and `5` at four
  steps.
-/

namespace JonesRep.Cable

open Matrix

/-- The scalars of the crossing of two cables of two strands at `r = 9` are the powers `4`,
`14`, `28` of `exp (2πi / 36)`. -/
theorem lam_nine_two (j : Fin 3) :
    lam 9 2 j = Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ (![4, 14, 28] : Fin 3 → ℕ) j :=
  cableEigenvalue_nine_two j

/-- The three scalars of the crossing of two cables of two strands at `r = 9` are pairwise
different, and the square of the second or third one is not the product of the other two. -/
theorem lam_nine_two_pairwise_ne :
    lam 9 2 2 ≠ lam 9 2 1 ∧ lam 9 2 1 ≠ lam 9 2 0 ∧ lam 9 2 2 ≠ lam 9 2 0 ∧
      lam 9 2 2 ^ 2 ≠ lam 9 2 1 * lam 9 2 0 ∧ lam 9 2 1 ^ 2 ≠ lam 9 2 2 * lam 9 2 0 := by
  have e0 := lam_nine_two 0
  have e1 := lam_nine_two 1
  have e2 := lam_nine_two 2
  have hmod : ∀ {x y : ℕ}, Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ x =
      Complex.exp (2 * Real.pi * Complex.I / (36 : ℕ)) ^ y → x % 36 = y % 36 :=
    fun h => mod_eq_of_exp_pow_eq (by norm_num) h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [show lam 9 2 2 = _ from e2, show lam 9 2 1 = _ from e1] at h
    exact absurd (hmod h) (by decide)
  · rw [show lam 9 2 1 = _ from e1, show lam 9 2 0 = _ from e0] at h
    exact absurd (hmod h) (by decide)
  · rw [show lam 9 2 2 = _ from e2, show lam 9 2 0 = _ from e0] at h
    exact absurd (hmod h) (by decide)
  · rw [show lam 9 2 2 = _ from e2, show lam 9 2 1 = _ from e1, show lam 9 2 0 = _ from e0,
      ← pow_mul, ← pow_add] at h
    exact absurd (hmod h) (by decide)
  · rw [show lam 9 2 2 = _ from e2, show lam 9 2 1 = _ from e1, show lam 9 2 0 = _ from e0,
      ← pow_mul, ← pow_add] at h
    exact absurd (hmod h) (by decide)

/-- The entries of the diagonal first generator of the coarse model of the cables of two strands
at `r = 9` are the scalars by which the crossing acts on two cables. -/
theorem lastBlock_nine_two :
    lastBlock 9 2 1 1 3 3 = lam 9 2 2 ∧ lastBlock 9 2 1 3 3 3 = lam 9 2 1 ∧
      lastBlock 9 2 1 5 3 3 = lam 9 2 0 := by
  have key : ∀ {ℓ : ℕ} (w : CPath 9 2 4 ℓ),
      lastBlock 9 2 1 (w.vertex 2) 3 3 = lam 9 2 ((2 * 2 + 1 - w.vertex 2) / 2) := by
    intro ℓ w
    have h := Face.gen_zero_nine_two (lastBlock 9 2) 3 ℓ
    rw [gen_zero_eq_diagonal_of_cableBraid (μ := lam 9 2)
      (fun j hj w hw => cableBraid_mulVec_two hw hj (by norm_num)) (by norm_num)] at h
    have h' := congrFun (congrFun h w) w
    rw [diagonal_apply_eq, diagonal_apply_eq] at h'
    exact h'.symm
  obtain ⟨w₁, h₁⟩ : ∃ w : CPath 9 2 4 3, ∀ j, j ≤ 4 → w.vertex j = [1, 3, 1, 3, 3].getD j 0 :=
    Face.exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  obtain ⟨w₃, h₃⟩ : ∃ w : CPath 9 2 4 3, ∀ j, j ≤ 4 → w.vertex j = [1, 3, 3, 3, 3].getD j 0 :=
    Face.exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  obtain ⟨w₅, h₅⟩ : ∃ w : CPath 9 2 4 3, ∀ j, j ≤ 4 → w.vertex j = [1, 3, 5, 3, 3].getD j 0 :=
    Face.exists_walk_nine_two _ rfl rfl (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · have h := key w₁
    rwa [h₁ 2 (by norm_num)] at h
  · have h := key w₃
    rwa [h₃ 2 (by norm_num)] at h
  · have h := key w₅
    rwa [h₅ 2 (by norm_num)] at h

/-- **The sector `7` at four steps** of the coarse model of the cables of two strands at
`r = 9`: if the claim of the induction holds for three steps, every traceless skew-Hermitian
matrix on the sector is the component of a traceless skew-Hermitian family of the Lie
algebra. -/
theorem mem_sectorImage_lastBlock_seven (hd : Face.Dense 9 (Adm 9 2) (lastBlock 9 2) 3)
    {Z : Matrix (CPath 9 2 4 (7 : Fin 9)) (CPath 9 2 4 (7 : Fin 9)) ℂ} (hZ : Zᴴ = -Z)
    (hZt : Z.trace = 0) : Z ∈ Face.sectorImage 9 (Adm 9 2) (lastBlock 9 2) 4 7 := by
  obtain ⟨-, h10, h20, -, -⟩ := lam_nine_two_pairwise_ne
  have hμ : ∀ j, 0 < j → j ≤ 2 → lam 9 2 j ≠ lam 9 2 0 := by
    intro j hj0 hj2
    obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · exact h10
    · exact h20
  exact Face.mem_sectorImage_seven_nine_two hd (fun ℓ => gen_mem_unitaryGroup (by norm_num))
    (exists_topGen_eq_aeval (μ := lam 9 2)
      (fun j hj w hw => cableBraid_mulVec_two hw hj (by norm_num)) (by norm_num) (lam_zero 9 2) hμ
      (by norm_num))
    (topVec_ne_zero (by decide) (by decide) (by decide))
    (topVec_ne_zero (by decide) (by decide) (by decide)) hZ hZt

/-- **Separation of the sectors `3` and `5` at four steps** of the coarse model of the cables of
two strands at `r = 9`: if the claim of the induction holds for three steps and every traceless
skew-Hermitian matrix on the sector `3` is the component of a traceless skew-Hermitian family of
the Lie algebra, then some such family vanishes on the sector `5` and not on the sector `3`. -/
theorem exists_mem_su_lastBlock (hd : Face.Dense 9 (Adm 9 2) (lastBlock 9 2) 3)
    (hproj : ∀ Z : Matrix (CPath 9 2 4 (3 : Fin 9)) (CPath 9 2 4 (3 : Fin 9)) ℂ, Zᴴ = -Z →
      Z.trace = 0 → Z ∈ Face.sectorImage 9 (Adm 9 2) (lastBlock 9 2) 4 3) :
    ∃ X ∈ Face.su 9 (Adm 9 2) (lastBlock 9 2) 4, X 3 ≠ 0 ∧ X 5 = 0 := by
  obtain ⟨e2, e1, e0⟩ := lastBlock_nine_two
  obtain ⟨h21, h10, h20, h2, h1⟩ := lam_nine_two_pairwise_ne
  refine Face.exists_mem_su_nine_two hd (fun ℓ => gen_mem_unitaryGroup (by norm_num)) ?_ ?_ ?_ ?_ ?_
    hproj
  · rw [e2, e1]; exact h21
  · rw [e1, e0]; exact h10
  · rw [e2, e0]; exact h20
  · rw [e2, e1, e0]; exact h2
  · rw [e2, e1, e0]; exact h1

end JonesRep.Cable
