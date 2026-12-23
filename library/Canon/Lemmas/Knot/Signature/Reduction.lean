/-
The signature of links from the signature of knots.
-/
import Canon.Lemmas.Knot.Signature.Phase
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.Khovanov.Thin.Links

/-!
# From knots to links

If for every knot the signature of each Seifert matrix is minus half the sum of the corner
signature and the writhe of each diagram, the same holds for every link and every Seifert matrix
`S` with `det (S + Sᵀ) ≠ 0`.  A link with at least two components is the third link of a skein
triple whose other two links have one component less and bordered Seifert matrices, one of which
has nonzero determinant.  Bordering moves the signature by at most one, the oriented smoothing
moves half the diagram sum by one, and the two agree modulo four.

## Main results

* `Matrix.abs_signature_bordered_sub_le`: the signature under bordering.
* `Knot.IsSeifertMatrix.signature_eq_of_forall_knot`: the reduction.
-/

open scoped Manifold
open Diagram Matrix

namespace Matrix

/-- Bordering `Qᵀ S Q`, `det Q = ± 1`, by one row and one column changes the signature of the
symmetrisation by at most one, if that of `S` has nonzero determinant. -/
theorem abs_signature_bordered_sub_le {r : ℕ} (S Q : Matrix (Fin r) (Fin r) ℤ)
    (hQ : IsUnit Q.det) (hdet : (S + Sᵀ).det ≠ 0) (U : Matrix (Fin r) (Fin 1) ℤ)
    (V : Matrix (Fin 1) (Fin r) ℤ) (D : Matrix (Fin 1) (Fin 1) ℤ) :
    let B := reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Qᵀ * S * Q) U V D)
    |((B + Bᵀ).map (Int.cast : ℤ → ℝ)).signature -
      ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).signature| ≤ 1 := by
  intro B
  set T := (S + Sᵀ).map (Int.cast : ℤ → ℝ) with hT
  set q := Q.map (Int.cast : ℤ → ℝ) with hq
  have hTh : T.IsHermitian := isHermitian_map_add_transpose S
  have hqdet : q.det ≠ 0 := by
    rw [det_map_intCast_real]
    exact Int.cast_ne_zero.2 hQ.ne_zero
  have hblock : qᵀ * T * q = (Qᵀ * S * Q + (Qᵀ * S * Q)ᵀ).map (Int.cast : ℤ → ℝ) := by
    have h : Qᵀ * S * Q + (Qᵀ * S * Q)ᵀ = Qᵀ * (S + Sᵀ) * Q := by
      rw [transpose_mul, transpose_mul, transpose_transpose, mul_add, add_mul, mul_assoc Qᵀ Sᵀ]
    rw [h, hq, hT, ← transpose_map]
    exact ((map_mul (Int.castRingHom ℝ).mapMatrix (Qᵀ * (S + Sᵀ)) Q).trans
      (congrArg (· * _) (map_mul (Int.castRingHom ℝ).mapMatrix Qᵀ (S + Sᵀ)))).symm
  have hM : (B + Bᵀ).map (Int.cast : ℤ → ℝ) = (fromBlocks (qᵀ * T * q)
      ((U + Vᵀ).map (Int.cast : ℤ → ℝ)) ((V + Uᵀ).map (Int.cast : ℤ → ℝ))
      ((D + Dᵀ).map (Int.cast : ℤ → ℝ))).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
    rw [hblock, ← fromBlocks_map, ← fromBlocks_add, ← fromBlocks_transpose]
    rfl
  have hMh : (fromBlocks (qᵀ * T * q)
      ((U + Vᵀ).map (Int.cast : ℤ → ℝ)) ((V + Uᵀ).map (Int.cast : ℤ → ℝ))
      ((D + Dᵀ).map (Int.cast : ℤ → ℝ))).IsHermitian := by
    rw [hblock, ← fromBlocks_map, ← fromBlocks_add, ← fromBlocks_transpose]
    exact isHermitian_map_add_transpose _
  have hAh : (qᵀ * T * q).IsHermitian := by
    rw [hblock]
    exact isHermitian_map_add_transpose _
  have hAdet : (qᵀ * T * q).det ≠ 0 := by
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero hqdet (by rw [det_map_intCast_real]; exact_mod_cast hdet))
      hqdet
  have h := abs_signature_fromBlocks_sub_le hAh hAdet hMh
  rw [hTh.signature_congr q (isUnit_iff_ne_zero.2 hqdet)] at h
  rw [hM]
  unfold signature at h ⊢
  rwa [posInertia_submatrix_equiv, negInertia_submatrix_equiv]

end Matrix

namespace Knot

/-- **From knots to links.**  If twice the signature of each Seifert matrix of each knot is minus
the sum of the corner signature and the writhe of each diagram, the same holds for each Seifert
matrix `S` with `det (S + Sᵀ) ≠ 0` of each link. -/
theorem IsSeifertMatrix.signature_eq_of_forall_knot
    (hknot : ∀ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (r : ℕ)
      (S : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix K S → ∀ (P : PD) (o : P.Orientation),
      P.IsDiagramOf o K →
        ((S + S.transpose).map (Int.cast : ℤ → ℝ)).signature * 2 =
          -(Goeritz.cornerSig P + P.writhe o))
    {n : ℕ} (hn : 0 < n) {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ}
    {S : Matrix (Fin r) (Fin r) ℤ} (hS : IsSeifertMatrix L S)
    (hdet : (S + S.transpose).det ≠ 0) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) :
    ((S + S.transpose).map (Int.cast : ℤ → ℝ)).signature * 2 =
      -(Goeritz.cornerSig P + P.writhe o) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  induction m generalizing r P with
  | zero => exact hknot L r S hS P o hP
  | succ m ih =>
    obtain ⟨L0, Lp, Lm, Q, u, v, c, hiso, hT, hQ, hSp, hSm⟩ := hS.exists_isSkeinTriple_bordered
    obtain ⟨Pp, Pm, Pz, hPMZ, hDp, hDm, hDz⟩ := hT.exists_isSkeinTriple_diagram
    have hP0 := hP.of_isotopic hiso
    have hmod := hS.eight_dvd_two_mul_signature_add hn hdet hP
    have hoz : Goeritz.oneCircleSum Pz.1 ≠ 0 := by
      have h := (hS.oneCircleSum_ne_zero_iff hn hP).2 hdet
      rw [← norm_ne_zero_iff] at h ⊢
      rwa [KhovanovB.norm_oneCircleSum_eq hn hP0 hDz]
    rw [← KhovanovB.cornerSig_add_writhe_eq hP0 hDz] at hmod ⊢
    have hd := det_add_transpose_bordered_sub S Q hQ u v c
    have key : ∀ {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} {z : ℤ}
        {D : Σ D : PD, D.Orientation}, D.1.IsDiagramOf D.2 L' →
        IsSeifertMatrix L' (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Qᵀ * S * Q)
          (of fun i (_ : Fin 1) => u i) (of fun (_ : Fin 1) j => v j) (of fun _ _ => z))) →
        (let B := reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Qᵀ * S * Q)
          (of fun i (_ : Fin 1) => u i) (of fun (_ : Fin 1) j => v j) (of fun _ _ => z))
        (B + Bᵀ).det ≠ 0) →
        (Goeritz.oneCircleSum D.1 ≠ 0 →
          Goeritz.cornerSig Pz.1 + Pz.1.writhe Pz.2 =
              Goeritz.cornerSig D.1 + D.1.writhe D.2 + 2 ∨
            Goeritz.cornerSig Pz.1 + Pz.1.writhe Pz.2 =
              Goeritz.cornerSig D.1 + D.1.writhe D.2 - 2) →
        ((S + Sᵀ).map (Int.cast : ℤ → ℝ)).signature * 2 =
          -(Goeritz.cornerSig Pz.1 + Pz.1.writhe Pz.2) := by
      intro L' z D hD hS' hd' hstep
      have hsig := ih hd' (Nat.succ_pos m) hS' hD
      have hle := abs_le.1 (abs_signature_bordered_sub_le S Q hQ hdet
        (of fun i (_ : Fin 1) => u i) (of fun (_ : Fin 1) j => v j) (of fun _ _ => z))
      obtain ⟨w, hw⟩ := hmod
      rcases hstep ((hS'.oneCircleSum_ne_zero_iff (Nat.succ_pos m) hD).2 hd') with h | h <;>
        omega
    dsimp only at hd
    by_cases h : (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Qᵀ * S * Q)
        (of fun i (_ : Fin 1) => u i) (of fun (_ : Fin 1) j => v j) (of fun _ _ => c)) +
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Qᵀ * S * Q)
        (of fun i (_ : Fin 1) => u i) (of fun (_ : Fin 1) j => v j) (of fun _ _ => c)))ᵀ).det = 0
    · refine key hDm hSm ?_ fun h' => Goeritz.cornerSig_add_writhe_skein_minus hPMZ h' hoz
      dsimp only
      rw [hd, h, zero_add]
      exact mul_ne_zero two_ne_zero hdet
    · exact key hDp hSp h fun h' => Goeritz.cornerSig_add_writhe_skein_plus hPMZ h' hoz

end Knot
