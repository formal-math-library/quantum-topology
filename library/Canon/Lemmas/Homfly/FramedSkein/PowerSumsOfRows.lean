/-
The power sums of the skein of the annulus.
-/
import Canon.Lemmas.SkeinStructure.Independence.EmbeddingParameters
import Canon.Lemmas.SkeinStructure.SolidTorus.IdempotentUnique
import Canon.Lemmas.SkeinStructure.SolidTorus.PowerSumImage

/-!
# The power sums of the annulus by closed symmetrisers

* `Homfly.FramedAnnulus.map_powerSum_of_map_complete`: if the complete functions `h_m` are the
  closures of the idempotents of one row, then the power sums `p_k` are the elements `P_k`.
-/

namespace Homfly.FramedAnnulus

open MvPolynomial SkeinStructure

/-- **The elements `P_k` are the power sums.**  Map the symmetric functions to the skein of the
annulus so that every complete function `h_m` goes to the closure of the idempotent of the Hecke
algebra on `m` strands that belongs to the diagram of one row.  Then `p_k` goes to `P_k`.  Such a
map exists by `SkeinStructure.exists_schurEmbedding_parameters`. -/
theorem map_powerSum_of_map_complete {K : Type} [Field K] [Algebra (MvPolynomial (Fin 2) ℚ) K]
    [IsFractionRing (MvPolynomial (Fin 2) ℚ) K] {s v : Kˣ}
    (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (X 1))
    {Φ : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s}
    (hΦ : ∀ m : ℕ, 0 < m → IsIdempotentClosure v s (YoungDiagram.ofRowLens [m] (by grind))
      (Φ (SymmetricFunction.complete K m))) {k : ℕ} (hk : 0 < k) :
    Φ (SymmetricFunction.powerSum K k) = powerSum v s k := by
  have := charZero_of_algebra_mvPolynomial K
  obtain ⟨τ, hτ, htr, hblock⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  obtain ⟨ι, -, -, hschur⟩ := exists_schurEmbedding_parameters s v hs hv
  have h : Φ = ι := by
    refine MvPolynomial.algHom_ext fun m => ?_
    have h1 : SymmetricFunction.complete K ((m + 1 : ℕ) : ℤ) = X m := by
      rw [SymmetricFunction.complete, if_neg (by omega), if_neg (by omega)]
      congr 1
    have h2 : SymmetricFunction.schur K (YoungDiagram.ofRowLens [m + 1] (by grind)) = X m :=
      SymmetricFunction.SmallDiagrams.schur_row_eq_X K
        (SymmetricFunction.SmallDiagrams.colLen_eq fun i => by simp [YoungDiagram.mem_ofRowLens])
        (SymmetricFunction.SmallDiagrams.rowLen_eq fun i => by simp [YoungDiagram.mem_ofRowLens])
    have h3 := hΦ (m + 1) m.succ_pos
    have h4 := hschur (YoungDiagram.ofRowLens [m + 1] (by grind))
    rw [h1] at h3
    rw [h2] at h4
    exact isIdempotentClosure_unique (τ _) (hτ _) h3 h4
  rw [h]
  exact SkeinStructure.map_powerSum τ hτ htr hblock ι hschur
    (exists_subfield_transcendental_parameters hs hv).1 k hk

end Homfly.FramedAnnulus
