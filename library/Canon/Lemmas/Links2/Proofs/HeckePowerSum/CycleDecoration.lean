/-
The decoration at a long cycle of the proofs and the official power sums of the annulus.
-/
import Canon.Homfly.SkeinHecke
import Canon.Lemmas.LMOV.Assembly.LinkValues
import Canon.Lemmas.Links3.Proofs.SymmetricFunction.PowerSumCoordinates
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Bridge
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Independence.SchurEmbedding
import Canon.Lemmas.SkeinStructure.SolidTorus.PowerSumImage

/-!
# The decoration at a long cycle

The proofs decorate a bundle of `n` parallel strands with an element of the Hecke algebra whose
traces are the characters of the symmetric group at the cycles of length `n`.  Its closure in the
skein of the annulus is the official power sum `P_n`.

## Main result

* `Published2.Links.HeckePowerSum.closure_cycleDeco`
-/

open Homfly Homfly.FramedAnnulus HeckeAlgebraB HeckeAlgebraB.ContentRep LMOV LMOV.Congruence
  SymmetricFunction

namespace Published2.Links.HeckePowerSum

variable {K : Type} [Field K] [CharZero K] {v s : Kˣ} {n : ℕ}

/-- The closure of a primitive idempotent is the image of the Schur function of its shape. -/
theorem apply_symm_matUnit (hs : Transcendental ℤ (s : K))
    (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K] AnnulusAlgebra v s)
    (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      τ n (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w)
    (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
      τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
    {ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s}
    (hι : ∀ μ, IsIdempotentClosure v s μ (ι (schur K μ))) {t : Kˣ} (e : t = s * s)
    (ht : Admissible t)
    {φ : SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n ≃ₐ[K]
      HeckeAlgebraB K ((t : K) - 1) (t : K) n}
    (hφ : IsStandardIso ((1⁻¹ : Kˣ) : K) (s : K) φ) (U : YoungDiagram.Std n) :
    τ n (φ.symm (matUnit ht U U)) = ι (schur K U.shape) := by
  subst e
  have h : φ.symm = heckeToSkein (1 : Kˣ) s rfl n := by
    refine AlgEquiv.coe_toAlgHom_injective (HeckeAlgebraB.algHom_ext _ _ fun i => ?_)
    change φ.symm (T _ _ i) = heckeToSkein (1 : Kˣ) s rfl n (T _ _ i)
    rw [AlgEquiv.symm_apply_eq, heckeToSkein_T, map_smul, hφ.2.2 i, smul_smul]
    simp
  have key : ∀ (ν : YoungDiagram) (n : ℕ), ν.cells.card = n → ∀ U : YoungDiagram.Std n,
      U.shape = ν → ι (schur K ν) = τ n (heckeToSkein (1 : Kˣ) s rfl n (matUnit ht U U)) := by
    rintro ν n rfl U hU
    obtain ⟨α, hα, hsq, hQ⟩ :=
      SkeinStructure.exists_smul_eq_apply_of_isIdempotentClosure _ (hτ _) (hι ν)
    rw [aistonMortonElement, mkAlgHom_eq_skeinClass, ← aistonMortonAt_self] at hsq hQ
    exact SkeinStructure.eq_apply_matUnit_of_smul_eq (x := (1 : Kˣ)) rfl hs ht τ htr rfl hα hsq hQ
      hU
  rw [h, key U.shape n U.card_shape U rfl]

/-- **The closure of the decoration at the long cycle is the official power sum**, when `s` and `v`
are independent variables. -/
theorem closure_cycleDeco (hs : Transcendental ℤ (s : K)) {k : Subfield K} (hsk : (s : K) ∈ k)
    (hvk : Transcendental k (v : K)) (ht : Admissible (s ^ 2)) (hn : 0 < n)
    {φ : SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n ≃ₐ[K]
      HeckeAlgebraB K (((s ^ 2 : Kˣ) : K) - 1) ((s ^ 2 : Kˣ) : K) n}
    (hφ : IsStandardIso ((1⁻¹ : Kˣ) : K) (s : K) φ)
    {f : SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K] AnnulusAlgebra v s}
    (hf : ∀ w : List (Fin (n - 1) × Bool),
      f (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w))) = closure _ _ _ w) :
    f (φ.symm (Assembly.cycleDeco ht n)) = powerSum v s n := by
  obtain ⟨τ, hτ, htr, hblock⟩ := SkeinStructure.AnnulusClosure.exists_closureMap (v := v) (s := s)
  have hz : (s : K) - ↑s⁻¹ ≠ 0 := fun h => hs.pow two_pos (by
    rw [pow_two]
    nth_rw 2 [sub_eq_zero.1 h]
    rw [s.mul_inv]
    exact isAlgebraic_one)
  obtain ⟨L, hL⟩ := SkeinStructure.BandBridge.exists_annulusMap v hz
  obtain ⟨ι, -, -, hι⟩ := SkeinStructure.exists_schurEmbedding τ hτ htr hblock L hL hs hsk hvk
  obtain rfl : f = τ n := SkeinAlgebra.linearMap_ext (1 : Kˣ) ((s : K) - ↑s⁻¹) fun β => by
    obtain ⟨w, rfl⟩ := AnnulusLoop.exists_word β
    exact (hf w).trans (hτ n w).symm
  have hp : SymmetricFunction.powerSum K n = ∑ ν ∈ diagramsOfSize n,
      (cycleCharacter n ν : K) • schur K ν := by
    have h := prod_powerSum_eq_sum_schur (weight_single_cycle hn)
    rw [Finsupp.prod_single_index (by exact pow_zero _), pow_one, Nat.sub_add_cancel hn] at h
    rw [← Published3.Links.PowerSumCoordinates.map_powerSum (algebraMap ℚ K), h, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [cycleCharacter_eq_symmetricCharacter hn, MvPolynomial.smul_eq_C_mul, map_mul,
      MvPolynomial.map_C, TorusPlethysm.map_schur_coeff, ← MvPolynomial.smul_eq_C_mul,
      eq_ratCast]
  rw [← SkeinStructure.map_powerSum τ hτ htr hblock ι hι hs n hn, hp, Assembly.cycleDeco]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun ν hν => ?_
  obtain ⟨U, rfl, hU⟩ := exists_shapeIdem_eq ht (mem_diagramsOfSize.1 hν)
  rw [hU, apply_symm_matUnit hs τ hτ htr hι (pow_two s) ht hφ]

end Published2.Links.HeckePowerSum
