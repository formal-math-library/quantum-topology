/-
The skein of the solid torus as the polynomials in its power sums.
-/
import Canon.Lemmas.Homfly.FramedSkein.Cables.GenericField
import Canon.Lemmas.FurtherNotions.AnnulusBasis.HalfSeries

/-!
# The skein of the solid torus as the polynomials in its power sums

## Main results

* `FurtherNotions.AnnulusBasis.exists_algEquiv_signedPowerSum`: over `ℚ(s, v)` the power sums and their
  flips are free generators of the skein of the solid torus.
-/

noncomputable section

open Homfly Homfly.FramedAnnulus Homfly.Cables MvPolynomial
open EllipticHall.Difference (Coeff)

namespace FurtherNotions.AnnulusBasis

variable {K : Type*} [Field K] [Algebra Coeff K] [IsFractionRing Coeff K] {s v : Kˣ}
  (hs : (s : K) = algebraMap Coeff K (X 0)) (hv : (v : K) = algebraMap Coeff K (X 1))

include hs hv in
/-- The power sums and their flips are free generators of the skein of the solid torus. -/
theorem exists_algEquiv_signedPowerSum :
    ∃ Θ : MvPolynomial (ℕ ⊕ ℕ) K ≃ₐ[K] AnnulusAlgebra v s,
      ∀ i, Θ (X i) = signedPowerSum v s (degree i) := by
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective Coeff K)
  let _ : CommRing (AnnulusAlgebra v s) :=
    { (inferInstance : Ring (AnnulusAlgebra v s)) with
      mul_comm := FramedSkeinAlgebra.mul_comm_annulus _ _ _ }
  have hgen := fun n (hn : n ≠ 0) => TorusAlgebra.zpow_ne_one_of_isFractionRing hs hn
  obtain ⟨P, h0, hP⟩ := TorusAlgebra.exists_slopeFamily (v := v) hgen
  have hli := linearIndependent_prod_signedPowerSum hs hv hP
    (TorusAlgebra.satisfiesBracket_slopeFamily hgen h0 hP)
  let L : (ℕ ⊕ ℕ →₀ ℕ) → {l : List ℤ // l.Pairwise (· ≤ ·) ∧ (0 : ℤ) ∉ l} := fun d =>
    ⟨((Finsupp.toMultiset d).map degree).sort (· ≤ ·), Multiset.pairwise_sort _ _, fun h => by
      obtain ⟨m, -, e⟩ := Multiset.mem_map.1 ((Multiset.mem_sort _).1 h)
      exact degree_ne_zero m e⟩
  have hL : Function.Injective L := fun d d' h => by
    have h' := congrArg (fun l : {l : List ℤ // _} => ((l.1 : List ℤ) : Multiset ℤ)) h
    simp only [L, Multiset.sort_eq] at h'
    exact Multiset.toFinsupp.symm.injective (Multiset.map_injective degree_injective h')
  let F : MvPolynomial (ℕ ⊕ ℕ) K →ₐ[K] AnnulusAlgebra v s :=
    aeval fun i => signedPowerSum v s (degree i)
  have hF : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    rw [aeval_def, eval₂_eq] at hp
    have hprod : ∀ d : ℕ ⊕ ℕ →₀ ℕ, ((L d).1.map (signedPowerSum v s)).prod =
        ∏ i ∈ d.support, signedPowerSum v s (degree i) ^ d i := fun d => by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map,
        Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
      exact Finset.prod_congr rfl fun m _ => by simp [Finsupp.count_toMultiset]
    have h := linearIndependent_iff'.1 (hli.comp L hL) p.support (fun d => p.coeff d) (by
      simp only [Function.comp_apply, hprod, Algebra.smul_def]
      exact hp)
    ext d
    by_cases hd : d ∈ p.support
    · simpa using h d hd
    · simpa using notMem_support_iff.1 hd
  have hF' : Function.Surjective F := by
    rw [← AlgHom.range_eq_top]
    refine eq_top_of_signedPowerSum_mem hgen fun m hm => ?_
    obtain ⟨i, rfl⟩ := exists_degree_eq hm
    exact ⟨X i, aeval_X _ i⟩
  exact ⟨AlgEquiv.ofBijective F ⟨hF, hF'⟩, fun i => aeval_X _ i⟩

end FurtherNotions.AnnulusBasis
