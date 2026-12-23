import Canon.KLR.Flip
import Canon.KLR.Juxtaposition
import Canon.Lemmas.KLR.Flip
import Canon.Lemmas.KLR.Juxtaposition

/-!
# The flip of diagrams placed side by side

The antiinvolution `ψ` of the algebras `R(ν)`, the flip of a diagram about a horizontal line,
commutes with the homomorphism `ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')` that places diagrams side
by side: `ψ(ι_{ν,ν'}(x ⊗ y)) = ι_{ν,ν'}(ψ(x) ⊗ ψ(y))` (`KLRAlgebra.psi_juxt`). Both maps
commute with the identifications `R(ν) = R(μ)` for `ν = μ`.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)
  {ν ν' : Multiset I}

/-- `ψ` commutes with the identification of `R(ν)` with `R(μ)` for `ν = μ`. -/
theorem psi_congr {μ : Multiset I} (h : ν = μ) (x : KLRAlgebra Q ν) :
    psi Q μ (congr Q h x) = congr Q h (psi Q ν x) := by
  subst h
  rfl

/-- The identification of `R(ν)` with itself is the identity. -/
theorem congr_self (h : ν = ν) (x : KLRAlgebra Q ν) : congr Q h x = x := rfl

/-- Placing diagrams side by side commutes with the identification of `R(ν)` with `R(μ)` in
the left factor. -/
theorem juxt_congr_left {μ : Multiset I} (h : ν = μ) (x : KLRAlgebra Q ν)
    (y : KLRAlgebra Q ν') :
    juxt Q μ ν' (congr Q h x ⊗ₜ[k] y) =
      congr Q (congrArg (· + ν') h) (juxt Q ν ν' (x ⊗ₜ[k] y)) := by
  subst h
  rfl

/-- `ψ` fixes the idempotent `1_{ν,ν'}`. -/
theorem psi_splitIdem : psi Q (ν + ν') (splitIdem Q ν ν') = splitIdem Q ν ν' := by
  simp only [splitIdem, map_sum, psi_idem]

/-- `ψ` commutes with placing vertical strands to the right of a diagram. -/
theorem psi_juxtFirst (x : KLRAlgebra Q ν) :
    psi Q (ν + ν') (juxtFirst Q ν ν' x) = juxtFirst Q ν ν' (psi Q ν x) := by
  obtain ⟨p, rfl⟩ := mk_surjective Q x
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, psi_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      juxtFirst_one, psi_splitIdem]
  | grade1 g =>
    rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
    · change psi Q _ (juxtFirst Q ν ν' (idem Q i)) = juxtFirst Q ν ν' (psi Q ν (idem Q i))
      simp only [psi_idem, juxtFirst_idem, map_sum]
    · change psi Q _ (juxtFirst Q ν ν' (dot Q a i)) = juxtFirst Q ν ν' (psi Q ν (dot Q a i))
      simp only [psi_dot, juxtFirst_dot, map_sum]
    · change psi Q _ (juxtFirst Q ν ν' (cross Q a i)) = juxtFirst Q ν ν' (psi Q ν (cross Q a i))
      rw [psi_cross, juxtFirst_cross, juxtFirst_cross, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [psi_cross, Seq.swap_crossLeft_append]
  | mul p q hp hq => rw [map_mul, map_mul, psi_mul, psi_mul, hp, hq, map_mul]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq, map_add]

/-- `ψ` commutes with placing vertical strands to the left of a diagram. -/
theorem psi_juxtSecond (y : KLRAlgebra Q ν') :
    psi Q (ν + ν') (juxtSecond Q ν ν' y) = juxtSecond Q ν ν' (psi Q ν' y) := by
  obtain ⟨p, rfl⟩ := mk_surjective Q y
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, psi_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      juxtSecond_one, psi_splitIdem]
  | grade1 g =>
    rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
    · change psi Q _ (juxtSecond Q ν ν' (idem Q i)) = juxtSecond Q ν ν' (psi Q ν' (idem Q i))
      simp only [psi_idem, juxtSecond_idem, map_sum]
    · change psi Q _ (juxtSecond Q ν ν' (dot Q a i)) = juxtSecond Q ν ν' (psi Q ν' (dot Q a i))
      simp only [psi_dot, juxtSecond_dot, map_sum]
    · change psi Q _ (juxtSecond Q ν ν' (cross Q a i)) =
        juxtSecond Q ν ν' (psi Q ν' (cross Q a i))
      rw [psi_cross, juxtSecond_cross, juxtSecond_cross, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [psi_cross, Seq.swap_crossRight_append]
  | mul p q hp hq => rw [map_mul, map_mul, psi_mul, psi_mul, hp, hq, map_mul]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq, map_add]

/-- `ψ(ι_{ν,ν'}(x ⊗ y)) = ι_{ν,ν'}(ψ(x) ⊗ ψ(y))`: the flip of two diagrams placed side by side
is made of the flips of the two diagrams. -/
theorem psi_juxt (x : KLRAlgebra Q ν) (y : KLRAlgebra Q ν') :
    psi Q (ν + ν') (juxt Q ν ν' (x ⊗ₜ[k] y)) = juxt Q ν ν' (psi Q ν x ⊗ₜ[k] psi Q ν' y) := by
  rw [juxt_tmul, juxt_tmul, psi_mul, psi_juxtFirst, psi_juxtSecond]
  exact (juxtFirst_commute_juxtSecond Q ν ν' _ _).eq.symm

end KLRAlgebra
