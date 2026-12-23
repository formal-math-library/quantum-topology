import Canon.Lemmas.KLR.FlipJuxtaposition
import Canon.Lemmas.KLR.NilHeckeDual
import Canon.Lemmas.KLR.Rescale
import Canon.KLR.GrothendieckRing

/-!
# Rescaling and diagrams placed side by side

The rescaling isomorphism between the algebras `R(ν)` of two matrices `Q`, `Q'`
(`KLRAlgebra.IsRescaling.algEquiv`) commutes with placing diagrams side by side and carries
`τ_{w₀} x_1^{n-1} ⋯ x_{n-1}` of one colour to the same element, the scalars cancelling.  Hence it
carries the idempotents `ψ(1_i)` of the divided power sequences to each other.

## Main results

* `KLRAlgebra.IsRescaling.hom_juxt`: compatibility with `KLRAlgebra.juxt`.
* `KLRAlgebra.IsRescaling.hom_psi_divIdem`: the idempotents `ψ(1_i)` are kept.
-/

universe u v

open scoped TensorProduct

namespace KLRAlgebra

namespace IsRescaling

variable {I : Type u} {k : Type v} [CommRing k] {Q Q' : I → I → MvPolynomial (Fin 2) k}
  {ε : I → kˣ} {η : I → I → kˣ} (h : IsRescaling Q Q' ε η) {ν ν' : Multiset I}

/-- The rescaling keeps the idempotent `1_{ν,ν'}`. -/
theorem hom_splitIdem : h.hom (ν + ν') (splitIdem Q ν ν') = splitIdem Q' ν ν' := by
  simp only [splitIdem, map_sum, hom_idem]

/-- The rescaling commutes with placing vertical strands to the right of a diagram. -/
theorem hom_juxtFirst (x : KLRAlgebra Q ν) :
    h.hom (ν + ν') (juxtFirst Q ν ν' x) = juxtFirst Q' ν ν' (h.hom ν x) := by
  obtain ⟨p, rfl⟩ := mk_surjective Q x
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      juxtFirst_one, hom_splitIdem, Algebra.algebraMap_eq_smul_one, map_smul, juxtFirst_one]
  | grade1 g =>
    rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
    · change h.hom _ (juxtFirst Q ν ν' (idem Q i)) = juxtFirst Q' ν ν' (h.hom ν (idem Q i))
      simp only [hom_idem, juxtFirst_idem, map_sum]
    · change h.hom _ (juxtFirst Q ν ν' (dot Q a i)) = juxtFirst Q' ν ν' (h.hom ν (dot Q a i))
      simp only [hom_dot, juxtFirst_dot, map_sum, map_smul, Finset.smul_sum, Seq.append_posLeft]
    · change h.hom _ (juxtFirst Q ν ν' (cross Q a i)) = juxtFirst Q' ν ν' (h.hom ν (cross Q a i))
      simp only [hom_cross, juxtFirst_cross, map_sum, map_smul, Finset.smul_sum, lo_crossLeft,
        hi_crossLeft, Seq.append_posLeft]
  | mul p q hp hq => simp only [map_mul, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The rescaling commutes with placing vertical strands to the left of a diagram. -/
theorem hom_juxtSecond (y : KLRAlgebra Q ν') :
    h.hom (ν + ν') (juxtSecond Q ν ν' y) = juxtSecond Q' ν ν' (h.hom ν' y) := by
  obtain ⟨p, rfl⟩ := mk_surjective Q y
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, map_smul,
      juxtSecond_one, hom_splitIdem, Algebra.algebraMap_eq_smul_one, map_smul, juxtSecond_one]
  | grade1 g =>
    rcases g with i | ⟨a, i⟩ | ⟨a, i⟩
    · change h.hom _ (juxtSecond Q ν ν' (idem Q i)) = juxtSecond Q' ν ν' (h.hom ν' (idem Q i))
      simp only [hom_idem, juxtSecond_idem, map_sum]
    · change h.hom _ (juxtSecond Q ν ν' (dot Q a i)) = juxtSecond Q' ν ν' (h.hom ν' (dot Q a i))
      simp only [hom_dot, juxtSecond_dot, map_sum, map_smul, Finset.smul_sum,
        Seq.append_posRight]
    · change h.hom _ (juxtSecond Q ν ν' (cross Q a i)) =
        juxtSecond Q' ν ν' (h.hom ν' (cross Q a i))
      simp only [hom_cross, juxtSecond_cross, map_sum, map_smul, Finset.smul_sum, lo_crossRight,
        hi_crossRight, Seq.append_posRight]
  | mul p q hp hq => simp only [map_mul, hp, hq]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- The rescaling commutes with placing diagrams side by side. -/
theorem hom_juxt (x : KLRAlgebra Q ν) (y : KLRAlgebra Q ν') :
    h.hom (ν + ν') (juxt Q ν ν' (x ⊗ₜ[k] y)) =
      juxt Q' ν ν' (h.hom ν x ⊗ₜ[k] h.hom ν' y) := by
  rw [juxt_tmul, juxt_tmul, map_mul, hom_juxtFirst, hom_juxtSecond]

/-- An algebra homomorphism that multiplies the elements `X a` by `r` multiplies the product of
dots `x_1 ⋯ x_j` by `r ^ j`. -/
theorem map_nilDots {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    (f : A →ₐ[k] B) {r : k} {X : ℕ → A} {X' : ℕ → B} (hX : ∀ a, f (X a) = r • X' a) (j : ℕ) :
    f (nilDots X j) = r ^ j • nilDots X' j := by
  induction j with
  | zero => simp
  | succ j ih => rw [nilDots_succ, nilDots_succ, map_mul, ih, hX, smul_mul_smul_comm, pow_succ]

/-- An algebra homomorphism that multiplies the elements `T a` by `r` multiplies the product
`τ_j ⋯ τ_1` by `r ^ j`. -/
theorem map_nilCyc {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    (f : A →ₐ[k] B) {r : k} {T : ℕ → A} {T' : ℕ → B} (hT : ∀ a, f (T a) = r • T' a) (j : ℕ) :
    f (nilCyc T j) = r ^ j • nilCyc T' j := by
  induction j with
  | zero => simp
  | succ j ih => rw [nilCyc_succ, nilCyc_succ, map_mul, ih, hT, smul_mul_smul_comm, pow_succ']

/-- An algebra homomorphism that multiplies the elements `X a` by `r` multiplies the staircase
of dots on `m` strands by `r ^ (m (m - 1) / 2)`. -/
theorem map_nilStair {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    (f : A →ₐ[k] B) {r : k} {X : ℕ → A} {X' : ℕ → B} (hX : ∀ a, f (X a) = r • X' a) (m : ℕ) :
    f (nilStair X m) = r ^ (∑ j ∈ Finset.range m, j) • nilStair X' m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nilStair_succ, nilStair_succ, map_mul, ih, map_nilDots f hX, smul_mul_smul_comm,
      Finset.sum_range_succ, ← pow_add, add_comm]

/-- An algebra homomorphism that multiplies the elements `T a` by `r` multiplies the crossings
of the longest permutation of `m` strands by `r ^ (m (m - 1) / 2)`. -/
theorem map_nilLong {A B : Type*} [Semiring A] [Algebra k A] [Semiring B] [Algebra k B]
    (f : A →ₐ[k] B) {r : k} {T : ℕ → A} {T' : ℕ → B} (hT : ∀ a, f (T a) = r • T' a) (m : ℕ) :
    f (nilLong T m) = r ^ (∑ j ∈ Finset.range m, j) • nilLong T' m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [nilLong_succ, nilLong_succ, map_mul, ih, map_nilCyc f hT, smul_mul_smul_comm,
      Finset.sum_range_succ, pow_add]

/-- When all strands have the colour `i`, the rescaling multiplies the dots by `ε i`. -/
theorem hom_dotAt {i : I} (hν : ∀ x ∈ ν, x = i) (a : ℕ) :
    h.hom ν (dotAt Q ν a) = (ε i : k) • dotAt Q' ν a := by
  unfold dotAt
  split
  · simp only [dotSum, map_sum, hom_dot, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hν _ (s.mem _)]
  · rw [map_zero, smul_zero]

/-- When all strands have the colour `i`, the rescaling multiplies the crossings by `η i i`. -/
theorem hom_crossAt {i : I} (hν : ∀ x ∈ ν, x = i) (a : ℕ) :
    h.hom ν (crossAt Q ν a) = (η i i : k) • crossAt Q' ν a := by
  unfold crossAt
  split
  · simp only [crossSum, map_sum, hom_cross, Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hν _ (s.mem (lo _)), hν _ (s.mem (hi _))]
  · rw [map_zero, smul_zero]

/-- When all strands have the colour `i`, the rescaling keeps `τ_{w₀} x_1^{n-1} ⋯ x_{n-1}`: the
two scalars cancel. -/
theorem hom_longCross_mul_stairDots {i : I} (hν : ∀ x ∈ ν, x = i) :
    h.hom ν (longCross Q ν * stairDots Q ν) = longCross Q' ν * stairDots Q' ν := by
  rw [longCross_eq, stairDots_eq, longCross_eq, stairDots_eq, map_mul,
    map_nilLong (h.hom ν) (h.hom_crossAt hν), map_nilStair (h.hom ν) (h.hom_dotAt hν),
    smul_mul_smul_comm, ← mul_pow, h.mul_self_coe, one_pow, one_smul]

/-- The rescaling keeps the flips `ψ(e_{i,m})` of the idempotents of the nilHecke rings. -/
theorem hom_psi_nilIdem (i : I) (m : ℕ) :
    h.hom _ (psi Q _ (nilIdem Q i m)) = psi Q' _ (nilIdem Q' i m) := by
  have hi : ∀ x ∈ m • ({i} : Multiset I), x = i := fun x hx => by
    rw [Multiset.nsmul_singleton] at hx
    exact Multiset.eq_of_mem_replicate hx
  rw [nilIdem, nilIdem, psi_stairDots_mul_longCross Q (forall_eq_nsmul_singleton i m),
    psi_stairDots_mul_longCross Q' (forall_eq_nsmul_singleton i m),
    h.hom_longCross_mul_stairDots hi]

/-- The rescaling keeps the idempotents `ψ(1_i)` of the divided power sequences. -/
theorem hom_psi_divIdem (w : List (I × ℕ)) :
    h.hom (divContent w) (psi Q _ (divIdem Q w)) = psi Q' _ (divIdem Q' w) := by
  induction w with
  | nil =>
    change h.hom 0 (psi Q 0 1) = psi Q' 0 1
    rw [psi_one, psi_one, map_one]
  | cons p w ih =>
    change h.hom _ (psi Q _ (juxt Q _ _ (nilIdem Q p.1 p.2 ⊗ₜ[k] divIdem Q w))) =
      psi Q' _ (juxt Q' _ _ (nilIdem Q' p.1 p.2 ⊗ₜ[k] divIdem Q' w))
    rw [psi_juxt, psi_juxt, hom_juxt, ih, hom_psi_nilIdem]

end IsRescaling

end KLRAlgebra
