import Canon.Lemmas.JonesRep.IndecomposableCol
import Canon.Lemmas.JonesRep.SuCoupled

/-!
# Seeds in one sector of a braid pair

Let `A` be a diagonal unitary matrix and `B` a unitary matrix with the braid relation
`A B A = B A B`: the images of the two generators of the braid group on three strands in a
sector of a unitary representation, in a basis of eigenvectors of the first.

* `pow_ne_smul_one_of_pow_ne_one`: the word `A ^ e * star B ^ e` has determinant one, so if none
  of its powers is the identity, none of its powers is a scalar.
* `mem_of_braid_of_eigenvector`: if the quotients of the eigenvalues of `A` are pairwise
  different and `B` has an eigenvector without zero coordinates for an eigenvalue of `A`, then
  a real Lie algebra of skew-Hermitian matrices that is normalised by `A` and `B` and contains a
  matrix that is not a scalar contains all traceless skew-Hermitian matrices.
* `mem_of_braid_of_eigenvector_of_coupled`: the same for four indices when one coincidence
  `a u / a v = a v / a r` of the quotients is allowed.
* `exists_equiv_of_injective`: an enumeration of a finite type along an injective labelling
  with a given list of labels.
-/

namespace JonesRep

open Matrix

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Let `A` be the diagonal matrix with entries `a i` of absolute value one and `B` a unitary
matrix with `A B A = B A B`. Then `A ^ e * star B ^ e` has determinant one; hence, if no power
of it with positive exponent is the identity, no such power is a scalar matrix. -/
theorem pow_ne_smul_one_of_pow_ne_one [Nonempty N] {a : N → ℂ} (ha : ∀ i, a i * star (a i) = 1)
    {B : Matrix N N ℂ} (hB : B * star B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B) (e : ℕ)
    (h : ∀ k : ℕ, 0 < k → (diagonal a ^ e * star B ^ e) ^ k ≠ 1) (k : ℕ) (hk : 0 < k) (c : ℂ) :
    (diagonal a ^ e * star B ^ e) ^ k ≠ c • (1 : Matrix N N ℂ) := by
  intro hc
  have hdA : (diagonal a).det * star (diagonal a).det = 1 := by
    rw [det_diagonal, star_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => ha i
  have hdB : B.det * star B.det = 1 := by
    have h1 := congrArg det hB
    rwa [det_mul, star_eq_conjTranspose, det_conjTranspose, det_one] at h1
  have hA0 : (diagonal a).det ≠ 0 := left_ne_zero_of_mul_eq_one hdA
  have hB0 : B.det ≠ 0 := left_ne_zero_of_mul_eq_one hdB
  have hAB : (diagonal a).det = B.det := by
    have h1 := congrArg det hbraid
    rw [det_mul, det_mul, det_mul, det_mul] at h1
    have h2 : (diagonal a).det * ((diagonal a).det * B.det) =
        B.det * ((diagonal a).det * B.det) := by
      linear_combination h1
    exact mul_right_cancel₀ (mul_ne_zero hA0 hB0) h2
  have hg : (diagonal a ^ e * star B ^ e).det = 1 := by
    rw [det_mul, det_pow, det_pow, star_eq_conjTranspose, det_conjTranspose, ← mul_pow, hAB, hdB,
      one_pow]
  have hcd : c ^ Fintype.card N = 1 := by
    have h1 := congrArg det hc
    rw [det_pow, hg, one_pow, det_smul, det_one, mul_one] at h1
    exact h1.symm
  refine h (k * Fintype.card N) (Nat.mul_pos hk Fintype.card_pos) ?_
  rw [pow_mul, hc, smul_pow, one_pow, hcd, one_smul]

/-- **Generation in a sector with a top vector.** Let `A` be the diagonal matrix with entries
`a i` of absolute value one whose quotients `a j / a k`, `j ≠ k`, are pairwise different, and
let `B` be a unitary matrix with `A B A = B A B` that has an eigenvector without zero
coordinates for the eigenvalue `a t`. Let `L` be a real subspace of skew-Hermitian matrices,
closed under commutators and stable under conjugation by `A`, by `B` and by the adjoint of `B`.
If `L` contains a matrix that is not a scalar, it contains every traceless skew-Hermitian
matrix. -/
theorem mem_of_braid_of_eigenvector {a : N → ℂ} (ha : ∀ i, a i * star (a i) = 1)
    (hratio : ∀ i j k l, k ≠ l → a i * a l = a k * a j → i = k ∧ j = l)
    {B : Matrix N N ℂ} (hB : Bᴴ * B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B) {u : N → ℂ} {t : N}
    (hu : B *ᵥ u = a t • u) (hu0 : ∀ x, u x ≠ 0) {L : Submodule ℝ (Matrix N N ℂ)}
    (hL : LieClosed L) (hskew : ∀ X ∈ L, Xᴴ = -X)
    (hS : ∀ X ∈ L, diagonal a * X * (diagonal a)ᴴ ∈ L) (hBL : ∀ X ∈ L, B * X * Bᴴ ∈ L)
    (hBL' : ∀ X ∈ L, Bᴴ * X * B ∈ L) {X : Matrix N N ℂ} (hX : X ∈ L)
    (hXs : ∀ c : ℂ, X ≠ c • (1 : Matrix N N ℂ)) {W : Matrix N N ℂ} (hW : Wᴴ = -W)
    (htr : W.trace = 0) : W ∈ L := by
  have ha0 : ∀ i, a i ≠ 0 := fun i => left_ne_zero_of_mul_eq_one (ha i)
  have hinv : (fun i => (a i)⁻¹) = star a := by
    funext i
    exact inv_eq_of_mul_eq_one_right (ha i)
  have ht : ∀ x, a x = a t → x = t := by
    intro x hx
    by_contra hne
    exact hne (hratio x x x t hne (by rw [hx])).2
  refine mem_of_normalised hL hskew ha0 hratio (fun Y hY => ?_) hB hBL hBL'
    (indecomposable_of_braid ha0 hB hbraid ht hu hu0) hX hXs hW htr
  have h1 := hS Y hY
  rwa [diagonal_conjTranspose, ← hinv] at h1

/-- **Generation in a sector of four walks with a top vector and one coincidence.** Let `A` be
the diagonal matrix with entries `a i` of absolute value one, indexed by the four indices `u`,
`v`, `r`, `w`, whose quotients `a j / a k`, `j ≠ k`, are pairwise different except possibly for
the coincidence `a u / a v = a v / a r`, and let `B` be a unitary matrix with `A B A = B A B`
that has an eigenvector without zero coordinates for the eigenvalue `a t`. Let `L` be a real
subspace of skew-Hermitian matrices, closed under commutators and stable under conjugation by
`A`, by `B` and by the adjoint of `B`. If `L` contains a matrix that is not a scalar, it contains
every traceless skew-Hermitian matrix. -/
theorem mem_of_braid_of_eigenvector_of_coupled {a : N → ℂ} (ha : ∀ i, a i * star (a i) = 1)
    {u v r w : N} (huv : u ≠ v) (hvr : v ≠ r) (hur : u ≠ r) (hwu : w ≠ u) (hwv : w ≠ v)
    (hwr : w ≠ r) (huniv : ∀ x, x = u ∨ x = v ∨ x = r ∨ x = w)
    (hratio : ∀ p q j k, j ≠ k → a p * a k = a j * a q →
      (p = j ∧ q = k) ∨ (p = u ∧ q = v ∧ j = v ∧ k = r) ∨ (p = v ∧ q = r ∧ j = u ∧ k = v) ∨
        (p = v ∧ q = u ∧ j = r ∧ k = v) ∨ (p = r ∧ q = v ∧ j = v ∧ k = u))
    {B : Matrix N N ℂ} (hB : Bᴴ * B = 1)
    (hbraid : diagonal a * B * diagonal a = B * diagonal a * B) {x : N → ℂ} {t : N}
    (hx : B *ᵥ x = a t • x) (hx0 : ∀ i, x i ≠ 0) {L : Submodule ℝ (Matrix N N ℂ)}
    (hL : LieClosed L) (hskew : ∀ X ∈ L, Xᴴ = -X)
    (hS : ∀ X ∈ L, diagonal a * X * (diagonal a)ᴴ ∈ L) (hBL : ∀ X ∈ L, B * X * Bᴴ ∈ L)
    (hBL' : ∀ X ∈ L, Bᴴ * X * B ∈ L) {X : Matrix N N ℂ} (hX : X ∈ L)
    (hXs : ∀ c : ℂ, X ≠ c • (1 : Matrix N N ℂ)) {W : Matrix N N ℂ} (hW : Wᴴ = -W)
    (htr : W.trace = 0) : W ∈ L := by
  have ha0 : ∀ i, a i ≠ 0 := fun i => left_ne_zero_of_mul_eq_one (ha i)
  have hinv : (fun i => (a i)⁻¹) = star a := by
    funext i
    exact inv_eq_of_mul_eq_one_right (ha i)
  have ht : ∀ i, a i = a t → i = t := by
    intro i hi
    by_contra hne
    rcases hratio i i i t hne (by rw [hi]) with h | h | h | h | h
    · exact hne h.2
    · exact huv (h.1.symm.trans h.2.1)
    · exact hvr (h.1.symm.trans h.2.1)
    · exact huv (h.2.1.symm.trans h.1)
    · exact hvr (h.2.1.symm.trans h.1)
  refine mem_of_normalised_of_coupled hL hskew ha0 huv hvr hur hwu hwv hwr huniv hratio
    (fun Y hY => ?_) hB hBL hBL' (indecomposable_of_braid ha0 hB hbraid ht hx hx0) hX hXs hW htr
  have h1 := hS Y hY
  rwa [diagonal_conjTranspose, ← hinv] at h1

omit [DecidableEq N] in
/-- An injective labelling `p` of a finite type of cardinality `d` whose labels occur in a list
`v` of length `d` is this list, for a suitable enumeration of the type. -/
theorem exists_equiv_of_injective {d : ℕ} (hcard : Fintype.card N = d) {α : Type*}
    {v : Fin d → α} {p : N → α} (hp : Function.Injective p) (hpv : ∀ i, ∃ k, p i = v k) :
    ∃ e : Fin d ≃ N, ∀ k, p (e k) = v k := by
  choose f hf using hpv
  have hfi : Function.Injective f := fun i i' h => hp (by rw [hf i, hf i', h])
  have hfb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfi, by rw [hcard, Fintype.card_fin]⟩
  refine ⟨(Equiv.ofBijective f hfb).symm, fun k => ?_⟩
  rw [hf]
  exact congrArg v (Equiv.ofBijective_apply_symm_apply f hfb k)

end JonesRep
