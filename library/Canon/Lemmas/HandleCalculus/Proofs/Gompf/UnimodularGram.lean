import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Nakayama

/-!
# Gram determinants in modules with a perfect form

Let a finitely generated module over a principal ideal domain have a sesquilinear form for which
every functional is the product with an element. The Gram determinant of a nondegenerate family that
spans the module up to torsion is a norm up to a unit. An odd integer that is such a determinant
over `ℤ[1/2]`, for a bilinear form, is a square up to sign.

## Main results

* `LinearMap.exists_associated_det_gram`: the determinant is a norm up to a unit.
* `LinearMap.exists_smul_mem_span_comp`: generators modulo `2` over `ℤ`, say, are generators up to
  torsion over `ℤ[1/2]`.
* `LinearMap.isSquare_abs_det_of_away_two`: an odd Gram determinant over `ℤ[1/2]` is a square up to
  sign.
-/

open Module Submodule

/-- The Gram determinant of a family of elements is the determinant of the form times the norm of
the determinant of the family. -/
theorem LinearMap.det_gram {ι R K : Type*} [CommRing R] [AddCommGroup K] [Module R K] [Fintype ι]
    [DecidableEq ι] {τ : R →+* R} (h : K →ₗ[R] K →ₛₗ[τ] R) (b : Basis ι R K) (x : ι → K) :
    (Matrix.of fun i j ↦ h (x i) (x j)).det =
      b.det x * τ (b.det x) * (Matrix.of fun i j ↦ h (b i) (b j)).det := by
  set G : Matrix ι ι R := Matrix.of fun i j ↦ h (b i) (b j)
  set X : Matrix ι ι R := Matrix.of fun i j ↦ b.repr (x i) j with hX
  have h1 : (Matrix.of fun i j ↦ h (x i) (x j)) = X * G * (X.map τ).transpose := by
    ext i j
    rw [Matrix.of_apply, ← LinearMap.sum_repr_mul_repr_mulₛₗ b b,
      Finsupp.sum_fintype _ _ (by simp), Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (by simp), Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [X, G, Matrix.of_apply, Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul,
      RingHom.id_apply]
    ring
  have h2 : X.det = b.det x := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    rfl
  have h3 : (X.map τ).det = τ X.det := (RingHom.map_det τ X).symm
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h3, h2]
  ring

/-- Let `h` be a sesquilinear form on a finitely generated module over a principal ideal domain for
which every functional is the product with an element. On the quotient by the torsion it is a form
of invertible determinant, and the quotient has a basis indexed like a nondegenerate family that
spans the module up to torsion. -/
theorem LinearMap.exists_basis_quotient_torsion {ι R K : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup K] [Module R K] [Module.Finite R K] [Fintype ι]
    [DecidableEq ι] {τ : R →+* R} (hτ : Function.Injective τ) (h : K →ₗ[R] K →ₛₗ[τ] R)
    (hh : ∀ φ : K →ₗ[R] R, ∃ z, ∀ x, h x z = φ x) (x : ι → K)
    (hx : (Matrix.of fun i j ↦ h (x i) (x j)).det ≠ 0)
    (hspan : ∀ z, ∃ r : R, r ≠ 0 ∧ r • z ∈ span R (Set.range x)) :
    ∃ (h' : K ⧸ torsion R K →ₗ[R] K ⧸ torsion R K →ₛₗ[τ] R)
      (b : Basis ι R (K ⧸ torsion R K)),
      (∀ x z, h' ((torsion R K).mkQ x) ((torsion R K).mkQ z) = h x z) ∧
        IsUnit (Matrix.of fun i j ↦ h' (b i) (b j)).det := by
  have h1 : torsion R K ≤ h.ker := by
    intro z hz
    obtain ⟨⟨a, ha⟩, haz⟩ := (mem_torsion_iff z).1 hz
    ext w
    have h2 : a * h z w = 0 := by
      rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul]
      exact (congrArg (h · w) haz).trans (by simp)
    exact (mul_eq_zero.1 h2).resolve_left (nonZeroDivisors.ne_zero ha)
  have h2 : torsion R K ≤ h.flip.ker := by
    intro z hz
    obtain ⟨⟨a, ha⟩, haz⟩ := (mem_torsion_iff z).1 hz
    ext w
    have h2 : τ a * h w z = 0 := by
      have h3 := (h w).map_smulₛₗ a z
      rw [show a • z = 0 from haz, map_zero] at h3
      exact h3.symm
    exact (mul_eq_zero.1 h2).resolve_left ((map_ne_zero_iff τ hτ).2
      (nonZeroDivisors.ne_zero ha))
  let h' := h.liftQ₂ _ _ h1 h2
  have hh' : ∀ x z, h' ((torsion R K).mkQ x) ((torsion R K).mkQ z) = h x z := fun x z ↦ rfl
  have hcard : finrank R (K ⧸ torsion R K) = Fintype.card ι := by
    refine le_antisymm ?_ ?_
    · have h3 := (span R (Set.range ((torsion R K).mkQ ∘ x))).finrank_quotient_add_finrank
      have h4 : finrank R ((K ⧸ torsion R K) ⧸ span R (Set.range ((torsion R K).mkQ ∘ x))) = 0 := by
        refine Module.finrank_eq_zero_iff_isTorsion.2 fun {z} ↦ ?_
        obtain ⟨z, rfl⟩ := mkQ_surjective _ z
        obtain ⟨z, rfl⟩ := mkQ_surjective _ z
        obtain ⟨r, hr, hrz⟩ := hspan z
        refine ⟨⟨r, mem_nonZeroDivisors_of_ne_zero hr⟩, ?_⟩
        change r • (span R (Set.range ((torsion R K).mkQ ∘ x))).mkQ ((torsion R K).mkQ z) = 0
        rw [← map_smul, ← LinearMap.mem_ker, ker_mkQ, Set.range_comp, span_image, ← map_smul]
        exact mem_map_of_mem hrz
      rw [← h3, h4, zero_add]
      exact finrank_range_le_card _
    · refine LinearIndependent.fintype_card_le_finrank (b := (torsion R K).mkQ ∘ x) ?_
      refine Fintype.linearIndependent_iff.2 fun g hg ↦ congrFun
        (Matrix.eq_zero_of_vecMul_eq_zero hx (funext fun j ↦ ?_))
      have h3 := LinearMap.congr_fun (congrArg h' hg) ((torsion R K).mkQ (x j))
      rw [map_sum, LinearMap.sum_apply, map_zero, LinearMap.zero_apply] at h3
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h3
      rw [map_smul, LinearMap.smul_apply, Function.comp_apply, hh', smul_eq_mul]
      rfl
  let b : Basis ι R (K ⧸ torsion R K) :=
    (Module.finBasisOfFinrankEq R _ hcard).reindex (Fintype.equivFin ι).symm
  refine ⟨h', b, hh', ?_⟩
  choose z hz using fun i ↦ hh ((b.coord i).comp (torsion R K).mkQ)
  have hbz : ∀ i j, h' (b i) ((torsion R K).mkQ (z j)) = (1 : Matrix ι ι R) i j := fun i j ↦ by
    obtain ⟨w, hw⟩ := (torsion R K).mkQ_surjective (b i)
    rw [← hw, hh', hz, LinearMap.comp_apply, hw, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, Matrix.one_apply]
  have h3 : ∀ i j, h' (b i) ((torsion R K).mkQ (z j)) =
      ∑ k, h' (b i) (b k) * τ (b.repr ((torsion R K).mkQ (z j)) k) := fun i j ↦ by
    conv_lhs => rw [← b.sum_repr ((torsion R K).mkQ (z j)), map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smulₛₗ, smul_eq_mul, mul_comm]
  exact Matrix.isUnit_det_of_right_inverse
    (B := Matrix.of fun i j ↦ τ (b.repr ((torsion R K).mkQ (z j)) i))
    (Matrix.ext fun i j ↦ (h3 i j).symm.trans (hbz i j))

/-- **Theorem.** Let `h` be a sesquilinear form on a finitely generated module over a principal
ideal domain for which every functional is the product with an element. The Gram determinant of a
nondegenerate family that spans the module up to torsion is a norm up to a unit. -/
theorem LinearMap.exists_associated_det_gram {ι R K : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [AddCommGroup K] [Module R K] [Module.Finite R K] [Fintype ι]
    [DecidableEq ι] {τ : R →+* R} (hτ : Function.Injective τ) (h : K →ₗ[R] K →ₛₗ[τ] R)
    (hh : ∀ φ : K →ₗ[R] R, ∃ z, ∀ x, h x z = φ x) (x : ι → K)
    (hx : (Matrix.of fun i j ↦ h (x i) (x j)).det ≠ 0)
    (hspan : ∀ z, ∃ r : R, r ≠ 0 ∧ r • z ∈ span R (Set.range x)) :
    ∃ d : R, Associated (Matrix.of fun i j ↦ h (x i) (x j)).det (d * τ d) := by
  obtain ⟨h', b, hh', hb⟩ := LinearMap.exists_basis_quotient_torsion hτ h hh x hx hspan
  have h1 := LinearMap.det_gram h' b ((torsion R K).mkQ ∘ x)
  simp only [Function.comp_apply, hh'] at h1
  exact ⟨_, h1 ▸ associated_mul_unit_left _ _ hb⟩

/-- If the elements of a submodule generate a finitely generated module over a domain up to
multiples of an element that is no unit, then they generate it up to torsion. -/
theorem Submodule.exists_smul_mem_of_sub_smul_mem {S K : Type*} [CommRing S] [Nontrivial S]
    [AddCommGroup K] [Module S K] [Module.Finite S K] {a : S} (ha : ¬ IsUnit a)
    (N : Submodule S K) (h : ∀ z, ∃ w, z - a • w ∈ N) : ∃ r : S, r ≠ 0 ∧ ∀ z, r • z ∈ N := by
  have h1 : (⊤ : Submodule S (K ⧸ N)) ≤ Ideal.span {a} • ⊤ := by
    rintro z -
    obtain ⟨z, rfl⟩ := N.mkQ_surjective z
    obtain ⟨w, hw⟩ := h z
    have h2 : N.mkQ z = a • N.mkQ w := by
      rw [← map_smul, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, ker_mkQ]
      exact hw
    exact h2 ▸ smul_mem_smul (Ideal.mem_span_singleton_self a) trivial
  obtain ⟨r, hr, hr'⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {a}) ⊤
    Module.Finite.fg_top h1
  refine ⟨r, fun h0 ↦ ha ?_, fun z ↦ ?_⟩
  · rw [h0, zero_sub, neg_mem_iff, ← Ideal.eq_top_iff_one, Ideal.span_singleton_eq_top] at hr
    exact hr
  · rw [← ker_mkQ N, LinearMap.mem_ker, map_smul]
    exact hr' _ trivial

/-- Let `j` be a map of modules over domains `S` and `R`, semilinear over an embedding of `S` in
`R`, whose image generates up to torsion. If elements `x i` generate the first module, which is
finitely generated, up to multiples of an element that is no unit, then the `j (x i)` generate the
second module up to torsion. -/
theorem LinearMap.exists_smul_mem_span_comp {ι S R K L : Type*} [CommRing S] [Nontrivial S]
    [CommRing R] [IsDomain R] [AddCommGroup K] [Module S K] [Module.Finite S K] [AddCommGroup L]
    [Module R L] {φ : S →+* R} (hφ : Function.Injective φ) (j : K →ₛₗ[φ] L)
    (hj : ∀ z, ∃ r : R, r ≠ 0 ∧ r • z ∈ span R (Set.range j)) {a : S} (ha : ¬ IsUnit a)
    (x : ι → K) (hx : ∀ z, ∃ w, z - a • w ∈ span S (Set.range x)) (z : L) :
    ∃ r : R, r ≠ 0 ∧ r • z ∈ span R (Set.range (j ∘ x)) := by
  obtain ⟨s, hs, hsx⟩ := Submodule.exists_smul_mem_of_sub_smul_mem ha _ hx
  obtain ⟨r, hr, hrz⟩ := hj z
  refine ⟨φ s * r, mul_ne_zero ((map_ne_zero_iff φ hφ).2 hs) hr, ?_⟩
  have h1 : span S (Set.range x) ≤ (span R (Set.range (j ∘ x))).comap j :=
    span_le.2 (Set.range_subset_iff.2 fun i ↦ subset_span ⟨i, rfl⟩)
  rw [mul_smul]
  generalize r • z = w at hrz ⊢
  induction hrz using span_induction with
  | mem w hw =>
    obtain ⟨w, rfl⟩ := hw
    exact j.map_smulₛₗ s w ▸ h1 (hsx w)
  | zero => simp
  | add w w' _ _ hw hw' => exact smul_add (φ s) w w' ▸ add_mem hw hw'
  | smul b w _ hw => exact smul_comm (φ s) b w ▸ smul_mem _ b hw

/-- An integer whose exponents at all primes are even is a square up to sign. -/
theorem Int.isSquare_abs_of_even_factorization {d : ℤ} (hd : d ≠ 0)
    (h : ∀ p : ℕ, p.Prime → Even (d.natAbs.factorization p)) : IsSquare |d| := by
  rw [Int.abs_eq_natAbs, ← Nat.prod_factorization_pow_eq_self (Int.natAbs_ne_zero.2 hd)]
  refine IsSquare.map (Nat.castRingHom ℤ) (Finset.isSquare_prod _ fun p hp ↦ ?_)
  exact (h p (Nat.prime_of_mem_primeFactors hp)).isSquare_pow p

/-- The integers are contained in `ℤ[1/2]`. -/
theorem Int.cast_injective_of_away_two (R : Type*) [CommRing R] [Algebra ℤ R]
    [IsLocalization.Away (2 : ℤ) R] : Function.Injective (Int.cast : ℤ → R) := fun a b hab ↦
  IsLocalization.injective (M := Submonoid.powers (2 : ℤ)) R
    (powers_le_nonZeroDivisors_of_noZeroDivisors two_ne_zero) (by simpa using hab)

/-- An odd integer that is a square over `ℤ[1/2]`, up to a unit, is a square up to sign. -/
theorem Int.isSquare_abs_of_away_two {R : Type*} [CommRing R] [Algebra ℤ R]
    [IsLocalization.Away (2 : ℤ) R] {d : ℤ} (hd : Odd d) {e : R} (h : Associated (d : R) (e ^ 2)) :
    IsSquare |d| := by
  obtain ⟨u, hu⟩ := h.symm
  have hinj := Int.cast_injective_of_away_two R
  have hsurj : ∀ x : R, ∃ (m : ℤ) (i : ℕ), x * 2 ^ i = m := fun x ↦ by
    obtain ⟨i, m, hm⟩ := IsLocalization.Away.surj (2 : ℤ) x
    exact ⟨m, i, by simpa using hm⟩
  obtain ⟨m, i, hm⟩ := hsurj e
  obtain ⟨r, j, hr⟩ := hsurj u
  obtain ⟨r', j', hr'⟩ := hsurj (u⁻¹ : Rˣ)
  have h1 : d * 2 ^ (i + i + j) = m ^ 2 * r := hinj (by
    push_cast
    rw [← hu, ← hm, ← hr]
    ring)
  have h2 : r * r' = 2 ^ (j + j') := hinj (by
    push_cast
    rw [← hr, ← hr', mul_mul_mul_comm, Units.mul_inv, one_mul, pow_add])
  obtain ⟨l, -, hl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
    (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 (Dvd.intro r' h2))
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact absurd hd (by decide)
  refine Int.isSquare_abs_of_even_factorization hd0 fun p hp ↦ ?_
  obtain rfl | hp2 := eq_or_ne p 2
  · rw [Nat.factorization_eq_zero_of_not_dvd]
    · exact Even.zero
    · exact (Int.natAbs_odd.2 hd).not_two_dvd_nat
  · have h3 : d.natAbs * 2 ^ (i + i + j) = m.natAbs ^ 2 * 2 ^ l := by
      rw [← hl, ← Int.natAbs_pow, ← Int.natAbs_mul, ← h1, Int.natAbs_mul, Int.natAbs_pow]
      rfl
    have hd1 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hd0
    have hm1 : m.natAbs ^ 2 ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at h3
      exact mul_ne_zero hd1 (pow_ne_zero _ two_ne_zero) h3
    have h4 : ∀ n, (2 ^ n).factorization p = 0 := fun n ↦ by
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2]
    have h5 := congrArg (fun n ↦ n.factorization p) h3
    rw [Nat.factorization_mul hd1 (pow_ne_zero _ two_ne_zero),
      Nat.factorization_mul hm1 (pow_ne_zero l two_ne_zero), Finsupp.add_apply, Finsupp.add_apply,
      h4, h4, add_zero, add_zero, Nat.factorization_pow] at h5
    exact h5 ▸ even_two_mul _

/-- **Theorem.** Let `K` be a finitely generated module over `ℤ[1/2]` with a bilinear form for which
every functional is the product with an element. If an integer matrix with odd determinant is the
Gram matrix of a family that spans `K` up to torsion, then the determinant is a square up to
sign. -/
theorem LinearMap.isSquare_abs_det_of_away_two {ι R K : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [Algebra ℤ R] [IsLocalization.Away (2 : ℤ) R] [AddCommGroup K]
    [Module R K] [Module.Finite R K] [Fintype ι] [DecidableEq ι] (h : LinearMap.BilinForm R K)
    (hh : ∀ φ : K →ₗ[R] R, ∃ z, ∀ x, h x z = φ x) (x : ι → K) {A : Matrix ι ι ℤ} (hA : Odd A.det)
    (hx : ∀ i j, h (x i) (x j) = A i j)
    (hspan : ∀ z, ∃ r : R, r ≠ 0 ∧ r • z ∈ span R (Set.range x)) : IsSquare |A.det| := by
  have h1 : (Matrix.of fun i j ↦ h (x i) (x j)).det = (A.det : R) :=
    (congrArg Matrix.det (Matrix.ext hx)).trans ((Int.castRingHom R).map_det A).symm
  obtain ⟨d, hd⟩ := LinearMap.exists_associated_det_gram Function.injective_id h hh x (by
    rw [h1]
    refine fun h0 ↦ absurd hA ?_
    rw [Int.cast_injective_of_away_two R (h0.trans Int.cast_zero.symm)]
    decide) hspan
  exact Int.isSquare_abs_of_away_two hA (h1 ▸ (sq d).symm ▸ hd)
