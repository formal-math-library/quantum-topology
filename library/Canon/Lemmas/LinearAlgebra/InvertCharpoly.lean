/-
Characteristic polynomials which are invariant, up to units, under the inversion of the variable.
-/
import Canon.Lemmas.LinearAlgebra.CharpolyDual
import Canon.Lemmas.LinearAlgebra.CharpolyExact
import Canon.Lemmas.LaurentPolynomial.Units
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Self-reciprocal characteristic polynomials

The complex eigenvalues of an endomorphism `S` of a finite dimensional rational vector space with
`(S ^ d - 1) ^ m = 0` are roots of unity, so its characteristic polynomial is, up to a unit of
`ℚ[T;T⁻¹]`, unchanged by `T ↦ T⁻¹`.  Consequently, if two finite dimensional spaces `U` and `V`
are in duality by a pairing invariant under endomorphisms `R` and `T`, and some equivariant map
`U → V` has kernel and cokernel killed by a power of `X ^ d - 1`, the characteristic polynomial
of `T` has this symmetry too.  This is how the boundary tori drop out of the symmetry of
Alexander polynomials.

## Main results

* `Polynomial.associated_invert_toLaurent_of_forall_norm_eq_one`: roots on the unit circle.
* `LinearMap.associated_invert_toLaurent_charpoly_of_pow_eq_zero`: nilpotent `S ^ d - 1`.
* `LinearMap.associated_invert_toLaurent_charpoly_of_pairing`: duality up to such maps.
-/

open Polynomial LaurentPolynomial
open scoped ComplexConjugate

namespace Polynomial

/-- A rational polynomial whose complex roots lie on the unit circle is, up to a unit of the
Laurent polynomials, unchanged by the inversion of the variable. -/
theorem associated_invert_toLaurent_of_forall_norm_eq_one {p : ℚ[X]} (hp : p ≠ 0)
    (h : ∀ z : ℂ, aeval z p = 0 → ‖z‖ = 1) :
    Associated (invert (toLaurent p)) (toLaurent p) := by
  revert hp h
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd rfl h
  | h₂ u hu =>
    intro _ _
    exact associated_of_dvd_dvd ((hu.map toLaurent).map invert.toRingEquiv.toRingHom).dvd
      (hu.map toLaurent).dvd
  | h₃ a q ha hq ih =>
    intro _ h
    rw [map_mul, map_mul]
    refine Associated.mul_mul ?_ (ih ha fun z hz => h z (by rw [map_mul, hz, mul_zero]))
    have hdeg : 0 < q.degree := degree_pos_of_irreducible hq.irreducible
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ q hdeg.ne'
    have hz1 : ‖z‖ = 1 := h z (by rw [map_mul, hz, zero_mul])
    have hinv : z⁻¹ = conj z := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz1]
      norm_num
    -- the conjugate of the root is its inverse, so the reversed polynomial vanishes at it
    have hzc : aeval z⁻¹ q = 0 := by
      rw [hinv]
      change aeval (((Complex.conjAe : ℂ →ₐ[ℝ] ℂ).restrictScalars ℚ) z) q = 0
      rw [aeval_algHom_apply, hz, map_zero]
    have hrev : aeval z q.reverse = 0 := by
      have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz1; exact zero_ne_one hz1
      have : Invertible z := invertibleOfNonzero hz0
      have : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz0)
      have := (Polynomial.eval₂_reverse_eq_zero_iff (algebraMap ℚ ℂ) z⁻¹ q).2 hzc
      rwa [invOf_eq_inv, inv_inv] at this
    have hdvd : q ∣ q.reverse := by
      -- `q` is, up to a unit, the minimal polynomial of `z`
      have hmin : Associated (minpoly ℚ z) q :=
        (minpoly.irreducible (IsAlgebraic.isIntegral ⟨q, hq.ne_zero, hz⟩)).associated_of_dvd
          hq.irreducible (minpoly.dvd_iff.2 hz)
      exact hmin.dvd_iff_dvd_left.1 (minpoly.dvd_iff.2 hrev)
    have hrev0 : q.reverse ≠ 0 := by rw [Ne, reverse_eq_zero]; exact hq.ne_zero
    have hass : Associated q q.reverse :=
      associated_of_dvd_of_natDegree_le hdvd hrev0 (reverse_natDegree_le q)
    have h2 := hass.map (toLaurent : ℚ[X] →+* ℚ[T;T⁻¹])
    rw [toLaurent_reverse] at h2
    exact ((associated_mul_unit_right _ _ (isUnit_T (q.natDegree : ℤ))).trans h2.symm)

end Polynomial

namespace LinearMap

variable {V U : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup U] [Module ℚ U]

/-- An endomorphism `S` with `(S ^ d - 1) ^ m = 0` has a self-reciprocal characteristic
polynomial. -/
theorem associated_invert_toLaurent_charpoly_of_pow_eq_zero [FiniteDimensional ℚ V]
    (S : Module.End ℚ V) {d m : ℕ} (hd : 0 < d) (h : (S ^ d - 1) ^ m = 0) :
    Associated (invert (toLaurent S.charpoly)) (toLaurent S.charpoly) := by
  classical
  refine associated_invert_toLaurent_of_forall_norm_eq_one (charpoly_monic S).ne_zero fun z hz => ?_
  let b := Module.finBasis ℚ V
  let M := (LinearMap.toMatrix b b S).map (algebraMap ℚ ℂ)
  have hroot : M.charpoly.IsRoot z := by
    rw [Matrix.charpoly_map, LinearMap.charpoly_toMatrix, IsRoot.def, eval_map, ← aeval_def, hz]
  have hspec : z ∈ spectrum ℂ M := Matrix.mem_spectrum_iff_isRoot_charpoly.2 hroot
  have hM : aeval M ((Polynomial.X ^ d - 1 : ℂ[X]) ^ m) = 0 := by
    have h' := congrArg (fun f => (algebraMap ℚ ℂ).mapMatrix (LinearMap.toMatrixAlgEquiv b f)) h
    simp only [map_pow, map_sub, map_one, map_zero, aeval_X] at h' ⊢
    exact h' 
  have hmem := spectrum.subset_polynomial_aeval (𝕜 := ℂ) M ((Polynomial.X ^ d - 1 : ℂ[X]) ^ m)
    ⟨z, hspec, rfl⟩
  rw [hM] at hmem
  rcases isEmpty_or_nonempty (Fin (Module.finrank ℚ V)) with he | hne
  · exact absurd hspec (by simp)
  have hzd : z ^ d = 1 := by
    rw [spectrum.zero_eq, Set.mem_singleton_iff] at hmem
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hmem
    simpa [sub_eq_zero, hm.ne'] using hmem
  exact Complex.norm_eq_one_of_pow_eq_one hzd hd.ne'

/-- **Symmetry from a duality up to roots of unity.**  Let `β` be a perfect pairing of `V` and `U`
invariant under `T` and `R`, and `ι : U → V` an equivariant map whose kernel and cokernel are
killed by powers of `X ^ d - 1`.  Then the characteristic polynomial of `T` is, up to a unit,
unchanged by the inversion of the variable. -/
theorem associated_invert_toLaurent_charpoly_of_pairing [FiniteDimensional ℚ V]
    [FiniteDimensional ℚ U] (T : Module.End ℚ V) (R : Module.End ℚ U) (ι : U →ₗ[ℚ] V)
    (hι : ∀ x, ι (R x) = T (ι x)) {d m : ℕ} (hd : 0 < d)
    (hker : ∀ x, ι x = 0 → ((R ^ d - 1) ^ m) x = 0)
    (hcoker : ∀ y, ((T ^ d - 1) ^ m) y ∈ range ι)
    (β : V →ₗ[ℚ] U →ₗ[ℚ] ℚ) (hβ : Function.Injective β) (hβ' : Function.Injective β.flip)
    (hinv : ∀ y x, β (T y) (R x) = β y x) :
    Associated (invert (toLaurent T.charpoly)) (toLaurent T.charpoly) := by
  have hK : ∀ x ∈ ker ι, R x ∈ ker ι := fun x hx => by
    rw [mem_ker, hι, mem_ker.1 hx, map_zero]
  have hI : ∀ y ∈ range ι, T y ∈ range ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨R x, hι x⟩
  let k := R.restrict hK
  let i := T.restrict hI
  let c : Module.End ℚ (V ⧸ range ι) := (range ι).mapQ (range ι) T hI
  have hR : R.charpoly = k.charpoly * i.charpoly :=
    charpoly_eq_mul_of_exact k R i (ker ι).subtype ι.rangeRestrict
      (Submodule.injective_subtype _) ι.surjective_rangeRestrict
      (by rw [exact_iff, ker_rangeRestrict, Submodule.range_subtype])
      (fun _ => rfl) fun x => Subtype.ext (hι x)
  have hT : T.charpoly = i.charpoly * c.charpoly :=
    charpoly_eq_mul_of_exact i T c (range ι).subtype (range ι).mkQ
      (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
      (exact_subtype_mkQ _) (fun _ => rfl) fun _ => rfl
  have hk : Associated (invert (toLaurent k.charpoly)) (toLaurent k.charpoly) := by
    refine associated_invert_toLaurent_charpoly_of_pow_eq_zero (m := m) k hd (ext fun x => ?_)
    have e : ∀ (n : ℕ) (z : ker ι), (((k ^ d - 1) ^ n) z : U) = ((R ^ d - 1) ^ n) z := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
        refine congrArg _ ?_
        rw [sub_apply, sub_apply, Submodule.coe_sub, Module.End.one_apply, Module.End.one_apply,
          Module.End.pow_restrict]
        rfl
    exact Subtype.ext ((e m x).trans (hker x x.2))
  have hc : Associated (invert (toLaurent c.charpoly)) (toLaurent c.charpoly) := by
    refine associated_invert_toLaurent_charpoly_of_pow_eq_zero (m := m) c hd (ext fun x => ?_)
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    have e : ∀ (n : ℕ) (z : V), ((c ^ d - 1) ^ n) ((range ι).mkQ z) =
        (range ι).mkQ (((T ^ d - 1) ^ n) z) := by
      intro n
      induction n with
      | zero => intro z; rfl
      | succ n ih =>
        intro z
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
        refine congrArg _ ?_
        rw [sub_apply, sub_apply, map_sub, Module.End.one_apply, Module.End.one_apply,
          Module.End.pow_apply, Module.End.pow_apply,
          Function.Semiconj.iterate_right (f := (range ι).mkQ) (ga := T) (gb := c) (fun _ => rfl)]
    rw [e, zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hcoker y
  -- `R` has the polynomial of `T` with the variable inverted
  have hdual : Associated (toLaurent R.charpoly) (invert (toLaurent T.charpoly)) :=
    associated_toLaurent_charpoly_of_forall_apply_eq β hβ hβ' T R hinv
  rw [hR, hT, map_mul, map_mul, map_mul] at hdual
  rw [hT, map_mul, map_mul]
  have hI0 : toLaurent i.charpoly ≠ 0 := by
    rw [Ne, toLaurent_eq_zero]; exact (charpoly_monic i).ne_zero
  have hC0 : toLaurent c.charpoly ≠ 0 := by
    rw [Ne, toLaurent_eq_zero]; exact (charpoly_monic c).ne_zero
  -- `k i ~ i' c` and, inverting, `k i' ~ i c`; so `(i c) ^ 2` and `(i' c) ^ 2` are associated
  have h1 : Associated (toLaurent k.charpoly * toLaurent i.charpoly)
      (invert (toLaurent i.charpoly) * toLaurent c.charpoly) :=
    hdual.trans (Associated.mul_left _ hc)
  have h2 : Associated (toLaurent k.charpoly * invert (toLaurent i.charpoly))
      (toLaurent i.charpoly * toLaurent c.charpoly) := by
    have := h1.map invert.toRingEquiv.toRingHom
    simp only [map_mul] at this
    exact (Associated.mul_right hk.symm _).trans (this.trans
      (by
        change Associated (invert (invert (toLaurent i.charpoly)) * invert (toLaurent c.charpoly)) _
        rw [involutive_invert (toLaurent i.charpoly)]
        exact Associated.mul_left _ hc))
  refine (Associated.mul_left _ hc).trans ?_
  have hk0 : toLaurent k.charpoly ≠ 0 := by
    rw [Ne, toLaurent_eq_zero]; exact (charpoly_monic k).ne_zero
  have hsq : Associated ((invert (toLaurent i.charpoly)) ^ 2) ((toLaurent i.charpoly) ^ 2) := by
    have h3 := h2.mul_mul h1.symm
    refine Associated.of_mul_left ?_ (Associated.refl (toLaurent k.charpoly * toLaurent c.charpoly))
      (mul_ne_zero hk0 hC0)
    rw [sq, sq]
    have e1 : ∀ a b e f : ℚ[T;T⁻¹], a * e * (b * b) = a * b * (b * e) ∧
        a * e * (f * f) = f * e * (a * f) := fun a b e f => ⟨by ring, by ring⟩
    rw [(e1 _ _ _ (toLaurent i.charpoly)).1, (e1 _ (invert (toLaurent i.charpoly)) _ _).2]
    exact h3
  refine Associated.mul_right ?_ _
  have := LaurentPolynomial.uniqueFactorizationMonoid ℚ
  exact associated_of_dvd_dvd ((IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 hsq.dvd)
    ((IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 hsq.symm.dvd)

end LinearMap
