import Canon.Lemmas.Links3.Proofs.Algebra.SkewPolynomialRing
import Canon.Lemmas.QHolonomic.Orthant.SkewNoetherian

/-!
# Maps, modules and leading coefficients of skew polynomials

The skew polynomials of the proofs on `q`-holonomic functions and the official skew polynomials have
the same homomorphisms given by a homomorphism of the coefficients, the same modules given by a
semilinear map, and the same ideals of leading coefficients.

## Main results

* `equiv_map`: the homomorphism given by a homomorphism of the coefficients.
* `equiv_smul`: the module given by a semilinear map.
* `leadIdeal_eq`: the ideals of leading coefficients of a left ideal.
-/

open QHolonomic.Orthant (SkewPoly)

namespace Published3.Links.SkewPolynomialRing

open Published3.SkewPolynomialRing

variable {R : Type*} [CommRing R] {σ : R →+* R}

/-- A homomorphism from the ring of skew polynomials is given by its values on the constants and at
the variable. -/
theorem hom_ext {T : Type*} [Semiring T] {φ ψ : SkewPoly R σ →+* T}
    (hC : ∀ a, φ (SkewPoly.C σ a) = ψ (SkewPoly.C σ a)) (hX : φ (SkewPoly.X σ) = ψ (SkewPoly.X σ)) :
    φ = ψ := by
  ext p
  rw [SkewPoly.eq_sum_C_mul_X_pow p]
  simp only [map_sum, map_mul, map_pow, hC, hX]

/-- **The homomorphism of skew polynomials** given by a homomorphism of the coefficients. -/
theorem equiv_map {S : Type*} [CommRing S] {τ : S →+* S} (f : R →+* S)
    (h : ∀ a, f (σ a) = τ (f a)) (p : SkewPoly R σ) :
    equiv τ (SkewPoly.map f h p) = map f h (equiv σ p) := by
  refine DFunLike.congr_fun (hom_ext (φ := (equiv τ).toRingHom.comp (SkewPoly.map f h))
    (ψ := (map f h).comp (equiv σ).toRingHom) (fun a => ?_) ?_) p
  · change equiv τ (SkewPoly.map f h (SkewPoly.C σ a)) = map f h (equiv σ (SkewPoly.C σ a))
    rw [equiv_C, map, lift_C, show SkewPoly.map f h (SkewPoly.C σ a) = SkewPoly.C τ (f a) from
      SkewPoly.ext (Polynomial.map_C f), equiv_C]
    rfl
  · change equiv τ (SkewPoly.map f h (SkewPoly.X σ)) = map f h (equiv σ (SkewPoly.X σ))
    rw [equiv_X, map, lift_X, show SkewPoly.map f h (SkewPoly.X σ) = SkewPoly.X τ from
      SkewPoly.ext (Polynomial.map_X f), equiv_X]

/-- **The module given by a semilinear map**: a skew polynomial acts in the same way. -/
theorem equiv_smul {M : Type*} [AddCommGroup M] [Module R M] (ε : M →ₛₗ[σ] M) (p : SkewPoly R σ)
    (u : M) :
    letI := SkewPoly.moduleOfSemilinear ε.toAddMonoidHom ε.map_smulₛₗ
    letI := moduleOfSemilinear ε
    equiv σ p • u = p • u := by
  let := SkewPoly.moduleOfSemilinear ε.toAddMonoidHom ε.map_smulₛₗ
  let := moduleOfSemilinear ε
  let e : AddMonoid.End M := ε.toAddMonoidHom
  have he (a : R) : e * Module.toAddMonoidEnd R M a = Module.toAddMonoidEnd R M (σ a) * e :=
    AddMonoidHom.ext fun m => ε.map_smulₛₗ a m
  have h : (Module.toAddMonoidEnd (SkewPolynomialRing σ) M).comp (equiv σ).toRingHom =
      Module.toAddMonoidEnd (SkewPoly R σ) M := by
    refine hom_ext (fun a => ?_) ?_ <;> ext u
    · change equiv σ (SkewPoly.C σ a) • u = SkewPoly.C σ a • u
      rw [equiv_C, SkewPoly.C_smul_of_act fun _ _ => rfl]
      exact DFunLike.congr_fun (lift_C _ _ he a) u
    · change equiv σ (SkewPoly.X σ) • u = SkewPoly.X σ • u
      rw [equiv_X, ← pow_one (SkewPoly.X σ), SkewPoly.X_pow_smul_of_act fun _ _ => rfl]
      exact DFunLike.congr_fun (lift_X _ _ he) u
  exact DFunLike.congr_fun (DFunLike.congr_fun h p) u

/-- **The ideals of leading coefficients** of a left ideal. -/
theorem leadIdeal_eq (I : Ideal (SkewPoly R σ)) (k : ℕ) :
    SkewPoly.leadIdeal I k = leadingIdeal (I.map (equiv σ)) k := by
  ext c
  constructor
  · rintro ⟨p, hp, hd, hc⟩
    refine ⟨equiv σ p, Ideal.mem_map_of_mem _ hp, by rw [coeff_equiv, hc], fun n hn => ?_⟩
    rw [coeff_equiv, Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hn)]
  · rintro ⟨q, hq, hc, hd⟩
    obtain ⟨p, hp, rfl⟩ := (Ideal.mem_map_of_equiv (equiv σ) q).1 hq
    refine ⟨p, hp, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_, ?_⟩
    · rw [← coeff_equiv, hd n hn]
    · rw [← coeff_equiv, hc]

end Published3.Links.SkewPolynomialRing
