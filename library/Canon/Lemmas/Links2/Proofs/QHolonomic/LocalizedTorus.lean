import Canon.Lemmas.Links2.Proofs.QHolonomic.Torus
import Canon.Bridge.Proofs.QHolonomic.Recurrence

/-!
# The localised quantum torus of the proofs and the official one

Both rings consist of the finite sums of terms `a(M) * L ^ k` with `a` a rational function over a
domain `R`.  In the one of the proofs `L M = q M L` for a unit `q` of `R`; in the official one
`L M = t² M L`.  They are the same ring exactly for `q = t²`.

## Main results

* `Published2.Links.QHolonomic.localizedEquiv`: the isomorphism of the two rings for `q = t²`, which
  keeps every term `a(M) * L ^ k`.
* `Published2.Links.QHolonomic.localizedEquiv_toLocalized`: it extends the isomorphism of the two
  quantum tori.
* `Published2.Links.QHolonomic.exists_localizedEquiv_iff`: such an isomorphism exists only for
  `q = t²`.
-/

noncomputable section

open SkewMonoidAlgebra

namespace Published2.Links.QHolonomic

variable {R : Type*} [CommRing R] [IsDomain R]

/-- The map of localised quantum tori keeps every term. -/
theorem fromCanonLocalized_single (t : Rˣ) (k : ℤ) (a : RatFunc R) :
    _root_.QHolonomic.fromCanonLocalized t (single (Canon.QShift.of (t ^ 2) k) a) =
      single (Multiplicative.ofAdd k) (_root_.QHolonomic.toScaled t a) := by
  change liftNC _ _ _ = _
  rw [liftNC_single]
  change single 1 (_root_.QHolonomic.toScaled t a) * single (Multiplicative.ofAdd k) 1 = _
  rw [single_mul_single, smul_one, mul_one, one_mul]

/-- The map of localised quantum tori keeps the coefficients. -/
theorem coeff_fromCanonLocalized (t : Rˣ) (x : Canon.LocalizedQuantumTorus R (t ^ 2)) :
    (_root_.QHolonomic.fromCanonLocalized t x).coeff = x.coeff := by
  induction x using SkewMonoidAlgebra.induction_on with
  | zero => rw [map_zero]; rfl
  | single g a => exact congrArg coeff (fromCanonLocalized_single t g.exp a)
  | add x y hx hy => rw [map_add, coeff_add, hx, hy, coeff_add]; rfl

/-- The isomorphism from the localised quantum torus of the proofs at `q = t²` to the official
one. -/
def localizedEquiv (t : Rˣ) :
    Canon.LocalizedQuantumTorus R (t ^ 2) ≃+* _root_.QHolonomic.LocalizedTorus R t :=
  RingEquiv.ofBijective (_root_.QHolonomic.fromCanonLocalized t)
    ⟨fun x y h => coeff_injective <| by
      rw [← coeff_fromCanonLocalized, ← coeff_fromCanonLocalized, h],
    fun y => ⟨⟨y.coeff⟩, coeff_injective (coeff_fromCanonLocalized t _)⟩⟩

/-- The isomorphism keeps the term `a(M) * L ^ k`, for every rational function `a` and every
integer `k`. -/
theorem localizedEquiv_single (t : Rˣ) (k : ℤ) (a : RatFunc R) :
    localizedEquiv t (single (Canon.QShift.of (t ^ 2) k) a) =
      single (Multiplicative.ofAdd k) (_root_.QHolonomic.toScaled t a) :=
  fromCanonLocalized_single t k a

/-- The two maps from the quantum torus of the proofs to the official one agree. -/
theorem fromCanonTorus_eq {R : Type*} [CommRing R] (t : Rˣ) (x : Canon.QuantumTorus R (t ^ 2)) :
    _root_.QHolonomic.fromCanonTorus t x = (QuantumTorus.weylEquiv t).symm x := by
  induction x using torus_induction with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | monomial r a b =>
    rw [weylEquiv_symm_smul_monomial, smul_monomial]
    refine (_root_.QHolonomic.fromCanonTorus_term t _ b).trans ?_
    rw [_root_.QHolonomic.laurentInM_C_mul_T, smul_mul_assoc, _root_.QHolonomic.e_mul_e_det]
    simp

/-- The isomorphism of the localised quantum tori extends the isomorphism of the quantum tori. -/
theorem localizedEquiv_toLocalized (t : Rˣ) (x : Canon.QuantumTorus R (t ^ 2)) :
    localizedEquiv t (Canon.QuantumTorus.toLocalized (t ^ 2) x) =
      _root_.QHolonomic.LocalizedTorus.ofTorus t ((QuantumTorus.weylEquiv t).symm x) := by
  rw [← fromCanonTorus_eq, _root_.QHolonomic.ofTorus_fromCanonTorus]
  rfl

/-- An isomorphism from the localised quantum torus of the proofs at `q` to the official one at `t`
that keeps the terms `a(M) * L ^ k` exists exactly for `q = t²`. -/
theorem exists_localizedEquiv_iff (q t : Rˣ) :
    (∃ f : Canon.LocalizedQuantumTorus R q ≃+* _root_.QHolonomic.LocalizedTorus R t,
      ∀ (k : ℤ) (a : RatFunc R), f (single (Canon.QShift.of q k) a) =
        single (Multiplicative.ofAdd k) (_root_.QHolonomic.toScaled t a)) ↔ q = t ^ 2 := by
  constructor
  · rintro ⟨f, hf⟩
    have h := map_mul f (single (Canon.QShift.of q 1) 1) (single (Canon.QShift.of q 0) RatFunc.X)
    rw [single_mul_single, one_mul, ← Canon.QShift.of_add, hf, hf, hf, single_mul_single,
      map_one (_root_.QHolonomic.toScaled t), one_mul, ← ofAdd_add] at h
    have h' : Canon.ratFuncScale (q ^ (1 : ℤ)) (RatFunc.X : RatFunc R) =
        Canon.ratFuncScale ((t ^ 2) ^ (1 : ℤ)) RatFunc.X :=
      (single_injective _ h).trans (_root_.QHolonomic.scaleAut_zpow_eq_ratFuncScale t 1 RatFunc.X)
    rw [← RatFunc.algebraMap_X, Canon.ratFuncScale_algebraMap, Canon.ratFuncScale_algebraMap] at h'
    have h2 := congrArg (fun p => p.coeff 1) (RatFunc.algebraMap_injective R h')
    exact Units.ext (by simpa [Canon.polynomialScale, ← map_pow] using h2)
  · rintro rfl
    exact ⟨localizedEquiv t, localizedEquiv_single t⟩

end Published2.Links.QHolonomic
