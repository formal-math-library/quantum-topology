import Canon.Lemmas.Links2.Proofs.QHolonomic.Torus
import Canon.Lemmas.QHolonomic.TorusEvaluation
import Canon.Other.Proofs.KnotPolynomial.CharacteristicVariety
import Mathlib.RingTheory.AdjoinRoot

/-!
# The characteristic variety of the proofs and the official one

The proofs attach a set of points `(l, m)` with non-zero coordinates to a left ideal of their
quantum torus `L M = q M L`, for an evaluation `χ` of the scalars with `χ q = 1`.  The official
characteristic variety belongs to a left ideal of the quantum torus `L M = t² M L`, for an
evaluation `φ` with `φ t = ±1`.  The two agree whenever `q` becomes the square of `t`: for `q = t²`
itself through the isomorphism of the two quantum tori, and for every other `q` after a square root
of `q` has been adjoined to the scalars.

## Main results

* `Published2.Links.QHolonomic.mem_characteristicVariety_iff`: the two agree for `q = t²`.
* `Published2.Links.QHolonomic.mem_characteristicVariety_iff_extend`: the same after an extension of
  scalars in which `q` becomes `t²`.
* `Published2.Links.QHolonomic.exists_characteristicVariety_eq`: every characteristic variety of the
  proofs is an official one.
-/

noncomputable section

open LaurentPolynomial SkewMonoidAlgebra

namespace Published2.Links.QHolonomic

variable {R S : Type*} [CommRing R] [CommRing S] {q : Rˣ}

/-- Extension of scalars on a monomial of Laurent polynomials. -/
theorem mapRingHom_C_mul_T (ι : R →+* S) (r : R) (n : ℤ) :
    AddMonoidAlgebra.mapRingHom ℤ ι (C r * T n) = C (ι r) * T n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.mapRingHom_single,
    LaurentPolynomial.single_eq_C_mul_T]

/-- The value at the point `(L, M) = (l, m)` of an element of the quantum torus of the proofs, for
an evaluation `χ` of the scalars at `q = 1`. -/
def torusValue (χ : R →+* ℂ) (hq : χ q = 1) (l m : ℂˣ) : Canon.QuantumTorus R q →+* ℂ :=
  (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (RingHom.id ℂ) m) l).comp
    (Canon.reduceTorus χ hq)

/-- The value of a multiple of a monomial. -/
theorem torusValue_smul_monomial (χ : R →+* ℂ) (hq : χ q = 1) (l m : ℂˣ) (r : R) (a b : ℤ) :
    torusValue χ hq l m (r • Canon.QuantumTorus.monomial q a b) =
      χ r * ((l ^ b * m ^ a : ℂˣ) : ℂ) := by
  have hT : Canon.shiftToL (Canon.QShift.of q b) = (T b : ℂ[T;T⁻¹][T;T⁻¹]) := rfl
  rw [smul_monomial, torusValue, RingHom.comp_apply, Canon.reduceTorus]
  change LaurentPolynomial.eval₂ _ l (liftNC _ _ _) = _
  rw [liftNC_single]
  change LaurentPolynomial.eval₂ _ l (C (AddMonoidAlgebra.mapRingHom ℤ χ (C r * T a)) * _) = _
  rw [mapRingHom_C_mul_T, hT, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
    map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply, Units.val_mul]
  ring

/-- Extension of scalars commutes with the scaling of the variable of a Laurent polynomial. -/
theorem mapRingHom_laurentScale (ι : R →+* S) (u : Rˣ) (p : R[T;T⁻¹]) :
    AddMonoidAlgebra.mapRingHom ℤ ι (Canon.laurentScale u p) =
      Canon.laurentScale (Units.map (ι : R →* S) u) (AddMonoidAlgebra.mapRingHom ℤ ι p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | C_mul_T n r =>
    rw [map_mul, Canon.laurentScale_C, Canon.laurentScale_T, ← mul_assoc, ← map_mul,
      mapRingHom_C_mul_T, mapRingHom_C_mul_T, map_mul (Canon.laurentScale _), Canon.laurentScale_C,
      Canon.laurentScale_T, ← mul_assoc, ← map_mul, map_mul ι, ← map_zpow]
    rfl

/-- Extension of scalars for the quantum torus of the proofs, along a homomorphism `ι` that sends
its parameter `q` to `u`. -/
def extendScalars (ι : R →+* S) {u : Sˣ} (h : Units.map (ι : R →* S) q = u) :
    Canon.QuantumTorus R q →+* Canon.QuantumTorus S u :=
  liftNCRingHom (singleOneRingHom.comp (AddMonoidAlgebra.mapRingHom ℤ ι))
    { toFun := fun g => single (Canon.QShift.of u g.exp) 1
      map_one' := rfl
      map_mul' := fun g g' => by
        rw [single_mul_single, smul_one, one_mul]
        rfl } fun {x g} => by
    change single 1 (AddMonoidAlgebra.mapRingHom ℤ ι (g • x)) * single (Canon.QShift.of u g.exp) 1 =
      single (Canon.QShift.of u g.exp) 1 * single 1 (AddMonoidAlgebra.mapRingHom ℤ ι x)
    rw [single_mul_single, single_mul_single, smul_one, mul_one, one_mul, mul_one, one_mul,
      Canon.QShift.smul_laurent_def, Canon.QShift.smul_laurent_def, mapRingHom_laurentScale,
      map_zpow, h]
    rfl

/-- Extension of scalars on a multiple of a monomial. -/
theorem extendScalars_smul_monomial (ι : R →+* S) {u : Sˣ} (h : Units.map (ι : R →* S) q = u)
    (r : R) (a b : ℤ) :
    extendScalars ι h (r • Canon.QuantumTorus.monomial q a b) =
      ι r • Canon.QuantumTorus.monomial u a b := by
  rw [smul_monomial, smul_monomial]
  change liftNC _ _ _ = _
  rw [liftNC_single]
  change single 1 (AddMonoidAlgebra.mapRingHom ℤ ι (C r * T a)) * single (Canon.QShift.of u b) 1 = _
  rw [single_mul_single, smul_one, mul_one, one_mul, mapRingHom_C_mul_T]

/-- The map from the quantum torus of the proofs to the official one over an extension of the
scalars in which its parameter `q` is the square of `t`. -/
def toOfficial (ι : R →+* S) (t : Sˣ) (h : Units.map (ι : R →* S) q = t ^ 2) :
    Canon.QuantumTorus R q →+* Skein.QuantumTorus S t Skein.detForm :=
  ((QuantumTorus.weylEquiv t).symm : _ →+* _).comp (extendScalars ι h)

/-- The map to the official quantum torus keeps the values at the points of the torus. -/
theorem torusEval_toOfficial (ι : R →+* S) (t : Sˣ) (h : Units.map (ι : R →* S) q = t ^ 2)
    (φ : S →+* ℂ) (ht : φ t * φ t = 1) (hq : φ.comp ι q = 1) (l m : ℂˣ)
    (P : Canon.QuantumTorus R q) :
    _root_.QHolonomic.torusEval φ t ht l m (toOfficial ι t h P) =
      torusValue (φ.comp ι) hq l m P := by
  induction P using torus_induction with
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | monomial r a b =>
    have hu : Units.map (φ : S →* ℂ) t ^ (-(a * b)) * Units.map (φ : S →* ℂ) t ^ (-(b * a)) = 1 := by
      rw [← zpow_add, mul_comm b a, ← two_mul, zpow_mul, zpow_ofNat, pow_two,
        show Units.map (φ : S →* ℂ) t * Units.map (φ : S →* ℂ) t = 1 from Units.ext ht, one_zpow]
    have hφ : φ ((t ^ (-(a * b)) : Sˣ) : S) * φ ((t ^ (-(b * a)) : Sˣ) : S) = 1 := by
      rw [← map_zpow, ← map_zpow] at hu
      exact congrArg Units.val hu
    rw [torusValue_smul_monomial, toOfficial, RingHom.comp_apply, extendScalars_smul_monomial]
    change _root_.QHolonomic.torusEval φ t ht l m ((QuantumTorus.weylEquiv t).symm _) = _
    rw [weylEquiv_symm_smul_monomial, _root_.QHolonomic.torusEval_smul,
      _root_.QHolonomic.torusEval_smul,
      _root_.QHolonomic.torusEval_e, ← mul_assoc (φ ((t ^ (-(a * b)) : Sˣ) : S)), hφ, one_mul]
    rfl

/-- The characteristic variety of a left ideal `I` of the quantum torus of the proofs is the
official characteristic variety of the left ideal that `I` generates over any extension of the
scalars, with an extension `φ` of the evaluation `χ`, in which the parameter `q` is the square of a
unit `t`; the coordinates are `(L, M)` in both. -/
theorem mem_characteristicVariety_iff_extend {χ : R →+* ℂ} (hq : χ q = 1) (ι : R →+* S) (t : Sˣ)
    (h : Units.map (ι : R →* S) q = t ^ 2) (φ : S →+* ℂ) (hχ : φ.comp ι = χ) (ht : φ t * φ t = 1)
    (I : Ideal (Canon.QuantumTorus R q)) (x y : ℂ) :
    (x, y) ∈ Canon.characteristicVariety χ hq I ↔
      ![x, y] ∈ _root_.QHolonomic.characteristicVariety φ t ht (I.map (toOfficial ι t h)) := by
  subst hχ
  have key : ∀ l m : ℂˣ, (∀ P ∈ I, torusValue (φ.comp ι) hq l m P = 0) ↔
      ∀ P ∈ I.map (toOfficial ι t h), _root_.QHolonomic.torusEval φ t ht l m P = 0 := by
    intro l m
    have hle := Ideal.map_le_iff_le_comap (f := toOfficial ι t h) (I := I)
      (K := RingHom.ker (_root_.QHolonomic.torusEval φ t ht l m))
    refine Iff.trans ?_ hle.symm
    refine forall₂_congr fun P _ => ?_
    rw [← torusEval_toOfficial ι t h φ ht hq]
    rfl
  rw [_root_.QHolonomic.characteristicVariety_eq]
  constructor
  · rintro ⟨l, m, hx, hP⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    exact ⟨l, m, rfl, rfl, (key l m).1 hP⟩
  · rintro ⟨l, m, hx, hy, hP⟩
    exact ⟨l, m, Prod.ext hx hy, (key l m).2 hP⟩

/-- Extension of scalars along the identity changes nothing. -/
theorem extendScalars_id (h : Units.map (RingHom.id R : R →* R) q = q)
    (P : Canon.QuantumTorus R q) : extendScalars (RingHom.id R) h P = P := by
  induction P using torus_induction with
  | add x y hx hy => rw [map_add, hx, hy]
  | monomial r a b => exact extendScalars_smul_monomial _ _ r a b

/-- The characteristic variety of the proofs at `q = t²` is the official one: the isomorphism of the
two quantum tori takes a left ideal with a given characteristic variety to a left ideal with the
same one. -/
theorem mem_characteristicVariety_iff (t : Rˣ) (φ : R →+* ℂ) (ht : φ t * φ t = 1)
    (hq : φ ((t ^ 2 : Rˣ) : R) = 1) (I : Ideal (Canon.QuantumTorus R (t ^ 2))) (x y : ℂ) :
    (x, y) ∈ Canon.characteristicVariety φ hq I ↔ ![x, y] ∈
      _root_.QHolonomic.characteristicVariety φ t ht (I.map (QuantumTorus.weylEquiv t).symm) := by
  have h : toOfficial (RingHom.id R) t rfl =
      ((QuantumTorus.weylEquiv t).symm : Canon.QuantumTorus R (t ^ 2) →+* _) :=
    RingHom.ext fun P => congrArg (QuantumTorus.weylEquiv t).symm (extendScalars_id rfl P)
  have h' := mem_characteristicVariety_iff_extend hq (RingHom.id R) t rfl φ rfl ht I x y
  rw [h] at h'
  exact h'

/-- Every parameter `q` with `χ q = 1` becomes the square of a unit `t` with `χ t = 1` in an
extension of the scalars.  So all characteristic varieties of the proofs are official ones. -/
theorem exists_characteristicVariety_eq {R : Type*} [CommRing R] {q : Rˣ} (χ : R →+* ℂ)
    (hq : χ q = 1) :
    ∃ (t : (AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (q : R)))ˣ)
      (h : Units.map (AdjoinRoot.of (Polynomial.X ^ 2 - Polynomial.C (q : R)) : R →* _) q = t ^ 2)
      (φ : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.C (q : R)) →+* ℂ) (ht : φ t * φ t = 1),
      ∀ (I : Ideal (Canon.QuantumTorus R q)) (x y : ℂ),
        (x, y) ∈ Canon.characteristicVariety χ hq I ↔ ![x, y] ∈
          _root_.QHolonomic.characteristicVariety φ t ht (I.map (toOfficial _ t h)) := by
  have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.C (q : R))
  rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
    sub_eq_zero] at hr
  have hu : IsUnit (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.C (q : R))) :=
    (isUnit_pow_iff two_ne_zero).1 (hr ▸ q.isUnit.map (AdjoinRoot.of _))
  have hφ : Polynomial.eval₂ χ 1 (Polynomial.X ^ 2 - Polynomial.C (q : R)) = 0 := by
    simp [Polynomial.eval₂_sub, hq]
  have h1 : AdjoinRoot.lift χ 1 hφ hu.unit = 1 := AdjoinRoot.lift_root hφ
  have hc : (AdjoinRoot.lift χ 1 hφ).comp (AdjoinRoot.of _) = χ :=
    RingHom.ext fun r => AdjoinRoot.lift_of hφ
  exact ⟨hu.unit, Units.ext hr.symm, AdjoinRoot.lift χ 1 hφ, by rw [h1, one_mul],
    mem_characteristicVariety_iff_extend hq _ _ _ _ hc _⟩

end Published2.Links.QHolonomic
