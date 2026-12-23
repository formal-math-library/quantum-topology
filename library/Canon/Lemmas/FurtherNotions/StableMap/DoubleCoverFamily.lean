import Canon.Lemmas.FurtherNotions.StableMap.DoubleCoverRank
import Canon.Lemmas.FurtherNotions.StableMap.GluedBaseChange
import Canon.Lemmas.FurtherNotions.StableMap.GluedCohomology
import Mathlib.RingTheory.PolynomialAlgebra

/-!
# Families of double covers

## Main definitions

* `FurtherNotions.StableMap.doubleCoverBase`: the projection of a family of double covers of the
  projective line to its base.

## Main results

* `FurtherNotions.StableMap.exists_isPullback_doubleCover`: the inverse image of a family of double
  covers.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial LaurentPolynomial
open scoped QuadraticAlgebra

namespace FurtherNotions.StableMap

variable (k : Type u) [CommRing k] {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
  [Algebra k S] {m : ℕ} {b : R[X]} (hb : b.natDegree ≤ 2 * m)

/-- The constants in the algebra with a square root of a polynomial. -/
def sqrtConst (b : R[X]) : R →ₐ[k] SqrtAlgebra R[X] b :=
  (IsScalarTower.toAlgHom k R[X] _).comp CAlgHom

/-- The functions on the base in a chart of a family of double covers. -/
def doubleCoverConst (i : Fin 2) : R →ₐ[k] (doubleCover k hb).A i := sqrtConst k _

/-- The functions on the base in the two charts of a family of double covers agree on the overlap.
-/
theorem res_comp_doubleCoverConst : ((doubleCover k hb).res 0).comp (doubleCoverConst k hb 0) =
    ((doubleCover k hb).res 1).comp (doubleCoverConst k hb 1) := by
  refine AlgHom.ext fun r => QuadraticAlgebra.ext ?_ ?_
  · change toLaurent (Polynomial.C r) = invert (toLaurent (Polynomial.C r))
    rw [toLaurent_C, invert_C]
  · change toLaurent 0 * 1 = invert (toLaurent 0) * T (-m)
    simp

/-- The projection of a family of double covers of the projective line to its base. -/
def doubleCoverBase : (doubleCover k hb).glued ⟶ Spec (.of R) :=
  (doubleCover k hb).toSpec (doubleCoverConst k hb) (res_comp_doubleCoverConst k hb)

variable {k} (σ : R →ₐ[k] S)

/-- The algebra with a square root of a polynomial over `S` is the base change, from `R` to `S`, of
the one over `R`. -/
theorem isPushout_sqrtConst {c : S[X]} (hc : Polynomial.mapAlgHom σ b = c * 1 ^ 2) :
    IsPushout (CommRingCat.ofHom (sqrtConst k b).toRingHom) (CommRingCat.ofHom σ.toRingHom)
      (CommRingCat.ofHom (SqrtAlgebra.map (Polynomial.mapAlgHom σ) hc).toRingHom)
      (CommRingCat.ofHom (sqrtConst k c).toRingHom) := by
  let := σ.toRingHom.toAlgebra
  let := Polynomial.algebra R S
  have h : IsPushout (CommRingCat.ofHom (algebraMap R R[X])) (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (algebraMap R[X] S[X])) (CommRingCat.ofHom (algebraMap S S[X])) :=
    CommRingCat.isPushout_iff_isPushout.2 inferInstance
  exact h.paste_horiz (SqrtAlgebra.isPushout_map _ hc isUnit_one)

/-- The extension of a map of rings to Laurent polynomials is on polynomials its extension to
polynomials. -/
theorem mapAlgHom_toLaurent (p : R[X]) :
    AddMonoidAlgebra.mapAlgHom ℤ σ (toLaurent p) = toLaurent (p.map (σ : R →+* S)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.map_add, map_add]
  | monomial n r =>
    rw [Polynomial.map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
      toLaurent_C_mul_X_pow, toLaurent_C_mul_X_pow, ← single_eq_C_mul_T, ← single_eq_C_mul_T]
    exact AddMonoidAlgebra.mapAlgHom_single σ _ r

/-- The extension of a map of rings to Laurent polynomials commutes with the exchange of the
coordinate and its inverse. -/
theorem mapAlgHom_invert (p : R[T;T⁻¹]) :
    AddMonoidAlgebra.mapAlgHom ℤ σ (invert p) = invert (AddMonoidAlgebra.mapAlgHom ℤ σ p) := by
  refine LaurentPolynomial.ext fun n => ?_
  rw [invert_apply, AddMonoidAlgebra.coeff_mapAlgHom, AddMonoidAlgebra.coeff_mapAlgHom,
    invert_apply]

/-- The extension of a map of rings to Laurent polynomials takes the powers of the coordinate to
themselves. -/
theorem mapAlgHom_T (n : ℤ) : AddMonoidAlgebra.mapAlgHom ℤ σ (T n) = T n := by
  refine (AddMonoidAlgebra.mapAlgHom_single σ n 1).trans ?_
  rw [map_one]
  rfl

include hb in
/-- **The inverse image of a family of double covers.** -/
theorem exists_isPullback_doubleCover (hσ : (b.map (σ : R →+* S)).natDegree ≤ 2 * m) :
    ∃ f : (doubleCover k hσ).glued ⟶ (doubleCover k hb).glued,
      f ≫ (doubleCover k hb).toLine = (doubleCover k hσ).toLine ∧
        IsPullback f (doubleCoverBase k hσ) (doubleCoverBase k hb)
          (Spec.map (CommRingCat.ofHom σ.toRingHom)) := by
  have h0 : ∀ i, Polynomial.mapAlgHom σ (![b, b.reflect (2 * m)] i) =
      (![b.map (σ : R →+* S), (b.map (σ : R →+* S)).reflect (2 * m)] i) * 1 ^ 2
    | 0 => by
      rw [one_pow, mul_one]
      rfl
    | 1 => by
      rw [one_pow, mul_one]
      exact (reflect_map _ _ _).symm
  have h1 : AddMonoidAlgebra.mapAlgHom ℤ σ (toLaurent b) =
      toLaurent (b.map (σ : R →+* S)) * 1 ^ 2 := by
    rw [mapAlgHom_toLaurent, one_pow, mul_one]
  let a (i : Fin 2) : (doubleCover k hb).A i →ₐ[k] (doubleCover k hσ).A i :=
    SqrtAlgebra.map _ (h0 i)
  let l : (doubleCover k hb).L →ₐ[k] (doubleCover k hσ).L := SqrtAlgebra.map _ h1
  have h : ∀ i, ((doubleCover k hσ).res i).comp (a i) = l.comp ((doubleCover k hb).res i)
    | 0 => by
      refine AlgHom.ext fun z => QuadraticAlgebra.ext (mapAlgHom_toLaurent σ _).symm ?_
      change toLaurent (z.im.map (σ : R →+* S) * 1) * 1 =
        AddMonoidAlgebra.mapAlgHom ℤ σ (toLaurent z.im * 1) * 1
      rw [mul_one, mul_one, mul_one, mul_one, mapAlgHom_toLaurent]
    | 1 => by
      refine AlgHom.ext fun z => QuadraticAlgebra.ext ?_ ?_
      · change invert (toLaurent (z.re.map (σ : R →+* S))) =
          AddMonoidAlgebra.mapAlgHom ℤ σ (invert (toLaurent z.re))
        rw [mapAlgHom_invert, mapAlgHom_toLaurent]
      · change invert (toLaurent (z.im.map (σ : R →+* S) * 1)) * T (-m) =
          AddMonoidAlgebra.mapAlgHom ℤ σ (invert (toLaurent z.im) * T (-m)) * 1
        rw [mul_one, mul_one, map_mul, mapAlgHom_invert, mapAlgHom_toLaurent, mapAlgHom_T]
  have ha (i) : a i ((doubleCover k hb).coord i) = (doubleCover k hσ).coord i := by
    refine QuadraticAlgebra.ext (map_X _) ?_
    change (0 : R[X]).map (σ : R →+* S) * 1 = 0
    rw [mul_one, Polynomial.map_zero]
  exact ⟨LineGluing.chartMap a l h, LineGluing.chartMap_toLine a l h ha,
    LineGluing.isPullback_chartMap_toSpec a l h ha _ _ fun i => isPushout_sqrtConst σ (h0 i)⟩

variable (k)

/-- The two projections of a family of double covers agree on the ground ring. -/
theorem doubleCover_toLine_hom : (doubleCover k hb).toLine ≫ (projectiveLine k).hom =
    doubleCoverBase k hb ≫ Spec.map (CommRingCat.ofHom (algebraMap k R)) :=
  LineGluing.hom_ext _ fun i => by
    rw [LineGluing.chart_toLine_hom, doubleCoverBase, LineGluing.chart_toSpec_assoc,
      ← Spec.map_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f))
      (doubleCoverConst k hb i).comp_algebraMap.symm

/-- The projection of a family of double covers to its base is the map to the projective line over
the base, followed by the projection of this line. -/
theorem doubleCoverBase_eq :
    doubleCoverBase R hb = (doubleCover R hb).toLine ≫ (projectiveLine R).hom := by
  rw [doubleCover_toLine_hom]
  exact ((congrArg _ (Spec.map_id _)).trans (Category.comp_id _)).symm

/-- A family of double covers is proper. -/
instance : IsProper (doubleCoverBase k hb) := by
  have : IsProper (doubleCoverBase R hb) := by
    rw [doubleCoverBase_eq]
    infer_instance
  exact this

/-- A family of double covers is flat. -/
instance : Flat (doubleCoverBase k hb) := by
  have : Flat (doubleCoverBase R hb) := by
    rw [doubleCoverBase_eq]
    infer_instance
  exact this

end FurtherNotions.StableMap
