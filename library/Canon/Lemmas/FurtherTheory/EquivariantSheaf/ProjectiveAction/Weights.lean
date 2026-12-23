/-
The weights of the homogeneous coordinates of the orbits.
-/
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.ProjectiveAction.Orbit
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# The weights of the homogeneous coordinates of the orbits

The homogeneous coordinates of the orbits of an action of the multiplicative group are Laurent
polynomials.  Their coefficients are multiplied by powers of `t` if the point is moved by `t`.

## Main results

* `FurtherTheory.EquivariantSheaf.exists_coeff_eq`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry LaurentPolynomial
  LaurentCoaction

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {A A' B : Type} [CommRing A] [Algebra ℂ A] [CommRing A'] [Algebra ℂ A'] [CommRing B]
  [Algebra ℂ B]

/-- The coefficients of a Laurent polynomial at a multiple of the variable. -/
theorem coeff_laurentValue_mul (f : A →ₐ[ℂ] B) (t : Bˣ) (p : A[T;T⁻¹]) (d : ℤ) :
    (laurentValue ((constantHom B).comp f) (unitT B * Units.map (C : B →+* B[T;T⁻¹]) t) p).coeff d =
      ((t ^ d : Bˣ) : B) * f (p.coeff d) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, mul_add]
  | C_mul_T n a =>
    have h : laurentValue ((constantHom B).comp f) (unitT B * Units.map (C : B →+* B[T;T⁻¹]) t)
        (C a * T n) = C (((t ^ n : Bˣ) : B) * f a) * T n := by
      refine (eval₂_C_mul_T _ _ a n).trans ?_
      rw [(Commute.all (unitT B) _).mul_zpow, Units.val_mul, coe_unitT_zpow, ← map_zpow,
        Units.coe_map, map_mul]
      show C (f a) * (T n * C ((t ^ n : Bˣ) : B)) = _
      ring
    rw [h, coeff_C_mul_T, coeff_C_mul_T]
    split_ifs with h0
    · rw [h0]
    · rw [map_zero, mul_zero]

variable {Y : Over (Spec (.of ℂ))} [ModObj multiplicativeGroup Y] {D : ProjectiveChartData Y.hom}
  {c : (Spec (.of A)).asOver (Spec (.of ℂ)) ⟶ Y} {c' : (Spec (.of A')).asOver (Spec (.of ℂ)) ⟶ Y}
  {p : D.index → A[T;T⁻¹]} {p' : D.index → A'[T;T⁻¹]}

/-- **The coefficients of the coordinates of the orbits are semi-invariant**, up to a shift of the
weights. -/
theorem exists_coeff_eq [IsDomain B] (hp : D.HasCoordinates (R := A[T;T⁻¹]) (orbitPoint c).left p)
    (hp' : D.HasCoordinates (R := A'[T;T⁻¹]) (orbitPoint c').left p') {f : A →ₐ[ℂ] B}
    {f' : A' →ₐ[ℂ] B} {t : Bˣ}
    (h : specOver (unitPoint t) • (specOver f ≫ c) = specOver f' ≫ c') :
    ∃ (e : Bˣ) (m : ℤ), ∀ k d, f' ((p' k).coeff (d + m)) =
      e * ((t ^ d : Bˣ) * f ((p k).coeff d)) := by
  let s : (B[T;T⁻¹])ˣ := Units.map (C : B →+* B[T;T⁻¹]) t
  have h1 : specOver (laurentValue ((constantHom B).comp f') (unitT B)) ≫ orbitPoint c' =
      specOver (laurentValue ((constantHom B).comp f) (unitT B * s)) ≫ orbitPoint c := by
    rw [specOver_laurentValue_comp_orbitPoint, specOver_laurentValue_comp_orbitPoint,
      specOver_unitPoint_mul, mul_smul, specOver_comp, Category.assoc, ← h, ModObj.comp_smul,
      ← specOver_comp, comp_unitPoint, specOver_comp, Category.assoc]
    rfl
  have h2 := (hp.comp (laurentValue ((constantHom B).comp f) (unitT B * s)).toRingHom)
  have h3 := (hp'.comp (laurentValue ((constantHom B).comp f') (unitT B)).toRingHom)
  have h4 : Spec.map (CommRingCat.ofHom
      (laurentValue ((constantHom B).comp f') (unitT B)).toRingHom) ≫ (orbitPoint c').left =
    Spec.map (CommRingCat.ofHom (laurentValue ((constantHom B).comp f) (unitT B * s)).toRingHom) ≫
      (orbitPoint c).left := congrArg (fun g => g.left) h1
  obtain ⟨u, hu⟩ := h2.exists_unit (h4 ▸ h3)
  obtain ⟨m, e, he, hm⟩ := isUnit_iff_exists_C_mul_T.1 u.isUnit
  refine ⟨he.unit, m, fun k d => ?_⟩
  have h5 := congrArg (fun q => q.coeff (d + m)) (hu k)
  rw [hm, ← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff d
    fun a => by omega] at h5
  exact (coeff_eval₂_C_comp f'.toRingHom (p' k) (d + m)).symm.trans
    (h5.trans (congrArg (e * ·) (coeff_laurentValue_mul f t (p k) d)))

end FurtherTheory.EquivariantSheaf
