/-
The fundamental class of the total space of an orbibundle in equivariant homology.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.Homology
import Canon.Lemmas.GromovWitten.Orbibundle.MovingEuler
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Agreement

/-!
# Fundamental classes in equivariant homology

The multiplicative group acts on the total space of an orbibundle over a compact orbifold `B`.  The
fundamental class of the total space is a class of the localised equivariant homology.  The Thom
isomorphism takes it to the fundamental class of `B`.  There is exactly one such class if only the
zero vectors are fixed.

## Main definitions

* `GromovWitten.orbifoldClass`: the fundamental class of a compact orbifold.
* `GromovWitten.Orbibundle.LinearAction.thomClass`: the Thom class.
* `GromovWitten.Orbibundle.LinearAction.IsFundamentalClass`: the fundamental class of the total
  space.

## Main results

* `GromovWitten.Orbibundle.LinearAction.exists_isFundamentalClass_mapZero`: existence.
* `GromovWitten.Orbibundle.LinearAction.IsFundamentalClass.eq`: uniqueness.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten

attribute [local instance] nonzeroSeqAction

open EquivariantHomology

variable {B : Type} [TopologicalSpace B] [CompactSpace B] [T2Space B] {D : ℕ}
  {chart : B → OrbifoldChart D B} {weight : B → ℕ}

omit [CompactSpace B] [T2Space B] in
/-- The polynomial of the parameter. -/
theorem toPolynomial_parameterClass : toPolynomial B (parameterClass (Still B)) = X := by
  rw [parameterClass_eq, ← toPolynomial_ofPolynomial X, ofPolynomial_X]
  rfl

/-- The **fundamental class of an orbifold** on which the multiplicative group acts trivially. -/
def orbifoldClass (hB : IsOrbifoldAtlas weight chart) : EquivariantHomology (Still B) :=
  ⟨{  toFun y := (coeffForm hB.integral (toPolynomial B y)).toLaurent
      map_add' y z := by rw [map_add, map_add, map_add]
      map_smul' t y := by
        rw [toPolynomial_smul, map_smul, smul_eq_C_mul, toLaurent_C_mul_eq, RingHom.id_apply,
          LaurentPolynomial.smul_eq_C_mul] },
    fun y => by
      change (coeffForm hB.integral (toPolynomial B _)).toLaurent =
        LaurentPolynomial.T 1 * (coeffForm _ _).toLaurent
      rw [map_mul, toPolynomial_parameterClass, coeffForm_mul_X, map_mul, toLaurent_X]⟩

namespace Orbibundle.LinearAction

variable [Nonempty B] {v : ℕ} {w : Fin v → ℕ} {E : Orbibundle chart w} (ρ : LinearAction E)

/-- The **Thom class**, as a class of the equivariant cohomology of the total space. -/
def thomClass : ComplexCohomology (HomotopyQuotient Unit ρ.Space) :=
  ComplexCohomology.of (2 * v) (Submodule.Quotient.mk ⟨ρ.thomCochain, ρ.thomCochain_mem.2⟩)

/-- The class `ν` **is the fundamental class of the total space**: the push-forward to the base of
its cap product with the Thom class is the fundamental class of the base. -/
def IsFundamentalClass (hB : IsOrbifoldAtlas weight chart) (ν : EquivariantHomology ρ.Space) :
    Prop :=
  map (toStill ρ.proj) (fun t x => ρ.proj_act (t ()) x) (cap ρ.thomClass ν) = orbifoldClass hB

/-- The push-forward along the zero section. -/
def mapZero : EquivariantHomology (Still B) →ₗ[ℂ[T;T⁻¹]] EquivariantHomology ρ.Space :=
  map (M := Still B) (M' := ρ.Space) E.zero fun t b => (ρ.act_zero (t ()) b).symm

omit [T2Space B] in
/-- The Thom class restricts to the Euler class. -/
theorem toPolynomial_pullback_thomClass :
    toPolynomial B (ComplexCohomology.pullback ρ.borelZero ρ.thomClass) = ρ.euler :=
  congrArg _ ((pullback_of ..).trans (congrArg _ (singularCohomologyB.map_mk ..)))

omit [CompactSpace B] [T2Space B] [Nonempty B] in
/-- The zero section is a section. -/
theorem pullback_borelZero_pullback_borelProj
    (y : ComplexCohomology (HomotopyQuotient Unit (Still B))) :
    ComplexCohomology.pullback ρ.borelZero (ComplexCohomology.pullback ρ.borelProj y) = y := by
  rw [pullback_pullback, ρ.borelProj_comp_borelZero]
  exact DFunLike.congr_fun (singularCohomologyRingMap_id ..) y

omit [CompactSpace B] [T2Space B] [Nonempty B] in
/-- The parameter restricts to the parameter. -/
theorem pullback_borelZero_parameterClass :
    ComplexCohomology.pullback ρ.borelZero (parameterClass ρ.Space) = parameterClass (Still B) :=
  pullback_parameterClass (M := Still B) (M' := ρ.Space) _ _

omit [CompactSpace B] [T2Space B] [Nonempty B] in
/-- The total space has the equivariant cohomology of the base. -/
theorem pullback_borelProj_pullback_borelZero
    (x : ComplexCohomology (HomotopyQuotient Unit ρ.Space)) :
    ComplexCohomology.pullback ρ.borelProj (ComplexCohomology.pullback ρ.borelZero x) = x := by
  let f : C(ρ.Space, ρ.Space) := ⟨fun x => E.zero (E.proj x),
    (map_continuous E.zero).comp (map_continuous E.proj)⟩
  let H : f.Homotopy (.id _) :=
    { toFun := fun p => E.unweighted.scale ((p.1 : ℝ) : ℂ) p.2
      continuous_toFun := E.unweighted.continuous_scale.comp
        (f := fun p : unitInterval × E.Total => (((p.1 : ℝ) : ℂ), p.2)) (by fun_prop)
      map_zero_left := fun x => (congrArg (E.unweighted.scale · x) Complex.ofReal_zero).trans
        (E.unweighted.zero_scale x)
      map_one_left := fun x => (congrArg (E.unweighted.scale · x) Complex.ofReal_one).trans
        (E.unweighted.one_scale x) }
  have h := homotopic_homotopyQuotientMap H
    (fun s t x => (ρ.act_unweighted_scale (t ()) _ x).symm)
    (fun t x => (congrArg E.zero (ρ.proj_act (t ()) x)).trans (ρ.act_zero (t ()) _).symm)
    fun _ _ => rfl
  rw [pullback_pullback]
  refine (DFunLike.congr_fun (singularCohomologyRingMap_eq_of_homotopic ℂ ?_) x).trans
    (DFunLike.congr_fun (singularCohomologyRingMap_id ..) x)
  convert h using 1
  · exact homotopyQuotient_ext fun _ => rfl
  · exact homotopyQuotient_ext fun _ => rfl

omit [T2Space B] in
/-- The Thom class commutes with all classes. -/
theorem commute_thomClass (x : ComplexCohomology (HomotopyQuotient Unit ρ.Space)) :
    Commute x ρ.thomClass := by
  refine Function.LeftInverse.injective ρ.pullback_borelProj_pullback_borelZero
    ((toPolynomial B).injective ?_)
  rw [map_mul, map_mul, map_mul, map_mul, toPolynomial_pullback_thomClass]
  exact ρ.commute_euler _

omit [T2Space B] in
/-- A cocycle of the product of the Thom class with a class of the base. -/
theorem exists_thomClass_mul_eq {l n : ℕ} (hn : l + 2 * v = n)
    (b : singularCocyclesB ℂ (HomotopyQuotient Unit (Still B)) ℂ l) :
    ∃ χ : singularCocyclesB ℂ (HomotopyQuotient Unit ρ.Space) ℂ n,
      χ.1 = cochainCupAux (LinearMap.mul ℂ ℂ) l (2 * v) n
        (singularCochainMap ℂ ℂ l ρ.borelProj b.1) ρ.thomCochain ∧
      ρ.thomClass * ComplexCohomology.pullback ρ.borelProj (ComplexCohomology.of l
        (Submodule.Quotient.mk b)) = ComplexCohomology.of n (Submodule.Quotient.mk χ) := by
  obtain ⟨χ, hχ, h⟩ := exists_of_mul_of_mk hn (singularCocycleMap ℂ ℂ l ρ.borelProj b)
    ⟨ρ.thomCochain, ρ.thomCochain_mem.2⟩
  refine ⟨χ, hχ, (ρ.commute_thomClass _).eq.symm.trans (Eq.trans (congrArg (· * _) ?_) h)⟩
  exact (pullback_of ..).trans (congrArg _ (singularCohomologyB.map_mk ..))

variable {ρ} {hB : IsOrbifoldAtlas weight chart} {ν ν' : EquivariantHomology ρ.Space}

/-- The fundamental class is the integral over the base on the products with the Thom class. -/
theorem IsFundamentalClass.apply (h : ρ.IsFundamentalClass hB ν)
    (y : ComplexCohomology (HomotopyQuotient Unit (Still B))) :
    ν (ρ.thomClass * ComplexCohomology.pullback ρ.borelProj y) =
      (coeffForm hB.integral (toPolynomial B y)).toLaurent :=
  DFunLike.congr_fun h y

variable (hρ : ∀ x, (∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → ρ.act t x = x) → x ∈ range E.zero)

include hρ in
/-- **The localised fundamental class** comes from the base. -/
theorem exists_isFundamentalClass_mapZero (hB : IsOrbifoldAtlas weight chart) :
    ∃ β, ρ.IsFundamentalClass hB (ρ.mapZero β) := by
  obtain ⟨N, a, ha⟩ := ρ.exists_pow_eq_mul_euler hρ
  refine ⟨(LaurentPolynomial.T (-N) : ℂ[T;T⁻¹]) • cap (ofPolynomial B a) (orbifoldClass hB),
    DFunLike.ext _ _ fun y => ?_⟩
  change LaurentPolynomial.T (-N) * (coeffForm hB.integral (toPolynomial B (ofPolynomial B a *
    ComplexCohomology.pullback ρ.borelZero (ρ.thomClass *
      ComplexCohomology.pullback ρ.borelProj y)))).toLaurent =
        (coeffForm hB.integral (toPolynomial B y)).toLaurent
  rw [map_mul (ComplexCohomology.pullback ρ.borelZero), pullback_borelZero_pullback_borelProj,
    map_mul (toPolynomial B), map_mul (toPolynomial B), toPolynomial_ofPolynomial,
    toPolynomial_pullback_thomClass, ← mul_assoc, ← ha, X_pow_mul, coeffForm_mul_X_pow, map_mul,
    toLaurent_X_pow, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, one_mul]

include hρ in
/-- **There is exactly one fundamental class** if the unit circle fixes only the zero vectors. -/
theorem IsFundamentalClass.eq (h : ρ.IsFundamentalClass hB ν) (h' : ρ.IsFundamentalClass hB ν') :
    ν = ν' := by
  obtain ⟨N, a, ha⟩ := ρ.exists_pow_eq_mul_euler hρ
  have key {ν : EquivariantHomology ρ.Space} (h : ρ.IsFundamentalClass hB ν) (x) :
      LaurentPolynomial.T N * ν x =
        orbifoldClass hB (ofPolynomial B a * ComplexCohomology.pullback ρ.borelZero x) := by
    have h2 : x * parameterClass ρ.Space ^ N = ρ.thomClass * ComplexCohomology.pullback ρ.borelProj
        (ofPolynomial B a * ComplexCohomology.pullback ρ.borelZero x) := by
      refine Function.LeftInverse.injective ρ.pullback_borelProj_pullback_borelZero
        ((toPolynomial B).injective ?_)
      rw [map_mul, map_pow, pullback_borelZero_parameterClass,
        map_mul (ComplexCohomology.pullback ρ.borelZero),
        pullback_borelZero_pullback_borelProj, map_mul, map_pow, map_mul, map_mul,
        toPolynomial_parameterClass, toPolynomial_pullback_thomClass, toPolynomial_ofPolynomial,
        ← mul_assoc, ← (ρ.commute_euler a).eq, ← ha, X_pow_mul]
    exact (apply_mul_pow ..).symm.trans ((congrArg ν h2).trans (DFunLike.congr_fun h _))
  refine DFunLike.ext _ _ fun x => (LaurentPolynomial.isUnit_T N).mul_left_cancel ?_
  rw [key h, key h']

include hρ in
/-- **A power of the parameter has its support at the zero vectors** if the unit circle fixes only
these vectors. -/
theorem exists_parameterClass_pow_eq :
    ∃ (N : ℕ) (κ : singularCocyclesB ℂ (HomotopyQuotient Unit ρ.Space) ℂ (2 * N)), v ≤ N ∧
      κ.1 ∈ relativeCochains ℂ _ ℂ (range ρ.borelZero)ᶜ (2 * N) ∧
        parameterClass ρ.Space ^ N = ComplexCohomology.of (2 * N) (Submodule.Quotient.mk κ) := by
  obtain ⟨j, a, ha⟩ := ρ.exists_pow_eq_of_mul_euler hρ
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨κ, hκ, h⟩ := exists_of_mul_of_mk (mul_add 2 j v).symm
    (singularCocycleMap ℂ ℂ (2 * j) ρ.borelProj c) ⟨ρ.thomCochain, ρ.thomCochain_mem.2⟩
  refine ⟨j + v, κ, Nat.le_add_left v j, ?_, Eq.trans ?_ h⟩
  · rw [hκ]
    exact (cup_mem_relativeCocycles (singularCocycleMap ℂ ℂ (2 * j) ρ.borelProj c).2
      ρ.thomCochain_mem (mul_add 2 j v).symm).1
  · have h1 : ComplexCohomology.of (2 * j) (Submodule.Quotient.mk (singularCocycleMap ℂ ℂ (2 * j)
        ρ.borelProj c)) = ComplexCohomology.pullback ρ.borelProj
          (ComplexCohomology.of (2 * j) (Submodule.Quotient.mk c)) :=
      ((pullback_of ..).trans (congrArg _ (singularCohomologyB.map_mk ..))).symm
    refine Function.LeftInverse.injective ρ.pullback_borelProj_pullback_borelZero
      ((toPolynomial B).injective (Eq.trans ?_ (congrArg _ (map_mul ..)).symm))
    rw [h1, pullback_borelZero_pullback_borelProj, map_pow, pullback_borelZero_parameterClass,
      map_pow, toPolynomial_parameterClass, ha, map_mul]
    exact congrArg (_ * ·) ρ.toPolynomial_pullback_thomClass.symm

end Orbibundle.LinearAction

end GromovWitten
