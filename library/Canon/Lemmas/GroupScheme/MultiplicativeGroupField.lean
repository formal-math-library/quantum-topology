import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# The multiplicative group over a field and its power maps

The multiplicative group `𝔾ₘ` over a field `K` is the group scheme `Spec K[T, T⁻¹]`, with the
group law dual to the Hopf algebra structure of the Laurent polynomials.  For an integer `n` the
`n`-th power map `𝔾ₘ ⟶ 𝔾ₘ` is dual to the homomorphism of Hopf algebras `T ↦ Tⁿ`.  The power
maps compose by multiplying the exponents, so the inversion, of exponent `-1`, is an isomorphism.

For `n ≠ 0` the ring homomorphism `T ↦ Tⁿ` is injective and integral, hence finite, so the `n`-th
power map is a finite surjective morphism of schemes; it is also flat, the Laurent polynomials
being a Dedekind domain, and of finite presentation.  The unit section `Spec K ⟶ 𝔾ₘ` is not
surjective, `𝔾ₘ` is not finite over `K`, and `𝔾ₘ` is commutative, connected, flat and of finite
presentation over `K`.  The points of `𝔾ₘ` with values in `K` that come from the units of `K` are
written down, with the effect of the power maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite
open scoped MonObj LaurentPolynomial Polynomial

namespace AlgebraicGeometry.GroupScheme

variable (K : Type u) [Field K]

/-- The multiplicative group `𝔾ₘ = Spec K[T, T⁻¹]` as a group scheme over the field `K`. -/
noncomputable def multiplicativeGroupOver : Grp (Over (Spec (CommRingCat.of K))) :=
  (hopfSpec (CommRingCat.of K)).obj (op (CommHopfAlgCat.of K K[T;T⁻¹]))

/-- The homomorphism of Hopf algebras `K[T, T⁻¹] → K[T, T⁻¹]` with `T ↦ Tⁿ`. -/
noncomputable def powBialgHom (n : ℤ) : K[T;T⁻¹] →ₐc[K] K[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainBialgHom K (AddMonoidHom.mulLeft n)

/-- The `n`-th power map `x ↦ xⁿ` of the multiplicative group over `K`. -/
noncomputable def multiplicativeGroupPow (n : ℤ) :
    multiplicativeGroupOver K ⟶ multiplicativeGroupOver K :=
  (hopfSpec (CommRingCat.of K)).map (CommHopfAlgCat.ofHom (powBialgHom K n)).op

/-- The homomorphism `T ↦ Tⁿ` sends `T^m` to `T^(n m)`. -/
theorem powBialgHom_T (n m : ℤ) :
    powBialgHom K n (LaurentPolynomial.T m) = LaurentPolynomial.T (n * m) :=
  AddMonoidAlgebra.mapDomainBialgHom_single _ _ _

/-- The homomorphism `T ↦ Tⁿ` fixes the constants. -/
theorem powBialgHom_C (n : ℤ) (a : K) :
    powBialgHom K n (LaurentPolynomial.C a) = LaurentPolynomial.C a := by
  have h := AddMonoidAlgebra.mapDomainBialgHom_single (R := K) (AddMonoidHom.mulLeft n) 0 a
  simpa [powBialgHom] using h

/-- For `n ≠ 0` the homomorphism `T ↦ Tⁿ` is injective. -/
theorem powBialgHom_injective {n : ℤ} (hn : n ≠ 0) : Function.Injective (powBialgHom K n) := by
  have h : Function.Injective (AddMonoidHom.mulLeft n : ℤ →+ ℤ) := fun a b hab =>
    mul_left_cancel₀ hn hab
  exact AddMonoidAlgebra.mapDomain_injective (R := K) h

/-- For `n ≠ 0` the homomorphism `T ↦ Tⁿ` is integral: `T^m` is a root of
`X^|n| - T^(± n m)`. -/
theorem powBialgHom_isIntegral {n : ℤ} (hn : n ≠ 0) :
    (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹]).IsIntegral := by
  intro x
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    change (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹]).IsIntegralElem
      (LaurentPolynomial.T (Multiplicative.toAdd m))
    refine ⟨Polynomial.X ^ n.natAbs -
        Polynomial.C (LaurentPolynomial.T (n.sign * (Multiplicative.toAdd m))),
      Polynomial.monic_X_pow_sub_C _ (Int.natAbs_ne_zero.2 hn), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    have h1 : (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹])
        (LaurentPolynomial.T (n.sign * (Multiplicative.toAdd m))) =
        LaurentPolynomial.T (n * (n.sign * (Multiplicative.toAdd m))) := powBialgHom_T K n _
    rw [h1, LaurentPolynomial.T_pow, sub_eq_zero]
    congr 1
    rw [← Int.sign_mul_self_eq_natAbs]
    ring
  | add x y hx hy => exact RingHom.IsIntegralElem.add _ hx hy
  | smul r x hx =>
    have h : r • x = (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹]) (LaurentPolynomial.C r) * x := by
      rw [show (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹]) (LaurentPolynomial.C r) =
        LaurentPolynomial.C r from powBialgHom_C K n r]
      rw [Algebra.smul_def]
      rfl
    rw [h]
    exact RingHom.IsIntegralElem.mul _ (RingHom.isIntegralElem_map _) hx

/-- For `n ≠ 0` the homomorphism `T ↦ Tⁿ` is finite. -/
theorem powBialgHom_finite {n : ℤ} (hn : n ≠ 0) :
    (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹]).Finite := by
  refine (powBialgHom_isIntegral K hn).to_finite ?_
  refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap K K[T;T⁻¹]) ?_
  have h : (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹]).comp (algebraMap K K[T;T⁻¹]) =
      algebraMap K K[T;T⁻¹] := by
    refine RingHom.ext fun a => ?_
    exact AlgHomClass.commutes (powBialgHom K n) a
  rw [h, RingHom.finiteType_algebraMap]
  exact AddMonoidAlgebra.finiteType_of_fg K ℤ

/-- For `n ≠ 0` the `n`-th power map of the multiplicative group is a finite morphism. -/
theorem isFinite_multiplicativeGroupPow {n : ℤ} (hn : n ≠ 0) :
    IsFinite (multiplicativeGroupPow K n).hom.hom.left := by
  change IsFinite (Spec.map (CommRingCat.ofHom (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹])))
  rw [IsFinite.SpecMap_iff]
  exact powBialgHom_finite K hn

/-- For `n ≠ 0` the `n`-th power map of the multiplicative group is surjective. -/
theorem surjective_multiplicativeGroupPow {n : ℤ} (hn : n ≠ 0) :
    Surjective (multiplicativeGroupPow K n).hom.hom.left := by
  change Surjective (Spec.map (CommRingCat.ofHom (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹])))
  refine ⟨fun x => ?_⟩
  obtain ⟨y, hy⟩ := (powBialgHom_isIntegral K hn).comap_surjective (powBialgHom_injective K hn) x
  exact ⟨y, hy⟩

/-- The multiplicative group is commutative. -/
theorem isCommMonObj_multiplicativeGroupOver : IsCommMonObj (multiplicativeGroupOver K).X :=
  inferInstanceAs
    (IsCommMonObj ((Spec (CommRingCat.of K[T;T⁻¹])).asOver (Spec (CommRingCat.of K))))

/-- The multiplicative group is not finite over `K`: the powers of `T` are linearly
independent. -/
theorem not_isFinite_multiplicativeGroupOver : ¬ IsFinite (multiplicativeGroupOver K).X.hom := by
  intro h
  have h1 : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K K[T;T⁻¹]))) := h
  rw [IsFinite.SpecMap_iff] at h1
  have h2 : Module.Finite K K[T;T⁻¹] := RingHom.finite_algebraMap.1 h1
  have h3 : Finite ℤ := Module.Finite.finite_basis (AddMonoidAlgebra.basis ℤ K)
  exact not_finite ℤ

/-- The scheme `𝔾ₘ` has more than one point: the generic point and the unit. -/
theorem nontrivial_multiplicativeGroupOver : Nontrivial (multiplicativeGroupOver K).X.left := by
  let c : K[T;T⁻¹] →+* K := (Bialgebra.counitAlgHom K K[T;T⁻¹] : K[T;T⁻¹] →+* K)
  have hc : (RingHom.ker c).IsPrime := RingHom.ker_isPrime c
  let p : PrimeSpectrum K[T;T⁻¹] := ⟨RingHom.ker c, hc⟩
  let q : PrimeSpectrum K[T;T⁻¹] := ⟨⊥, Ideal.isPrime_bot⟩
  refine ⟨⟨p, q, fun hpq => ?_⟩⟩
  have h1 : RingHom.ker c = ⊥ := congrArg PrimeSpectrum.asIdeal hpq
  have h2 : LaurentPolynomial.T 1 - 1 ∈ RingHom.ker c := by
    rw [RingHom.mem_ker, map_sub, map_one]
    change Coalgebra.counit (R := K) (LaurentPolynomial.T (1 : ℤ) : K[T;T⁻¹]) - 1 = 0
    rw [sub_eq_zero]
    exact AddMonoidAlgebra.counit_single (R := K) (1 : ℤ) (1 : K)
  rw [h1, Ideal.mem_bot, sub_eq_zero, ← LaurentPolynomial.T_zero] at h2
  have h3 : (1 : ℤ) = 0 := AddMonoidAlgebra.single_left_injective (R := K) one_ne_zero h2
  exact one_ne_zero h3

/-- The unit section `Spec K ⟶ 𝔾ₘ` is not surjective: its source is a single point. -/
theorem not_surjective_unit_multiplicativeGroupOver :
    ¬ Surjective η[(multiplicativeGroupOver K).X].left := by
  intro h
  obtain ⟨p, q, hpq⟩ := (nontrivial_multiplicativeGroupOver K).exists_pair_ne
  obtain ⟨x, rfl⟩ := h.surj p
  obtain ⟨y, rfl⟩ := h.surj q
  have hs : Subsingleton (Spec (CommRingCat.of K)) := inferInstance
  exact hpq (congrArg _ (@Subsingleton.elim _ hs x y))

/-- The Laurent polynomials over a field form a Dedekind domain: they are a localization of
the polynomial ring. -/
theorem isDedekindDomain_laurentPolynomial : IsDedekindDomain K[T;T⁻¹] :=
  IsLocalization.isDedekindDomain K[X] (M := Submonoid.powers (Polynomial.X : K[X]))
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero) K[T;T⁻¹]

/-- For `n ≠ 0` the homomorphism `T ↦ Tⁿ` is flat: it makes the Laurent polynomials a
torsion-free module over a Dedekind domain. -/
theorem powBialgHom_flat {n : ℤ} (hn : n ≠ 0) :
    (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹]).Flat := by
  have hded := isDedekindDomain_laurentPolynomial K
  let alg : Algebra K[T;T⁻¹] K[T;T⁻¹] := (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹]).toAlgebra
  have htf : @Module.IsTorsionFree K[T;T⁻¹] K[T;T⁻¹] _ _ alg.toModule :=
    @Module.IsTorsionFree.comap K[T;T⁻¹] K[T;T⁻¹] K[T;T⁻¹] _ _ _ alg.toModule _ _
      (powBialgHom K n) (fun r hr => IsRegular.of_ne_zero
        ((map_ne_zero_iff _ (powBialgHom_injective K hn)).2 hr.ne_zero)) (fun r m => rfl)
  change @Module.Flat K[T;T⁻¹] K[T;T⁻¹] _ _ alg.toModule
  infer_instance

/-- For `n ≠ 0` the homomorphism `T ↦ Tⁿ` is of finite presentation: it is finite, and the
Laurent polynomials over a field form a noetherian ring. -/
theorem powBialgHom_finitePresentation {n : ℤ} (hn : n ≠ 0) :
    (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹]).FinitePresentation := by
  have hded := isDedekindDomain_laurentPolynomial K
  exact RingHom.FinitePresentation.of_finiteType.1 (powBialgHom_finite K hn).finiteType

/-- For `n ≠ 0` the `n`-th power map of the multiplicative group is flat. -/
theorem flat_multiplicativeGroupPow {n : ℤ} (hn : n ≠ 0) :
    Flat (multiplicativeGroupPow K n).hom.hom.left := by
  change Flat (Spec.map (CommRingCat.ofHom (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹])))
  rw [Flat.SpecMap_iff]
  exact powBialgHom_flat K hn

/-- For `n ≠ 0` the `n`-th power map of the multiplicative group is locally of finite
presentation. -/
theorem locallyOfFinitePresentation_multiplicativeGroupPow {n : ℤ} (hn : n ≠ 0) :
    LocallyOfFinitePresentation (multiplicativeGroupPow K n).hom.hom.left := by
  change LocallyOfFinitePresentation
    (Spec.map (CommRingCat.ofHom (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹])))
  rw [LocallyOfFinitePresentation.SpecMap_iff]
  exact powBialgHom_finitePresentation K hn

/-- The multiplicative group is locally of finite presentation over `K`. -/
theorem locallyOfFinitePresentation_multiplicativeGroupOver :
    LocallyOfFinitePresentation (multiplicativeGroupOver K).X.hom := by
  change LocallyOfFinitePresentation (Spec.map (CommRingCat.ofHom (algebraMap K K[T;T⁻¹])))
  rw [LocallyOfFinitePresentation.SpecMap_iff]
  exact RingHom.FinitePresentation.of_finiteType.1
    (RingHom.finiteType_algebraMap.2 (AddMonoidAlgebra.finiteType_of_fg K ℤ))

/-- The multiplicative group is flat over `K`. -/
theorem flat_multiplicativeGroupOver : Flat (multiplicativeGroupOver K).X.hom := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap K K[T;T⁻¹])))
  infer_instance

/-- The multiplicative group is connected, being irreducible: the Laurent polynomials over a
field form a domain. -/
theorem connectedSpace_multiplicativeGroupOver :
    ConnectedSpace (multiplicativeGroupOver K).X.left := by
  change ConnectedSpace (Spec (CommRingCat.of K[T;T⁻¹]))
  infer_instance

/-- The homomorphisms `T ↦ Tⁿ` compose by multiplying the exponents. -/
theorem powBialgHom_comp (m n : ℤ) :
    (powBialgHom K m).comp (powBialgHom K n) = powBialgHom K (m * n) := by
  refine BialgHom.coe_toAlgHom_injective ?_
  refine AddMonoidAlgebra.algHom_ext (R := K) (A := K) (B := K[T;T⁻¹]) (M := ℤ) (fun k => ?_)
    (Subsingleton.elim _ _)
  change powBialgHom K m (powBialgHom K n (LaurentPolynomial.T k)) =
    powBialgHom K (m * n) (LaurentPolynomial.T k)
  rw [powBialgHom_T, powBialgHom_T, powBialgHom_T, mul_assoc]

/-- The power maps of the multiplicative group compose by multiplying the exponents. -/
theorem multiplicativeGroupPow_comp (m n : ℤ) :
    multiplicativeGroupPow K m ≫ multiplicativeGroupPow K n = multiplicativeGroupPow K (m * n) := by
  refine ((hopfSpec (CommRingCat.of K)).map_comp (CommHopfAlgCat.ofHom (powBialgHom K m)).op
    (CommHopfAlgCat.ofHom (powBialgHom K n)).op).symm.trans ?_
  rw [← op_comp, ← CommHopfAlgCat.ofHom_comp, powBialgHom_comp]
  rfl

/-- The first power map of the multiplicative group is the identity. -/
theorem multiplicativeGroupPow_one :
    multiplicativeGroupPow K 1 = 𝟙 (multiplicativeGroupOver K) := by
  have h : powBialgHom K 1 = BialgHom.id K K[T;T⁻¹] := by
    refine BialgHom.coe_toAlgHom_injective ?_
    refine AddMonoidAlgebra.algHom_ext (R := K) (A := K) (B := K[T;T⁻¹]) (M := ℤ) (fun k => ?_)
      (Subsingleton.elim _ _)
    change powBialgHom K 1 (LaurentPolynomial.T k) = LaurentPolynomial.T k
    rw [powBialgHom_T, one_mul]
  refine Eq.trans ?_ ((hopfSpec (CommRingCat.of K)).map_id _)
  change (hopfSpec (CommRingCat.of K)).map (CommHopfAlgCat.ofHom (powBialgHom K 1)).op = _
  rw [h]
  rfl

/-- The inversion `x ↦ x⁻¹` of the multiplicative group is an isomorphism: it is its own
inverse. -/
theorem isIso_multiplicativeGroupPow_neg_one : IsIso (multiplicativeGroupPow K (-1)) := by
  have h : multiplicativeGroupPow K (-1) ≫ multiplicativeGroupPow K (-1) = 𝟙 _ := by
    rw [multiplicativeGroupPow_comp, ← multiplicativeGroupPow_one]
    norm_num
  exact ⟨⟨multiplicativeGroupPow K (-1), h, h⟩⟩

variable {K}

/-- Evaluation of Laurent polynomials at a unit `u` of `K`: the `K`-algebra homomorphism
`K[T, T⁻¹] → K` with `T ↦ u`. -/
noncomputable def evalUnit (u : Kˣ) : K[T;T⁻¹] →ₐ[K] K :=
  AddMonoidAlgebra.lift K K ℤ ((Units.coeHom K).comp (zpowersHom Kˣ u))

/-- Evaluation at `u` sends `T^m` to `u^m`. -/
theorem evalUnit_T (u : Kˣ) (m : ℤ) :
    evalUnit u (LaurentPolynomial.T m) = ((u ^ m : Kˣ) : K) := by
  change AddMonoidAlgebra.lift K K ℤ ((Units.coeHom K).comp (zpowersHom Kˣ u))
    (AddMonoidAlgebra.single m 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- Evaluation at `u` after `T ↦ Tⁿ` is evaluation at `uⁿ`. -/
theorem evalUnit_comp_powBialgHom (u : Kˣ) (n : ℤ) :
    (evalUnit u).comp (powBialgHom K n : K[T;T⁻¹] →ₐ[K] K[T;T⁻¹]) = evalUnit (u ^ n) := by
  refine AddMonoidAlgebra.algHom_ext (R := K) (A := K) (B := K) (M := ℤ) (fun m => ?_)
    (Subsingleton.elim _ _)
  change evalUnit u (powBialgHom K n (LaurentPolynomial.T m)) =
    evalUnit (u ^ n) (LaurentPolynomial.T m)
  rw [powBialgHom_T, evalUnit_T, evalUnit_T, ← zpow_mul]

/-- The point of the multiplicative group with values in `K` given by a unit `u` of `K`. -/
noncomputable def unitPoint (u : Kˣ) :
    (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) ⟶ (multiplicativeGroupOver K).X :=
  Spec.mapMulEquiv (WithConv.toConv (evalUnit u))

/-- The `n`-th power map sends the point `u` to the point `uⁿ`. -/
theorem unitPoint_comp_multiplicativeGroupPow (u : Kˣ) (n : ℤ) :
    unitPoint u ≫ (multiplicativeGroupPow K n).hom.hom = unitPoint (u ^ n) := by
  ext : 1
  change Spec.map (CommRingCat.ofHom (evalUnit u).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (powBialgHom K n : K[T;T⁻¹] →+* K[T;T⁻¹])) =
    Spec.map (CommRingCat.ofHom (evalUnit (u ^ n)).toRingHom)
  rw [← Spec.map_comp, ← evalUnit_comp_powBialgHom]
  rfl

/-- Distinct units give distinct points. -/
theorem unitPoint_injective : Function.Injective (unitPoint (K := K)) := by
  intro u v h
  have h1 : evalUnit u = evalUnit v :=
    WithConv.toConv_injective
      ((Spec.mapMulEquiv (R := K) (S := K[T;T⁻¹]) (T := K)).injective h)
  have h2 := congrArg (fun f : K[T;T⁻¹] →ₐ[K] K => f (LaurentPolynomial.T 1)) h1
  simp only [evalUnit_T, zpow_one] at h2
  exact Units.ext h2

/-- The point given by the unit `1` of `K` is the unit of the group of points of the
multiplicative group with values in `K`. -/
theorem unitPoint_one : unitPoint (1 : Kˣ) = 1 := by
  have h : WithConv.toConv (evalUnit (1 : Kˣ)) = 1 := by
    refine WithConv.ofConv_injective ?_
    refine AddMonoidAlgebra.algHom_ext (R := K) (A := K) (B := K) (M := ℤ) (fun m => ?_)
      (Subsingleton.elim _ _)
    change evalUnit (1 : Kˣ) (LaurentPolynomial.T m) =
      algebraMap K K (Coalgebra.counit (R := K) (LaurentPolynomial.T m : K[T;T⁻¹]))
    rw [evalUnit_T, one_zpow, Units.val_one]
    exact (AddMonoidAlgebra.counit_single (R := K) m (1 : K)).symm
  exact (congrArg (Spec.mapMulEquiv (R := K) (S := K[T;T⁻¹]) (T := K)) h).trans
    (map_one (Spec.mapMulEquiv (R := K) (S := K[T;T⁻¹]) (T := K)))

end AlgebraicGeometry.GroupScheme
