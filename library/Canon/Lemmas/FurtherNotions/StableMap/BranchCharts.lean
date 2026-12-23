import Canon.Lemmas.FurtherNotions.StableMap.AxesChart
import Canon.Lemmas.FurtherNotions.StableMap.SquareRootEtale
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# Local structure of the double covers of a line

The double cover of the line that is branched over the zeros of a polynomial is étale locally given
by the square root of a power of the coordinate. It has étale charts to the union of the axes over
the zeros of order at most two, and over no other ones.

## Main results

* `FurtherNotions.StableMap.hasAxesChart_sqrt`
-/

open CategoryTheory AlgebraicGeometry Polynomial
open scoped QuadraticAlgebra

namespace FurtherNotions.StableMap

/-- Two is invertible in algebras over the complex numbers. -/
theorem inv_two_mul (B : Type) [CommRing B] [Algebra ℂ B] : algebraMap ℂ B 2⁻¹ * 2 = 1 := by
  rw [← map_ofNat (algebraMap ℂ B) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]

/-- Maps of algebras inverse to each other are étale. -/
theorem etale_of_comp_eq_id {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (g : B →ₐ[ℂ] A) (h : f.comp g = .id ℂ B) (h' : g.comp f = .id ℂ A) :
    f.toRingHom.Etale :=
  .of_bijective (AlgEquiv.ofAlgHom f g h h').bijective

/-- The square root of the coordinate of a line is the coordinate of a line. -/
theorem etale_sqrt_one : (MvPolynomial.aeval (R := ℂ) fun _ : Fin 1 =>
    (ω : SqrtAlgebra ℂ[X] (X ^ 1))).toRingHom.Etale := by
  refine etale_of_comp_eq_id _ (SqrtAlgebra.lift (Polynomial.aeval (MvPolynomial.X 0 ^ 2))
    (MvPolynomial.X 0) (by simp)) (SqrtAlgebra.hom_ext (fun p => ?_) ?_)
    (MvPolynomial.algHom_ext fun i => ?_)
  · have : ((MvPolynomial.aeval (R := ℂ) fun _ : Fin 1 => (ω : SqrtAlgebra ℂ[X] (X ^ 1))).comp
        (Polynomial.aeval (MvPolynomial.X 0 ^ 2))) = IsScalarTower.toAlgHom ℂ ℂ[X] _ :=
      Polynomial.algHom_ext (by simp [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap])
    rw [AlgHom.comp_apply, SqrtAlgebra.lift_algebraMap]
    exact DFunLike.congr_fun this p
  · rw [AlgHom.comp_apply, SqrtAlgebra.lift_omega]
    simp
  · rw [AlgHom.comp_apply, MvPolynomial.aeval_X, SqrtAlgebra.lift_omega, Subsingleton.elim i 0]
    rfl

/-- For the square root `ω` of `X ^ 2`, the product of `ω - X` and `ω + X` is zero. -/
theorem axes_mul_eq_zero : (ω - algebraMap ℂ[X] _ X : SqrtAlgebra ℂ[X] (X ^ 2)) *
    (ω + algebraMap ℂ[X] _ X) = 0 := by
  ext <;> simp [pow_two]

/-- The square root of the square of the coordinate of a line is the union of two lines. -/
theorem etale_sqrt_two : (axesPoint _ _ axes_mul_eq_zero).toRingHom.Etale := by
  let c : AxesRing := algebraMap ℂ AxesRing 2⁻¹
  let g : SqrtAlgebra ℂ[X] (X ^ 2) →ₐ[ℂ] AxesRing :=
    SqrtAlgebra.lift (Polynomial.aeval (c * (axesCoord 1 - axesCoord 0)))
    (c * (axesCoord 0 + axesCoord 1)) (by
      rw [map_pow, aeval_X]
      linear_combination (4 * c ^ 2) * axesCoord_mul)
  have hX : g (algebraMap ℂ[X] _ X) = c * (axesCoord 1 - axesCoord 0) := by
    rw [SqrtAlgebra.lift_algebraMap, aeval_X]
  have hω : g ω = c * (axesCoord 0 + axesCoord 1) := SqrtAlgebra.lift_omega ..
  refine etale_of_comp_eq_id _ g (SqrtAlgebra.hom_ext (fun p => ?_) ?_)
    (axesHom_ext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · have : ((axesPoint _ _ axes_mul_eq_zero).comp g).comp (IsScalarTower.toAlgHom ℂ ℂ[X] _) =
        IsScalarTower.toAlgHom ℂ ℂ[X] _ := by
      refine Polynomial.algHom_ext ?_
      change axesPoint _ _ axes_mul_eq_zero (g (algebraMap ℂ[X] _ X)) = algebraMap ℂ[X] _ X
      rw [hX, map_mul, map_sub, axesPoint_zero, axesPoint_one, AlgHom.commutes]
      linear_combination algebraMap ℂ[X] _ X * inv_two_mul (SqrtAlgebra ℂ[X] (X ^ 2))
    exact DFunLike.congr_fun this p
  · rw [AlgHom.comp_apply, hω, map_mul, map_add, axesPoint_zero, axesPoint_one, AlgHom.commutes]
    change _ = ω
    linear_combination ω * inv_two_mul (SqrtAlgebra ℂ[X] (X ^ 2))
  · rw [AlgHom.comp_apply, axesPoint_zero, map_sub, hX, hω]
    change _ = axesCoord 0
    linear_combination axesCoord 0 * inv_two_mul AxesRing
  · rw [AlgHom.comp_apply, axesPoint_one, map_add, hX, hω]
    change _ = axesCoord 1
    linear_combination axesCoord 1 * inv_two_mul AxesRing

/-- The square root of a power of the coordinate has charts to the union of the axes if the exponent
is at most two, and so has any algebra étale over it. -/
theorem hasAxesChart_sqrt_pow {n : ℕ} (hn : n ≤ 2) {B : Type} [CommRing B] [Algebra ℂ B]
    (f : SqrtAlgebra ℂ[X] (X ^ n) →ₐ[ℂ] B) (hf : f.toRingHom.Etale) (y : Spec (.of B)) :
    HasAxesChart (Spec.map (CommRingCat.ofHom (algebraMap ℂ B))) y := by
  have hcomp {P : Type} [CommRing P] [Algebra ℂ P] (g : P →ₐ[ℂ] SqrtAlgebra ℂ[X] (X ^ n))
      (hg : g.toRingHom.Etale) : (f.comp g).toRingHom.Etale :=
    RingHom.Etale.stableUnderComposition _ _ hg hf
  interval_cases n
  · have h := SqrtAlgebra.etale (P := ℂ[X]) (c := X ^ 0)
      (.of_mul_eq_one_right _ (inv_two_mul _)) (by simp)
    exact hasAxesChart_of_etale _ (hcomp ((IsScalarTower.toAlgHom ℂ ℂ[X] _).comp
      (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toAlgHom) (RingHom.Etale.stableUnderComposition _ _
        (.of_bijective (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).bijective)
        (RingHom.etale_algebraMap.2 h))) y
  · exact hasAxesChart_of_etale _ (hcomp _ etale_sqrt_one) y
  · refine ⟨Spec (.of B), 𝟙 _, Spec.map (CommRingCat.ofHom (f.comp
      (axesPoint _ _ axes_mul_eq_zero)).toRingHom), inferInstance,
      (HasRingHomProperty.Spec_iff (P := @Etale)).2 (hcomp _ etale_sqrt_two), ⟨y, rfl⟩, ?_⟩
    rw [Category.id_comp, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun c => ?_))
    exact ((f.comp (axesPoint _ _ axes_mul_eq_zero)).commutes c).symm

/-- Near a point over which the polynomial is the power of a coordinate up to a function without
zero. -/
theorem hasAxesChart_sqrt_mul {b c : ℂ[X]} {a : ℂ} {n : ℕ} (hn : n ≤ 2)
    (hb : b = (X - C a) ^ n * c) (y : Spec (.of (SqrtAlgebra ℂ[X] b)))
    (hy : algebraMap ℂ[X] _ c ∉ y.asIdeal) :
    HasAxesChart (Spec.map (CommRingCat.ofHom (algebraMap ℂ (SqrtAlgebra ℂ[X] b)))) y := by
  let L := Localization.Away c
  let Q := SqrtAlgebra L (algebraMap _ L c)
  have hc : IsUnit (algebraMap _ L c) := IsLocalization.Away.algebraMap_isUnit c
  let q : ℂ[X] →ₐ[ℂ] Q := (IsScalarTower.toAlgHom ℂ L Q).comp (IsScalarTower.toAlgHom ℂ ℂ[X] L)
  have hq : q.toRingHom.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.etale_algebraMap.2 (.of_isLocalizationAway c))
    (RingHom.etale_algebraMap.2 (SqrtAlgebra.etale (.of_mul_eq_one_right _ (inv_two_mul _)) hc))
  have hω : q c = (ω : Q) ^ 2 := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero]
    rfl
  have hωu : IsUnit (ω : Q) := (isUnit_pow_iff two_ne_zero).1 (hω ▸ hc.map (algebraMap L Q))
  have hf : q b = q (X - C a) ^ n * ω ^ 2 := by rw [hb, map_mul, map_pow, hω]
  obtain ⟨z, rfl⟩ : ∃ z, Spec.map (CommRingCat.ofHom (SqrtAlgebra.map q hf).toRingHom) z = y := by
    have hv : PrimeSpectrum.comap (algebraMap ℂ[X] (SqrtAlgebra ℂ[X] b)) y ∈
        Set.range (PrimeSpectrum.comap (algebraMap ℂ[X] L)) :=
      (PrimeSpectrum.localization_away_comap_range L c).ge hy
    obtain ⟨v, hv⟩ := hv
    have := PrimeSpectrum.nonempty_iff_nontrivial.1 ⟨v⟩
    obtain ⟨t, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := Q) v
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
      (isPullback_SpecMap_of_isPushout _ _ _ _ (SqrtAlgebra.isPushout_map q hf hωu)) y t hv.symm
    exact ⟨z, hz⟩
  let τ (d : ℂ) : ℂ[X] →ₐ[ℂ] ℂ[X] := aeval (X - C d)
  have hτ (d : ℂ) : (τ (-d)).comp (τ d) = .id ℂ _ := Polynomial.algHom_ext (by simp [τ])
  have hτ' : (τ a).toRingHom.Etale := etale_of_comp_eq_id _ (τ (-a)) (by simpa using hτ (-a)) (hτ a)
  have hg : q.comp (τ a) (X ^ n) = q (X - C a) ^ n * 1 ^ 2 := by simp [τ]
  have : Etale (Spec.map (CommRingCat.ofHom (SqrtAlgebra.map q hf).toRingHom)) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).2 (SqrtAlgebra.etale_map q hq hf hωu)
  refine HasAxesChart.map _ ?_
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  erw [(SqrtAlgebra.map q hf).comp_algebraMap]
  exact hasAxesChart_sqrt_pow hn _ (SqrtAlgebra.etale_map _
    (RingHom.Etale.stableUnderComposition _ _ hτ' hq) hg isUnit_one) z

/-- **The double cover of a line has étale charts to the union of the axes if the zeros of the
polynomial over which it branches are of order at most two.** -/
theorem hasAxesChart_sqrt {b : ℂ[X]} (hb : b ≠ 0) (h : ∀ a, b.rootMultiplicity a ≤ 2)
    (y : Spec (.of (SqrtAlgebra ℂ[X] b))) :
    HasAxesChart (Spec.map (CommRingCat.ofHom (algebraMap ℂ (SqrtAlgebra ℂ[X] b)))) y := by
  choose c hc hdvd using fun a => b.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hb a
  by_contra! hy
  let v := y.asIdeal.comap (algebraMap ℂ[X] (SqrtAlgebra ℂ[X] b))
  have hv (a) : c a ∈ v := by_contra fun ha => hy (hasAxesChart_sqrt_mul (h a) (hc a) y ha)
  have hp : v.IsPrime := y.isPrime.comap _
  obtain ⟨a, ha⟩ : ∃ a, X - C a ∈ v := by
    have h0 := hv 0
    have hne : c 0 ≠ 0 := fun h0 => hdvd 0 (h0 ▸ dvd_zero _)
    rw [(IsAlgClosed.splits (c 0)).eq_prod_roots] at h0
    have h1 := (hp.mem_or_mem h0).resolve_left fun h1 => hp.ne_top (Ideal.eq_top_of_isUnit_mem _ h1
      (isUnit_C.2 (IsUnit.mk0 _ (leadingCoeff_ne_zero.2 hne))))
    obtain ⟨_, hq, h2⟩ := (hp.multiset_prod_mem_iff_exists_mem _).1 h1
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hq
    exact ⟨a, h2⟩
  obtain ⟨s, t, hst⟩ := (irreducible_X_sub_C a).coprime_iff_not_dvd.2 (hdvd a)
  exact hp.ne_top ((Ideal.eq_top_iff_one _).2
    (hst ▸ add_mem (v.mul_mem_left s ha) (v.mul_mem_left t (hv a))))

end FurtherNotions.StableMap
