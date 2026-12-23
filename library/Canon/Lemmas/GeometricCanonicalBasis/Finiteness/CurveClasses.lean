/-
Finiteness of the cohomology of roots of unity of an affine curve.
-/
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Extension
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.BoundedClasses
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.Kummer
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.Ultrapower
import Canon.Lemmas.StatementNotions.EtaleCohomology.Curve.Torsion

/-!
# Finiteness of the first cohomology of a curve

The first cohomology of roots of unity of an affine curve over an algebraically closed field is
finite. By Kummer theory its classes are functions that generate powers of ideals, and all these lie
in one finite-dimensional space up to powers. If infinitely many were different, their ultraproduct
would be a class over a larger field, which comes from the given one by rigidity; so infinitely many
would be equal.
-/

universe u

open Polynomial TensorProduct Algebra.TensorProduct StatementNotions.EtaleCohomology

namespace ComparisonTheorems.GeometricCanonicalBasis

section Extension

variable (K K' A : Type u) [Field K] [Field K'] [Algebra K K'] [CommRing A] [Algebra K A]

/-- Over an algebraically closed field the extension of the constants of a domain is a domain. -/
lemma isDomain_tensorProduct [IsAlgClosed K] [IsDomain A] : IsDomain (K' ⊗[K] A) := by
  have := CurveField.Descent.isDomain_tensorProduct K (FractionRing A) K'
  let φ : K' ⊗[K] A →ₐ[K'] K' ⊗[K] FractionRing A :=
    Algebra.TensorProduct.map (.id K' K') (IsScalarTower.toAlgHom K A (FractionRing A))
  have hφ : Function.Injective φ := Module.Flat.lTensor_preserves_injective_linearMap (M := K')
    (IsScalarTower.toAlgHom K A (FractionRing A)).toLinearMap
    (IsFractionRing.injective A (FractionRing A))
  exact hφ.isDomain φ.toRingHom

attribute [local instance] Polynomial.algebra

/-- The extension of the constants of a curve over the line is a curve over the line. -/
lemma exists_etale_polynomial [Algebra K[X] A] [IsScalarTower K K[X] A] [Algebra.Etale K[X] A] :
    ∃ _ : Algebra K'[X] (K' ⊗[K] A), IsScalarTower K' K'[X] (K' ⊗[K] A) ∧
      Algebra.Etale K'[X] (K' ⊗[K] A) := by
  let e := Algebra.IsPushout.cancelBaseChangeAlg K K' K[X] K'[X] A
  let : Algebra K'[X] (K' ⊗[K] A) :=
    (e.toRingHom.comp (algebraMap K'[X] (K'[X] ⊗[K[X]] A))).toAlgebra
  exact ⟨inferInstance, .of_algebraMap_eq fun v ↦ (e.commutes v).symm,
    .of_equiv { e with commutes' := fun _ ↦ rfl }⟩

end Extension

variable {k : Type u} [CommRing k] (J : UnitsResolution k) {K A : Type u} [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra k A] [Algebra K A] [Algebra K[X] A] [IsScalarTower K K[X] A]
  [Algebra.Etale K[X] A] {N : ℕ}

include K in
variable (K) in
/-- The first cohomology of units of the field of functions of a curve over the line vanishes. -/
lemma exists_d_eq_fractionRing_of_etale [IsDomain A] (a : J.obj 1 (FractionRing A))
    (ha : J.d 1 (FractionRing A) a = 0) : ∃ b, J.d 0 (FractionRing A) b = a := by
  have : IsDedekindDomain A := isDedekindDomain_of_formallyUnramified K[X] A
  have : Algebra.FiniteType K A := .trans (S := K[X]) inferInstance inferInstance
  have := CurveTorsor.isCurveField_of_isDedekindDomain (k := K) (FractionRing A)
    (not_isField_of_etale_polynomial K A)
  exact J.exists_d_eq_of_isAlgebraic K (FractionRing A) ha

variable [IsDedekindDomain A]

/-- If `f g ^ N = x h ^ N` and `f` generates the `N`-th power of an ideal, so does `x`. -/
lemma exists_pow_eq_span_of_mul_pow_eq (hN0 : N ≠ 0) {f x g h : A} (hh : h ≠ 0)
    (hf : ∃ I : Ideal A, I ^ N = Ideal.span {f}) (hx : f * g ^ N = x * h ^ N) :
    ∃ I : Ideal A, I ^ N = Ideal.span {x} := by
  obtain ⟨I, hI⟩ := hf
  have h1 : (I * Ideal.span {g}) ^ N = Ideal.span {x} * Ideal.span {h} ^ N := by
    rw [mul_pow, hI, Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, hx,
      Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  obtain ⟨L, hL⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd hN0).1 (Dvd.intro_left _ h1.symm)
  refine ⟨L, mul_right_cancel₀ (b := Ideal.span {h} ^ N) (pow_ne_zero N ?_) ?_⟩
  · rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  · rw [← h1, hL, mul_pow, mul_comm]

variable (K A) in
/-- The classes of roots of unity of a curve belong to functions in one finite-dimensional space. -/
lemma exists_isKummerClass_sum (hN0 : N ≠ 0) : ∃ (n : ℕ) (v : Fin n → A), ∀ a : J.obj 1 A,
    N • a = 0 → J.d 1 A a = 0 → ∃ (c : Fin n → K) (w : (FractionRing A)ˣ),
      w = algebraMap A (FractionRing A) (∑ j, c j • v j) ∧
      (∃ I : Ideal A, I ^ N = Ideal.span {∑ j, c j • v j}) ∧
      IsKummerClass J (FractionRing A) N a w := by
  obtain ⟨n, v, hv⟩ := exists_bounded_classes K A hN0
  refine ⟨n, v, fun a hNa ha ↦ ?_⟩
  let F := FractionRing A
  obtain ⟨f, I, w, hw, hI, h⟩ :=
    exists_isKummerClass (F := F) (exists_d_eq_fractionRing_of_etale J K) hN0 hNa ha
  have hf : f ≠ 0 := fun h0 ↦ w.ne_zero (by rw [hw, h0, map_zero])
  obtain ⟨x, y, c, hx, hy, hc⟩ := hv f hf ⟨I, hI⟩
  have hinj := IsFractionRing.injective A F
  let γ : Fˣ := Units.mk0 (algebraMap A F x) ((map_ne_zero_iff _ hinj).2 hx)
  let δ : Fˣ := Units.mk0 (algebraMap A F y) ((map_ne_zero_iff _ hinj).2 hy)
  refine ⟨c, w * (γ * δ⁻¹) ^ N, ?_, exists_pow_eq_span_of_mul_pow_eq hN0 hy ⟨I, hI⟩ hc,
    by simpa using h.add (isKummerClass_zero_pow (γ * δ⁻¹))⟩
  refine mul_right_cancel₀ (b := (δ ^ N : F)) (pow_ne_zero N δ.ne_zero) ?_
  have h1 : w * (γ * δ⁻¹) ^ N * δ ^ N = w * γ ^ N := by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel_right]
  have h2 : ((w * (γ * δ⁻¹) ^ N : Fˣ) : F) * δ ^ N = w * γ ^ N := by
    simpa using congrArg Units.val h1
  rw [h2, hw]
  exact (by simpa only [map_mul, map_pow] using congrArg (algebraMap A F) hc :
    algebraMap A F f * algebraMap A F x ^ N = algebraMap A F _ * algebraMap A F y ^ N)

variable [Algebra k K] [IsScalarTower k K A]

/-- **The first cohomology of roots of unity of an affine curve is finite**, if it does not change
under extensions of the algebraically closed field of constants. -/
theorem exists_finset_isTorsionBoundary_sub (hN : (N : K) ≠ 0)
    (hrig : ∀ (K' : Type u) [Field K'] [IsAlgClosed K'] [Algebra K K'] [Algebra k K']
      [IsScalarTower k K K'],
      J.IsTorsionEquiv N ((includeRight : A →ₐ[K] K' ⊗[K] A).restrictScalars k)) :
    ∃ s : Finset (J.obj 1 A), ∀ a, N • a = 0 → J.d 1 A a = 0 →
      ∃ b ∈ s, J.IsTorsionBoundary N 1 (a - b) := by
  by_contra! h
  have hN0 : N ≠ 0 := fun h ↦ hN (by rw [h, Nat.cast_zero])
  obtain ⟨a, ha, hab⟩ := exists_seq_of_forall_finset_exists
    (fun a : J.obj 1 A ↦ N • a = 0 ∧ J.d 1 A a = 0)
    (fun b a ↦ ¬ J.IsTorsionBoundary N 1 (a - b)) fun s _ ↦ by
      obtain ⟨a, h1, h2, h3⟩ := h s
      exact ⟨a, ⟨h1, h2⟩, h3⟩
  obtain ⟨n, v, hv⟩ := exists_isKummerClass_sum J K A hN0
  choose c w hw hI hK using fun i ↦ hv (a i) (ha i).1 (ha i).2
  let F := FractionRing A
  obtain ⟨K', _, _, _, f, hf, ⟨I, hI⟩, hlim⟩ := exists_ultraproduct_class N v c
    (fun i h0 ↦ (w i).ne_zero (by rw [hw, h0, map_zero])) hI
  let : Algebra k K' := Algebra.compHom K' (algebraMap k K)
  have : IsScalarTower k K K' := .of_algebraMap_eq' rfl
  obtain ⟨_, _, _⟩ := exists_etale_polynomial K K' A
  have := isDomain_tensorProduct K K' A
  have : IsDedekindDomain (K' ⊗[K] A) := isDedekindDomain_of_formallyUnramified K'[X] _
  let F' := FractionRing (K' ⊗[K] A)
  have hinj := IsFractionRing.injective (K' ⊗[K] A) F'
  -- the ultraproduct has a class, which comes from a class over `A`
  obtain ⟨b, hNb, hb, hbK⟩ := exists_isKummerClass_of_pow_eq_span (J := J) (F := F') hN0
    (f := Units.mk0 (algebraMap _ F' f) ((map_ne_zero_iff _ hinj).2 hf)) hI rfl
  obtain ⟨a₀, hNa₀, ha₀, r, hNr, hr⟩ := (hrig K').surjective 1 b hNb hb
  obtain ⟨f₀, -, w₀, hw₀, -, hK₀⟩ :=
    exists_isKummerClass (F := F) (exists_d_eq_fractionRing_of_etale J K) hN0 hNa₀ ha₀
  let φ : A →ₐ[k] K' ⊗[K] A := (includeRight : A →ₐ[K] K' ⊗[K] A).restrictScalars k
  have hφ : Function.Injective ((IsScalarTower.toAlgHom k (K' ⊗[K] A) F').comp φ) :=
    hinj.comp (includeRight_injective (algebraMap K K').injective)
  let ψ : F →ₐ[k] F' := IsFractionRing.liftAlgHom hφ
  have hψ (x : A) : ψ (algebraMap A F x) = algebraMap _ F' ((1 : K') ⊗ₜ[K] x) :=
    IsFractionRing.lift_algebraMap hφ x
  obtain ⟨g, hg⟩ := (hr.symm ▸ hbK.sub (hK₀.map φ ψ (AlgHom.ext hψ)) : IsKummerClass J F' N
    (J.d 0 _ r) _).exists_pow_eq hNr
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := K' ⊗[K] A) (g : F')
  have hyF : algebraMap _ F' y ≠ 0 := (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hy)
  have hgf : (g : F') ^ N * algebraMap _ F' ((1 : K') ⊗ₜ[K] f₀) = algebraMap _ F' f := by
    have h := congrArg Units.val (eq_div_iff_mul_eq'.1 hg)
    rwa [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe, hw₀, hψ] at h
  -- so infinitely many of the classes are equal
  have hinf := hlim f₀ y x (nonZeroDivisors.ne_zero hy)
    (fun h ↦ g.ne_zero (by rw [← hxy, h, map_zero, zero_div])) (hinj (by
      rw [map_mul, map_mul, map_pow, map_pow, ← hgf, mul_right_comm, ← mul_pow, ← hxy,
        div_mul_cancel₀ _ hyF, mul_comm]))
  have key (i : ℕ) (hi : ∃ g h : A, g ≠ 0 ∧ h ≠ 0 ∧ (∑ j, c i j • v j) * g ^ N = f₀ * h ^ N) :
      J.IsTorsionBoundary N 1 (a i - a₀) := by
    obtain ⟨g, h, hg, hh, hgh⟩ := hi
    have hinj := IsFractionRing.injective A F
    let γ : Fˣ := Units.mk0 (algebraMap A F g) ((map_ne_zero_iff _ hinj).2 hg)
    let δ : Fˣ := Units.mk0 (algebraMap A F h) ((map_ne_zero_iff _ hinj).2 hh)
    have hγδ : w i / w₀ = (δ / γ) ^ N := by
      rw [div_pow, div_eq_div_iff_mul_eq_mul]
      refine Units.ext ?_
      rw [Units.val_mul, Units.val_mul, hw, hw₀, mul_comm ((δ ^ N : Fˣ) : F)]
      exact (by simpa only [map_mul, map_pow] using congrArg (algebraMap A F) hgh :
        algebraMap A F _ * algebraMap A F g ^ N = algebraMap A F f₀ * algebraMap A F h ^ N)
    exact (hγδ ▸ (hK i).sub hK₀).exists_torsion_d_eq hN0
      (by simpa using hN.isUnit.map (algebraMap K A)) (by rw [smul_sub, (ha i).1, hNa₀, sub_zero])
      (by rw [map_sub, (ha i).2, ha₀, sub_zero])
  obtain ⟨i, hi⟩ := hinf.nonempty
  obtain ⟨j, hj, hij⟩ := hinf.exists_gt i
  exact hab i j hij (by simpa using (key j hj).sub (key i hi))

end ComparisonTheorems.GeometricCanonicalBasis
