/-
Classes of roots of unity over a normal domain and elements of its field of fractions.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Kummer

/-!
# Kummer classes

Let `R` be a domain with field of fractions `F` and `J` a resolution of the functor of units. A
class of `H¹(J[N](R))`, the first cohomology of `N`-th roots of unity, belongs to an element `f` of
`F`, unique up to `N`-th powers, if all classes of `H¹(J(F))` vanish (`IsKummerClass`). The elements
that occur are those that generate the `N`-th power of an ideal.

## Main results

* `exists_isKummerClass`: every class belongs to an element that generates the `N`-th power of an
  ideal.
* `exists_isKummerClass_of_pow_eq_span`: over a Dedekind domain all these elements occur.
* `IsKummerClass.exists_torsion_d_eq`: over a normal domain only the class zero belongs to an `N`-th
  power.
* `IsKummerClass.exists_pow_eq`: the class zero belongs to `N`-th powers only.
-/

universe u

open TensorProduct Algebra.TensorProduct StatementNotions.EtaleCohomology
  StatementNotions.EtaleCohomology.UnitsResolution

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {k : Type u} [CommRing k] (J : UnitsResolution k) {R : Type u} [CommRing R] [Algebra k R]
  (F : Type u) [Field F] [Algebra k F] [Algebra R F] [IsScalarTower k R F] (N : ℕ)

/-- Over the field `F` the class `-a` is the differential of an `N`-th part of `f`. -/
def IsKummerClass (a : J.obj 1 R) (f : Fˣ) : Prop :=
  ∃ b : J.obj 0 F, J.d 0 F b + J.map 1 (IsScalarTower.toAlgHom k R F) a = 0 ∧
    N • b = J.ε F (.ofMul f)

variable {J F N} {a a' : J.obj 1 R} {f f' : Fˣ}

namespace IsKummerClass

/-- The sum of two classes belongs to the product. -/
lemma add (h : IsKummerClass J F N a f) (h' : IsKummerClass J F N a' f') :
    IsKummerClass J F N (a + a') (f * f') := by
  obtain ⟨b, hb, hf⟩ := h
  obtain ⟨b', hb', hf'⟩ := h'
  refine ⟨b + b', ?_, by rw [smul_add, hf, hf', ofMul_mul, map_add]⟩
  rw [map_add, map_add, add_add_add_comm, hb, hb', add_zero]

/-- The difference of two classes belongs to the quotient. -/
lemma sub (h : IsKummerClass J F N a f) (h' : IsKummerClass J F N a' f') :
    IsKummerClass J F N (a - a') (f / f') := by
  obtain ⟨b, hb, hf⟩ := h
  obtain ⟨b', hb', hf'⟩ := h'
  refine ⟨b - b', ?_, by rw [smul_sub, hf, hf', ofMul_div, map_sub]⟩
  rw [map_sub, map_sub, sub_add_sub_comm, hb, hb', sub_zero]

/-- Homomorphisms of domains keep the relation between classes and functions. -/
lemma map {R' F' : Type u} [CommRing R'] [Algebra k R'] [Field F'] [Algebra k F'] [Algebra R' F']
    [IsScalarTower k R' F'] (h : IsKummerClass J F N a f) (φ : R →ₐ[k] R') (ψ : F →ₐ[k] F')
    (hφ : ψ.comp (IsScalarTower.toAlgHom k R F) = (IsScalarTower.toAlgHom k R' F').comp φ) :
    IsKummerClass J F' N (J.map 1 φ a) (Units.map (ψ : F →* F') f) := by
  obtain ⟨b, hb, hf⟩ := h
  refine ⟨J.map 0 ψ b, ?_, by rw [← map_nsmul, hf, J.map_ε]⟩
  rw [J.d_map, ← J.map_comp, ← hφ, J.map_comp, ← map_add, hb, map_zero]

/-- The class zero belongs to `N`-th powers only. -/
lemma exists_pow_eq {r : J.obj 0 R} (hr : N • r = 0) (h : IsKummerClass J F N (J.d 0 R r) f) :
    ∃ g, g ^ N = f := by
  obtain ⟨b, hb, hf⟩ := h
  obtain ⟨g, hg⟩ := (J.d_eq_zero_iff (b + J.map 0 (IsScalarTower.toAlgHom k R F) r)).1
    (by rw [map_add, J.d_map, hb])
  refine ⟨g.toMul, Additive.ofMul.injective (J.ε_injective F ?_)⟩
  rw [ofMul_pow, ofMul_toMul, map_nsmul, hg, smul_add, ← map_nsmul, hr, map_zero, add_zero, hf]

end IsKummerClass

/-- The class zero belongs to every `N`-th power. -/
lemma isKummerClass_zero_pow (g : Fˣ) : IsKummerClass J F N (0 : J.obj 1 R) (g ^ N) :=
  ⟨J.ε F (.ofMul g), by rw [(J.d_eq_zero_iff _).2 ⟨_, rfl⟩, map_zero, add_zero],
    by rw [ofMul_pow, map_nsmul]⟩

/-- Over a normal domain only the class zero belongs to an `N`-th power. -/
theorem IsKummerClass.exists_torsion_d_eq [IsIntegrallyClosed R] [IsFractionRing R F] (hN0 : N ≠ 0)
    (hN : IsUnit (N : R)) (hNa : N • a = 0) (ha : J.d 1 R a = 0) {g : Fˣ}
    (h : IsKummerClass J F N a (g ^ N)) : ∃ r, N • r = 0 ∧ J.d 0 R r = a := by
  obtain ⟨b, hb, hNb⟩ : ∃ b, J.d 0 F b = J.map 1 (IsScalarTower.toAlgHom k R F) a ∧ N • b = 0 := by
    obtain ⟨b, hb, hg⟩ := h
    refine ⟨J.ε F (.ofMul g) - b, ?_, by rw [smul_sub, hg, ofMul_pow, map_nsmul, sub_self]⟩
    rw [map_sub, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, zero_sub, neg_eq_iff_add_eq_zero, hb]
  obtain ⟨S, _, _, _, _, _, _, s, hNs, hs⟩ := J.exists_cover_torsion hN0 hN hNa ha
  let i : S →ₐ[k] F ⊗[R] S := (includeRight : S →ₐ[R] F ⊗[R] S).restrictScalars k
  let j : F →ₐ[k] F ⊗[R] S := includeLeft
  have hi : Function.Injective i := includeRight_injective (IsFractionRing.injective R F)
  obtain ⟨w, hw⟩ := (J.d_eq_zero_iff (J.map 0 i s - J.map 0 j b)).1 (by
    have h : i.comp (IsScalarTower.toAlgHom k R S) = j.comp (IsScalarTower.toAlgHom k R F) := by
      ext r
      simp [i, j, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [map_sub, J.d_map, J.d_map, hs, hb, ← J.map_comp, ← J.map_comp, h, sub_self])
  obtain ⟨w, rfl⟩ := Additive.ofMul.surjective w
  -- the difference is a root of unity
  have hwN : w ^ N = 1 := by
    refine Additive.ofMul.injective (J.ε_injective _ ?_)
    rw [ofMul_pow, map_nsmul, hw, smul_sub, ← map_nsmul, ← map_nsmul, hNs, hNb, map_zero, map_zero,
      sub_zero, ofMul_one, map_zero]
  obtain ⟨z, hz⟩ := exists_one_tmul_eq_of_isIntegralElem (v := (w : F ⊗[R] S))
    ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN0, by
      simp [← Units.val_pow_eq_pow_val, hwN]⟩
  have hzN : z ^ N = 1 := hi (by
    rw [map_pow, show i z = w from hz, ← Units.val_pow_eq_pow_val, hwN, Units.val_one, map_one])
  let ζ : Sˣ := Units.ofPowEqOne z N hzN hN0
  obtain ⟨r, hr⟩ := J.exists_map_eq_of_generic (F := F) (s := s - J.ε S (.ofMul ζ)) (a := a)
    (b := b) (by rw [map_sub, hs, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, sub_zero]) (by
      change J.map 0 i _ = J.map 0 j _
      rw [map_sub, J.map_ε, show Units.map (i : S →* F ⊗[R] S) ζ = w from Units.ext hz, hw]
      abel)
  refine ⟨r, J.map_algebraMap_injective 0 (S := S) ?_, J.map_algebraMap_injective 1 (S := S) ?_⟩
  · rw [map_nsmul, hr, smul_sub, hNs, ← map_nsmul, ← ofMul_pow, Units.pow_ofPowEqOne, ofMul_one,
      map_zero, map_zero, sub_zero]
  · rw [← J.d_map, hr, map_sub, hs, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, sub_zero]

/-- A class with the ideal `I` on a cover belongs to a generator of the fractional ideal `I ^ N`. -/
lemma exists_isKummerClass_of_isClassOn [IsDomain R] [IsFractionRing R F] {S : Type u}
    [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra.Etale R S]
    [Module.FaithfullyFlat R S] (hNa : N • a = 0) {I : Ideal R} (h : J.IsClassOn F S a I) :
    ∃ (f : Fˣ) (x y : R), y ≠ 0 ∧ f * algebraMap R F y = algebraMap R F x ∧
      Ideal.span {y} * I ^ N = Ideal.span {x} ∧ IsKummerClass J F N a f := by
  obtain ⟨s, b, u, v, hs, hu, hv, hb⟩ := h
  let i : S →ₐ[k] F ⊗[R] S := (includeRight : S →ₐ[R] F ⊗[R] S).restrictScalars k
  let j : F →ₐ[k] F ⊗[R] S := includeLeft
  have hi : Function.Injective i := includeRight_injective (IsFractionRing.injective R F)
  have hij : i.comp (IsScalarTower.toAlgHom k R S) = j.comp (IsScalarTower.toAlgHom k R F) := by
    ext r
    simp [i, j, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hda : J.d 0 F b = J.map 1 (IsScalarTower.toAlgHom k R F) a := by
    refine J.map_algebraMap_injective 1 (S := F ⊗[R] S) (Eq.trans ?_ (J.map_comp 1 j _ a))
    have h := congrArg (J.d 0 _) hb
    rw [map_add, (J.d_eq_zero_iff (J.ε _ (.ofMul v))).2 ⟨_, rfl⟩, add_zero, J.d_map, J.d_map, hs,
      ← J.map_comp] at h
    exact h.symm.trans (congrArg (J.map 1 · a) hij)
  obtain ⟨z, hz⟩ := (J.d_eq_zero_iff (N • s)).1 (by
    rw [map_nsmul, hs, ← map_nsmul, hNa, map_zero])
  obtain ⟨g, hg⟩ := (J.d_eq_zero_iff (N • b)).1 (by
    rw [map_nsmul, hda, ← map_nsmul, hNa, map_zero])
  obtain ⟨z, rfl⟩ := Additive.ofMul.surjective z
  obtain ⟨g, rfl⟩ := Additive.ofMul.surjective g
  have hzg : Units.map (i : S →* F ⊗[R] S) z = Units.map (j : F →* F ⊗[R] S) g * v ^ N := by
    refine Additive.ofMul.injective (J.ε_injective _ ?_)
    rw [← J.map_ε, hz, map_nsmul, hb, smul_add, ofMul_mul, map_add, ← J.map_ε, hg, map_nsmul,
      ofMul_pow, map_nsmul]
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := R) ((g⁻¹ : Fˣ) : F)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyF : algebraMap R F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hy0
  have hgx : ((g⁻¹ : Fˣ) : F) * algebraMap R F y = algebraMap R F x := by
    rw [← hxy, div_mul_cancel₀ _ hyF]
  have hij' (r : R) : i (algebraMap R S r) = j (algebraMap R F r) := AlgHom.congr_fun hij r
  have hxz : algebraMap R S x * z = algebraMap R S y * u ^ N := hi (by
    have h1 : i z = j g * (v : F ⊗[R] S) ^ N := congrArg Units.val hzg
    have h2 : i u = v := hv
    have h3 : j (algebraMap R F x) * j g = j (algebraMap R F y) := by
      rw [← map_mul, ← hgx, mul_right_comm, Units.inv_mul, one_mul]
    rw [map_mul, map_mul, map_pow, h1, h2, hij', hij', ← mul_assoc, h3])
  refine ⟨g⁻¹, x, y, hy0, hgx, ?_, -b, by rw [map_neg, hda, neg_add_cancel], ?_⟩
  · rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (Ideal.span {y} * I ^ N),
      ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (Ideal.span {x}), Ideal.map_mul,
      Ideal.map_pow, hu, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
      Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton, ← hxz,
      Ideal.span_singleton_mul_right_unit z.isUnit]
  · rw [smul_neg, ← hg, ofMul_inv, map_neg]

/-- Every class of roots of unity belongs to an element of `R` that generates the `N`-th power of an
ideal. -/
theorem exists_isKummerClass [IsDomain R] [IsFractionRing R F]
    (hF : ∀ a : J.obj 1 F, J.d 1 F a = 0 → ∃ b, J.d 0 F b = a) (hN0 : N ≠ 0) (hNa : N • a = 0)
    (ha : J.d 1 R a = 0) : ∃ (f : R) (I : Ideal R) (w : Fˣ), w = algebraMap R F f ∧
      I ^ N = Ideal.span {f} ∧ IsKummerClass J F N a w := by
  obtain ⟨b, hb⟩ := hF (J.map 1 (IsScalarTower.toAlgHom k R F) a) (by
    rw [J.d_map, ha, map_zero])
  obtain ⟨S, _, _, _, _, _, _, I, -, h⟩ := J.exists_isClassOn ha hb
  obtain ⟨f, x, y, hy, hxy, hI, hf⟩ := exists_isKummerClass_of_isClassOn hNa h
  let γ : Fˣ := Units.mk0 (algebraMap R F y)
    ((map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hy)
  refine ⟨x * y ^ (N - 1), Ideal.span {y} * I, f * γ ^ N, ?_, ?_, ?_⟩
  · rw [map_mul, ← hxy, map_pow, mul_assoc, mul_pow_sub_one hN0, Units.val_mul,
      Units.val_pow_eq_pow_val]
    rfl
  · rw [mul_pow, ← mul_pow_sub_one hN0, mul_right_comm, hI, Ideal.span_singleton_pow,
      Ideal.span_singleton_mul_span_singleton]
  · simpa using hf.add (isKummerClass_zero_pow γ)

/-- Over a Dedekind domain every element that generates the `N`-th power of an ideal has a class of
roots of unity. -/
theorem exists_isKummerClass_of_pow_eq_span [IsDedekindDomain R] [IsFractionRing R F] (hN0 : N ≠ 0)
    {I : Ideal R} {c : R} (hI : I ^ N = Ideal.span {c}) (hf : f = algebraMap R F c) :
    ∃ a, N • a = 0 ∧ J.d 1 R a = 0 ∧ IsKummerClass J F N a f := by
  have hc : c ≠ 0 := fun h => f.ne_zero (by rw [hf, h, map_zero])
  have hI0 : I ≠ ⊥ := fun h => hc (by
    rwa [h, ← Ideal.zero_eq_bot, zero_pow hN0, Ideal.zero_eq_bot, eq_comm,
      Ideal.span_singleton_eq_bot] at hI)
  obtain ⟨t, ht, u, hu⟩ := exists_cover_map_eq_span hI0
  have := faithfullyFlat_pi_away ht
  let S := ∀ f : t, Localization.Away (f : R)
  obtain ⟨a, ha, h⟩ := exists_isClassOn_of_map_eq_span J F hI0 hu
  obtain ⟨r, hr⟩ := (h.nsmul N).exists_d_eq_sub (hI ▸ isClassOn_zero_span J S F hc)
  obtain ⟨r, rfl⟩ := J.exists_nsmul_eq hN0 r
  have hNa : N • (a - J.d 0 R r) = 0 := by rw [smul_sub, ← map_nsmul, hr, sub_zero, sub_self]
  have h' : J.IsClassOn F S (a - J.d 0 R r) I := by
    obtain ⟨s, b, u, v, hs, hu, hv, hb⟩ := h
    refine ⟨s - J.map 0 (IsScalarTower.toAlgHom k R S) r,
      b - J.map 0 (IsScalarTower.toAlgHom k R F) r, u, v, by rw [map_sub, hs, J.d_map, map_sub], hu,
      hv, ?_⟩
    rw [map_sub, map_sub, hb, ← J.map_comp, ← J.map_comp, add_sub_right_comm]
    congr 4
    ext r
    simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  obtain ⟨g, x, y, hy, hxy, hI', hg⟩ := exists_isKummerClass_of_isClassOn hNa h'
  -- the two generators of the ideal differ by a unit of `R`, which has a class as well
  rw [hI, Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_eq_span_singleton] at hI'
  obtain ⟨e, rfl⟩ := hI'
  obtain ⟨z, hz⟩ := J.exists_nsmul_eq hN0 (J.ε R (.ofMul e))
  have he : IsKummerClass J F N (J.d 0 R z) (Units.map (algebraMap R F : R →* F) e)⁻¹ := by
    refine ⟨-J.map 0 (IsScalarTower.toAlgHom k R F) z, by rw [map_neg, J.d_map, neg_add_cancel], ?_⟩
    rw [smul_neg, ← map_nsmul, hz, J.map_ε, ofMul_inv, map_neg]
    rfl
  have hge : g * (Units.map (algebraMap R F : R →* F) e)⁻¹ = f := by
    have hyF : algebraMap R F y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).2 hy
    refine mul_inv_eq_iff_eq_mul.2 (Units.ext (mul_right_cancel₀ hyF (hxy.trans ?_)))
    rw [map_mul, map_mul, Units.val_mul, hf, mul_assoc, mul_comm (algebraMap R F y)]
    rfl
  refine ⟨a - J.d 0 R r + J.d 0 R z, ?_, ?_, hge ▸ hg.add he⟩
  · rw [smul_add, hNa, ← map_nsmul, hz, (J.d_eq_zero_iff _).2 ⟨_, rfl⟩, zero_add]
  · rw [map_add, map_sub, ha, J.d_d, J.d_d, sub_zero, add_zero]

end ComparisonTheorems.GeometricCanonicalBasis
