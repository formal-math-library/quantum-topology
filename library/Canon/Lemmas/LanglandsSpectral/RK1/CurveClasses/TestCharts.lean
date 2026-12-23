import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.TorsorTest
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The two charts of the affine test algebra

Functions on two charts of a curve, given by embeddings in a field `K`, are glued along `τ`.  The
localisations of the affine test algebra at an element and at its complement receive the two
algebras compatibly over the functions of the overlap, and a function on the overlap that becomes
a ratio of units of the localisations is a ratio of units of the charts.

Original citation: Jouanolou, Une suite exacte de Mayer-Vietoris en K-théorie algébrique.
See more: Asok and Østvær, A^1-homotopy theory and contractible varieties: a survey,
arXiv:1903.07851, Lemma 3.1.4, Example 3.1.6 (after Jouanolou, 1973).

## Main results

* `LanglandsSpectral.CurveClasses.exists_awayEmbedding`: localisations inside a field.
* `LanglandsSpectral.CurveClasses.exists_testCharts`: the charts.
-/

noncomputable section

universe u

open Polynomial

namespace LanglandsSpectral.CurveClasses

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

/-- A map of algebras that lands in the image of an injective one factors through it. -/
theorem exists_algHom_comp_eq {B C L : Type*} [CommRing B] [CommRing C] [CommRing L] [Algebra k B]
    [Algebra k C] [Algebra k L] {ι : B →ₐ[k] L} (hι : Function.Injective ι) (f : C →ₐ[k] L)
    (h : ∀ c, f c ∈ ι.range) : ∃ φ : C →ₐ[k] B, ∀ c, ι (φ c) = f c :=
  ⟨(AlgEquiv.ofInjective ι hι).symm.toAlgHom.comp (f.codRestrict ι.range h), fun c =>
    congrArg Subtype.val ((AlgEquiv.ofInjective ι hι).apply_symm_apply ⟨f c, h c⟩)⟩

/-- Maps out of a localisation that agree on the ring agree. -/
theorem apply_eq_of_algebraMap {R A B L : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing L] [Algebra R A] [Algebra R B] [Algebra k A] [Algebra k B] [Algebra k L]
    (M : Submonoid R) [IsLocalization M A] (σ : A →ₐ[R] B) {ι : B →ₐ[k] L} {ι' : A →ₐ[k] L}
    (h : ∀ r : R, ι (algebraMap R B r) = ι' (algebraMap R A r)) (w : A) : ι (σ w) = ι' w :=
  DFunLike.congr_fun (show ι.toRingHom.comp σ.toRingHom = ι'.toRingHom from
    IsLocalization.ringHom_ext M (RingHom.ext fun r => (congrArg ι (σ.commutes r)).trans (h r))) w

/-- **A localisation of a subalgebra of the polynomials inside the rational functions.** -/
theorem exists_awayEmbedding (R : Subalgebra k K[X]) (e : R) (he : (e : K[X]) ≠ 0) :
    ∃ ι : Localization.Away e →ₐ[k] FractionRing K[X], Function.Injective ι ∧
      (∀ r : R, ι (algebraMap R _ r) = algebraMap K[X] _ (r : K[X])) ∧
      (∀ w, ∃ P ∈ R, ∃ n : ℕ, ι w * algebraMap K[X] _ (e : K[X]) ^ n = algebraMap K[X] _ P) ∧
      ∀ x : K[X], (∃ n : ℕ, x * (e : K[X]) ^ n ∈ R) → algebraMap K[X] _ x ∈ ι.range := by
  let g : R →ₐ[k] FractionRing K[X] :=
    (IsScalarTower.toAlgHom k K[X] (FractionRing K[X])).comp R.val
  have hg : ∀ r : R, g r = algebraMap K[X] _ (r : K[X]) := fun _ => rfl
  have hne : algebraMap K[X] (FractionRing K[X]) (e : K[X]) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] _)).2 he
  have hu : ∀ y : Submonoid.powers e, IsUnit (g y) := fun y => by
    obtain ⟨n, hn⟩ := y.2
    rw [← hn, map_pow]
    exact (isUnit_iff_ne_zero.2 hne).pow n
  let ι : Localization.Away e →ₐ[k] FractionRing K[X] := IsLocalization.liftAlgHom hu
  have hι : ∀ r : R, ι (algebraMap R _ r) = algebraMap K[X] _ (r : K[X]) := fun r =>
    (IsLocalization.lift_eq _ r).trans (hg r)
  have hsurj : ∀ w, ∃ P ∈ R, ∃ n : ℕ,
      ι w * algebraMap K[X] _ (e : K[X]) ^ n = algebraMap K[X] _ P := fun w => by
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hr⟩ := IsLocalization.surj (Submonoid.powers e) w
    refine ⟨r, r.2, n, ?_⟩
    rw [← hι r, ← hr, map_mul]
    congr 1
    rw [hι, SubmonoidClass.coe_pow, map_pow]
  refine ⟨ι, (injective_iff_map_eq_zero ι).2 fun w hw => ?_, hι, hsurj, fun x ⟨n, hn⟩ => ?_⟩
  · obtain ⟨⟨r, s⟩, hr⟩ := IsLocalization.surj (Submonoid.powers e) w
    have h0 := congrArg ι hr
    rw [map_mul, hw, zero_mul, hι, eq_comm,
      map_eq_zero_iff _ (IsFractionRing.injective K[X] _)] at h0
    rw [show r = 0 from Subtype.ext h0, map_zero] at hr
    exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units _ s)).1 hr
  · refine ⟨IsLocalization.mk' _ (⟨_, hn⟩ : R) (⟨e ^ n, n, rfl⟩ : Submonoid.powers e),
      mul_right_cancel₀ (pow_ne_zero n hne) ?_⟩
    have h := congrArg ι (IsLocalization.mk'_spec (Localization.Away e) (⟨_, hn⟩ : R)
      (⟨e ^ n, n, rfl⟩ : Submonoid.powers e))
    rw [map_mul, hι, hι, SubmonoidClass.coe_pow, map_pow, map_mul, map_pow] at h
    exact h

/-- **The charts of the test algebra**: an algebra with an element, maps from the functions on the
two charts and on their overlap to its localisations, and the descent of ratios of units. -/
theorem exists_testCharts {G₁ G₂ G : Type u} [CommRing G₁] [CommRing G₂] [CommRing G]
    [Algebra k G₁] [Algebra k G₂] [Algebra k G] (i₁ : G₁ →ₐ[k] K) (i₂ : G₂ →ₐ[k] K)
    (i : G →ₐ[k] K) (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (hi : Function.Injective i) (res₁ : G₁ →ₐ[k] G) (res₂ : G₂ →ₐ[k] G)
    (h₁ : ∀ x, i (res₁ x) = i₁ x) (h₂ : ∀ x, i (res₂ x) = i₂ x) {τ : K} (hτ : τ ≠ 0)
    (hτ₁ : τ ∈ i₁.range) (hτ₂ : τ⁻¹ ∈ i₂.range)
    (h₁₂ : ∀ x ∈ i₁.range, ∃ n : ℕ, x * τ⁻¹ ^ n ∈ i₂.range)
    (h₂₁ : ∀ x ∈ i₂.range, ∃ n : ℕ, x * τ ^ n ∈ i₁.range)
    (hG : ∀ x ∈ i.range, ∃ n : ℕ, x * τ ^ n ∈ i₁.range) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (e : R)
      (φ₁ : G₁ →ₐ[k] Localization.Away (1 - e)) (φ₂ : G₂ →ₐ[k] Localization.Away e)
      (φ : G →ₐ[k] Localization.Away ((1 - e) * e))
      (σ₁ : Localization.Away (1 - e) →ₐ[R] Localization.Away ((1 - e) * e))
      (σ₂ : Localization.Away e →ₐ[R] Localization.Away ((1 - e) * e)),
      (∀ x, φ (res₁ x) = σ₁ (φ₁ x)) ∧ (∀ x, φ (res₂ x) = σ₂ (φ₂ x)) ∧
      ∀ (c : Gˣ) (u : (Localization.Away (1 - e))ˣ) (v : (Localization.Away e)ˣ),
        σ₂ (v : Localization.Away e) * φ c = σ₁ (u : Localization.Away (1 - e)) →
          ∃ (r : G₁ˣ) (s : G₂ˣ), (c : G) * res₂ s = res₁ r := by
  let L := FractionRing K[X]
  let T := testAlgebra i₁.range i₂.range τ
  let e : T := ⟨testElement τ, testElement_mem hτ hτ₁ hτ₂⟩
  have he₂ : (e : K[X]) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 (C_ne_zero.2 hτ)) X_ne_zero
  have he₁ : ((1 - e : T) : K[X]) ≠ 0 := fun h => by
    have h' := congrArg (eval 0) h
    simp [e, testElement] at h'
  obtain ⟨ι₁, hι₁, hι₁r, hι₁s, hι₁m⟩ := exists_awayEmbedding T (1 - e) he₁
  obtain ⟨ι₂, hι₂, hι₂r, hι₂s, hι₂m⟩ := exists_awayEmbedding T e he₂
  obtain ⟨ι, hι, hιr, -, hιm⟩ := exists_awayEmbedding T ((1 - e) * e) (mul_ne_zero he₁ he₂)
  let σ₁ : Localization.Away (1 - e) →ₐ[T] Localization.Away ((1 - e) * e) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (1 - e))
      (f := Algebra.ofId T (Localization.Away ((1 - e) * e))) fun y => by
        obtain ⟨n, hn⟩ := y.2
        rw [← hn, map_pow]
        refine IsUnit.pow n (isUnit_of_mul_isUnit_left (y := algebraMap T _ e) ?_)
        rw [Algebra.ofId_apply, ← map_mul]
        exact IsLocalization.Away.algebraMap_isUnit ((1 - e) * e)
  let σ₂ : Localization.Away e →ₐ[T] Localization.Away ((1 - e) * e) :=
    IsLocalization.liftAlgHom (M := Submonoid.powers e)
      (f := Algebra.ofId T (Localization.Away ((1 - e) * e))) fun y => by
        obtain ⟨n, hn⟩ := y.2
        rw [← hn, map_pow]
        refine IsUnit.pow n (isUnit_of_mul_isUnit_right (x := algebraMap T _ (1 - e)) ?_)
        rw [Algebra.ofId_apply, ← map_mul]
        exact IsLocalization.Away.algebraMap_isUnit ((1 - e) * e)
  have hσ₁ : ∀ w, ι (σ₁ w) = ι₁ w := apply_eq_of_algebraMap (Submonoid.powers (1 - e)) σ₁
    fun r => (hιr r).trans (hι₁r r).symm
  have hσ₂ : ∀ w, ι (σ₂ w) = ι₂ w := apply_eq_of_algebraMap (Submonoid.powers e) σ₂
    fun r => (hιr r).trans (hι₂r r).symm
  let κ : K →ₐ[k] L := IsScalarTower.toAlgHom k K L
  have hκ : ∀ x : K, κ x = algebraMap K[X] L (C x) := fun x =>
    IsScalarTower.algebraMap_apply K K[X] L x
  obtain ⟨φ₁, hφ₁⟩ := exists_algHom_comp_eq hι₁ (κ.comp i₁) fun x => by
    obtain ⟨n, hn⟩ := h₁₂ _ ⟨x, rfl⟩
    rw [AlgHom.comp_apply, hκ]
    exact hι₁m _ ⟨n, exists_mul_pow_mem_testAlgebra hτ hτ₁ ⟨x, rfl⟩ hn⟩
  obtain ⟨φ₂, hφ₂⟩ := exists_algHom_comp_eq hι₂ (κ.comp i₂) fun x => by
    obtain ⟨n, hn⟩ := h₂₁ _ ⟨x, rfl⟩
    rw [AlgHom.comp_apply, hκ]
    exact hι₂m _ ⟨n, exists_mul_pow_mem_testAlgebra' hτ hτ₂ ⟨x, rfl⟩ hn⟩
  have htrans₁ : ∀ w, ι₁ w ∈ ι.range := fun w => ⟨σ₁ w, hσ₁ w⟩
  have htrans₂ : ∀ w, ι₂ w ∈ ι.range := fun w => ⟨σ₂ w, hσ₂ w⟩
  obtain ⟨φ, hφ⟩ := exists_algHom_comp_eq hι (κ.comp i) fun x => by
    obtain ⟨n, hn⟩ := hG _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hn
    obtain ⟨y', hy'⟩ := id hτ₂
    have : (κ.comp i) x = κ (i₁ y) * κ (i₂ y') ^ n := by
      rw [← map_pow, ← map_mul, show i₁ y = i x * τ ^ n from hy,
        show i₂ y' = τ⁻¹ from hy', mul_assoc, ← mul_pow, mul_inv_cancel₀ hτ, one_pow, mul_one]
      rfl
    rw [this]
    exact mul_mem ((hφ₁ y).symm ▸ htrans₁ _) (pow_mem ((hφ₂ y').symm ▸ htrans₂ _) n)
  refine ⟨T, inferInstance, inferInstance, e, φ₁, φ₂, φ, σ₁, σ₂,
    fun x => hι (by rw [hφ, hσ₁, hφ₁, AlgHom.comp_apply, AlgHom.comp_apply, h₁]),
    fun x => hι (by rw [hφ, hσ₂, hφ₂, AlgHom.comp_apply, AlgHom.comp_apply, h₂]),
    fun c u v h => ?_⟩
  obtain ⟨P, hP, a, hPa⟩ := hι₁s (u : Localization.Away (1 - e))
  obtain ⟨Q, hQ, a', hQa⟩ := hι₁s (↑u⁻¹ : Localization.Away (1 - e))
  obtain ⟨P', hP', b, hPb⟩ := hι₂s (v : Localization.Away e)
  obtain ⟨Q', hQ', b', hQb⟩ := hι₂s (↑v⁻¹ : Localization.Away e)
  have hinj := IsFractionRing.injective K[X] L
  have hN : P * Q = (1 - testElement τ) ^ (a + a') := hinj (by
    rw [map_mul, map_pow, ← hPa, ← hQa, mul_mul_mul_comm, ← map_mul ι₁, Units.mul_inv, map_one,
      one_mul, pow_add]
    rfl)
  have hM : P' * Q' = testElement τ ^ (b + b') := hinj (by
    rw [map_mul, map_pow, ← hPb, ← hQb, mul_mul_mul_comm, ← map_mul ι₂, Units.mul_inv, map_one,
      one_mul, pow_add])
  have heq : C (i c) * P' * (1 - testElement τ) ^ a = P * testElement τ ^ b := hinj (by
    have h' := congrArg ι h
    rw [map_mul, hσ₁, hσ₂, hφ, AlgHom.comp_apply, hκ] at h'
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, ← hPa, ← hPb, ← h']
    change algebraMap K[X] L (C (i c)) * (ι₂ v * algebraMap K[X] L (testElement τ) ^ b) *
      algebraMap K[X] L (1 - testElement τ) ^ a = ι₂ v * algebraMap K[X] L (C (i c)) *
        algebraMap K[X] L ((1 - e : T) : K[X]) ^ a * algebraMap K[X] L (testElement τ) ^ b
    rw [show ((1 - e : T) : K[X]) = 1 - testElement τ from rfl]
    ring)
  obtain ⟨r, s, ⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩, ⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, hr, hs, hcs⟩ :=
    exists_units_of_ratio hτ hP hQ hP' hQ' hN hM heq
  replace hr₁ : i₁ r₁ = r := hr₁
  replace hr₂ : i₁ r₂ = r⁻¹ := hr₂
  replace hs₁ : i₂ s₁ = s := hs₁
  replace hs₂ : i₂ s₂ = s⁻¹ := hs₂
  exact ⟨⟨r₁, r₂, hi₁ (by rw [map_mul, hr₁, hr₂, mul_inv_cancel₀ hr, map_one]),
      hi₁ (by rw [map_mul, hr₁, hr₂, inv_mul_cancel₀ hr, map_one])⟩,
    ⟨s₁, s₂, hi₂ (by rw [map_mul, hs₁, hs₂, mul_inv_cancel₀ hs, map_one]),
      hi₂ (by rw [map_mul, hs₁, hs₂, inv_mul_cancel₀ hs, map_one])⟩,
    hi (by rw [map_mul, h₁, h₂, hr₁, hs₁, hcs])⟩

end LanglandsSpectral.CurveClasses
