import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Prime

/-!
# Functions on the locus where one of two elements is invertible

In a domain with a prime element `x` that does not divide `y`, fractions that have a power of `x`
as denominator and also one of `y` are elements of the domain.  So the locus where `x` or `y` is
invertible has no more functions than the whole spectrum, and an algebra through which maps out of
this locus factor has a map to the domain.

## Main results

* `FurtherNotions.exists_of_awayToFraction_eq`
* `FurtherNotions.nonempty_hom_of_corepresents`
-/

universe u

namespace FurtherNotions

variable {A : Type u} [CommRing A] [IsDomain A]

/-- The localisation at a nonzero element, in the field of fractions. -/
noncomputable def awayToFraction {x : A} (hx : x ≠ 0) : Localization.Away x →ₐ[A] FractionRing A :=
  IsLocalization.liftAlgHom (M := Submonoid.powers x) (f := Algebra.ofId A (FractionRing A))
    fun ⟨_, n, hn⟩ ↦ by
      subst hn
      exact IsUnit.mk0 _ fun h ↦ pow_ne_zero n hx
        ((FaithfulSMul.algebraMap_injective A (FractionRing A)) (h.trans (map_zero _).symm))

/-- Its elements become elements of the ring after multiplication by a power. -/
theorem exists_mul_awayToFraction {x : A} (hx : x ≠ 0) (z : Localization.Away x) :
    ∃ (n : ℕ) (p : A), algebraMap A (FractionRing A) p =
      algebraMap A (FractionRing A) (x ^ n) * awayToFraction hx z := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj x z
  refine ⟨n, p, ?_⟩
  rw [← AlgHom.commutes (awayToFraction hx), ← hp, map_mul, map_pow, AlgHom.commutes, map_pow,
    mul_comm]

/-- **Fractions with denominators powers of `x` and of `y` are elements of the ring**, if `x` is
prime and does not divide `y`. -/
theorem exists_of_awayToFraction_eq {x y : A} (hx : Prime x) (hxy : ¬ x ∣ y) (hy : y ≠ 0)
    {z : Localization.Away x} {w : Localization.Away y}
    (h : awayToFraction hx.ne_zero z = awayToFraction hy w) :
    ∃ p : A, algebraMap A (FractionRing A) p = awayToFraction hx.ne_zero z := by
  have hinj := FaithfulSMul.algebraMap_injective A (FractionRing A)
  obtain ⟨n, p, hp⟩ := exists_mul_awayToFraction hx.ne_zero z
  obtain ⟨m, q, hq⟩ := exists_mul_awayToFraction hy w
  have hpq : p * y ^ m = q * x ^ n := hinj (by
    rw [map_mul, map_mul, hp, hq, h]
    ring)
  obtain ⟨r, rfl⟩ := hx.pow_dvd_of_dvd_mul_right n (fun h ↦ hxy (hx.dvd_of_dvd_pow h))
    ⟨q, hpq.trans (mul_comm _ _)⟩
  refine ⟨r, mul_left_cancel₀ (fun h0 ↦ pow_ne_zero n hx.ne_zero
    (hinj (h0.trans (map_zero _).symm))) ((map_mul _ _ _).symm.trans hp)⟩

open CategoryTheory

/-- **Hartogs for corepresented functors.**  Suppose that a functor on algebras is corepresented
by an algebra `B` on some of its elements, among them a compatible family over the algebras over a
domain `A` in which `x` or `y` is invertible.  Then `B` has a map to `A`. -/
theorem nonempty_hom_of_corepresents {k : Type u} [CommRing k] [Algebra k A]
    {F : CommAlgCat.{u} k ⥤ Type (u + 1)} {x y : A}
    (hx : Prime x) (hxy : ¬ x ∣ y) {j : ∀ R, F.obj R}
    (hj : ∀ ⦃R S : CommAlgCat.{u} k⦄ (f : R ⟶ S), F.map f (j R) = j S)
    {Q : ∀ R, Set (F.obj R)} {B : CommAlgCat.{u} k} {a : F.obj B}
    (ha : ∀ (R : CommAlgCat.{u} k) (b : F.obj R), b ∈ Q R → ∃! φ : B ⟶ R, F.map φ a = b)
    (hQx : ∀ (R : CommAlgCat.{u} k) (φ : A →ₐ[k] R), IsUnit (φ x) → j R ∈ Q R)
    (hQy : ∀ (R : CommAlgCat.{u} k) (φ : A →ₐ[k] R), IsUnit (φ y) → j R ∈ Q R) :
    Nonempty (B →ₐ[k] A) := by
  have hy : y ≠ 0 := fun h ↦ hxy (h ▸ dvd_zero x)
  let K := CommAlgCat.of k (FractionRing A)
  let X := CommAlgCat.of k (Localization.Away x)
  let Y := CommAlgCat.of k (Localization.Away y)
  let ιx : X ⟶ K := CommAlgCat.ofHom ((awayToFraction hx.ne_zero).restrictScalars k)
  let ιy : Y ⟶ K := CommAlgCat.ofHom ((awayToFraction hy).restrictScalars k)
  obtain ⟨f, hf, -⟩ := ha X _ (hQx X (IsScalarTower.toAlgHom k A _)
    (IsLocalization.Away.algebraMap_isUnit x))
  obtain ⟨g, hg, -⟩ := ha Y _ (hQy Y (IsScalarTower.toAlgHom k A _)
    (IsLocalization.Away.algebraMap_isUnit y))
  have hinj := FaithfulSMul.algebraMap_injective A (FractionRing A)
  obtain ⟨ψ, hψ, huniq⟩ := ha K _ (hQx K (IsScalarTower.toAlgHom k A _)
    (IsUnit.mk0 (algebraMap A (FractionRing A) x) fun h =>
      hx.ne_zero (hinj (h.trans (map_zero _).symm))))
  have hfψ : f ≫ ιx = ψ := huniq _ (by
    show F.map _ _ = _
    rw [Functor.map_comp_apply, hf, hj])
  have hgψ : g ≫ ιy = ψ := huniq _ (by
    show F.map _ _ = _
    rw [Functor.map_comp_apply, hg, hj])
  have hfg : ∀ b, awayToFraction hx.ne_zero (f.hom b) = awayToFraction hy (g.hom b) := fun b =>
    congrArg (fun χ : B ⟶ K ↦ χ.hom b) (hfψ.trans hgψ.symm)
  choose φ hφ using fun b ↦ exists_of_awayToFraction_eq hx hxy hy (hfg b)
  exact ⟨{
    toFun := φ
    map_one' := hinj (by rw [hφ, map_one, map_one, map_one])
    map_mul' := fun b c ↦ hinj (by rw [hφ, map_mul, map_mul, map_mul, hφ, hφ])
    map_zero' := hinj (by rw [hφ, map_zero, map_zero, map_zero])
    map_add' := fun b c ↦ hinj (by rw [hφ, map_add, map_add, map_add, hφ, hφ])
    commutes' := fun r ↦ hinj (by
      rw [hφ, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
      exact AlgHom.commutes ((awayToFraction hx.ne_zero).restrictScalars k) r) }⟩

end FurtherNotions
