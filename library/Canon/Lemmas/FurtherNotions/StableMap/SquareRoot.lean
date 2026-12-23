import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Adjoining a square root

## Main definitions

* `FurtherNotions.StableMap.SqrtAlgebra`: the free algebra of rank two with a square root of an element.
* `FurtherNotions.StableMap.SqrtAlgebra.map`: a ring map extends, also after a change of the square root
  by a factor.

## Main results

* `FurtherNotions.StableMap.SqrtAlgebra.isPushout_map`: the extension is a base change.
* `FurtherNotions.StableMap.SqrtAlgebra.isLocalization_map`: it is a localization if the map is one.
-/

open CategoryTheory Limits QuadraticAlgebra

universe u

namespace FurtherNotions.StableMap

/-- The algebra with a square root of an element adjoined. -/
abbrev SqrtAlgebra (P : Type u) [CommRing P] (b : P) : Type u := QuadraticAlgebra P b 0

namespace SqrtAlgebra

variable {k P Q : Type u} [CommRing k] [CommRing P] [Algebra k P] [CommRing Q] [Algebra k Q]

/-- An element of the algebra in terms of the square root. -/
theorem eq_add_mul_omega {b : P} (z : SqrtAlgebra P b) :
    z = algebraMap P _ z.re + algebraMap P _ z.im * ω := by
  ext <;> simp

/-- A map out of the algebra with a square root. -/
def lift (f : P →ₐ[k] Q) {b : P} (r : Q) (h : r ^ 2 = f b) : SqrtAlgebra P b →ₐ[k] Q where
  toFun z := f z.re + f z.im * r
  map_one' := by simp
  map_mul' y z := by
    simp only [re_mul, im_mul, map_add, map_mul, zero_mul, add_zero]
    linear_combination (-(f y.im * f z.im)) * h
  map_zero' := by simp
  map_add' y z := by
    simp only [re_add, im_add, map_add]
    ring
  commutes' c := by
    change f (algebraMap k P c) + f 0 * r = _
    rw [f.commutes, map_zero, zero_mul, add_zero]

/-- The map given by `f` and a root `r` is `f` on the elements of `P`. -/
theorem lift_algebraMap (f : P →ₐ[k] Q) {b : P} (r : Q) (h : r ^ 2 = f b) (p : P) :
    lift f r h (algebraMap P _ p) = f p := by
  change f p + f 0 * r = f p
  rw [map_zero, zero_mul, add_zero]

/-- The map given by `f` and a root `r` takes the square root to `r`. -/
theorem lift_omega (f : P →ₐ[k] Q) {b : P} (r : Q) (h : r ^ 2 = f b) : lift f r h ω = r := by
  change f 0 + f 1 * r = r
  rw [map_zero, map_one, one_mul, zero_add]

/-- A map out of the algebra with a square root is determined by the root. -/
theorem hom_ext {b : P} {f g : SqrtAlgebra P b →ₐ[k] Q}
    (h : ∀ p, f (algebraMap P _ p) = g (algebraMap P _ p)) (hω : f ω = g ω) : f = g := by
  refine AlgHom.ext fun z => ?_
  rw [eq_add_mul_omega z, map_add, map_add, map_mul, map_mul, h, h, hω]

/-- The extension of a map of algebras to the algebras with a square root, for a factor `u` by which
the square roots differ. -/
def map (f : P →ₐ[k] Q) {b : P} {c u : Q} (h : f b = c * u ^ 2) :
    SqrtAlgebra P b →ₐ[k] SqrtAlgebra Q c where
  toFun z := ⟨f z.re, f z.im * u⟩
  map_one' := by ext <;> simp
  map_mul' z w := by
    ext
    · simp only [re_mul, map_add, map_mul, h]
      ring
    · simp only [im_mul, map_add, map_mul, zero_mul, add_zero]
      ring
  map_zero' := by ext <;> simp
  map_add' z w := by
    ext
    · simp
    · simp [add_mul]
  commutes' r := by
    ext
    · exact f.commutes r
    · change f 0 * u = 0
      rw [map_zero, zero_mul]

variable (f : P →ₐ[k] Q) {b : P} {c u : Q} (h : f b = c * u ^ 2)

/-- The extension of `f` to the algebras with a square root is `f` on the part without the root. -/
@[simp] theorem map_re (z : SqrtAlgebra P b) : (map f h z).re = f z.re := rfl

/-- The extension of `f` to the algebras with a square root multiplies the coefficient of the root,
after `f`, by the factor `u`. -/
@[simp] theorem map_im (z : SqrtAlgebra P b) : (map f h z).im = f z.im * u := rfl

/-- The extension of `f` to the algebras with a square root is `f` on the elements of `P`. -/
theorem map_algebraMap (p : P) : map f h (algebraMap P _ p) = algebraMap Q _ (f p) := by
  ext <;> simp

/-- The extension of an injective map is injective. -/
theorem map_injective (hf : Function.Injective f) (hu : IsUnit u) : Function.Injective (map f h) :=
  fun _ _ hyz =>
    QuadraticAlgebra.ext (hf (congrArg re hyz)) (hf (hu.mul_right_cancel (congrArg im hyz)))

/-- The extension is a base change. -/
theorem isPushout_map (hu : IsUnit u) :
    IsPushout (CommRingCat.ofHom (algebraMap P (SqrtAlgebra P b))) (CommRingCat.ofHom f.toRingHom)
      (CommRingCat.ofHom (map f h).toRingHom)
      (CommRingCat.ofHom (algebraMap Q (SqrtAlgebra Q c))) := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hQ (z : SqrtAlgebra Q c) :
      z = algebraMap Q _ z.re + algebraMap Q _ (z.im * v) * map f h ω := by
    ext
    · simp
    · simp [mul_assoc, mul_comm v u, hv]
  have key (s : PushoutCocone (CommRingCat.ofHom (algebraMap P (SqrtAlgebra P b)))
      (CommRingCat.ofHom f.toRingHom)) (p : P) : s.inl (algebraMap P _ p) = s.inr (f p) :=
    ConcreteCategory.congr_hom s.condition p
  have hw (s : PushoutCocone (CommRingCat.ofHom (algebraMap P (SqrtAlgebra P b)))
      (CommRingCat.ofHom f.toRingHom)) : s.inl ω * s.inl ω = s.inr c * s.inr u ^ 2 := by
    rw [← map_mul, omega_mul_omega_eq_algebraMap, map_zero, zero_mul, add_zero, key, h, map_mul,
      map_pow]
  refine ⟨⟨CommRingCat.hom_ext (RingHom.ext (map_algebraMap f h))⟩,
    ⟨PushoutCocone.IsColimit.mk _ (fun s => CommRingCat.ofHom
      { toFun := fun z => s.inr z.re + s.inr (z.im * v) * s.inl ω
        map_one' := by simp
        map_mul' := fun y z => ?_
        map_zero' := by simp
        map_add' := fun y z => ?_ })
    (fun s => CommRingCat.hom_ext (RingHom.ext fun z => ?_))
    (fun s => CommRingCat.hom_ext (RingHom.ext fun z => ?_))
    fun s m h1 h2 => CommRingCat.hom_ext (RingHom.ext fun z => ?_)⟩⟩
  · have hUV : s.inr u * s.inr v = 1 := by rw [← map_mul, hv, map_one]
    simp only [re_mul, im_mul, map_add, map_mul, zero_mul, add_zero]
    linear_combination (-(s.inr y.im * s.inr z.im * s.inr v ^ 2)) * hw s -
      s.inr c * s.inr y.im * s.inr z.im * (s.inr u * s.inr v + 1) * hUV
  · simp only [re_add, im_add, map_add, map_mul]
    ring
  · have hz := congrArg s.inl (eq_add_mul_omega z)
    rw [map_add, map_mul, key, key] at hz
    refine Eq.trans ?_ hz.symm
    change s.inr (f z.re) + s.inr (f z.im * u * v) * s.inl ω = _
    rw [mul_assoc, hv, mul_one]
  · change s.inr z + s.inr (0 * v) * s.inl ω = s.inr z
    rw [zero_mul, map_zero, zero_mul, add_zero]
  · have h1' (y) : m (map f h y) = s.inl y := ConcreteCategory.congr_hom h1 y
    have h2' (y) : m (algebraMap Q _ y) = s.inr y := ConcreteCategory.congr_hom h2 y
    have hz := congrArg m (hQ z)
    rwa [map_add, map_mul, h1', h2', h2'] at hz

/-- The extension of a localization is a localization. -/
theorem isLocalization_map (hu : IsUnit u) (x : P)
    (hf : letI := f.toRingHom.toAlgebra; IsLocalization.Away x Q) :
    letI := (map f h).toRingHom.toAlgebra
    IsLocalization.Away (algebraMap P (SqrtAlgebra P b) x) (SqrtAlgebra Q c) := by
  let := f.toRingHom.toAlgebra
  let := (map f h).toRingHom.toAlgebra
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  have hpow (n : ℕ) : algebraMap P (SqrtAlgebra P b) x ^ n = algebraMap P _ (x ^ n) :=
    (map_pow _ _ _).symm
  have hz (p : P) (z : SqrtAlgebra P b) :
      algebraMap P (SqrtAlgebra P b) p * z = ⟨p * z.re, p * z.im⟩ := C_mul_eq_smul p z
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {y z} hyz => ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (map f h (algebraMap P _ x ^ n))
    rw [map_pow, map_algebraMap]
    exact ((IsLocalization.Away.algebraMap_isUnit (S := Q) x).map (algebraMap Q _)).pow n
  · obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj x z.re
    obtain ⟨m, q, hq⟩ := IsLocalization.Away.surj x (z.im * v)
    have hp' : z.re * f x ^ n = f p := hp
    have hq' : z.im * v * f x ^ m = f q := hq
    refine ⟨(⟨x ^ m * p, x ^ n * q⟩, ⟨_, n + m, rfl⟩), ?_⟩
    change z * map f h (algebraMap P _ x ^ (n + m)) = map f h ⟨x ^ m * p, x ^ n * q⟩
    rw [hpow, map_algebraMap, mul_comm]
    refine (C_mul_eq_smul _ z).trans (QuadraticAlgebra.ext ?_ ?_)
    · change f (x ^ (n + m)) * z.re = f (x ^ m * p)
      rw [map_mul, ← hp', map_pow, map_pow]
      ring
    · change f (x ^ (n + m)) * z.im = f (x ^ n * q) * u
      rw [map_mul, ← hq', map_pow, map_pow]
      linear_combination (-z.im * f x ^ (n + m)) * hv
  · have hre : f y.re = f z.re := congrArg QuadraticAlgebra.re hyz
    have him : f y.im * u = f z.im * u := congrArg QuadraticAlgebra.im hyz
    have him' : f y.im = f z.im := by linear_combination v * him - (f y.im - f z.im) * hv
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := Q) x hre
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (S := Q) x him'
    refine ⟨⟨_, n + m, rfl⟩, ?_⟩
    change algebraMap P _ x ^ (n + m) * y = algebraMap P _ x ^ (n + m) * z
    rw [hpow, hz, hz]
    ext
    · change x ^ (n + m) * y.re = x ^ (n + m) * z.re
      linear_combination x ^ m * hn
    · change x ^ (n + m) * y.im = x ^ (n + m) * z.im
      linear_combination x ^ n * hm

end SqrtAlgebra

end FurtherNotions.StableMap
