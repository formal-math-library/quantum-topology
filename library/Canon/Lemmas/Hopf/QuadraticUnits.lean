/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.BorelTwoUnipotent
import Mathlib.RingTheory.HopfAlgebra.GroupLike

/-!
# The units of a quadratic algebra as an affine group scheme

Let `t` be an element of a field `k`.  The units `x + y √t` of the quadratic algebras
`R[√t] = R[T] / (T² - t)`, for the commutative `k`-algebras `R`, are the elements whose norm
`x² - t y²` is a unit of `R`.  They form a smooth commutative affine group scheme over `k` with
the ring of functions `k[x, y, (x² - t y²)⁻¹]` and the comultiplication
`Δ x = x ⊗ x + t y ⊗ y`, `Δ y = x ⊗ y + y ⊗ x`.

In characteristic `2`, for `t` not a square in `k`, this is the standard example of a group that
is not reductive although over `k` it has no smooth unipotent subgroup except the trivial one: a
smooth subgroup over `k` whose points in an algebraically closed extension are unipotent is
trivial, while over an extension that contains a square root `s` of `t` the units with
`x + s y = 1` form a smooth connected subgroup with unipotent points, an additive group.

## Main results

All names are in the namespace `Supplements.QuadraticUnits`.

* `CoordRing`: the ring of functions, a commutative Hopf algebra; `smooth`: the group is smooth.
* `isGroupLikeElem_character`: for a square root `s` of `t` the function `x + s y` is a character.
* `unipotentRes`: the restriction of functions to the units with `x + s y = 1`, in characteristic
  `2`; its kernel is the ideal of this subgroup.
* `isHopfIdeal_ker_unipotentRes`, `smooth_quotient_ker_unipotentRes`,
  `connectedSpace_quotient_ker_unipotentRes`, `pow_two_eq_zero_of_forall_mem_ker_unipotentRes`,
  `one_tmul_y_notMem_ker_unipotentRes`: this subgroup is closed, smooth and connected, its points
  are unipotent, and it is not trivial.
* `ker_counit_le_of_unipotent`: if `t` is not a square in `k`, a smooth subgroup over `k` with
  unipotent points is trivial.
-/

open scoped TensorProduct Polynomial

open WithConv HopfPoint

noncomputable section

namespace Supplements.QuadraticUnits

section GroupLike

variable {K : Type*} [Field K] {B : Type*} [CommRing B] [HopfAlgebra K B]

/-- Right translation by a point multiplies a character by its value at the point. -/
theorem translate_of_isGroupLikeElem (h : B →ₐ[K] K) {g : B} (hg : IsGroupLikeElem K g) :
    translate h g = h g • g := by
  change Algebra.TensorProduct.rid K K B (Algebra.TensorProduct.map _ h
    (Coalgebra.comul (R := K) g)) = _
  rw [hg.comul_eq_tmul_self, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.rid_tmul]
  rfl

/-- A character takes the value `1` at a unipotent point. -/
theorem apply_eq_one_of_isGroupLikeElem (h : B →ₐ[K] K) {g : B} (hg : IsGroupLikeElem K g)
    (hu : ∃ n : ℕ, (((translate h).toLinearMap - 1) ^ n) g = 0) : h g = 1 := by
  obtain ⟨n, hn⟩ := hu
  rw [BorelTwo.pow_sub_one_apply_of_eq_smul _ (translate_of_isGroupLikeElem h hg)] at hn
  have h1 := congrArg h hn
  rw [map_smul, map_zero, smul_eq_mul, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h1)
  · exact absurd h1 (hg.isUnit.map h).ne_zero

end GroupLike

section Ring

variable {k : Type*} [CommRing k] (t : k)

/-- The norm `x² - t y²` of `x + y √t`, a polynomial in `x` and `y`. -/
def norm : MvPolynomial (Fin 2) k :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.C t * MvPolynomial.X 1 ^ 2

/-- The ring of functions `k[x, y, (x² - t y²)⁻¹]` on the group of the units `x + y √t`. -/
def CoordRing := Localization.Away (norm t)

/-- The ring of functions is a commutative ring. -/
instance : CommRing (CoordRing t) := inferInstanceAs (CommRing (Localization.Away (norm t)))

/-- The ring of functions is an algebra over the polynomial ring `k[x, y]`. -/
instance : Algebra (MvPolynomial (Fin 2) k) (CoordRing t) :=
  inferInstanceAs (Algebra _ (Localization.Away (norm t)))

/-- The ring of functions is the localization of `k[x, y]` away from the norm. -/
instance : IsLocalization.Away (norm t) (CoordRing t) :=
  inferInstanceAs (IsLocalization.Away (norm t) (Localization.Away (norm t)))

/-- The ring of functions is an algebra over `k`. -/
instance : Algebra k (CoordRing t) :=
  ((algebraMap (MvPolynomial (Fin 2) k) (CoordRing t)).comp (algebraMap k _)).toAlgebra

/-- The scalars of `k` act on the ring of functions through `k[x, y]`. -/
instance : IsScalarTower k (MvPolynomial (Fin 2) k) (CoordRing t) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- The function `x`. -/
def x : CoordRing t := algebraMap (MvPolynomial (Fin 2) k) (CoordRing t) (MvPolynomial.X 0)

/-- The function `y`. -/
def y : CoordRing t := algebraMap (MvPolynomial (Fin 2) k) (CoordRing t) (MvPolynomial.X 1)

/-- The function `(x² - t y²)⁻¹`. -/
def uinv : CoordRing t := IsLocalization.Away.invSelf (norm t)

/-- The norm as a function on the group. -/
theorem algebraMap_norm : algebraMap _ (CoordRing t) (norm t) =
    x t ^ 2 - algebraMap k _ t * y t ^ 2 := by
  rw [norm, map_sub, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply]
  rfl

/-- The function `(x² - t y²)⁻¹` is the inverse of the norm. -/
theorem norm_mul_uinv : (x t ^ 2 - algebraMap k _ t * y t ^ 2) * uinv t = 1 := by
  rw [← algebraMap_norm]
  exact IsLocalization.Away.mul_invSelf (norm t)

variable {t} in
/-- Two algebra maps out of the ring of functions that agree on `x` and `y` are equal. -/
theorem algHom_ext {A : Type*} [CommRing A] [Algebra k A] {f g : CoordRing t →ₐ[k] A}
    (hx : f (x t) = g (x t)) (hy : f (y t) = g (y t)) : f = g := by
  have : f.comp (IsScalarTower.toAlgHom k _ (CoordRing t)) =
      g.comp (IsScalarTower.toAlgHom k _ (CoordRing t)) :=
    MvPolynomial.algHom_ext fun i : Fin 2 => by
      fin_cases i
      · exact hx
      · exact hy
  exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers (norm t))
    (congrArg AlgHom.toRingHom this))

/-- The algebra map out of the ring of functions that sends `x` to `a` and `y` to `b`, for
elements with `a² - t b²` a unit. -/
def lift {A : Type*} [CommRing A] [Algebra k A] (a b : A)
    (h : IsUnit (a ^ 2 - algebraMap k A t * b ^ 2)) : CoordRing t →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom (norm t) (f := MvPolynomial.aeval ![a, b])
    (by simpa [norm] using h)

/-- The algebra map `lift t a b h` sends `x` to `a`. -/
@[simp]
theorem lift_x {A : Type*} [CommRing A] [Algebra k A] (a b : A)
    (h : IsUnit (a ^ 2 - algebraMap k A t * b ^ 2)) : lift t a b h (x t) = a := by
  simp [lift, x]

/-- The algebra map `lift t a b h` sends `y` to `b`. -/
@[simp]
theorem lift_y {A : Type*} [CommRing A] [Algebra k A] (a b : A)
    (h : IsUnit (a ^ 2 - algebraMap k A t * b ^ 2)) : lift t a b h (y t) = b := by
  simp [lift, y]

/-- The norm is a unit of the ring of functions. -/
theorem isUnit_norm : IsUnit (x t ^ 2 - algebraMap k (CoordRing t) t * y t ^ 2) :=
  IsUnit.of_mul_eq_one _ (norm_mul_uinv t)

/-- The norm of the element with the coordinates `x ⊗ x + t y ⊗ y` and `x ⊗ y + y ⊗ x`, a product
of two elements, is a unit. -/
theorem isUnit_norm_comul : IsUnit ((x t ⊗ₜ[k] x t + t • (y t ⊗ₜ[k] y t)) ^ 2 -
    algebraMap k (CoordRing t ⊗[k] CoordRing t) t * (x t ⊗ₜ y t + y t ⊗ₜ x t) ^ 2) := by
  have h := ((isUnit_norm t).map (Algebra.TensorProduct.includeLeft :
      CoordRing t →ₐ[k] CoordRing t ⊗[k] CoordRing t)).mul
    ((isUnit_norm t).map (Algebra.TensorProduct.includeRight :
      CoordRing t →ₐ[k] CoordRing t ⊗[k] CoordRing t))
  have e : ∀ a b : CoordRing t, a ⊗ₜ[k] b =
      (Algebra.TensorProduct.includeLeft : CoordRing t →ₐ[k] CoordRing t ⊗[k] CoordRing t) a *
        (Algebra.TensorProduct.includeRight : CoordRing t →ₐ[k] CoordRing t ⊗[k] CoordRing t) b :=
    fun a b => by simp
  convert h using 1
  simp only [e, map_sub, map_mul, map_pow, AlgHom.commutes, Algebra.smul_def]
  ring

/-- The comultiplication `x ↦ x ⊗ x + t y ⊗ y`, `y ↦ x ⊗ y + y ⊗ x`. -/
def comulAlgHom : CoordRing t →ₐ[k] CoordRing t ⊗[k] CoordRing t :=
  lift t (x t ⊗ₜ x t + t • (y t ⊗ₜ y t)) (x t ⊗ₜ y t + y t ⊗ₜ x t) (isUnit_norm_comul t)

/-- The counit `x ↦ 1`, `y ↦ 0`. -/
def counitAlgHom : CoordRing t →ₐ[k] k := lift t 1 0 (by simp)

/-- The comultiplication, as an algebra map, at `x`. -/
theorem comulAlgHom_x : comulAlgHom t (x t) = x t ⊗ₜ x t + t • (y t ⊗ₜ y t) :=
  lift_x t _ _ (isUnit_norm_comul t)

/-- The comultiplication, as an algebra map, at `y`. -/
theorem comulAlgHom_y : comulAlgHom t (y t) = x t ⊗ₜ y t + y t ⊗ₜ x t :=
  lift_y t _ _ (isUnit_norm_comul t)

/-- The counit, as an algebra map, at `x`. -/
theorem counitAlgHom_x : counitAlgHom t (x t) = 1 := lift_x t _ _ _

/-- The counit, as an algebra map, at `y`. -/
theorem counitAlgHom_y : counitAlgHom t (y t) = 0 := lift_y t _ _ _

/-- The ring of functions is a bialgebra, with the comultiplication and the counit above. -/
instance : Bialgebra k (CoordRing t) := Bialgebra.ofAlgHom (comulAlgHom t) (counitAlgHom t)
  (by
    refine algHom_ext ?_ ?_ <;>
    · simp only [AlgHom.comp_apply, comulAlgHom_x, comulAlgHom_y, map_add, map_smul,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.tmul_add,
        TensorProduct.add_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add,
        AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.assoc_tmul]
      abel)
  (algHom_ext (by simp [comulAlgHom_x, counitAlgHom_x, counitAlgHom_y])
    (by simp [comulAlgHom_y, counitAlgHom_x, counitAlgHom_y]))
  (algHom_ext (by simp [comulAlgHom_x, counitAlgHom_x, counitAlgHom_y])
    (by simp [comulAlgHom_y, counitAlgHom_x, counitAlgHom_y]))

/-- The comultiplication at `x` is `x ⊗ x + t y ⊗ y`. -/
theorem comul_x : Coalgebra.comul (R := k) (x t) = x t ⊗ₜ x t + t • (y t ⊗ₜ y t) :=
  comulAlgHom_x t

/-- The comultiplication at `y` is `x ⊗ y + y ⊗ x`. -/
theorem comul_y : Coalgebra.comul (R := k) (y t) = x t ⊗ₜ y t + y t ⊗ₜ x t := comulAlgHom_y t

/-- The counit at `x` is `1`. -/
theorem counit_x : Coalgebra.counit (R := k) (x t) = 1 := counitAlgHom_x t

/-- The counit at `y` is `0`. -/
theorem counit_y : Coalgebra.counit (R := k) (y t) = 0 := counitAlgHom_y t

/-- The antipode `x ↦ x (x² - t y²)⁻¹`, `y ↦ -y (x² - t y²)⁻¹`. -/
def antipodeAlgHom : CoordRing t →ₐ[k] CoordRing t :=
  lift t (x t * uinv t) (-y t * uinv t)
    (IsUnit.of_mul_eq_one (x t ^ 2 - algebraMap k _ t * y t ^ 2) (by
      linear_combination ((x t ^ 2 - algebraMap k _ t * y t ^ 2) * uinv t + 1) * norm_mul_uinv t))

/-- The antipode, as an algebra map, at `x`. -/
theorem antipodeAlgHom_x : antipodeAlgHom t (x t) = x t * uinv t := lift_x t _ _ _

/-- The antipode, as an algebra map, at `y`. -/
theorem antipodeAlgHom_y : antipodeAlgHom t (y t) = -y t * uinv t := lift_y t _ _ _

/-- The ring of functions is a Hopf algebra, with the antipode above. -/
instance : HopfAlgebra k (CoordRing t) := HopfAlgebra.ofAlgHom (antipodeAlgHom t)
  (by
    refine algHom_ext ?_ ?_
    · rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_x, AlgHom.comp_apply,
        Bialgebra.counitAlgHom_apply, counit_x, map_one, map_add, map_smul]
      change antipodeAlgHom t (x t) * x t + t • (antipodeAlgHom t (y t) * y t) = 1
      rw [antipodeAlgHom_x, antipodeAlgHom_y, Algebra.smul_def]
      linear_combination norm_mul_uinv t
    · rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_y, AlgHom.comp_apply,
        Bialgebra.counitAlgHom_apply, counit_y, map_zero, map_add]
      change antipodeAlgHom t (x t) * y t + antipodeAlgHom t (y t) * x t = 0
      rw [antipodeAlgHom_x, antipodeAlgHom_y]
      ring)
  (by
    refine algHom_ext ?_ ?_
    · rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_x, AlgHom.comp_apply,
        Bialgebra.counitAlgHom_apply, counit_x, map_one, map_add, map_smul]
      change x t * antipodeAlgHom t (x t) + t • (y t * antipodeAlgHom t (y t)) = 1
      rw [antipodeAlgHom_x, antipodeAlgHom_y, Algebra.smul_def]
      linear_combination norm_mul_uinv t
    · rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_y, AlgHom.comp_apply,
        Bialgebra.counitAlgHom_apply, counit_y, map_zero, map_add]
      change x t * antipodeAlgHom t (y t) + y t * antipodeAlgHom t (x t) = 0
      rw [antipodeAlgHom_x, antipodeAlgHom_y]
      ring)

/-- The antipode at `x` is `x (x² - t y²)⁻¹`. -/
theorem antipode_x : HopfAlgebra.antipode k (x t) = x t * uinv t := antipodeAlgHom_x t

/-- The antipode at `y` is `-y (x² - t y²)⁻¹`. -/
theorem antipode_y : HopfAlgebra.antipode k (y t) = -y t * uinv t := antipodeAlgHom_y t

/-- The group is commutative. -/
instance : Coalgebra.IsCocomm k (CoordRing t) where
  comm_comp_comul := by
    have h : ((Algebra.TensorProduct.comm k (CoordRing t) (CoordRing t)).toAlgHom.comp
        (Bialgebra.comulAlgHom k (CoordRing t))) = Bialgebra.comulAlgHom k (CoordRing t) := by
      refine algHom_ext ?_ ?_
      · rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_x]
        simp
      · rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_y]
        simp [add_comm]
    exact congrArg AlgHom.toLinearMap h

/-- The group is smooth. -/
instance smooth : Algebra.Smooth k (CoordRing t) :=
  haveI : Algebra.Smooth (MvPolynomial (Fin 2) k) (CoordRing t) :=
    Algebra.Smooth.of_isLocalization_Away (norm t)
  haveI : Algebra.Smooth k (MvPolynomial (Fin 2) k) := ⟨inferInstance, inferInstance⟩
  Algebra.Smooth.comp k (MvPolynomial (Fin 2) k) (CoordRing t)

end Ring

section Character

variable {k : Type*} [Field k] (t : k) {K : Type*} [Field K] [Algebra k K] (s : K)

/-- The function `x + s y` on the base change of the group to an extension `K` that contains
`s`. -/
def character : K ⊗[k] CoordRing t := 1 ⊗ₜ x t + s • (1 ⊗ₜ y t)

variable (K) in
/-- The comultiplication of the base change to `K` at the function `x`. -/
theorem comul_one_tmul_x : Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[k] x t) =
    (1 ⊗ₜ x t) ⊗ₜ (1 ⊗ₜ x t) + algebraMap k K t • ((1 ⊗ₜ y t) ⊗ₜ (1 ⊗ₜ y t)) := by
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, comul_x,
    TensorProduct.tmul_add, map_add, TensorProduct.tmul_smul, ← algebraMap_smul K t, map_smul]
  rfl

variable (K) in
/-- The comultiplication of the base change to `K` at the function `y`. -/
theorem comul_one_tmul_y : Coalgebra.comul (R := K) ((1 : K) ⊗ₜ[k] y t) =
    (1 ⊗ₜ x t) ⊗ₜ (1 ⊗ₜ y t) + (1 ⊗ₜ y t) ⊗ₜ (1 ⊗ₜ x t) := by
  rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def, comul_y,
    TensorProduct.tmul_add, map_add]
  rfl

variable {s} in
/-- For a square root `s` of `t` the function `x + s y` is a character of the group. -/
theorem isGroupLikeElem_character (hs : s ^ 2 = algebraMap k K t) :
    IsGroupLikeElem K (character t s) := by
  refine ⟨?_, ?_⟩
  · rw [character, map_add, map_smul, TensorProduct.counit_tmul, TensorProduct.counit_tmul,
      counit_x, counit_y]
    simp
  · rw [character, map_add, map_smul, comul_one_tmul_x, comul_one_tmul_y, ← hs]
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add, smul_smul, pow_two]
    abel

variable {t}

/-- Two algebra maps out of the base change of the ring of functions that agree on `x` and `y`
are equal. -/
theorem baseChange_ext {R : Type*} [CommRing R] [Algebra K R] {f g : K ⊗[k] CoordRing t →ₐ[K] R}
    (hx : f (1 ⊗ₜ x t) = g (1 ⊗ₜ x t)) (hy : f (1 ⊗ₜ y t) = g (1 ⊗ₜ y t)) : f = g := by
  let := Algebra.compHom R (algebraMap k K)
  have : IsScalarTower k K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : (f.restrictScalars k).comp Algebra.TensorProduct.includeRight =
      (g.restrictScalars k).comp Algebra.TensorProduct.includeRight := algHom_ext hx hy
  exact baseChange_algHom_ext fun a => congrArg (fun φ : CoordRing t →ₐ[k] R => φ a) h

/-- Right translation by the point `a + b √t` sends the function `x` to `a x + t b y`. -/
theorem translate_one_tmul_x (h : K ⊗[k] CoordRing t →ₐ[K] K) :
    translate h ((1 : K) ⊗ₜ[k] x t) = h (1 ⊗ₜ x t) • ((1 : K) ⊗ₜ[k] x t) +
      (algebraMap k K t * h (1 ⊗ₜ y t)) • ((1 : K) ⊗ₜ[k] y t) := by
  rw [translate_one_tmul, comul_x, map_add, map_add, map_smul, map_smul, mul_smul,
    algebraMap_smul]
  simp [TensorProduct.smul_tmul']

/-- Right translation by the point `a + b √t` sends the function `y` to `b x + a y`. -/
theorem translate_one_tmul_y (h : K ⊗[k] CoordRing t →ₐ[K] K) :
    translate h ((1 : K) ⊗ₜ[k] y t) = h (1 ⊗ₜ y t) • ((1 : K) ⊗ₜ[k] x t) +
      h (1 ⊗ₜ x t) • ((1 : K) ⊗ₜ[k] y t) := by
  rw [translate_one_tmul, comul_y]
  simp [TensorProduct.smul_tmul']

end Character

section Unipotent

variable {k : Type*} [Field k] [CharP k 2] (t : k) {K : Type*} [Field K] [Algebra k K] {s : K}
  (hs : s ^ 2 = algebraMap k K t)

include hs in
/-- The norm of `1 + s X + X √t` is `1`, in characteristic `2`. -/
theorem norm_one_add : (1 + Polynomial.C s * Polynomial.X) ^ 2 -
    algebraMap k K[X] t * Polynomial.X ^ 2 = 1 := by
  have h2 : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
  have h3 : algebraMap k K[X] t = Polynomial.C s ^ 2 := by
    rw [← Polynomial.C_pow, hs]
    rfl
  rw [h3, CharTwo.add_sq, one_pow, mul_pow, add_sub_cancel_right]

/-- In characteristic `2`, the restriction of functions to the subgroup of the units `x + y √t`
with `x + s y = 1`, for a square root `s` of `t`: these are the `1 + s X + X √t`. -/
def unipotentRes : K ⊗[k] CoordRing t →ₐ[K] K[X] :=
  Algebra.TensorProduct.lift (Algebra.ofId K K[X])
    (lift t (1 + Polynomial.C s * Polynomial.X) Polynomial.X
      (by rw [norm_one_add t hs]; exact isUnit_one)) fun _ _ => Commute.all _ _

/-- The restriction of the function `x` is `1 + s X`. -/
theorem unipotentRes_x : unipotentRes t hs (1 ⊗ₜ x t) = 1 + Polynomial.C s * Polynomial.X := by
  rw [unipotentRes, Algebra.TensorProduct.lift_tmul, map_one, one_mul, lift_x]

/-- The restriction of the function `y` is `X`. -/
theorem unipotentRes_y : unipotentRes t hs (1 ⊗ₜ y t) = Polynomial.X := by
  rw [unipotentRes, Algebra.TensorProduct.lift_tmul, map_one, one_mul, lift_y]

/-- The restriction of the function `(x² - t y²)⁻¹` is `1`. -/
theorem unipotentRes_uinv : unipotentRes t hs (1 ⊗ₜ uinv t) = 1 := by
  have h := congrArg (((unipotentRes t hs).restrictScalars k).comp
    Algebra.TensorProduct.includeRight) (norm_mul_uinv t)
  rw [map_mul, map_sub, map_mul, map_pow, map_pow, AlgHom.commutes, map_one] at h
  change (unipotentRes t hs (1 ⊗ₜ x t) ^ 2 -
    algebraMap k K[X] t * unipotentRes t hs (1 ⊗ₜ y t) ^ 2) * unipotentRes t hs (1 ⊗ₜ uinv t) =
    1 at h
  rwa [unipotentRes_x, unipotentRes_y, norm_one_add t hs, one_mul] at h

/-- The units with `x + s y = 1` form a closed subgroup. -/
theorem isHopfIdeal_ker_unipotentRes : (RingHom.ker (unipotentRes t hs)).IsHopfIdeal K := by
  refine BorelTwo.isHopfIdeal_ker K (unipotentRes t hs)
    (Polynomial.aeval ((Polynomial.X : K[X]) ⊗ₜ[K] (1 : K[X]) + 1 ⊗ₜ[K] Polynomial.X))
    (baseChange_ext ?_ ?_) (Polynomial.aeval (0 : K)) (baseChange_ext ?_ ?_)
    (Polynomial.aeval (-Polynomial.X : K[X])) (baseChange_ext ?_ ?_)
  · have h2 : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
    have h3 : (Polynomial.C s * Polynomial.X : K[X]) = s • Polynomial.X :=
      (Polynomial.smul_eq_C_mul s).symm
    have h4 : s • s • ((Polynomial.X : K[X]) ⊗ₜ[K] (Polynomial.X : K[X])) +
        s • s • ((Polynomial.X : K[X]) ⊗ₜ[K] (Polynomial.X : K[X])) = 0 := by
      rw [← smul_add, ← smul_add, ← two_smul K, CharTwo.two_eq_zero, zero_smul, smul_zero,
        smul_zero]
    rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_one_tmul_x, AlgHom.comp_apply,
      unipotentRes_x, h3, map_add, map_smul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, unipotentRes_x, unipotentRes_y, h3, map_add, map_smul,
      map_one, Polynomial.aeval_X, ← hs, pow_two, mul_smul, Algebra.TensorProduct.one_def]
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, smul_add]
    linear_combination (exp := 1) h4
  · have h2 : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
    have h3 : (Polynomial.C s * Polynomial.X : K[X]) = s • Polynomial.X :=
      (Polynomial.smul_eq_C_mul s).symm
    have h4 : s • ((Polynomial.X : K[X]) ⊗ₜ[K] (Polynomial.X : K[X])) +
        s • ((Polynomial.X : K[X]) ⊗ₜ[K] (Polynomial.X : K[X])) = 0 := by
      rw [← smul_add, ← two_smul K, CharTwo.two_eq_zero, zero_smul, smul_zero]
    rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_one_tmul_y, AlgHom.comp_apply,
      unipotentRes_y, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, unipotentRes_x, unipotentRes_y, h3, Polynomial.aeval_X]
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul]
    linear_combination (exp := 1) h4
  · rw [AlgHom.comp_apply, counit_one_tmul, unipotentRes_x, counit_x]
    simp
  · rw [AlgHom.comp_apply, counit_one_tmul, unipotentRes_y, counit_y]
    simp
  · have h2 : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
    have h3 : HopfAlgebra.antipodeAlgHom K (K ⊗[k] CoordRing t) (1 ⊗ₜ x t) =
        1 ⊗ₜ x t * 1 ⊗ₜ uinv t := by
      change HopfAlgebra.antipode K (1 : K) ⊗ₜ[k] HopfAlgebra.antipode k (x t) = _
      rw [HopfAlgebra.antipode_one, antipode_x, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h3, map_mul, unipotentRes_uinv, mul_one,
      unipotentRes_x, map_add, map_one, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      CharTwo.neg_eq]
    rfl
  · have h3 : HopfAlgebra.antipodeAlgHom K (K ⊗[k] CoordRing t) (1 ⊗ₜ y t) =
        -(1 ⊗ₜ y t) * 1 ⊗ₜ uinv t := by
      change HopfAlgebra.antipode K (1 : K) ⊗ₜ[k] HopfAlgebra.antipode k (y t) = _
      rw [HopfAlgebra.antipode_one, antipode_y, neg_mul, neg_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, TensorProduct.tmul_neg]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h3, map_mul, unipotentRes_uinv, mul_one, map_neg,
      unipotentRes_y, Polynomial.aeval_X]

/-- The restriction of functions to the subgroup of the units with `x + s y = 1` is
surjective. -/
theorem unipotentRes_surjective : Function.Surjective (unipotentRes t hs) := fun p => by
  have h : (unipotentRes t hs).comp (Polynomial.aeval (1 ⊗ₜ y t)) = AlgHom.id K K[X] :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, Polynomial.aeval_X, unipotentRes_y]
      rfl)
  exact ⟨Polynomial.aeval (1 ⊗ₜ y t) p, congrArg (fun f : K[X] →ₐ[K] K[X] => f p) h⟩

/-- The subgroup of the units with `x + s y = 1` is smooth: its ring of functions is the
polynomial ring. -/
theorem smooth_quotient_ker_unipotentRes :
    Algebra.Smooth K ((K ⊗[k] CoordRing t) ⧸ RingHom.ker (unipotentRes t hs)) :=
  have : Algebra.Smooth K K[X] := ⟨inferInstance, inferInstance⟩
  Algebra.Smooth.of_equiv
    (Ideal.quotientKerAlgEquivOfSurjective (unipotentRes_surjective t hs)).symm

/-- The subgroup of the units with `x + s y = 1` is connected. -/
theorem connectedSpace_quotient_ker_unipotentRes :
    ConnectedSpace (PrimeSpectrum ((K ⊗[k] CoordRing t) ⧸ RingHom.ker (unipotentRes t hs))) := by
  have : (RingHom.ker (unipotentRes t hs)).IsPrime := RingHom.ker_isPrime _
  infer_instance

/-- The function `x + s y - 1` vanishes on the subgroup of the units with `x + s y = 1`. -/
theorem character_sub_one_mem_ker_unipotentRes :
    character t s - 1 ∈ RingHom.ker (unipotentRes t hs) := by
  have h2 : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
  rw [RingHom.mem_ker, character, map_sub, map_one, map_add, map_smul, unipotentRes_x,
    unipotentRes_y, Polynomial.smul_eq_C_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero,
    sub_self]

/-- The function `y` does not vanish on the subgroup of the units with `x + s y = 1`. -/
theorem one_tmul_y_notMem_ker_unipotentRes :
    (1 : K) ⊗ₜ[k] y t ∉ RingHom.ker (unipotentRes t hs) := by
  rw [RingHom.mem_ker, unipotentRes_y]
  exact Polynomial.X_ne_zero

/-- The units with `x + s y = 1` are unipotent: right translation by such a point, which is its
own inverse, satisfies `(ρ - 1) ^ 2 = ρ ^ 2 - 1 = 0` in characteristic `2`. -/
theorem pow_two_eq_zero_of_forall_mem_ker_unipotentRes (h : K ⊗[k] CoordRing t →ₐ[K] K)
    (hh : ∀ b ∈ RingHom.ker (unipotentRes t hs), h b = 0) :
    ((translate h).toLinearMap - 1) ^ 2 = 0 := by
  have h2 : CharP K 2 := charP_of_injective_algebraMap (algebraMap k K).injective 2
  have h1 : h (1 ⊗ₜ x t) = 1 + s * h (1 ⊗ₜ y t) := by
    have h3 := hh _ (character_sub_one_mem_ker_unipotentRes t hs)
    rw [character, map_sub, map_one, map_add, map_smul, smul_eq_mul] at h3
    linear_combination h3 - s * h (1 ⊗ₜ y t) * CharTwo.two_eq_zero (R := K)
  have h0 : (2 : K) = 0 := CharTwo.two_eq_zero
  have h4 : (translate h).comp (translate h) = AlgHom.id K _ := by
    refine baseChange_ext ?_ ?_
    · rw [AlgHom.comp_apply, AlgHom.id_apply, translate_one_tmul_x, map_add, map_smul, map_smul,
        translate_one_tmul_x, translate_one_tmul_y, h1, ← hs]
      match_scalars
      · linear_combination (s * h (1 ⊗ₜ y t) + s ^ 2 * h (1 ⊗ₜ y t) ^ 2) * h0
      · linear_combination (s ^ 2 * h (1 ⊗ₜ y t) * (1 + s * h (1 ⊗ₜ y t))) * h0
    · rw [AlgHom.comp_apply, AlgHom.id_apply, translate_one_tmul_y, map_add, map_smul, map_smul,
        translate_one_tmul_x, translate_one_tmul_y, h1, ← hs]
      match_scalars
      · linear_combination (h (1 ⊗ₜ y t) * (1 + s * h (1 ⊗ₜ y t))) * h0
      · linear_combination (s * h (1 ⊗ₜ y t) + s ^ 2 * h (1 ⊗ₜ y t) ^ 2) * h0
  refine LinearMap.ext fun b => ?_
  have h5 : translate h (translate h b) = b := congrArg (fun φ : _ →ₐ[K] _ => φ b) h4
  have h6 : b - translate h b - (translate h b - b) = (2 : K) • (b - translate h b) := by module
  rw [pow_two, Module.End.mul_apply, sub_one_apply, sub_one_apply, map_sub, h5, h6, h0, zero_smul,
    LinearMap.zero_apply]

end Unipotent

section Descent

variable {k : Type*} [Field k] {t : k}

/-- For an element `s` of an extension `K` of `k` that does not lie in `k`, an element
`1 ⊗ a + s ⊗ b` of `K ⊗[k] B` vanishes only for `a = b = 0`. -/
theorem eq_zero_of_one_tmul_add_smul {K : Type*} [Field K] [Algebra k K] {s : K}
    (hs : s ∉ Set.range (algebraMap k K)) {B : Type*} [CommRing B] [Algebra k B] {a b : B}
    (h : (1 : K) ⊗ₜ[k] a + s • ((1 : K) ⊗ₜ[k] b) = 0) : a = 0 ∧ b = 0 := by
  have h1 : s ∉ Submodule.span k {(1 : K)} := fun h2 => by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
    exact hs ⟨c, by rw [← hc, Algebra.smul_def, mul_one]⟩
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_notMem h1
  have h2 : f 1 = 0 := hle (Submodule.mem_span_singleton_self _)
  have h3 := congrArg (fun z => TensorProduct.lid k B (LinearMap.rTensor B f z)) h
  simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one, map_add, LinearMap.rTensor_tmul, h2,
    TensorProduct.zero_tmul, zero_add, TensorProduct.lid_tmul, map_zero, smul_eq_zero] at h3
  have hb : b = 0 := h3.resolve_left hf
  refine ⟨?_, hb⟩
  rw [hb, TensorProduct.tmul_zero, smul_zero, add_zero] at h
  exact Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
    (h.trans (map_zero (Algebra.TensorProduct.includeRight : B →ₐ[k] K ⊗[k] B)).symm)

/-- If `t` is not a square in `k`, then a smooth subgroup over `k` all of whose points in an
algebraically closed extension `K` are unipotent is trivial: its ideal contains the augmentation
ideal.  For a square root `s` of `t` in `K` the character `x + s y` takes the value `1` at all
points of the subgroup, so that `(x - 1) + s y` vanishes on it, and with it `x - 1` and `y`. -/
theorem ker_counit_le_of_unipotent (ht : ¬ IsSquare t) (K : Type*) [Field K] [Algebra k K]
    [IsAlgClosed K] {I : Ideal (CoordRing t)} [Algebra.Smooth k (CoordRing t ⧸ I)]
    (hu : ∀ h : K ⊗[k] CoordRing t →ₐ[K] K, (∀ a ∈ I, h (1 ⊗ₜ[k] a) = 0) →
      ∀ b, ∃ n : ℕ, (((translate h).toLinearMap - 1) ^ n) b = 0) :
    RingHom.ker (Bialgebra.counitAlgHom k (CoordRing t)) ≤ I := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k K t) two_pos
  have hs' : s ∉ Set.range (algebraMap k K) := by
    rintro ⟨c, rfl⟩
    rw [← map_pow] at hs
    exact ht ⟨c, ((algebraMap k K).injective hs).symm.trans (pow_two c)⟩
  have : Algebra.Smooth K (K ⊗[k] (CoordRing t ⧸ I)) := ⟨inferInstance, inferInstance⟩
  have h1 : (1 : K) ⊗ₜ[k] (Ideal.Quotient.mk I (x t) - 1) +
      s • ((1 : K) ⊗ₜ[k] Ideal.Quotient.mk I (y t)) = 0 := by
    refine eq_zero_of_forall_algHom_eq_zero_of_smooth (K := K) fun φ => ?_
    have h2 := apply_eq_one_of_isGroupLikeElem
      (φ.comp (Algebra.TensorProduct.map (AlgHom.id K K) (Ideal.Quotient.mkₐ k I)))
      (isGroupLikeElem_character t hs) (hu _ (fun a ha => by
        rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq_zero_iff_mem.2 ha, TensorProduct.tmul_zero, map_zero]) _)
    rw [AlgHom.comp_apply, character, map_add, map_smul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, Ideal.Quotient.mkₐ_eq_mk, AlgHom.id_apply] at h2
    rw [TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def, sub_add_eq_add_sub, map_sub, h2,
      map_one, sub_self]
  obtain ⟨hx, hy⟩ := eq_zero_of_one_tmul_add_smul hs' h1
  have h2 : Ideal.Quotient.mkₐ k I =
      (Algebra.ofId k (CoordRing t ⧸ I)).comp (Bialgebra.counitAlgHom k (CoordRing t)) :=
    algHom_ext (by
      rw [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_x, map_one]
      exact sub_eq_zero.1 hx) (by
      rw [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_y, map_zero]
      exact hy)
  intro a ha
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, h2, AlgHom.comp_apply,
    (RingHom.mem_ker).1 ha, map_zero]

end Descent

end Supplements.QuadraticUnits
