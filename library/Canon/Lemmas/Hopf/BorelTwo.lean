/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hopf.GeometricPoints
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The group of upper triangular `2 × 2` matrices as an affine group scheme

The group `B` of the invertible upper triangular matrices `(a, b; 0, d)` is a connected
solvable affine group scheme that is not commutative. Its ring of functions is
`k[a, b, d, (a d)⁻¹]` with `Δ a = a ⊗ a`, `Δ b = a ⊗ b + b ⊗ d`, `Δ d = d ⊗ d`.

* `BorelTwo.CoordRing k`: the ring of functions, a commutative Hopf algebra.
* `BorelTwo.point`: the point `(a, b; 0, d)` in an algebra, and `BorelTwo.point_mul_point`: the
  product of points is the product of matrices.
* `BorelTwo.scalarRes`, `BorelTwo.unipotentRes`: the restriction of functions to the scalar
  matrices and to the matrices `(1, b; 0, 1)`; their kernels are the Hopf ideals of the
  subgroup of the scalar matrices and of the unipotent subgroup.
* `BorelTwo.forall_mem_ker_scalarRes_iff`, `BorelTwo.forall_mem_ker_unipotentRes_iff`: the
  points of the two subgroups.
* `BorelTwo.mem_commutator_iff`: the commutator subgroup of the points in an infinite field is
  the group of the points of the unipotent subgroup.
* `BorelTwo.exists_forall_mul_comm`: over the field with two elements a matrix that is not
  scalar commutes with all points in that field.
-/

open scoped TensorProduct LaurentPolynomial Polynomial commutatorElement

open WithConv

noncomputable section

namespace BorelTwo

section Ring

variable (k : Type*) [CommRing k]

/-- The polynomial `a d` in `k[a, b, d]`. -/
def diag : MvPolynomial (Fin 3) k := MvPolynomial.X 0 * MvPolynomial.X 2

/-- The ring of functions `k[a, b, d, (a d)⁻¹]` on the group of the invertible upper
triangular matrices `(a, b; 0, d)`. -/
def CoordRing := Localization.Away (diag k)

/-- The ring of functions `k[a, b, d, (a d)⁻¹]` is a commutative ring. -/
instance : CommRing (CoordRing k) := inferInstanceAs (CommRing (Localization.Away (diag k)))

/-- The ring of functions is an algebra over the polynomial ring `k[a, b, d]`. -/
instance : Algebra (MvPolynomial (Fin 3) k) (CoordRing k) :=
  inferInstanceAs (Algebra _ (Localization.Away (diag k)))

/-- The ring of functions is the localization of `k[a, b, d]` away from `a d`. -/
instance : IsLocalization.Away (diag k) (CoordRing k) :=
  inferInstanceAs (IsLocalization.Away (diag k) (Localization.Away (diag k)))

/-- The ring of functions is an algebra over `k`. -/
instance : Algebra k (CoordRing k) :=
  ((algebraMap (MvPolynomial (Fin 3) k) (CoordRing k)).comp (algebraMap k _)).toAlgebra

/-- The scalars of `k` act on the ring of functions through `k[a, b, d]`. -/
instance : IsScalarTower k (MvPolynomial (Fin 3) k) (CoordRing k) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

variable {k}

/-- The coordinate `a`, `b` or `d`, for the index `0`, `1` or `2`. -/
def y (i : Fin 3) : CoordRing k :=
  algebraMap (MvPolynomial (Fin 3) k) (CoordRing k) (MvPolynomial.X i)

/-- The function `(a d)⁻¹`. -/
def uinv : CoordRing k := IsLocalization.Away.invSelf (diag k)

/-- The function `(a d)⁻¹` is the inverse of `a d`. -/
theorem ad_mul_uinv : y 0 * y 2 * (uinv : CoordRing k) = 1 := by
  have : algebraMap _ (CoordRing k) (diag k) = y 0 * y 2 := by simp [diag, y]
  rw [← this]
  exact IsLocalization.Away.mul_invSelf (diag k)

/-- Two algebra maps out of the ring of functions that agree on `a`, `b`, `d` are equal. -/
theorem algHom_ext {A : Type*} [CommRing A] [Algebra k A] {f g : CoordRing k →ₐ[k] A}
    (h : ∀ i, f (y i) = g (y i)) : f = g := by
  have : f.comp (IsScalarTower.toAlgHom k _ (CoordRing k)) =
      g.comp (IsScalarTower.toAlgHom k _ (CoordRing k)) :=
    MvPolynomial.algHom_ext h
  exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (Submonoid.powers (diag k))
    (congrArg AlgHom.toRingHom this))

/-- The algebra map out of the ring of functions that sends `a`, `b`, `d` to `v 0`, `v 1`,
`v 2`, for `v 0 * v 2` a unit. -/
def lift {A : Type*} [CommRing A] [Algebra k A] (v : Fin 3 → A) (hv : IsUnit (v 0 * v 2)) :
    CoordRing k →ₐ[k] A :=
  IsLocalization.Away.liftAlgHom (diag k) (f := MvPolynomial.aeval v)
    (by simpa only [diag, map_mul, MvPolynomial.aeval_X] using hv)

/-- The algebra map `lift v hv` sends the coordinates `a`, `b`, `d` to `v 0`, `v 1`, `v 2`. -/
@[simp]
theorem lift_y {A : Type*} [CommRing A] [Algebra k A] (v : Fin 3 → A)
    (hv : IsUnit (v 0 * v 2)) (i : Fin 3) : lift v hv (y i : CoordRing k) = v i := by
  simp [lift, y]

/-- The function `a d` is a unit of the ring of functions. -/
theorem isUnit_y_zero_mul_y_two : IsUnit (y 0 * y 2 : CoordRing k) :=
  IsUnit.of_mul_eq_one _ ad_mul_uinv

/-- The comultiplication `a ↦ a ⊗ a`, `b ↦ a ⊗ b + b ⊗ d`, `d ↦ d ⊗ d`. -/
def comulAlgHom : CoordRing k →ₐ[k] CoordRing k ⊗[k] CoordRing k :=
  lift ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] (by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Algebra.TensorProduct.tmul_mul_tmul]
    exact IsUnit.of_mul_eq_one (uinv ⊗ₜ uinv) (by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ad_mul_uinv, Algebra.TensorProduct.one_def]))

/-- The counit `a, d ↦ 1`, `b ↦ 0`. -/
def counitAlgHom : CoordRing k →ₐ[k] k := lift ![1, 0, 1] (by simp)

/-- The comultiplication, as an algebra map, on the coordinates: `a ↦ a ⊗ a`, `b ↦ a ⊗ b + b ⊗ d`,
`d ↦ d ⊗ d`. -/
theorem comulAlgHom_y (i : Fin 3) : comulAlgHom (y i : CoordRing k) =
    ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] i := lift_y _ _ _

/-- The counit, as an algebra map, on the coordinates: `a, d ↦ 1` and `b ↦ 0`. -/
theorem counitAlgHom_y (i : Fin 3) : counitAlgHom (y i : CoordRing k) = ![1, 0, 1] i :=
  lift_y _ _ _

/-- The ring of functions is a bialgebra, with the comultiplication and the counit above. -/
instance : Bialgebra k (CoordRing k) := Bialgebra.ofAlgHom comulAlgHom counitAlgHom
  (algHom_ext fun i => by
    fin_cases i <;> simp [comulAlgHom_y, TensorProduct.tmul_add, TensorProduct.add_tmul,
      add_assoc])
  (algHom_ext fun i => by
    fin_cases i <;> simp [comulAlgHom_y, counitAlgHom_y])
  (algHom_ext fun i => by
    fin_cases i <;> simp [comulAlgHom_y, counitAlgHom_y])

/-- The comultiplication of the bialgebra on the coordinates: `a ↦ a ⊗ a`, `b ↦ a ⊗ b + b ⊗ d`, `d ↦
d ⊗ d`. -/
theorem bialgebra_comulAlgHom_y (i : Fin 3) : Bialgebra.comulAlgHom k (CoordRing k) (y i) =
    ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] i := comulAlgHom_y i

/-- The counit of the bialgebra on the coordinates: `a, d ↦ 1` and `b ↦ 0`. -/
theorem bialgebra_counitAlgHom_y (i : Fin 3) :
    Bialgebra.counitAlgHom k (CoordRing k) (y i) = ![1, 0, 1] i := counitAlgHom_y i

/-- The comultiplication of the coalgebra on the coordinates: `a ↦ a ⊗ a`, `b ↦ a ⊗ b + b ⊗ d`, `d ↦
d ⊗ d`. -/
theorem comul_y (i : Fin 3) : Coalgebra.comul (R := k) (y i : CoordRing k) =
    ![y 0 ⊗ₜ y 0, y 0 ⊗ₜ y 1 + y 1 ⊗ₜ y 2, y 2 ⊗ₜ y 2] i := comulAlgHom_y i

/-- The counit of the coalgebra on the coordinates: `a, d ↦ 1` and `b ↦ 0`. -/
theorem counit_y (i : Fin 3) : Coalgebra.counit (R := k) (y i : CoordRing k) = ![1, 0, 1] i :=
  counitAlgHom_y i

/-- The antipode `a ↦ a⁻¹`, `b ↦ -b (a d)⁻¹`, `d ↦ d⁻¹`. -/
def antipodeAlgHom : CoordRing k →ₐ[k] CoordRing k :=
  lift ![y 2 * uinv, -y 1 * uinv, y 0 * uinv]
    (IsUnit.of_mul_eq_one (y 0 * y 2) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linear_combination (y 0 * y 2 * uinv + 1) * ad_mul_uinv (k := k)))

/-- The antipode, as an algebra map, on the coordinates: `a ↦ d (a d)⁻¹`, `b ↦ -b (a d)⁻¹`, `d ↦ a
(a d)⁻¹`. -/
theorem antipodeAlgHom_y (i : Fin 3) : antipodeAlgHom (y i : CoordRing k) =
    ![y 2 * uinv, -y 1 * uinv, y 0 * uinv] i := lift_y _ _ _

/-- The ring of functions is a Hopf algebra, with the antipode above. -/
instance : HopfAlgebra k (CoordRing k) := HopfAlgebra.ofAlgHom antipodeAlgHom
  (algHom_ext fun i => by
    rw [AlgHom.comp_apply, bialgebra_comulAlgHom_y, AlgHom.comp_apply, bialgebra_counitAlgHom_y]
    fin_cases i <;> simp [antipodeAlgHom] <;>
      first | ring1 | linear_combination ad_mul_uinv (k := k))
  (algHom_ext fun i => by
    rw [AlgHom.comp_apply, bialgebra_comulAlgHom_y, AlgHom.comp_apply, bialgebra_counitAlgHom_y]
    fin_cases i <;> simp [antipodeAlgHom] <;>
      first | ring1 | linear_combination ad_mul_uinv (k := k))

/-- The antipode of the Hopf algebra on the coordinates: `a ↦ d (a d)⁻¹`, `b ↦ -b (a d)⁻¹`, `d ↦ a
(a d)⁻¹`. -/
theorem antipode_y (i : Fin 3) : HopfAlgebra.antipode k (y i : CoordRing k) =
    ![y 2 * uinv, -y 1 * uinv, y 0 * uinv] i := antipodeAlgHom_y i

end Ring

section Points

variable {k : Type*} [CommRing k] {R : Type*} [CommRing R] [Algebra k R]

/-- Two points of the group that agree on `a`, `b`, `d` are equal. -/
theorem conv_ext {f g : WithConv (CoordRing k →ₐ[k] R)}
    (h : ∀ i, f.ofConv (y i) = g.ofConv (y i)) : f = g :=
  WithConv.ofConv_injective (algHom_ext h)

/-- The entry `a` of a product of points is the product of the entries `a`. -/
theorem convMul_apply_y_zero (f g : WithConv (CoordRing k →ₐ[k] R)) :
    (f * g).ofConv (y 0) = f.ofConv (y 0) * g.ofConv (y 0) := by
  rw [AlgHom.convMul_apply, comul_y]
  simp

/-- The entry `b` of the product of the points `(a, b; 0, d)` and `(a', b'; 0, d')` is
`a b' + b d'`. -/
theorem convMul_apply_y_one (f g : WithConv (CoordRing k →ₐ[k] R)) :
    (f * g).ofConv (y 1) = f.ofConv (y 0) * g.ofConv (y 1) + f.ofConv (y 1) * g.ofConv (y 2) := by
  rw [AlgHom.convMul_apply, comul_y]
  simp

/-- The entry `d` of a product of points is the product of the entries `d`. -/
theorem convMul_apply_y_two (f g : WithConv (CoordRing k →ₐ[k] R)) :
    (f * g).ofConv (y 2) = f.ofConv (y 2) * g.ofConv (y 2) := by
  rw [AlgHom.convMul_apply, comul_y]
  simp

/-- The entries `a` and `d` of a point are units. -/
theorem isUnit_apply_y_zero (g : CoordRing k →ₐ[k] R) : IsUnit (g (y 0)) :=
  (isUnit_of_mul_isUnit_left (isUnit_y_zero_mul_y_two (k := k))).map g

/-- The entry `d` of a point is a unit. -/
theorem isUnit_apply_y_two (g : CoordRing k →ₐ[k] R) : IsUnit (g (y 2)) :=
  (isUnit_of_mul_isUnit_right (isUnit_y_zero_mul_y_two (k := k))).map g

/-- The point `(a, b; 0, d)` of the group in an algebra `R`, for units `a`, `d` and an element
`b` of `R`. -/
def point (a d : Rˣ) (b : R) : (WithConv (CoordRing k →ₐ[k] R))ˣ :=
  HopfPoint.ofAlgHom (lift ![(a : R), b, (d : R)] (a.isUnit.mul d.isUnit))

/-- The point `(a, b; 0, d)` takes the values `a`, `b`, `d` on the three coordinates. -/
theorem point_apply_y (a d : Rˣ) (b : R) (i : Fin 3) :
    (point (k := k) a d b).val.ofConv (y i) = ![(a : R), b, (d : R)] i :=
  lift_y _ (a.isUnit.mul d.isUnit) _

end Points

section Kernel

variable (k : Type*) [Field k] {A : Type*} [CommRing A] [HopfAlgebra k A]
  {B : Type*} [CommRing B] [Algebra k B]

/-- The kernel of an algebra map `f` out of a commutative Hopf algebra is a Hopf ideal as soon
as the comultiplication, the counit and the antipode pass through `f`. -/
theorem isHopfIdeal_ker (f : A →ₐ[k] B) (δ : B →ₐ[k] B ⊗[k] B)
    (hδ : (Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom k A) = δ.comp f)
    (ε : B →ₐ[k] k) (hε : ε.comp f = Bialgebra.counitAlgHom k A)
    (s : B →ₐ[k] B) (hs : f.comp (HopfAlgebra.antipodeAlgHom k A) = s.comp f) :
    (RingHom.ker f).IsHopfIdeal k := by
  set I : Submodule k A := (RingHom.ker f).restrictScalars k with hI
  have hle : I ≤ LinearMap.ker f.toLinearMap := fun x hx => hx
  have hinj : Function.Injective (I.liftQ f.toLinearMap hle) := by
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.ker_liftQ_eq_bot _ _ _ fun x hx => hx
  refine { counit_eq_zero := fun x hx => ?_, map_mkQ_comul_eq_zero := fun x hx => ?_,
           antipode_mem := fun x hx => ?_ }
  · have h1 := congrArg (fun g : A →ₐ[k] k => g x) hε
    have hx' : f x = 0 := hx
    change ε (f x) = Coalgebra.counit (R := k) x at h1
    rw [← h1, hx', map_zero]
  · apply TensorProduct.map_injective_of_flat_flat _ _ hinj hinj
    rw [map_zero, ← LinearMap.comp_apply, ← TensorProduct.map_comp, Submodule.liftQ_mkQ]
    have h1 := congrArg (fun g : A →ₐ[k] B ⊗[k] B => g x) hδ
    have hx' : f x = 0 := hx
    change Algebra.TensorProduct.map f f (Coalgebra.comul (R := k) x) = δ (f x) at h1
    rw [hx', map_zero] at h1
    exact h1
  · have h1 := congrArg (fun g : A →ₐ[k] B => g x) hs
    have hx' : f x = 0 := hx
    change f (HopfAlgebra.antipode k x) = s (f x) at h1
    rw [hx', map_zero] at h1
    exact h1

end Kernel

section Subgroups

variable (k : Type*) [Field k]

/-- The restriction of functions to the subgroup of the scalar matrices, a multiplicative
group: `a, d ↦ T` and `b ↦ 0`. -/
def scalarRes : CoordRing k →ₐ[k] k[T;T⁻¹] :=
  lift ![LaurentPolynomial.T 1, 0, LaurentPolynomial.T 1]
    ((LaurentPolynomial.isUnit_T 1).mul (LaurentPolynomial.isUnit_T 1))

/-- The restriction to the scalar matrices on the coordinates: `a, d ↦ T` and `b ↦ 0`. -/
theorem scalarRes_y (i : Fin 3) :
    scalarRes k (y i) = ![LaurentPolynomial.T 1, 0, LaurentPolynomial.T 1] i :=
  lift_y _ ((LaurentPolynomial.isUnit_T 1).mul (LaurentPolynomial.isUnit_T 1)) _

/-- The restriction of functions to the subgroup of the unipotent matrices `(1, b; 0, 1)`, an
additive group: `a, d ↦ 1` and `b ↦ X`. -/
def unipotentRes : CoordRing k →ₐ[k] k[X] :=
  lift ![1, Polynomial.X, 1] (by simp)

/-- The restriction to the unipotent matrices on the coordinates: `a, d ↦ 1` and `b ↦ X`. -/
theorem unipotentRes_y (i : Fin 3) : unipotentRes k (y i) = ![1, Polynomial.X, 1] i :=
  lift_y _ (by simp) _

variable {k} in
/-- An algebra map out of the ring of functions sends `(a d)⁻¹` to the inverse of the image
of `a d`. -/
theorem apply_uinv_eq {B : Type*} [CommRing B] [Algebra k B] (g : CoordRing k →ₐ[k] B) {c : B}
    (hc : g (y 0) * g (y 2) * c = 1) : g uinv = c := by
  have h := congrArg g (ad_mul_uinv (k := k))
  rw [map_mul, map_mul, map_one] at h
  calc g uinv = g uinv * (g (y 0) * g (y 2) * c) := by rw [hc, mul_one]
    _ = g (y 0) * g (y 2) * g uinv * c := by ring
    _ = c := by rw [h, one_mul]

/-- The restriction of `(a d)⁻¹` to the scalar matrices is `T⁻²`. -/
theorem scalarRes_uinv : scalarRes k uinv = LaurentPolynomial.T (-2) :=
  apply_uinv_eq _ <| by
    rw [scalarRes_y, scalarRes_y]
    change LaurentPolynomial.T 1 * LaurentPolynomial.T 1 * LaurentPolynomial.T (-2) = 1
    rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
    exact LaurentPolynomial.T_zero

/-- The restriction of `(a d)⁻¹` to the unipotent matrices is `1`. -/
theorem unipotentRes_uinv : unipotentRes k uinv = 1 :=
  apply_uinv_eq _ <| by
    rw [unipotentRes_y, unipotentRes_y]
    change (1 : k[X]) * 1 * 1 = 1
    rw [mul_one, mul_one]

/-- The kernel of the restriction to the scalar matrices is a Hopf ideal. -/
theorem isHopfIdeal_ker_scalarRes : (RingHom.ker (scalarRes k)).IsHopfIdeal k := by
  refine isHopfIdeal_ker k (scalarRes k) (Bialgebra.comulAlgHom k k[T;T⁻¹])
    (algHom_ext fun i => ?_) (Bialgebra.counitAlgHom k k[T;T⁻¹]) (algHom_ext fun i => ?_)
    (HopfAlgebra.antipodeAlgHom k k[T;T⁻¹]) (algHom_ext fun i => ?_)
  · rw [AlgHom.comp_apply, bialgebra_comulAlgHom_y, AlgHom.comp_apply, scalarRes_y]
    fin_cases i <;> simp [scalarRes_y]
  · rw [AlgHom.comp_apply, bialgebra_counitAlgHom_y, scalarRes_y]
    fin_cases i <;> simp
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, scalarRes_y]
    change scalarRes k (HopfAlgebra.antipode k (y i)) = HopfAlgebra.antipode k _
    rw [antipode_y]
    fin_cases i
    · change scalarRes k (y 2 * uinv) = HopfAlgebra.antipode k (LaurentPolynomial.T 1)
      rw [map_mul, scalarRes_y, scalarRes_uinv, LaurentPolynomial.antipode_T]
      exact (LaurentPolynomial.T_add 1 (-2)).symm
    · change scalarRes k (-y 1 * uinv) = HopfAlgebra.antipode k (0 : k[T;T⁻¹])
      rw [map_mul, map_neg, scalarRes_y, map_zero]
      change -(0 : k[T;T⁻¹]) * _ = 0
      rw [neg_zero, zero_mul]
    · change scalarRes k (y 0 * uinv) = HopfAlgebra.antipode k (LaurentPolynomial.T 1)
      rw [map_mul, scalarRes_y, scalarRes_uinv, LaurentPolynomial.antipode_T]
      exact (LaurentPolynomial.T_add 1 (-2)).symm

/-- The kernel of the restriction to the unipotent matrices is a Hopf ideal. -/
theorem isHopfIdeal_ker_unipotentRes : (RingHom.ker (unipotentRes k)).IsHopfIdeal k := by
  refine isHopfIdeal_ker k (unipotentRes k)
    (Polynomial.aeval ((Polynomial.X : k[X]) ⊗ₜ[k] (1 : k[X]) + 1 ⊗ₜ[k] Polynomial.X))
    (algHom_ext fun i => ?_) (Polynomial.aeval (0 : k)) (algHom_ext fun i => ?_)
    (Polynomial.aeval (-Polynomial.X : k[X])) (algHom_ext fun i => ?_)
  · rw [AlgHom.comp_apply, bialgebra_comulAlgHom_y, AlgHom.comp_apply, unipotentRes_y]
    fin_cases i
    · simp only [unipotentRes_y, Fin.zero_eta, Matrix.cons_val_zero,
        Algebra.TensorProduct.map_tmul, map_one]
      exact Algebra.TensorProduct.one_def.symm
    · simp only [unipotentRes_y, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_add,
        Algebra.TensorProduct.map_tmul, Polynomial.aeval_X]
      exact add_comm _ _
    · simp only [unipotentRes_y, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Algebra.TensorProduct.map_tmul, map_one]
      exact Algebra.TensorProduct.one_def.symm
  · rw [AlgHom.comp_apply, bialgebra_counitAlgHom_y, unipotentRes_y]
    fin_cases i <;> simp
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, unipotentRes_y]
    change unipotentRes k (HopfAlgebra.antipode k (y i)) = _
    rw [antipode_y]
    fin_cases i <;> simp [unipotentRes_y, unipotentRes_uinv]

end Subgroups

section Criteria

variable (k : Type*) [Field k] {R : Type*} [CommRing R] [Algebra k R]

/-- A point vanishes on the kernel of the restriction to the scalar matrices exactly if it is
a scalar matrix: `b = 0` and `a = d`. -/
theorem forall_mem_ker_scalarRes_iff (g : CoordRing k →ₐ[k] R) :
    (∀ x ∈ RingHom.ker (scalarRes k), g x = 0) ↔ g (y 1) = 0 ∧ g (y 0) = g (y 2) := by
  constructor
  · intro h
    refine ⟨h _ ?_, sub_eq_zero.1 ?_⟩
    · rw [RingHom.mem_ker, scalarRes_y]
      rfl
    · rw [← map_sub]
      refine h _ ?_
      rw [RingHom.mem_ker, map_sub, scalarRes_y, scalarRes_y]
      exact sub_self _
  · rintro ⟨h1, h02⟩ x hx
    have hg : g = ((HopfPoint.gmPoint k (isUnit_apply_y_zero g).unit).val.ofConv).comp
        (scalarRes k) := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, scalarRes_y]
      fin_cases i
      · exact ((HopfPoint.gmPoint_T k _ 1).trans (by rw [zpow_one]; rfl)).symm
      · exact h1.trans (map_zero _).symm
      · exact h02.symm.trans ((HopfPoint.gmPoint_T k _ 1).trans (by rw [zpow_one]; rfl)).symm
    rw [hg, AlgHom.comp_apply, (RingHom.mem_ker).1 hx, map_zero]

/-- A point vanishes on the kernel of the restriction to the unipotent matrices exactly if it
is unipotent: `a = d = 1`. -/
theorem forall_mem_ker_unipotentRes_iff (g : CoordRing k →ₐ[k] R) :
    (∀ x ∈ RingHom.ker (unipotentRes k), g x = 0) ↔ g (y 0) = 1 ∧ g (y 2) = 1 := by
  constructor
  · intro h
    have key : ∀ i : Fin 3, i ≠ 1 → g (y i) = 1 := fun i hi => by
      refine sub_eq_zero.1 ?_
      rw [← map_one g, ← map_sub]
      refine h _ ?_
      rw [RingHom.mem_ker, map_sub, map_one, unipotentRes_y]
      fin_cases i
      · exact sub_self _
      · exact absurd rfl hi
      · exact sub_self _
    exact ⟨key 0 (by decide), key 2 (by decide)⟩
  · rintro ⟨h0, h2⟩ x hx
    have hg : g = (Polynomial.aeval (g (y 1))).comp (unipotentRes k) := by
      refine algHom_ext fun i => ?_
      rw [AlgHom.comp_apply, unipotentRes_y]
      fin_cases i
      · exact h0.trans (map_one _).symm
      · exact (Polynomial.aeval_X _).symm
      · exact h2.trans (map_one _).symm
    rw [hg, AlgHom.comp_apply, (RingHom.mem_ker).1 hx, map_zero]

/-- The restriction of functions to the unipotent matrices is surjective. -/
theorem unipotentRes_surjective : Function.Surjective (unipotentRes k) := fun p => by
  have h : (unipotentRes k).comp (Polynomial.aeval (y 1 : CoordRing k)) = AlgHom.id k k[X] :=
    Polynomial.algHom_ext (by
      rw [AlgHom.comp_apply, Polynomial.aeval_X, unipotentRes_y]
      rfl)
  exact ⟨Polynomial.aeval (y 1 : CoordRing k) p, congrArg (fun f : k[X] →ₐ[k] k[X] => f p) h⟩

/-- The unipotent subgroup is algebraic: its ring of functions is of finite type. -/
theorem finiteType_quotient_ker_unipotentRes :
    Algebra.FiniteType k (CoordRing k ⧸ RingHom.ker (unipotentRes k)) :=
  Algebra.FiniteType.equiv (inferInstance : Algebra.FiniteType k k[X])
    (Ideal.quotientKerAlgEquivOfSurjective (unipotentRes_surjective k)).symm

/-- The unipotent subgroup is smooth: its ring of functions, the polynomial ring, is
geometrically reduced. -/
theorem isGeometricallyReduced_quotient_ker_unipotentRes :
    Algebra.IsGeometricallyReduced k (CoordRing k ⧸ RingHom.ker (unipotentRes k)) :=
  haveI := HopfPoint.isGeometricallyReduced_laurentPolynomial k
  Algebra.IsGeometricallyReduced.of_injective
    ((Polynomial.toLaurentAlg (R := k)).comp (Ideal.kerLiftAlg (unipotentRes k)))
    (Polynomial.toLaurent_injective.comp (Ideal.kerLiftAlg_injective (unipotentRes k)))

end Criteria

section Commutator

variable (k : Type*) [Field k] (K : Type*) [Field K] [Algebra k K]

/-- The entry `a` or `d` of a point, as a homomorphism on the group of points. -/
def entryHom (i : Fin 3) (hi : i ≠ 1) : (WithConv (CoordRing k →ₐ[k] K))ˣ →* K where
  toFun u := u.val.ofConv (y i)
  map_one' := by
    rw [HopfPoint.one_apply, counit_y]
    fin_cases i
    · exact map_one _
    · exact absurd rfl hi
    · exact map_one _
  map_mul' u v := by
    rw [Units.val_mul]
    fin_cases i
    · exact convMul_apply_y_zero _ _
    · exact absurd rfl hi
    · exact convMul_apply_y_two _ _

variable {k K} in
/-- The entries `a` and `d` of a product of commutators of points are `1`. -/
theorem apply_y_of_mem_commutator {u : (WithConv (CoordRing k →ₐ[k] K))ˣ}
    (hu : u ∈ commutator (WithConv (CoordRing k →ₐ[k] K))ˣ) (i : Fin 3) (hi : i ≠ 1) :
    u.val.ofConv (y i) = 1 :=
  congrArg Units.val (MonoidHom.mem_ker.1
    (Abelianization.commutator_subset_ker (entryHom k K i hi).toHomUnits hu))

/-- In an infinite field the products of commutators of points of the group of the upper
triangular matrices are the unipotent matrices `(1, b; 0, 1)`: such a matrix is the commutator
of `(t, 0; 0, 1)` and `(1, b / (t - 1); 0, 1)` for any `t` other than `0` and `1`. -/
theorem mem_commutator_iff [Infinite K] (u : (WithConv (CoordRing k →ₐ[k] K))ˣ) :
    u ∈ commutator (WithConv (CoordRing k →ₐ[k] K))ˣ ↔
      u.val.ofConv (y 0) = 1 ∧ u.val.ofConv (y 2) = 1 := by
  constructor
  · intro hu
    exact ⟨apply_y_of_mem_commutator hu 0 (by decide), apply_y_of_mem_commutator hu 2 (by decide)⟩
  · rintro ⟨h0, h2⟩
    classical
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.2 ht.2
    have key : point (k := k) (Units.mk0 t ht.1) 1 0 *
        point (k := k) (1 : Kˣ) 1 (u.val.ofConv (y 1) / (t - 1)) =
        u * (point (k := k) (1 : Kˣ) 1 (u.val.ofConv (y 1) / (t - 1)) *
          point (k := k) (Units.mk0 t ht.1) 1 0) := by
      refine Units.ext (conv_ext fun i => ?_)
      fin_cases i
      · simp only [Units.val_mul, Fin.zero_eta, convMul_apply_y_zero, point_apply_y, h0,
          Matrix.cons_val_zero, Units.val_mk0, Units.val_one, mul_one, one_mul]
      · simp only [Units.val_mul, Fin.mk_one, convMul_apply_y_one, convMul_apply_y_two,
          point_apply_y, h0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Units.val_mk0, Units.val_one, mul_one, one_mul,
          mul_zero, zero_add, add_zero]
        field_simp
        ring
      · simp only [Units.val_mul, Fin.reduceFinMk, convMul_apply_y_two, point_apply_y, h2,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Units.val_one, mul_one]
    have hu : u = ⁅point (k := k) (Units.mk0 t ht.1) 1 0,
        point (k := k) (1 : Kˣ) 1 (u.val.ofConv (y 1) / (t - 1))⁆ := by
      rw [commutatorElement_def, key]
      group
    rw [hu]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end Commutator

section Membership

variable (k : Type*) [Field k]

/-- The coordinate `b` vanishes on the scalar matrices. -/
theorem y_one_mem_ker_scalarRes : (y 1 : CoordRing k) ∈ RingHom.ker (scalarRes k) := by
  rw [RingHom.mem_ker, scalarRes_y]
  rfl

/-- The coordinate `b` lies in the kernel of the counit. -/
theorem y_one_mem_ker_counit :
    (y 1 : CoordRing k) ∈ RingHom.ker (Bialgebra.counitAlgHom k (CoordRing k)) := by
  rw [RingHom.mem_ker, bialgebra_counitAlgHom_y]
  rfl

/-- The coordinate `b` does not vanish on the unipotent matrices. -/
theorem y_one_notMem_ker_unipotentRes : (y 1 : CoordRing k) ∉ RingHom.ker (unipotentRes k) := by
  rw [RingHom.mem_ker, unipotentRes_y]
  exact Polynomial.X_ne_zero

/-- The function `a - 1` vanishes on the unipotent matrices. -/
theorem y_zero_sub_one_mem_ker_unipotentRes :
    (y 0 - 1 : CoordRing k) ∈ RingHom.ker (unipotentRes k) := by
  rw [RingHom.mem_ker, map_sub, map_one, unipotentRes_y]
  exact sub_self _

/-- The function `a - 1` lies in the kernel of the counit. -/
theorem y_zero_sub_one_mem_ker_counit :
    (y 0 - 1 : CoordRing k) ∈ RingHom.ker (Bialgebra.counitAlgHom k (CoordRing k)) := by
  rw [RingHom.mem_ker, map_sub, map_one, bialgebra_counitAlgHom_y]
  exact sub_self _

/-- The function `a - 1` does not vanish on the scalar matrices. -/
theorem y_zero_sub_one_notMem_ker_scalarRes :
    (y 0 - 1 : CoordRing k) ∉ RingHom.ker (scalarRes k) := by
  rw [RingHom.mem_ker, map_sub, map_one, scalarRes_y]
  intro h0
  change LaurentPolynomial.T 1 - 1 = (0 : k[T;T⁻¹]) at h0
  rw [sub_eq_zero, ← LaurentPolynomial.T_zero] at h0
  exact one_ne_zero ((AddMonoidAlgebra.single_left_inj (one_ne_zero (α := k))).1 h0)

end Membership

section Two

/-- Over the field with two elements the group of the upper triangular matrices has the two
points `1` and `(1, 1; 0, 1)` in that field, so the matrix `(1, 1; 0, 1)` commutes with every
such point; it is not a scalar matrix. -/
theorem exists_forall_mul_comm :
    ∃ g : CoordRing (ZMod 2) →ₐ[ZMod 2] ZMod 2,
      (∀ h : WithConv (CoordRing (ZMod 2) →ₐ[ZMod 2] ZMod 2), toConv g * h = h * toConv g) ∧
      ¬ ∀ a ∈ RingHom.ker (scalarRes (ZMod 2)), g a = 0 := by
  have hu : IsUnit ((![1, 1, 1] : Fin 3 → ZMod 2) 0 * (![1, 1, 1] : Fin 3 → ZMod 2) 2) := by
    simp
  have key : ∀ x : ZMod 2, IsUnit x → x = 1 := by decide
  refine ⟨lift ![1, 1, 1] hu, fun h => conv_ext fun i => ?_, fun hg => ?_⟩
  · fin_cases i
    · exact ((convMul_apply_y_zero _ _).trans (mul_comm _ _)).trans
        (convMul_apply_y_zero _ _).symm
    · refine (convMul_apply_y_one _ _).trans (Eq.trans ?_ (convMul_apply_y_one _ _).symm)
      change lift ![1, 1, 1] hu (y 0) * h.ofConv (y 1) +
          lift ![1, 1, 1] hu (y 1) * h.ofConv (y 2) =
        h.ofConv (y 0) * lift ![1, 1, 1] hu (y 1) + h.ofConv (y 1) * lift ![1, 1, 1] hu (y 2)
      rw [lift_y, lift_y, lift_y, key _ (isUnit_apply_y_zero h.ofConv),
        key _ (isUnit_apply_y_two h.ofConv)]
      change (1 : ZMod 2) * h.ofConv (y 1) + 1 * 1 = 1 * 1 + h.ofConv (y 1) * 1
      ring
    · exact ((convMul_apply_y_two _ _).trans (mul_comm _ _)).trans
        (convMul_apply_y_two _ _).symm
  · have h1 := hg _ (y_one_mem_ker_scalarRes (ZMod 2))
    rw [lift_y] at h1
    exact one_ne_zero h1

end Two

end BorelTwo
