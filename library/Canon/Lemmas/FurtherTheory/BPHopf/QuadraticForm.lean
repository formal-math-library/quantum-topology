/-
BP Hopf algebras of functions on a finite abelian group with a quadratic form.
-/
import Canon.Lemmas.CategoryTheory.BPHopf.RibbonUnit
import Canon.Lemmas.GroupScheme.ConstantGroup
import Mathlib.RingTheory.IntegralDomain

/-!
# Functions on a finite abelian group with a quadratic form

Let `q` be a quadratic form on a finite abelian group `Γ` with values in the units of a field `K`,
and let `c` be a unit of `K`.  The functions on `Γ` are a BP Hopf algebra among vector spaces: the
ribbon morphism multiplies by `q`, the copairing is the bicharacter `q x q y / q (x y)`, the
integral form is `c` times the sum of the values and the integral element is `c⁻¹` times the
indicator function of the unit.  In the pointed ribbon category that `q` determines this is the sum
of the objects `x ⊗ x⁻¹`.

## Main definitions

* `FurtherTheory.UnitQuadraticForm`: quadratic forms with values in the units of a field.
* `FurtherTheory.UnitQuadraticForm.bpHopf`: the BP Hopf algebra.
* `FurtherTheory.UnitQuadraticForm.hyperbolic`: the form `(-1) ^ (a b)` on pairs of residues
  modulo two.

## Main results

* `FurtherTheory.UnitQuadraticForm.contraction_eq_iff`: the integral form contracts the copairing
  to the integral element just when `c² |Γ| = 1` and the bicharacter is non-degenerate.
* `FurtherTheory.UnitQuadraticForm.one_ribbon_integral_iff`: the integral form takes the value one
  on `q` just when the Gauss sum is `c⁻¹`.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct
open AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.FiniteGroupFunctions

noncomputable section

namespace FurtherTheory

/-- A quadratic form on an abelian group with values in the units of a field: it takes the same
value on inverses, and its polarisation is multiplicative. -/
structure UnitQuadraticForm (K : Type u) [Field K] (Γ : Type) [CommGroup Γ] where
  /-- The values. -/
  toFun : Γ → Kˣ
  map_inv : ∀ x, toFun x⁻¹ = toFun x
  map_mul_mul : ∀ x y z, toFun (x * y * z) * toFun x * toFun y * toFun z =
    toFun (x * y) * toFun (x * z) * toFun (y * z)

namespace UnitQuadraticForm

variable {K : Type u} [Field K] {Γ : Type}

section Evaluation

variable (K)

/-- Evaluation of a tensor of two functions at a pair. -/
def ev₂ (x y : Γ) : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ →ₐ[K] K :=
  Algebra.TensorProduct.lift (evalAt x) (evalAt y) fun _ _ => Commute.all _ _

/-- Evaluation of a tensor of three functions at a triple. -/
def ev₃ (x y z : Γ) : FiniteGroupFunctions K Γ ⊗[K]
    (FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ) →ₐ[K] K :=
  Algebra.TensorProduct.lift (evalAt x) (ev₂ K y z) fun _ _ => Commute.all _ _

variable {K}

@[simp]
theorem ev₂_tmul (x y : Γ) (f g : FiniteGroupFunctions K Γ) : ev₂ K x y (f ⊗ₜ g) = f x * g y := rfl

@[simp]
theorem ev₃_tmul (x y z : Γ) (f : FiniteGroupFunctions K Γ)
    (t : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ) :
    ev₃ K x y z (f ⊗ₜ t) = f x * ev₂ K y z t := rfl

variable [Fintype Γ]

theorem repr_eq_ev₂ (s : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ) (i : Γ × Γ) :
    ((basis K Γ).tensorProduct (basis K Γ)).repr s i = ev₂ K i.1 i.2 s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq]
  | tmul f g =>
    rw [Module.Basis.tensorProduct_repr_tmul_apply, ev₂_tmul, smul_eq_mul, mul_comm]
    rfl

/-- Tensors of two functions with the same values are equal. -/
theorem ext₂ {s t : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ}
    (h : ∀ x y, ev₂ K x y s = ev₂ K x y t) : s = t :=
  ((basis K Γ).tensorProduct (basis K Γ)).ext_elem fun i => by
    rw [repr_eq_ev₂, repr_eq_ev₂, h]

/-- Tensors of three functions with the same values are equal. -/
theorem ext₃ {s t : FiniteGroupFunctions K Γ ⊗[K]
    (FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ)}
    (h : ∀ x y z, ev₃ K x y z s = ev₃ K x y z t) : s = t := by
  have key : ∀ (s : FiniteGroupFunctions K Γ ⊗[K]
      (FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ)) (i : Γ × Γ × Γ),
      ((basis K Γ).tensorProduct ((basis K Γ).tensorProduct (basis K Γ))).repr s i =
        ev₃ K i.1 i.2.1 i.2.2 s := fun s i => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq]
    | tmul f g =>
      rw [Module.Basis.tensorProduct_repr_tmul_apply, ev₃_tmul, smul_eq_mul, mul_comm, repr_eq_ev₂]
      rfl
  exact ((basis K Γ).tensorProduct ((basis K Γ).tensorProduct (basis K Γ))).ext_elem fun i => by
    rw [key, key, h]

variable [DecidableEq Γ] [CommGroup Γ]

/-- The coproduct of a function has its values at products. -/
theorem ev₂_comul (x y : Γ) (f : FiniteGroupFunctions K Γ) :
    ev₂ K x y (Coalgebra.comul (R := K) f) = f (x * y) := by
  refine LinearMap.congr_fun (f := (ev₂ K x y).toLinearMap ∘ₗ Coalgebra.comul)
    (g := (evalAt (x * y)).toLinearMap) ((basis K Γ).ext fun c => ?_) f
  rw [basis_apply]
  change ev₂ K x y (comul K Γ (delta c)) = (delta c : FiniteGroupFunctions K Γ) (x * y)
  rw [comul_delta, map_sum, delta_apply]
  simp only [ev₂_tmul, delta_apply]
  rw [Finset.sum_eq_single x (fun b _ hb => by rw [if_neg hb.symm, zero_mul])
    fun h => absurd (Finset.mem_univ _) h, if_pos rfl, one_mul]
  exact if_congr (eq_inv_mul_iff_mul_eq) rfl rfl

end Evaluation

variable [CommGroup Γ] (q : UnitQuadraticForm K Γ)

/-- The value at the unit. -/
theorem map_one : q.toFun 1 = 1 := by
  have h := q.map_mul_mul 1 1 1
  simpa using h

/-- The bicharacter of a quadratic form. -/
def bichar (x y : Γ) : Kˣ := q.toFun x * q.toFun y * (q.toFun (x * y))⁻¹

/-- The bicharacter is symmetric. -/
theorem bichar_comm (x y : Γ) : q.bichar x y = q.bichar y x := by
  rw [bichar, bichar, mul_comm x y, mul_comm (q.toFun x)]

/-- The bicharacter is multiplicative on the right. -/
theorem bichar_mul_right (x y z : Γ) : q.bichar x (y * z) = q.bichar x y * q.bichar x z := by
  have h := congrArg Units.val (q.map_mul_mul x y z)
  ext
  simp only [bichar, ← mul_assoc x y z]
  push_cast at h ⊢
  field_simp
  linear_combination -h

/-- The bicharacter is multiplicative on the left. -/
theorem bichar_mul_left (x y z : Γ) : q.bichar (x * y) z = q.bichar x z * q.bichar y z := by
  rw [bichar_comm, bichar_mul_right, bichar_comm q z x, bichar_comm q z y]

/-- The character that the bicharacter gives. -/
def character (y : Γ) : Γ →* K where
  toFun x := q.bichar x y
  map_one' := by simp [bichar, map_one]
  map_mul' x x' := by simp [bichar_mul_left]

variable [DecidableEq Γ] [Fintype Γ]

/-- The quadratic form as a unit among functions. -/
def unit : (FiniteGroupFunctions K Γ)ˣ where
  val x := q.toFun x
  inv x := ((q.toFun x)⁻¹ : Kˣ)
  val_inv := funext fun x => Units.mul_inv (q.toFun x)
  inv_val := funext fun x => Units.inv_mul (q.toFun x)

/-- The bicharacter as a tensor of two functions. -/
def tensor : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ :=
  ∑ x, ∑ y, (q.bichar x y : K) • (delta x ⊗ₜ[K] delta y)

/-- The values of the tensor are those of the bicharacter. -/
theorem ev₂_tensor (x y : Γ) : ev₂ K x y q.tensor = q.bichar x y := by
  simp only [tensor, map_sum, map_smul, ev₂_tmul, delta_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
  · simp
  · intro b _ hb
    simp [hb.symm]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro b _ hb
    simp [hb.symm]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- A multiple of the sum of the values of a function. -/
def sum (c : K) : FiniteGroupFunctions K Γ →ₗ[K] K :=
  c • ∑ x : Γ, (evalAt x).toLinearMap

omit [DecidableEq Γ] [CommGroup Γ] in
theorem sum_apply (c : K) (f : FiniteGroupFunctions K Γ) : sum c f = c * ∑ x, f x := by
  rw [sum, LinearMap.smul_apply, LinearMap.sum_apply]
  rfl

omit [DecidableEq Γ] [CommGroup Γ] [Fintype Γ] in
theorem ev₂_comm (x y : Γ) (t : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ) :
    ev₂ K x y (TensorProduct.comm K _ _ t) = ev₂ K y x t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f g => simp [mul_comm]

theorem ev₃_map_comul (x y z : Γ) (t : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ) :
    ev₃ K x y z (Algebra.TensorProduct.map (AlgHom.id K _) (Bialgebra.comulAlgHom K _) t) =
      ev₂ K x (y * z) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f g => simp [ev₂_comul]

omit [DecidableEq Γ] [CommGroup Γ] [Fintype Γ] in
theorem ev₃_map_includeLeft (x y z : Γ)
    (t : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ) :
    ev₃ K x y z (Algebra.TensorProduct.map (AlgHom.id K _)
      Algebra.TensorProduct.includeLeft t) = ev₂ K x y t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f g =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ev₃_tmul, ev₂_tmul,
      Algebra.TensorProduct.includeLeft_apply]
    exact congrArg _ (mul_one _)

omit [DecidableEq Γ] [CommGroup Γ] [Fintype Γ] in
theorem ev₃_map_includeRight (x y z : Γ)
    (t : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ) :
    ev₃ K x y z (Algebra.TensorProduct.map (AlgHom.id K _)
      Algebra.TensorProduct.includeRight t) = ev₂ K x z t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f g =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ev₃_tmul, ev₂_tmul,
      Algebra.TensorProduct.includeRight_apply]
    exact congrArg _ (one_mul _)

theorem ev₂_antipode_left (x y : Γ)
    (t : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ) :
    ev₂ K x y (Algebra.TensorProduct.map (HopfAlgebra.antipodeAlgHom K _) (AlgHom.id K _) t) =
      ev₂ K x⁻¹ y t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f g => rfl

theorem ev₂_antipode_right (x y : Γ)
    (t : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ) :
    ev₂ K x y (Algebra.TensorProduct.map (AlgHom.id K _) (HopfAlgebra.antipodeAlgHom K _) t) =
      ev₂ K x y⁻¹ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul f g => rfl

omit [DecidableEq Γ] [CommGroup Γ] in
/-- The sum over the first entry. -/
theorem lid_rTensor_sum (c : K) (t : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ)
    (y : Γ) : TensorProduct.lid K _ (LinearMap.rTensor _ (sum c) t) y = c * ∑ x, ev₂ K x y t := by
  induction t using TensorProduct.induction_on with
  | zero =>
    simp
    rfl
  | add s t hs ht =>
    simp only [map_add, Finset.sum_add_distrib, mul_add, ← hs, ← ht]
    rfl
  | tmul f g =>
    simp only [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, sum_apply, ev₂_tmul]
    exact (mul_assoc c _ (g y)).trans (congrArg (c * ·) (Finset.sum_mul _ _ _))

omit [DecidableEq Γ] [CommGroup Γ] in
/-- The sum over the second entry. -/
theorem rid_lTensor_sum (c : K) (t : FiniteGroupFunctions K Γ ⊗[K] FiniteGroupFunctions K Γ)
    (x : Γ) : TensorProduct.rid K _ (LinearMap.lTensor _ (sum c) t) x = c * ∑ y, ev₂ K x y t := by
  induction t using TensorProduct.induction_on with
  | zero =>
    simp
    rfl
  | add s t hs ht =>
    simp only [map_add, Finset.sum_add_distrib, mul_add, ← hs, ← ht]
    rfl
  | tmul f g =>
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, sum_apply, ev₂_tmul]
    exact (mul_assoc c _ (f x)).trans (congrArg (c * ·)
      ((mul_comm _ _).trans (Finset.mul_sum _ _ _)))

/-- The data of the BP Hopf algebra. -/
def data (c : Kˣ) : RibbonUnit K (FiniteGroupFunctions K Γ) where
  v := q.unit
  W := q.tensor
  lam := sum (c : K)
  Lam := ((c⁻¹ : Kˣ) : K) • delta 1
  cocomm f := ext₂ fun x y => by rw [ev₂_comm, ev₂_comul, ev₂_comul, mul_comm]
  W_eq := ext₂ fun x y => by
    rw [ev₂_tensor, map_mul, ev₂_tmul, ev₂_comul, bichar, Units.val_mul, Units.val_mul]
    rfl
  W_comul := ext₃ fun x y z => by
    rw [map_mul, ev₃_map_comul, ev₃_map_includeLeft, ev₃_map_includeRight, ev₂_tensor, ev₂_tensor,
      ev₂_tensor, bichar_mul_right, Units.val_mul]
  W_antipode_left := ext₂ fun x y => by
    rw [map_mul, ev₂_antipode_left, ev₂_tensor, ev₂_tensor, ← Units.val_mul, ← bichar_mul_left]
    simp [bichar, map_one]
  W_antipode_right := ext₂ fun x y => by
    rw [map_mul, ev₂_antipode_right, ev₂_tensor, ev₂_tensor, ← Units.val_mul, ← bichar_mul_right]
    simp [bichar, map_one]
  counit_v := by
    change ((q.toFun 1 : Kˣ) : K) = 1
    rw [map_one, Units.val_one]
  antipode_v := funext fun x => congrArg Units.val (q.map_inv x)
  comul_lam f := funext fun x => by
    rw [rid_lTensor_sum, sum_apply]
    simp only [ev₂_comul]
    exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft x) _ _ fun y => rfl)
  Lam_mul f := funext fun x => by
    change ((c⁻¹ : Kˣ) : K) * (delta 1 : FiniteGroupFunctions K Γ) x * f x =
      f 1 * (((c⁻¹ : Kˣ) : K) * (delta 1 : FiniteGroupFunctions K Γ) x)
    rw [delta_apply]
    split_ifs with h
    · rw [h, mul_comm]
    · simp
  lam_Lam := by
    rw [map_smul, sum_apply]
    simp [delta_apply]
  antipode_Lam := by
    rw [map_smul]
    exact congrArg _ ((antipode_delta (K := K) (1 : Γ)).trans (by rw [inv_one]))
  antipode_antipode f := funext fun x => congrArg f (inv_inv x)
  lam_antipode f := by
    rw [sum_apply, sum_apply]
    exact congrArg _ (Fintype.sum_equiv (Equiv.inv Γ) _ _ fun y => rfl)

/-- The BP Hopf algebra of functions of a quadratic form. -/
def bpHopf (c : Kˣ) : BPHopfObj (ModuleCat.of K (FiniteGroupFunctions K Γ)) :=
  (q.data c).bpHopf

/-- The integral form contracts the copairing to the integral element just when the integrals are
normalised and the bicharacter is non-degenerate. -/
theorem contraction_eq_iff (c : Kˣ) :
    (q.bpHopf c).copairing ≫ (q.bpHopf c).integral ▷ ModuleCat.of K (FiniteGroupFunctions K Γ) ≫
        (λ_ (ModuleCat.of K (FiniteGroupFunctions K Γ))).hom = (q.bpHopf c).cointegral ↔
      (c : K) ^ 2 * Fintype.card Γ = 1 ∧ ∀ y, (∀ x, q.bichar x y = 1) → y = 1 := by
  have h₁ : (q.bpHopf c).copairing ≫ (q.bpHopf c).integral ▷
        ModuleCat.of K (FiniteGroupFunctions K Γ) ≫
          (λ_ (ModuleCat.of K (FiniteGroupFunctions K Γ))).hom = (q.bpHopf c).cointegral ↔
      ∀ y, (c : K) * ∑ x, (q.bichar x y : K) = if y = 1 then ((c⁻¹ : Kˣ) : K) else 0 := by
    have e : ∀ y, TensorProduct.lid K _ (LinearMap.rTensor _ (sum (c : K)) ((1 : K) • q.tensor)) y =
        (c : K) * ∑ x, (q.bichar x y : K) := fun y => by
      rw [one_smul, lid_rTensor_sum]
      simp only [ev₂_tensor]
    have e' : ∀ y, ((1 : K) • ((c⁻¹ : Kˣ) : K) • (delta 1 : FiniteGroupFunctions K Γ)) y =
        if y = 1 then ((c⁻¹ : Kˣ) : K) else 0 := fun y => by
      rw [one_smul]
      change ((c⁻¹ : Kˣ) : K) * (delta 1 : FiniteGroupFunctions K Γ) y = _
      rw [delta_apply, mul_ite, mul_one, mul_zero]
    refine ⟨fun h y => ?_, fun h => ModuleCat.hom_ext (LinearMap.ext_ring (funext fun y => ?_))⟩
    · rw [← e, ← e']
      exact congrFun (congrArg (fun f : 𝟙_ (ModuleCat K) ⟶ ModuleCat.of K
        (FiniteGroupFunctions K Γ) => f.hom (1 : K)) h) y
    · exact (e y).trans ((h y).trans (e' y).symm)
  rw [h₁]
  have h₂ : ∀ y, (∀ x, q.bichar x y = 1) ↔ q.character y = 1 := fun y =>
    ⟨fun h => MonoidHom.ext fun x => congrArg Units.val (h x), fun h x =>
      Units.ext (DFunLike.congr_fun h x)⟩
  have h₃ : ∀ y, q.character y = 1 → ∑ x, (q.bichar x y : K) = Fintype.card Γ := fun y h => by
    simp [(h₂ y).2 h]
  have h₄ : q.character 1 = 1 := (h₂ 1).1 fun x => by simp [bichar, map_one]
  refine ⟨fun h => ?_, fun h y => ?_⟩
  · have hc : (c : K) ^ 2 * Fintype.card Γ = 1 := by
      have h' := h 1
      rw [h₃ 1 h₄, if_pos rfl] at h'
      rw [sq, mul_assoc, h', Units.mul_inv]
    refine ⟨hc, fun y hy => ?_⟩
    by_contra hne
    have h' := h y
    rw [h₃ y ((h₂ y).1 hy), if_neg hne] at h'
    rw [sq, mul_assoc, h', mul_zero] at hc
    exact zero_ne_one hc
  · split_ifs with hy
    · rw [hy, h₃ 1 h₄, ← mul_one ((c⁻¹ : Kˣ) : K), ← h.1, sq, mul_assoc,
        Units.inv_mul_cancel_left]
    · have : q.character y ≠ 1 := fun e => hy (h.2 y ((h₂ y).2 e))
      rw [show ∑ x, (q.bichar x y : K) = ∑ x, q.character y x from rfl,
        sum_hom_units_eq_zero _ this, mul_zero]

/-- The integral form takes the value one on the quadratic form just when the Gauss sum is inverse
to the scalar. -/
theorem one_ribbon_integral_iff (c : Kˣ) :
    (q.bpHopf c).hopf.toBimonObj.toMonObj.one ≫ (q.bpHopf c).ribbon.hom ≫ (q.bpHopf c).integral =
      𝟙 (𝟙_ (ModuleCat K)) ↔ (c : K) * ∑ x, (q.toFun x : K) = 1 := by
  have e : sum (c : K) ((q.unit : FiniteGroupFunctions K Γ) * algebraMap K _ 1) =
      (c : K) * ∑ x, (q.toFun x : K) := by
    rw [_root_.map_one, mul_one, sum_apply]
    rfl
  refine ⟨fun h => ?_, fun h => ModuleCat.hom_ext (LinearMap.ext_ring ?_)⟩
  · rw [← e]
    exact congrArg (fun f : 𝟙_ (ModuleCat K) ⟶ 𝟙_ (ModuleCat K) => f.hom (1 : K)) h
  · exact e.trans h

/-- The integral element is not the unit, unless the group is trivial. -/
theorem cointegral_ne_one [Nontrivial Γ] (c : Kˣ) :
    (q.bpHopf c).cointegral ≠ (q.bpHopf c).hopf.toBimonObj.toMonObj.one := fun h => by
  obtain ⟨y, hy⟩ := exists_ne (1 : Γ)
  have e : ((1 : K) • ((c⁻¹ : Kˣ) : K) • (delta 1 : FiniteGroupFunctions K Γ)) y =
      (algebraMap K (FiniteGroupFunctions K Γ) 1) y :=
    congrFun (congrArg (fun f : 𝟙_ (ModuleCat K) ⟶ ModuleCat.of K (FiniteGroupFunctions K Γ) =>
      f.hom (1 : K)) h) y
  rw [one_smul] at e
  replace e : ((c⁻¹ : Kˣ) : K) * (delta 1 : FiniteGroupFunctions K Γ) y = 1 := e
  rw [delta_apply, if_neg hy, mul_zero] at e
  exact zero_ne_one e

/-- The form `(-1) ^ (a b)` on the pairs of residues modulo two, the twists of the four simple
objects of the double of the group with two elements. -/
def hyperbolic : UnitQuadraticForm ℚ (Multiplicative (ZMod 2 × ZMod 2)) where
  toFun x := Units.map (Int.castRingHom ℚ).toMonoidHom (if x.toAdd = (1, 1) then -1 else 1)
  map_inv x := congrArg _ (by revert x; decide)
  map_mul_mul x y z := by
    simp only [← _root_.map_mul]
    exact congrArg _ (by revert x y z; decide)

end UnitQuadraticForm

end FurtherTheory
