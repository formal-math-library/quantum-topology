/-
The R-matrix of a bicharacter on the Hopf algebra of functions on a finite commutative group.
-/
import Canon.Lemmas.Hopf.FunctionGroup
import Canon.Lemmas.Hopf.IsRibbonOfAntipode
import Canon.RingTheory.HopfAlgebra.Quasitriangular.Basic
import Mathlib.Algebra.Star.Pi
import Mathlib.Algebra.Star.TensorProduct
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic

/-!
# The R-matrix of a bicharacter

Let `G` be a finite commutative group and `A = G → R` its Hopf algebra of functions
(`Hadic.FunctionMonoid.hopfAlgebra`); over `ℂ` this is the group algebra of the dual group.  An
element of `A ⊗ A` is a function of two variables (`Hadic.FunctionMonoid.eval₂`,
`ext_eval₂`), and a function `χ : G → G → R` is the element `ofFun₂ χ = ∑ χ(x, y) δ_x ⊗ δ_y`.

* `Hadic.FunctionMonoid.isQuasitriangular_ofFun₂`: if `χ` is a bicharacter with invertible values,
  then `ofFun₂ χ` is an R-matrix.
* `Hadic.FunctionMonoid.drinfeldElement_ofFun₂`: its Drinfeld element is `a ↦ χ(a, a⁻¹)`.
* `Hadic.FunctionMonoid.isRibbon_ofFun₂`: the Drinfeld element is a ribbon element.
* `Hadic.FunctionMonoid.isRibbon_ofFun₂_mul`: so is its product with a character of square `1`.
* `Hadic.FunctionMonoid.eval₂_comm_star`: the flipped `*` on `A ⊗ A`, for the pointwise `*` of
  `A`, is `t ↦ ((x, y) ↦ star (t (y, x)))`.
* `Hadic.FunctionMonoid.cyclicThreeChar`: the bicharacter `(x, y) ↦ ω^{xy}` of `ℤ/3`, with
  `ω = (-1 + i√3)/2`.
* `Hadic.FunctionMonoid.cyclicFourChar`: the bicharacter `(x, y) ↦ i^{xy}` of `ℤ/4`.
-/

open scoped TensorProduct

namespace Hadic.FunctionMonoid

attribute [local instance] Hadic.FunctionMonoid.hopfAlgebra

section Eval

variable {R : Type*} [CommRing R] {G : Type*} [Fintype G] [DecidableEq G]

variable (R) in
/-- The value at a pair `(x, y)` of an element of the tensor square of the functions on `G`,
seen as a function of two variables: the algebra map `a ⊗ b ↦ a x * b y`. -/
noncomputable def eval₂ (x y : G) : (G → R) ⊗[R] (G → R) →ₐ[R] R :=
  Algebra.TensorProduct.lift (Pi.evalAlgHom R (fun _ : G => R) x)
    (Pi.evalAlgHom R (fun _ : G => R) y) (fun _ _ => Commute.all _ _)

omit [Fintype G] [DecidableEq G] in
/-- The map `eval₂ R x y` sends a pure tensor `a ⊗ₜ b` to the product `a x * b y`. -/
theorem eval₂_tmul (a b : G → R) (x y : G) : eval₂ R x y (a ⊗ₜ[R] b) = a x * b y := by
  rw [eval₂, Algebra.TensorProduct.lift_tmul]
  rfl

omit [DecidableEq G] in
/-- An element of the tensor square of the functions on `G` is determined by its values. -/
theorem ext_eval₂ {s t : (G → R) ⊗[R] (G → R)} (h : ∀ x y, eval₂ R x y s = eval₂ R x y t) :
    s = t :=
  Module.Basis.ext_elem ((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)) fun ⟨x, y⟩ => by
    rw [← lift_eval_eq_repr, ← lift_eval_eq_repr]
    exact h x y

omit [Fintype G] [DecidableEq G] in
/-- Exchanging the two factors exchanges the two variables. -/
theorem eval₂_comm (t : (G → R) ⊗[R] (G → R)) (x y : G) :
    eval₂ R x y (TensorProduct.comm R (G → R) (G → R) t) = eval₂ R y x t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [TensorProduct.comm_tmul, eval₂_tmul, eval₂_tmul, mul_comm]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

variable (R) in
/-- The value at a triple `(x, y, z)` of an element of the tensor cube of the functions on `G`,
bracketed to the left: the algebra map `(a ⊗ b) ⊗ c ↦ a x * b y * c z`. -/
noncomputable def eval₃ (x y z : G) : ((G → R) ⊗[R] (G → R)) ⊗[R] (G → R) →ₐ[R] R :=
  Algebra.TensorProduct.lift (eval₂ R x y) (Pi.evalAlgHom R (fun _ : G => R) z)
    (fun _ _ => Commute.all _ _)

omit [Fintype G] [DecidableEq G] in
/-- The map `eval₃ R x y z` sends `s ⊗ₜ c` to the value of `s` at `(x, y)` times `c z`. -/
theorem eval₃_tmul (s : (G → R) ⊗[R] (G → R)) (c : G → R) (x y z : G) :
    eval₃ R x y z (s ⊗ₜ[R] c) = eval₂ R x y s * c z := by
  rw [eval₃, Algebra.TensorProduct.lift_tmul]
  rfl

omit [DecidableEq G] in
/-- An element of the tensor cube of the functions on `G` is determined by its values. -/
theorem ext_eval₃ {s t : ((G → R) ⊗[R] (G → R)) ⊗[R] (G → R)}
    (h : ∀ x y z, eval₃ R x y z s = eval₃ R x y z t) : s = t := by
  have key : ∀ (u : ((G → R) ⊗[R] (G → R)) ⊗[R] (G → R)) (x y z : G),
      (((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).tensorProduct
        (Pi.basisFun R G)).repr u ((x, y), z) = eval₃ R x y z u := by
    intro u x y z
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul s c =>
      rw [Module.Basis.tensorProduct_repr_tmul_apply, eval₃_tmul, Pi.basisFun_repr,
        ← lift_eval_eq_repr, smul_eq_mul, mul_comm]
      rfl
    | add u v hu hv => simp [hu, hv]
  exact Module.Basis.ext_elem (((Pi.basisFun R G).tensorProduct (Pi.basisFun R G)).tensorProduct
    (Pi.basisFun R G)) fun ⟨⟨x, y⟩, z⟩ => by rw [key, key]; exact h x y z

omit [Fintype G] [DecidableEq G] in
/-- Putting a tensor on the first and third factors: `t₁₃`. -/
theorem eval₃_map_includeLeft (t : (G → R) ⊗[R] (G → R)) (x y z : G) :
    eval₃ R x y z (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := R))
      (AlgHom.id R (G → R)) t) = eval₂ R x z t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, eval₃_tmul, Algebra.TensorProduct.includeLeft_apply,
      eval₂_tmul, eval₂_tmul, AlgHom.id_apply, Pi.one_apply, mul_one]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

omit [Fintype G] [DecidableEq G] in
/-- Putting a tensor on the second and third factors: `t₂₃`. -/
theorem eval₃_map_includeRight (t : (G → R) ⊗[R] (G → R)) (x y z : G) :
    eval₃ R x y z (Algebra.TensorProduct.map
      (Algebra.TensorProduct.includeRight : (G → R) →ₐ[R] (G → R) ⊗[R] (G → R))
      (AlgHom.id R (G → R)) t) = eval₂ R y z t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, eval₃_tmul, Algebra.TensorProduct.includeRight_apply,
      eval₂_tmul, eval₂_tmul, AlgHom.id_apply, Pi.one_apply, one_mul]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

omit [Fintype G] [DecidableEq G] in
/-- Putting a tensor on the first and second factors: `t₁₂`. -/
theorem eval₃_includeLeft (t : (G → R) ⊗[R] (G → R)) (x y z : G) :
    eval₃ R x y z (Algebra.TensorProduct.includeLeft (S := R) t) = eval₂ R x y t := by
  rw [Algebra.TensorProduct.includeLeft_apply, eval₃_tmul, Pi.one_apply, mul_one]

omit [Fintype G] [DecidableEq G] in
/-- The value at `(x, y, z)` of `a ⊗ₜ s`, rebracketed to the left by the associator, is `a x` times
the value of `s` at `(y, z)`. -/
theorem eval₃_assoc_symm_tmul (a : G → R) (s : (G → R) ⊗[R] (G → R)) (x y z : G) :
    eval₃ R x y z ((Algebra.TensorProduct.assoc (R := R) (S := R) (T := R) (A := G → R)
      (C := G → R) (D := G → R)).symm (a ⊗ₜ[R] s)) = a x * eval₂ R y z s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul b c =>
    rw [Algebra.TensorProduct.assoc_symm_tmul, eval₃_tmul, eval₂_tmul, eval₂_tmul, mul_assoc]
  | add s t hs ht => rw [TensorProduct.tmul_add, map_add, map_add, map_add, hs, ht, mul_add]

/-- The element `∑ χ(x, y) δ_x ⊗ δ_y` of the tensor square of the functions on `G`: the function
`χ` of two variables. -/
noncomputable def ofFun₂ (χ : G → G → R) : (G → R) ⊗[R] (G → R) :=
  ∑ x : G, ∑ y : G, χ x y • ((Pi.single x 1 : G → R) ⊗ₜ[R] (Pi.single y 1 : G → R))

/-- The value of `ofFun₂ χ` at the pair `(x, y)` is `χ x y`. -/
theorem eval₂_ofFun₂ (χ : G → G → R) (x y : G) : eval₂ R x y (ofFun₂ χ) = χ x y := by
  simp only [ofFun₂, map_sum, map_smul, eval₂_tmul, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x, Finset.sum_eq_single y]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [Ne.symm ha]
  · simp

end Eval

section Group

variable {R : Type*} [CommRing R] {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The coproduct of a function `f` is the function `(x, y) ↦ f (x y)`. -/
theorem eval₂_comul (f : G → R) (x y : G) :
    eval₂ R x y ((hopfAlgebra R G).comul f) = f (x * y) :=
  lift_eval_comul f x y

/-- Applying the coproduct to the first factor: `((Δ ⊗ id) t)(x, y, z) = t(x y, z)`. -/
theorem eval₃_map_comul (t : (G → R) ⊗[R] (G → R)) (x y z : G) :
    eval₃ R x y z (Algebra.TensorProduct.map (Bialgebra.comulAlgHom R (G → R))
      (AlgHom.id R (G → R)) t) = eval₂ R (x * y) z t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, eval₃_tmul, Bialgebra.comulAlgHom_apply, eval₂_comul,
      eval₂_tmul, AlgHom.id_apply]
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- Applying the coproduct to the second factor: `((id ⊗ Δ) t)(x, y, z) = t(x, y z)`. -/
theorem eval₃_assoc_symm_map_comul (t : (G → R) ⊗[R] (G → R)) (x y z : G) :
    eval₃ R x y z ((Algebra.TensorProduct.assoc (R := R) (S := R) (T := R) (A := G → R)
      (C := G → R) (D := G → R)).symm (Algebra.TensorProduct.map (AlgHom.id R (G → R))
        (Bialgebra.comulAlgHom R (G → R)) t)) = eval₂ R x (y * z) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul, eval₃_assoc_symm_tmul, Bialgebra.comulAlgHom_apply,
      eval₂_comul, eval₂_tmul, AlgHom.id_apply]
  | add s t hs ht => rw [map_add, map_add, map_add, map_add, hs, ht]

omit [Fintype G] [DecidableEq G] in
/-- A bicharacter with invertible values takes the value `1` when its second argument is `1`, so
that `χ(x, y⁻¹)` is the inverse of `χ(x, y)`. -/
theorem mul_inv_right_eq_one {χ χ' : G → G → R} (hinv : ∀ x y, χ x y * χ' x y = 1)
    (hr : ∀ x y z, χ x (y * z) = χ x y * χ x z) (x y : G) : χ x y * χ x y⁻¹ = 1 := by
  have h1 : χ x 1 = 1 := by
    have h := hr x 1 1
    rw [mul_one] at h
    linear_combination (-χ' x 1) * h + (1 - χ x 1) * hinv x 1
  rw [← hr, mul_inv_cancel, h1]

omit [Fintype G] [DecidableEq G] in
/-- A bicharacter with invertible values takes the value `1` when its first argument is `1`, so
that `χ(x⁻¹, y)` is the inverse of `χ(x, y)`. -/
theorem mul_inv_left_eq_one {χ χ' : G → G → R} (hinv : ∀ x y, χ x y * χ' x y = 1)
    (hl : ∀ x y z, χ (x * y) z = χ x z * χ y z) (x y : G) : χ x y * χ x⁻¹ y = 1 := by
  have h1 : χ 1 y = 1 := by
    have h := hl 1 1 y
    rw [mul_one] at h
    linear_combination (-χ' 1 y) * h + (1 - χ 1 y) * hinv 1 y
  rw [← hl, mul_inv_cancel, h1]

/-- **The R-matrix of a bicharacter.**  If `χ` is multiplicative in each variable and has
invertible values, then `∑ χ(x, y) δ_x ⊗ δ_y` is an R-matrix of the Hopf algebra of functions on
the finite commutative group `G`. -/
theorem isQuasitriangular_ofFun₂ {χ χ' : G → G → R} (hinv : ∀ x y, χ x y * χ' x y = 1)
    (hl : ∀ x y z, χ (x * y) z = χ x z * χ y z) (hr : ∀ x y z, χ x (y * z) = χ x y * χ x z) :
    HopfAlgebra.IsQuasitriangular (ofFun₂ χ) where
  isUnit := IsUnit.of_mul_eq_one (ofFun₂ χ') (ext_eval₂ fun x y => by
    rw [map_mul, eval₂_ofFun₂, eval₂_ofFun₂, hinv, map_one])
  comul_op h := ext_eval₂ fun x y => by
    rw [map_mul, map_mul, eval₂_comm, eval₂_comul, eval₂_comul, eval₂_ofFun₂, mul_comm y x,
      mul_comm]
  comul_left := ext_eval₃ fun x y z => by
    rw [map_mul, eval₃_map_comul, eval₃_map_includeLeft, eval₃_map_includeRight, eval₂_ofFun₂,
      eval₂_ofFun₂, eval₂_ofFun₂, hl]
  comul_right := ext_eval₃ fun x y z => by
    rw [map_mul, eval₃_assoc_symm_map_comul, eval₃_map_includeLeft, eval₃_includeLeft,
      eval₂_ofFun₂, eval₂_ofFun₂, eval₂_ofFun₂, hr, mul_comm]

/-- The Drinfeld element `u = ∑ S(r²) r¹` of an element `t = ∑ r¹ ⊗ r²` of the tensor square of
the functions on `G` is the function `a ↦ t(a, a⁻¹)`. -/
theorem drinfeldElement_apply (t : (G → R) ⊗[R] (G → R)) (a : G) :
    HopfAlgebra.drinfeldElement t a = eval₂ R a a⁻¹ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp [HopfAlgebra.drinfeldElement]
  | tmul p q =>
    rw [HopfAlgebra.drinfeldElement, TensorProduct.comm_tmul, TensorProduct.map_tmul,
      LinearMap.mul'_apply, LinearMap.id_apply, eval₂_tmul, Pi.mul_apply, mul_comm]
    rfl
  | add s t hs ht =>
    rw [map_add, ← hs, ← ht]
    simp only [HopfAlgebra.drinfeldElement, map_add, Pi.add_apply]

/-- The Drinfeld element of the R-matrix of `χ` is the function `a ↦ χ(a, a⁻¹)`. -/
theorem drinfeldElement_ofFun₂ (χ : G → G → R) :
    HopfAlgebra.drinfeldElement (ofFun₂ χ) = fun a => χ a a⁻¹ :=
  funext fun a => by rw [drinfeldElement_apply, eval₂_ofFun₂]

/-- **The ribbon element of a bicharacter.**  The Drinfeld element `a ↦ χ(a, a⁻¹)` of the
R-matrix of a bicharacter `χ` with invertible values is a ribbon element. -/
theorem isRibbon_ofFun₂ {χ χ' : G → G → R} (hinv : ∀ x y, χ x y * χ' x y = 1)
    (hl : ∀ x y z, χ (x * y) z = χ x z * χ y z) (hr : ∀ x y z, χ x (y * z) = χ x y * χ x z) :
    HopfAlgebra.IsRibbon (ofFun₂ χ) (fun a => χ a a⁻¹) := by
  refine HopfAlgebra.IsRibbon.of_antipode_eq ?_ ?_ ?_ ?_ ?_
  · exact isQuasitriangular_ofFun₂ hinv hl hr
  · exact IsUnit.of_mul_eq_one (fun a => χ' a a⁻¹) (funext fun a => hinv a a⁻¹)
  · exact fun x => Commute.all _ x
  · exact ext_eval₂ fun x y => by
      rw [map_mul, map_mul, eval₂_comul, eval₂_comm, eval₂_ofFun₂, eval₂_ofFun₂, eval₂_tmul,
        mul_inv, hl, hr, hr]
      linear_combination (χ x x⁻¹ * χ y y⁻¹ * χ y x * χ y x⁻¹) * mul_inv_right_eq_one hinv hr x y +
        (χ x x⁻¹ * χ y y⁻¹) * mul_inv_right_eq_one hinv hr y x
  · exact funext fun a => by
      change χ a⁻¹ a⁻¹⁻¹ = χ a a⁻¹
      rw [inv_inv]
      linear_combination χ a a⁻¹ * mul_inv_left_eq_one hinv hl a a -
        χ a⁻¹ a * mul_inv_right_eq_one hinv hr a a

/-- **The other ribbon elements of a bicharacter.**  The product of the Drinfeld element
`a ↦ χ(a, a⁻¹)` of the R-matrix of a bicharacter `χ` with a character `g` of square `1` is again
a ribbon element. -/
theorem isRibbon_ofFun₂_mul {χ χ' : G → G → R} (hinv : ∀ x y, χ x y * χ' x y = 1)
    (hl : ∀ x y z, χ (x * y) z = χ x z * χ y z) (hr : ∀ x y z, χ x (y * z) = χ x y * χ x z)
    {g : G → R} (hg : ∀ x y, g (x * y) = g x * g y) (hg2 : ∀ x, g x * g x = 1) :
    HopfAlgebra.IsRibbon (ofFun₂ χ) (fun a => χ a a⁻¹ * g a) := by
  refine HopfAlgebra.IsRibbon.of_antipode_eq ?_ ?_ ?_ ?_ ?_
  · exact isQuasitriangular_ofFun₂ hinv hl hr
  · exact IsUnit.of_mul_eq_one (fun a => χ' a a⁻¹ * g a) (funext fun a => by
      change χ a a⁻¹ * g a * (χ' a a⁻¹ * g a) = 1
      linear_combination g a * g a * hinv a a⁻¹ + hg2 a)
  · exact fun x => Commute.all _ x
  · exact ext_eval₂ fun x y => by
      rw [map_mul, map_mul, eval₂_comul, eval₂_comm, eval₂_ofFun₂, eval₂_ofFun₂, eval₂_tmul,
        mul_inv, hl, hr, hr, hg]
      linear_combination (g x * g y) * ((χ x x⁻¹ * χ y y⁻¹ * χ y x * χ y x⁻¹) *
        mul_inv_right_eq_one hinv hr x y + (χ x x⁻¹ * χ y y⁻¹) * mul_inv_right_eq_one hinv hr y x)
  · exact funext fun a => by
      change χ a⁻¹ a⁻¹⁻¹ * g a⁻¹ = χ a a⁻¹ * g a
      have h1 : g 1 = 1 := by
        have h := hg 1 1
        rw [mul_one] at h
        exact h.trans (hg2 1)
      have h2 : g a * g a⁻¹ = 1 := by rw [← hg, mul_inv_cancel, h1]
      have h3 : g a⁻¹ = g a := by linear_combination (-g a⁻¹) * hg2 a + g a * h2
      rw [inv_inv, h3]
      linear_combination g a * (χ a a⁻¹ * mul_inv_left_eq_one hinv hl a a -
        χ a⁻¹ a * mul_inv_right_eq_one hinv hr a a)

end Group

section Star

variable {R : Type*} [CommRing R] [StarRing R] {G : Type*}

/-- For the pointwise `*` of the functions on `G`, the flipped `*` of the tensor square,
`(a ⊗ b)* = b* ⊗ a*`, sends the function `t` of two variables to `(x, y) ↦ star (t(y, x))`. -/
theorem eval₂_comm_star (t : (G → R) ⊗[R] (G → R)) (x y : G) :
    eval₂ R x y (TensorProduct.comm R (G → R) (G → R) (star t)) = star (eval₂ R y x t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.star_tmul, TensorProduct.comm_tmul, eval₂_tmul, eval₂_tmul, star_mul',
      Pi.star_apply, Pi.star_apply, mul_comm]
  | add s t hs ht => rw [star_add, map_add, map_add, map_add, hs, ht, star_add]

end Star

section CyclicThree

/-- The primitive cube root of unity `ω = (-1 + i√3)/2`. -/
noncomputable def cubeRoot : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The complex conjugate of `cubeRoot` is its square. -/
theorem star_cubeRoot : star cubeRoot = cubeRoot ^ 2 := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [cubeRoot, pow_two, Complex.star_def, Complex.conj_re, Complex.mul_re]
    linear_combination (1 / 4 : ℝ) * h
  · simp only [cubeRoot, pow_two, Complex.star_def, Complex.conj_im, Complex.mul_im]
    ring

/-- The cube of `cubeRoot` is `1`. -/
theorem cubeRoot_pow_three : cubeRoot ^ 3 = 1 := by
  have h : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [cubeRoot, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.one_re]
    linear_combination (3 / 8 : ℝ) * h
  · simp only [cubeRoot, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
      Complex.one_im]
    linear_combination (-Real.sqrt 3 / 8 : ℝ) * h

/-- The number `cubeRoot` has absolute value one: its conjugate times itself is `1`. -/
theorem star_cubeRoot_mul : star cubeRoot * cubeRoot = 1 := by
  rw [star_cubeRoot, ← pow_succ, cubeRoot_pow_three]

/-- `ω` is not real: its conjugate is another number. -/
theorem star_cubeRoot_ne : star cubeRoot ≠ cubeRoot := by
  intro h
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have him := congrArg Complex.im h
  simp only [cubeRoot, Complex.star_def, Complex.conj_im] at him
  linarith

/-- The conjugate of `ω²` is `ω`, another number. -/
theorem star_cubeRoot_sq_ne : star (cubeRoot ^ 2) ≠ cubeRoot ^ 2 := by
  intro h
  rw [← star_cubeRoot, star_star] at h
  exact star_cubeRoot_ne h.symm

/-- The bicharacter `(x, y) ↦ ω^{xy}` of the cyclic group of order three. -/
noncomputable def cyclicThreeChar (x y : Multiplicative (ZMod 3)) : ℂ :=
  cubeRoot ^ (Multiplicative.toAdd x * Multiplicative.toAdd y).val

/-- Powers of `cubeRoot` whose exponents are residues modulo three turn sums of residues into
products. -/
theorem cubeRoot_pow_val_add (p q : ZMod 3) :
    cubeRoot ^ (p + q).val = cubeRoot ^ p.val * cubeRoot ^ q.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ cubeRoot_pow_three]

/-- The function `cyclicThreeChar` is multiplicative in its first variable. -/
theorem cyclicThreeChar_mul_left (x y z : Multiplicative (ZMod 3)) :
    cyclicThreeChar (x * y) z = cyclicThreeChar x z * cyclicThreeChar y z := by
  rw [cyclicThreeChar, cyclicThreeChar, cyclicThreeChar, toAdd_mul, add_mul,
    cubeRoot_pow_val_add]

/-- The function `cyclicThreeChar` is multiplicative in its second variable. -/
theorem cyclicThreeChar_mul_right (x y z : Multiplicative (ZMod 3)) :
    cyclicThreeChar x (y * z) = cyclicThreeChar x y * cyclicThreeChar x z := by
  rw [cyclicThreeChar, cyclicThreeChar, cyclicThreeChar, toAdd_mul, mul_add,
    cubeRoot_pow_val_add]

/-- The function `cyclicThreeChar` is symmetric in its two variables. -/
theorem cyclicThreeChar_comm (x y : Multiplicative (ZMod 3)) :
    cyclicThreeChar x y = cyclicThreeChar y x := by
  rw [cyclicThreeChar, cyclicThreeChar, mul_comm]

/-- Every value of `cyclicThreeChar` has absolute value one: its conjugate times itself is `1`. -/
theorem star_cyclicThreeChar_mul (x y : Multiplicative (ZMod 3)) :
    star (cyclicThreeChar x y) * cyclicThreeChar x y = 1 := by
  rw [cyclicThreeChar, star_pow, ← mul_pow, star_cubeRoot_mul, one_pow]

/-- The value of the bicharacter on the generator: `χ(g, g) = ω`. -/
theorem cyclicThreeChar_ofAdd_one :
    cyclicThreeChar (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = cubeRoot := by
  rw [cyclicThreeChar, toAdd_ofAdd, mul_one, show (1 : ZMod 3).val = 1 from rfl, pow_one]

/-- The value `χ(g, g⁻¹) = ω²` of the bicharacter. -/
theorem cyclicThreeChar_ofAdd_one_inv :
    cyclicThreeChar (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)⁻¹ = cubeRoot ^ 2 := by
  rw [cyclicThreeChar, toAdd_inv, toAdd_ofAdd, mul_neg, mul_one,
    show (-1 : ZMod 3).val = 2 from rfl]

end CyclicThree

section CyclicFour

/-- The bicharacter `(x, y) ↦ i^{xy}` of the cyclic group of order four. -/
noncomputable def cyclicFourChar (x y : Multiplicative (ZMod 4)) : ℂ :=
  Complex.I ^ (Multiplicative.toAdd x * Multiplicative.toAdd y).val

/-- Powers of `Complex.I` whose exponents are residues modulo four turn sums of residues into
products. -/
theorem I_pow_val_add (p q : ZMod 4) :
    Complex.I ^ (p + q).val = Complex.I ^ p.val * Complex.I ^ q.val := by
  rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ Complex.I_pow_four]

/-- The function `cyclicFourChar` is multiplicative in its first variable. -/
theorem cyclicFourChar_mul_left (x y z : Multiplicative (ZMod 4)) :
    cyclicFourChar (x * y) z = cyclicFourChar x z * cyclicFourChar y z := by
  rw [cyclicFourChar, cyclicFourChar, cyclicFourChar, toAdd_mul, add_mul, I_pow_val_add]

/-- The function `cyclicFourChar` is multiplicative in its second variable. -/
theorem cyclicFourChar_mul_right (x y z : Multiplicative (ZMod 4)) :
    cyclicFourChar x (y * z) = cyclicFourChar x y * cyclicFourChar x z := by
  rw [cyclicFourChar, cyclicFourChar, cyclicFourChar, toAdd_mul, mul_add, I_pow_val_add]

/-- The function `cyclicFourChar` is symmetric in its two variables. -/
theorem cyclicFourChar_comm (x y : Multiplicative (ZMod 4)) :
    cyclicFourChar x y = cyclicFourChar y x := by
  rw [cyclicFourChar, cyclicFourChar, mul_comm]

/-- Every value of `cyclicFourChar` has absolute value one: its conjugate times itself is `1`. -/
theorem star_cyclicFourChar_mul (x y : Multiplicative (ZMod 4)) :
    star (cyclicFourChar x y) * cyclicFourChar x y = 1 := by
  rw [cyclicFourChar, star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul,
    Complex.I_mul_I, neg_neg, one_pow]

/-- The fourth power of every value of `cyclicFourChar` is `1`. -/
theorem cyclicFourChar_pow_four (x y : Multiplicative (ZMod 4)) : cyclicFourChar x y ^ 4 = 1 := by
  rw [cyclicFourChar, ← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow]

/-- The value of the bicharacter on the generator: `χ(g, g) = i`. -/
theorem cyclicFourChar_ofAdd_one :
    cyclicFourChar (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = Complex.I := by
  rw [cyclicFourChar, toAdd_ofAdd, mul_one, show (1 : ZMod 4).val = 1 from rfl, pow_one]

/-- At the pair of identity elements `cyclicFourChar` takes the value `1`. -/
theorem cyclicFourChar_one_one : cyclicFourChar 1 1 = 1 := by
  simp [cyclicFourChar]

end CyclicFour

end Hadic.FunctionMonoid
