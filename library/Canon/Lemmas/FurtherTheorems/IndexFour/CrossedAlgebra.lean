import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.Complex.Basic

/-!
# The algebraic crossed product of a star-algebra by the integers

For an automorphism `θ` of a complex star-algebra `A`, the algebraic crossed product consists of
the finite sums `∑ a_j U ^ j` with `a_j` in `A` and a unitary `U` for which `U a = θ(a) U`. A
trace of `A` that `θ` preserves extends to it by `∑ a_j U ^ j ↦ tr a_0`.

## Main definitions

* `FurtherTheorems.IndexFour.Crossed θ`: the crossed product.
* `FurtherTheorems.IndexFour.Crossed.coeffHom`, `FurtherTheorems.IndexFour.Crossed.shift`: the inclusion
  of `A` and the unitary `U`.
* `FurtherTheorems.IndexFour.Crossed.lift`: its universal property.
* `FurtherTheorems.IndexFour.Crossed.extendTrace`: the extension of a trace.
-/

noncomputable section

namespace FurtherTheorems.IndexFour

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The star-algebra `A` with the action of the integers by the powers of `θ`. -/
def Coeff (_θ : A ≃⋆ₐ[ℂ] A) : Type _ := A

variable {θ : A ≃⋆ₐ[ℂ] A}

instance : Ring (Coeff θ) := inferInstanceAs (Ring A)

instance : StarRing (Coeff θ) := inferInstanceAs (StarRing A)

instance : Algebra ℂ (Coeff θ) := inferInstanceAs (Algebra ℂ A)

instance [StarModule ℂ A] : StarModule ℂ (Coeff θ) := inferInstanceAs (StarModule ℂ A)

instance : MulSemiringAction (Multiplicative ℤ) (Coeff θ) where
  smul g a := (θ ^ g.toAdd) (show A from a)
  one_smul a := rfl
  mul_smul g h a := by
    show (θ ^ (g * h).toAdd) _ = (θ ^ g.toAdd) ((θ ^ h.toAdd) _)
    rw [toAdd_mul, zpow_add]
    rfl
  smul_zero g := map_zero (θ ^ g.toAdd)
  smul_add g a b := map_add (θ ^ g.toAdd) _ _
  smul_one g := map_one (θ ^ g.toAdd)
  smul_mul g a b := map_mul (θ ^ g.toAdd) _ _

instance : SMulCommClass (Multiplicative ℤ) ℂ (Coeff θ) :=
  ⟨fun g c a => map_smul (θ ^ g.toAdd) c (show A from a)⟩

/-- The action commutes with the adjoint. -/
theorem coeff_star_smul (g : Multiplicative ℤ) (a : Coeff θ) : star (g • a) = g • star a :=
  (map_star (θ ^ g.toAdd) (show A from a)).symm

/-- The algebraic crossed product of `A` by the powers of `θ`. -/
abbrev Crossed (θ : A ≃⋆ₐ[ℂ] A) : Type _ := SkewMonoidAlgebra (Coeff θ) (Multiplicative ℤ)

namespace Crossed

open SkewMonoidAlgebra

instance : Star (Crossed θ) where
  star f := f.sum fun g a => single g⁻¹ (g⁻¹ • star a)

/-- The adjoint of a term. -/
theorem star_single (g : Multiplicative ℤ) (a : Coeff θ) :
    star (single g a : Crossed θ) = single g⁻¹ (g⁻¹ • star a) := by
  show (single g a : Crossed θ).sum _ = _
  rw [sum_single_index]
  rw [star_zero, smul_zero, single_zero]

private theorem star_add' (f g : Crossed θ) : star (f + g) = star f + star g := by
  show (f + g).sum _ = f.sum _ + g.sum _
  exact sum_add_index' (fun _ => by rw [star_zero, smul_zero, single_zero])
    fun _ _ _ => by rw [star_add, smul_add, single_add]

/-- Two additive maps on the crossed product agree if they agree on the terms. -/
theorem addHom_ext' {M : Type*} [AddCommMonoid M] {f g : Crossed θ → M}
    (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (h : ∀ j a, f (single j a) = g (single j a)) (x : Crossed θ) : f x = g x := by
  induction x using SkewMonoidAlgebra.induction_on' with
  | single j a => exact h j a
  | add x y hx hy => rw [hf, hg, hx, hy]

instance : StarRing (Crossed θ) where
  star_involutive x := by
    refine addHom_ext' (f := fun x => star (star x)) (g := id)
      (fun x y => by simp only [star_add']) (fun _ _ => rfl) (fun j a => ?_) x
    simp only [star_single, id, inv_inv, coeff_star_smul, star_star, smul_inv_smul]
  star_mul x y := by
    refine addHom_ext' (f := fun x => star (x * y)) (g := fun x => star y * star x)
      (fun x z => by simp only [add_mul, star_add']) (fun x z => by simp only [mul_add, star_add'])
      (fun j a => ?_) x
    refine addHom_ext' (f := fun y => star (single j a * y))
      (g := fun y => star y * star (single j a))
      (fun x z => by simp only [mul_add, star_add']) (fun x z => by simp only [add_mul, star_add'])
      (fun k b => ?_) y
    simp only [star_single, single_mul_single, mul_inv_rev, star_mul, coeff_star_smul, smul_mul',
      smul_smul]
    congr 2
    rw [mul_assoc, inv_mul_cancel, mul_one]
  star_add := star_add'

instance [StarModule ℂ A] : StarModule ℂ (Crossed θ) where
  star_smul c x := by
    refine addHom_ext' (f := fun x => star (c • x)) (g := fun x => star c • star x)
      (fun x y => by simp only [smul_add, star_add'])
      (fun x y => by simp only [smul_add, star_add'])
      (fun j a => ?_) x
    simp only [smul_single, star_single, star_smul]
    congr 1
    exact smul_comm _ _ _

/-- The inclusion of the coefficients. -/
def coeffHom (θ : A ≃⋆ₐ[ℂ] A) : A →⋆ₐ[ℂ] Crossed θ where
  toFun a := single 1 (show Coeff θ from a)
  map_one' := single_one_one
  map_mul' a b := by
    rw [single_mul_single, one_mul, one_smul]
    rfl
  map_zero' := single_zero_right 1
  map_add' a b := single_add 1 _ _
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← single_one_one,
      smul_single]
    rfl
  map_star' a := by
    rw [star_single, inv_one, one_smul]
    rfl

/-- The inclusion of the coefficients as a term. -/
theorem coeffHom_apply (a : A) : coeffHom θ a = single 1 (show Coeff θ from a) := rfl

/-- The unitaries that implement the powers of `θ`. -/
def shift (θ : A ≃⋆ₐ[ℂ] A) : Multiplicative ℤ →* unitary (Crossed θ) where
  toFun g := ⟨single g 1, by
    rw [Unitary.mem_iff, star_single, star_one, smul_one, single_mul_single, single_mul_single,
      smul_one, smul_one, mul_one, inv_mul_cancel, mul_inv_cancel]
    exact ⟨single_one_one, single_one_one⟩⟩
  map_one' := Subtype.ext single_one_one
  map_mul' g h := Subtype.ext (by
    show single (g * h) (1 : Coeff θ) = single g 1 * single h 1
    rw [single_mul_single, smul_one, mul_one])

/-- The implementing unitary as a term. -/
theorem coe_shift (g : Multiplicative ℤ) : (shift θ g : Crossed θ) = single g 1 := rfl

/-- A term is a product. -/
theorem single_eq (g : Multiplicative ℤ) (a : A) :
    (single g (show Coeff θ from a) : Crossed θ) = coeffHom θ a * shift θ g := by
  rw [coeffHom_apply, coe_shift, single_mul_single, one_smul, mul_one, one_mul]

/-- The unitaries implement the powers of `θ`. -/
theorem shift_mul_coeffHom (g : Multiplicative ℤ) (a : A) :
    (shift θ g : Crossed θ) * coeffHom θ a = coeffHom θ ((θ ^ g.toAdd) a) * shift θ g := by
  rw [coeffHom_apply, coeffHom_apply, coe_shift, single_mul_single, single_mul_single, one_smul,
    mul_one, one_mul, mul_one, one_mul]
  rfl

section Lift

variable {D : Type*} [Ring D] [StarRing D] [Algebra ℂ D]

/-- A unitary that implements `θ` implements its powers. -/
theorem map_zpow_mul (f : A →⋆ₐ[ℂ] D) (V : unitary D) (h : ∀ x, f (θ x) * V = V * f x) (j : ℤ)
    (x : A) : f ((θ ^ j) x) * (V ^ j : unitary D) = (V ^ j : unitary D) * f x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [zpow_add_one, zpow_add_one]
    show f ((θ ^ (j : ℤ)) (θ x)) * ((V ^ (j : ℤ) : unitary D) * (V : D)) = _
    rw [← mul_assoc, ih, mul_assoc, h, ← mul_assoc]
    rfl
  | pred j ih =>
    have h' : ∀ x, f (θ⁻¹ x) * (V⁻¹ : unitary D) = (V⁻¹ : unitary D) * f x := fun x => by
      have h1 := h (θ⁻¹ x)
      rw [show θ (θ⁻¹ x) = x from θ.apply_symm_apply x] at h1
      calc f (θ⁻¹ x) * (V⁻¹ : unitary D)
          = (V⁻¹ * V : unitary D) * f (θ⁻¹ x) * (V⁻¹ : unitary D) := by
            rw [inv_mul_cancel, OneMemClass.coe_one, one_mul]
        _ = (V⁻¹ : unitary D) * (V * f (θ⁻¹ x)) * (V⁻¹ : unitary D) := by
            rw [Submonoid.coe_mul, mul_assoc (V⁻¹ : unitary D).1]
        _ = (V⁻¹ : unitary D) * f x * (V * V⁻¹ : unitary D) := by
            rw [← h1, Submonoid.coe_mul]
            simp only [mul_assoc]
        _ = _ := by rw [mul_inv_cancel, OneMemClass.coe_one, mul_one]
    rw [zpow_sub_one, zpow_sub_one]
    show f ((θ ^ (-(j : ℤ))) (θ⁻¹ x)) * ((V ^ (-(j : ℤ)) : unitary D) * (V⁻¹ : unitary D)) = _
    rw [← mul_assoc, ih, mul_assoc, h', ← mul_assoc]
    rfl

/-- The homomorphism of the crossed product given by one of `A` and a unitary that implements
`θ`. -/
private def liftAlg (f : A →⋆ₐ[ℂ] D) (V : unitary D) (h : ∀ x, f (θ x) * V = V * f x) :
    Crossed θ →ₐ[ℂ] D :=
  liftNCAlgHom (A := Coeff θ) (show Coeff θ →ₐ[ℂ] D from f.toAlgHom)
    ((unitary D).subtype.comp (zpowersHom (unitary D) V)) fun {x y} => map_zpow_mul f V h y.toAdd x

private theorem liftAlg_single (f : A →⋆ₐ[ℂ] D) (V : unitary D)
    (h : ∀ x, f (θ x) * V = V * f x) (g : Multiplicative ℤ) (a : A) :
    liftAlg f V h (single g (show Coeff θ from a)) = f a * (V ^ g.toAdd : unitary D) :=
  liftNC_single _ _ _ _

/-- The star-homomorphism of the crossed product given by one of `A` and a unitary that implements
`θ`. -/
def lift (f : A →⋆ₐ[ℂ] D) (V : unitary D) (h : ∀ x, f (θ x) * V = V * f x) :
    Crossed θ →⋆ₐ[ℂ] D where
  toAlgHom := liftAlg f V h
  map_star' x := by
    refine addHom_ext' (f := fun x => liftAlg f V h (star x))
      (g := fun x => star (liftAlg f V h x))
      (fun x y => by rw [star_add, map_add]) (fun x y => by rw [map_add, star_add])
      (fun g a => ?_) x
    show liftAlg f V h (star (single g a)) = star (liftAlg f V h (single g a))
    rw [star_single]
    refine (liftAlg_single f V h g⁻¹ ((θ ^ g⁻¹.toAdd) (star (show A from a)))).trans ?_
    refine Eq.trans ?_ (congrArg star (liftAlg_single f V h g a)).symm
    rw [map_zpow_mul f V h, star_mul, map_star, toAdd_inv, zpow_neg]
    rfl

/-- The value of `lift` on a term. -/
theorem lift_single (f : A →⋆ₐ[ℂ] D) (V : unitary D) (h : ∀ x, f (θ x) * V = V * f x)
    (g : Multiplicative ℤ) (a : A) :
    lift f V h (single g (show Coeff θ from a)) = f a * (V ^ g.toAdd : unitary D) :=
  liftAlg_single f V h g a

end Lift

section Trace

/-- A functional of `A` on the coefficients. -/
private def coeffFun (θ : A ≃⋆ₐ[ℂ] A) (φ : A →ₗ[ℂ] ℂ) : Coeff θ →ₗ[ℂ] ℂ := φ

/-- The extension of a functional of `A` to the crossed product: it reads the coefficient at
`1`. -/
def extendTrace (θ : A ≃⋆ₐ[ℂ] A) (φ : A →ₗ[ℂ] ℂ) : Crossed θ →ₗ[ℂ] ℂ where
  toFun x := coeffFun θ φ (x.coeff 1)
  map_add' x y := by rw [coeff_add, Finsupp.add_apply, map_add]
  map_smul' c x := by rw [coeff_smul, Finsupp.smul_apply, map_smul, RingHom.id_apply]

variable {φ : A →ₗ[ℂ] ℂ}

private theorem extendTrace_apply (x : Crossed θ) :
    extendTrace θ φ x = coeffFun θ φ (x.coeff 1) := rfl

/-- The extended functional on a term. -/
private theorem extendTrace_single (g : Multiplicative ℤ) (a : Coeff θ) :
    extendTrace θ φ (single g a) = if g = 1 then coeffFun θ φ a else 0 := by
  rw [extendTrace_apply, coeff_single_apply]
  split_ifs
  · rfl
  · exact map_zero _

/-- The extended functional on the coefficients. -/
theorem extendTrace_coeffHom (a : A) : extendTrace θ φ (coeffHom θ a) = φ a :=
  (extendTrace_single 1 _).trans (if_pos rfl)

/-- The extended functional is normalised. -/
theorem extendTrace_one (h1 : φ 1 = 1) : extendTrace θ φ 1 = 1 := by
  rw [← map_one (coeffHom θ), extendTrace_coeffHom, h1]

/-- An invariant functional is invariant under the powers of `θ`. -/
private theorem coeffFun_smul (hθ : ∀ a, φ (θ a) = φ a) (g : Multiplicative ℤ) (a : Coeff θ) :
    coeffFun θ φ (g • a) = coeffFun θ φ a := by
  have h : ∀ (j : ℤ) (a : A), φ ((θ ^ j) a) = φ a := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro a
      rw [zpow_add_one]
      exact (ih (θ a)).trans (hθ a)
    | pred j ih =>
      intro a
      rw [zpow_sub_one]
      exact (ih (θ⁻¹ a)).trans ((hθ _).symm.trans (congrArg φ (θ.apply_symm_apply a)))
  exact h g.toAdd a

/-- The extension of an invariant trace is a trace. -/
theorem extendTrace_mul_comm (hφ : ∀ a b, φ (a * b) = φ (b * a)) (hθ : ∀ a, φ (θ a) = φ a)
    (x y : Crossed θ) : extendTrace θ φ (x * y) = extendTrace θ φ (y * x) := by
  refine addHom_ext' (f := fun x => extendTrace θ φ (x * y)) (g := fun x => extendTrace θ φ (y * x))
    (fun x z => by rw [add_mul, map_add]) (fun x z => by rw [mul_add, map_add]) (fun g a => ?_) x
  refine addHom_ext' (f := fun y => extendTrace θ φ (single g a * y))
    (g := fun y => extendTrace θ φ (y * single g a))
    (fun x z => by rw [mul_add, map_add]) (fun x z => by rw [add_mul, map_add]) (fun h b => ?_) y
  show extendTrace θ φ (single g a * single h b) = extendTrace θ φ (single h b * single g a)
  rw [single_mul_single, single_mul_single, extendTrace_single, extendTrace_single, mul_comm h g]
  split_ifs with hgh
  · obtain rfl : h = g⁻¹ := eq_inv_of_mul_eq_one_right hgh
    have hφ' : ∀ a b : Coeff θ, coeffFun θ φ (a * b) = coeffFun θ φ (b * a) := hφ
    rw [← coeffFun_smul hθ g (b * _), smul_mul', smul_inv_smul, hφ']
  · rfl

/-- The extended trace of `x⋆ y` is the sum over the coefficients. -/
private theorem extendTrace_star_mul (hθ : ∀ a, φ (θ a) = φ a) (x y : Crossed θ) :
    extendTrace θ φ (star x * y) = x.sum fun g a => coeffFun θ φ (star a * y.coeff g) := by
  refine addHom_ext' (f := fun x => extendTrace θ φ (star x * y))
    (g := fun x => x.sum fun g a => coeffFun θ φ (star a * y.coeff g))
    (fun x z => by rw [star_add, add_mul, map_add]) (fun x z => ?_) (fun g a => ?_) x
  · exact sum_add_index' (fun _ => by rw [star_zero, zero_mul, map_zero]) fun _ _ _ => by
      rw [star_add, add_mul, map_add]
  · show extendTrace θ φ (star (single g a) * y) = (single g a).sum _
    rw [sum_single_index (by rw [star_zero, zero_mul, map_zero]), star_single, extendTrace_apply,
      coeff_single_mul_aux (z := g) _ fun h => by rw [inv_mul_eq_one, eq_comm], ← smul_mul',
      coeffFun_smul hθ]

/-- The extension of a faithful positive invariant trace is faithful and positive. -/
theorem exists_pos_extendTrace (hθ : ∀ a, φ (θ a) = φ a)
    (hpos : ∀ a : A, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) (x : Crossed θ) (hx : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ extendTrace θ φ (star x * x) = r := by
  have h : ∀ g ∈ x.support, ∃ r : ℝ, 0 < r ∧
      coeffFun θ φ (star (x.coeff g) * x.coeff g) = r := fun g hg =>
    hpos _ (mem_support_iff.1 hg)
  choose! r hr hr' using h
  refine ⟨∑ g ∈ x.support, r g, Finset.sum_pos hr ?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    exact hx
  · rw [extendTrace_star_mul hθ, Complex.ofReal_sum]
    exact Finset.sum_congr rfl hr'

end Trace

end Crossed

end FurtherTheorems.IndexFour
