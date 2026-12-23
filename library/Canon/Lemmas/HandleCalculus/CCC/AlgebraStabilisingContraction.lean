/-
The contraction of the standard stabilising datum.
-/
import Canon.Lemmas.Trisection.StateSum

/-!
# The three blocks of the standard stabilising datum

The contraction of `Trisection.Code.stabilising` factors into three numbers, one for each handle:
on each handle the curve that crosses twice carries the two pairings, with the antipode at the
crossing of sign `-1`.

## Main results

* `HandleCalculus.stabilising_contraction_eq`: the contraction as the product over the handles.
-/

open Coalgebra WithConv

noncomputable section

namespace HandleCalculus

section Forms

variable {k M ι : Type*} [Field k] [AddCommGroup M] [Module k M] [Fintype ι]

/-- A form is the combination of the coordinate forms with its values on the basis. -/
theorem toConv_eq_sum_coord (b : Module.Basis ι k M) (f : M →ₗ[k] k) :
    toConv f = ∑ a, f (b a) • toConv (b.coord a) := by
  have h : f = ∑ a, f (b a) • b.coord a := (b.sum_dual_apply_smul_coord f).symm
  conv_lhs => rw [h, toConv_sum]
  simp only [toConv_smul]

variable [Coalgebra k M]

/-- Coordinates in the first factor of a convolution product resolve a form. -/
theorem sum_coord_convMul (b : Module.Basis ι k M) (f : M →ₗ[k] k)
    (h : WithConv (M →ₗ[k] k)) (x : M) :
    ∑ a, (toConv (b.coord a) * h) x * f (b a) = (toConv f * h) x := by
  conv_rhs => rw [toConv_eq_sum_coord b f, Finset.sum_mul]
  simp [smul_mul_assoc, mul_comm]

/-- Coordinates in the second factor of a convolution product resolve a form. -/
theorem sum_convMul_coord (b : Module.Basis ι k M) (f : M →ₗ[k] k)
    (h : WithConv (M →ₗ[k] k)) (x : M) :
    ∑ a, (h * toConv (b.coord a)) x * f (b a) = (h * toConv f) x := by
  conv_rhs => rw [toConv_eq_sum_coord b f, Finset.mul_sum]
  simp [mul_smul_comm, mul_comm]

omit [Coalgebra k M] in
/-- A family of forms in the second factor, linear in its parameter, at the element with given
coordinates. -/
theorem sum_convMul_apply_mul_coord (b : Module.Basis ι k M) {W : Type*} [AddCommGroup W]
    [Module k W] [Coalgebra k W] (f : WithConv (W →ₗ[k] k)) (T : M →ₗ[k] W →ₗ[k] k) (x : W)
    (Λ : M) :
    ∑ a, (f * toConv (T (b a))) x * b.coord a Λ = (f * toConv (T Λ)) x := by
  conv_rhs => rw [← b.sum_repr Λ, map_sum, toConv_sum, Finset.mul_sum]
  simp [-LinearMap.convMul_apply, mul_smul_comm, mul_comm]

omit [Coalgebra k M] in
/-- A family of forms in the first factor, linear in its parameter, at the element with given
coordinates. -/
theorem sum_apply_convMul_mul_coord (b : Module.Basis ι k M) {W : Type*} [AddCommGroup W]
    [Module k W] [Coalgebra k W] (f : WithConv (W →ₗ[k] k)) (T : M →ₗ[k] W →ₗ[k] k) (x : W)
    (Λ : M) :
    ∑ a, (toConv (T (b a)) * f) x * b.coord a Λ = (toConv (T Λ) * f) x := by
  conv_rhs => rw [← b.sum_repr Λ, map_sum, toConv_sum, Finset.sum_mul]
  simp [-LinearMap.convMul_apply, smul_mul_assoc, mul_comm]

end Forms

/-- A sum over pairs of indices of a product of two functions, one of each index. -/
theorem sum_pi_two {k α : Type*} [CommSemiring k] [Fintype α] (F G : α → k) :
    ∑ a : Fin 2 → α, F (a 0) * G (a 1) = (∑ a, F a) * ∑ a, G a := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← (piFinTwoEquiv fun _ => α).symm.sum_comp]
  exact Finset.sum_congr rfl fun p _ => by simp

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)

open Trisection in
/-- The contraction of the stabilising datum is the product of the numbers of its three handles. -/
theorem stabilising_contraction_eq (ΛA : A) (ΛB : B) (ΛC : C) :
    Code.stabilising.stateSum P Q R ΛA ΛB ΛC =
      (toConv (P.flip ΛB) * toConv (R (HopfAlgebra.antipode k ΛC))) ΛA *
      (toConv (P (HopfAlgebra.antipode k ΛA)) * toConv (Q.flip ΛC)) ΛB *
      (toConv (Q (HopfAlgebra.antipode k ΛB)) * toConv (R.flip ΛA)) ΛC := by
  set a₀ := Module.finBasis k A with ha₀
  set b₀ := Module.finBasis k B with hb₀
  set c₀ := Module.finBasis k C with hc₀
  let f := fun a c => (toConv (a₀.coord a) * toConv (R (HopfAlgebra.antipode k (c₀ c)))) ΛA *
    P.flip ΛB (a₀ a) * c₀.coord c ΛC
  let g := fun a b => (toConv (P (HopfAlgebra.antipode k (a₀ a))) * toConv (b₀.coord b)) ΛB *
    Q.flip ΛC (b₀ b) * a₀.coord a ΛA
  let h := fun b c => (toConv (Q (HopfAlgebra.antipode k (b₀ b))) * toConv (c₀.coord c)) ΛC *
    R.flip ΛA (c₀ c) * b₀.coord b ΛB
  have hsum : Code.stabilising.stateSum P Q R ΛA ΛB ΛC =
      (∑ a, ∑ c, f a c) * (∑ a, ∑ b, g a b) * ∑ b, ∑ c, h b c := by
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    refine Eq.trans (b := ∑ a : Fin 2 → _, ∑ b : Fin 2 → _, ∑ c : Fin 2 → _,
      g (a 1) (b 0) * (f (a 0) (c 0) * h (b 1) (c 1))) ?_ ?_
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      simp [Code.stabilising, Fin.prod_univ_three, Code.signMap, hne, f, g, h, ha₀, hb₀, hc₀]
      ring
    · refine Eq.trans (b := ∑ a : Fin 2 → _,
        (∑ c, f (a 0) c) * (∑ b, g (a 1) b) * ∑ b, ∑ c, h b c) ?_ ?_
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_assoc, ← sum_pi_two, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [mul_left_comm, ← sum_pi_two, ← Finset.mul_sum]
      · rw [← Finset.sum_mul, sum_pi_two (fun a => ∑ c, f a c) fun a => ∑ b, g a b]
  rw [hsum]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · rw [Finset.sum_comm]
    simp only [f, ← Finset.sum_mul, sum_coord_convMul]
    exact sum_convMul_apply_mul_coord c₀ _ (R ∘ₗ HopfAlgebra.antipode k) ΛA ΛC
  · simp only [g, ← Finset.sum_mul, sum_convMul_coord]
    exact sum_apply_convMul_mul_coord a₀ _ (P ∘ₗ HopfAlgebra.antipode k) ΛB ΛA
  · simp only [h, ← Finset.sum_mul, sum_convMul_coord]
    exact sum_apply_convMul_mul_coord b₀ _ (Q ∘ₗ HopfAlgebra.antipode k) ΛC ΛB

end HandleCalculus
