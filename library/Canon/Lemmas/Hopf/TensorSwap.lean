/-
Exchanges of the legs of the triple tensor power of an algebra, and the laws of a universal
R-matrix of a quasi-Hopf algebra on function algebras.
-/
import Canon.Lemmas.Hopf.FunAlg

/-!
# Exchanging legs of the triple tensor power

For an algebra `H` over a commutative ring `k`, with triple tensor power bracketed to the left,
`Hopf.swapFirst k H` is the algebra map `(a ⊗ b) ⊗ c ↦ (b ⊗ a) ⊗ c` and `Hopf.swapLast k H` is
`(a ⊗ b) ⊗ c ↦ (a ⊗ c) ⊗ b`. For an element `Φ = ∑ X ⊗ Y ⊗ Z` they give the permuted elements
of Drinfeld's notation: `Φ₂₁₃ = swapFirst Φ`, `Φ₁₃₂ = swapLast Φ`,
`Φ₃₁₂ = ∑ Y ⊗ Z ⊗ X = swapLast (swapFirst Φ)` and `Φ₂₃₁ = ∑ Z ⊗ X ⊗ Y = swapFirst (swapLast Φ)`.

On the algebra of functions on a finite set `M` with a binary operation, the three laws of a
universal R-matrix `R` for an associator `Φ`, namely `R Δ(f) = Δᵒᵖ(f) R`,
`(Δ ⊗ id)(R) = Φ₃₁₂ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ` and `(id ⊗ Δ)(R) = Φ₂₃₁⁻¹ R₁₃ Φ₂₁₃ R₁₂ Φ⁻¹`, are
identities between the values of `R` and `Φ` (`Hopf.FunAlg.mul_comul_iff`,
`Hopf.FunAlg.hexagon_fst_iff`, `Hopf.FunAlg.hexagon_snd_iff`).
-/

open TensorProduct

namespace Hopf

universe u v

section Swap

variable (k : Type u) (H : Type v) [CommRing k] [Ring H] [Algebra k H]

/-- The exchange of the first two legs of the triple tensor power of an algebra: the algebra
map `(a ⊗ b) ⊗ c ↦ (b ⊗ a) ⊗ c`. -/
def swapFirst : (H ⊗[k] H) ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map (Algebra.TensorProduct.comm k H H).toAlgHom (AlgHom.id k H)

/-- The exchange of the last two legs of the triple tensor power of an algebra: the algebra
map `(a ⊗ b) ⊗ c ↦ (a ⊗ c) ⊗ b`. -/
def swapLast : (H ⊗[k] H) ⊗[k] H →ₐ[k] (H ⊗[k] H) ⊗[k] H :=
  ((Algebra.TensorProduct.assoc k k k H H H).symm.toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k H) (Algebra.TensorProduct.comm k H H).toAlgHom)).comp
    (Algebra.TensorProduct.assoc k k k H H H).toAlgHom

variable {k H}

/-- The exchange of the first two legs on a pure tensor. -/
@[simp]
theorem swapFirst_tmul (a b c : H) :
    swapFirst k H ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (b ⊗ₜ[k] a) ⊗ₜ[k] c := by
  simp [swapFirst]

/-- The exchange of the last two legs on a pure tensor. -/
@[simp]
theorem swapLast_tmul (a b c : H) :
    swapLast k H ((a ⊗ₜ[k] b) ⊗ₜ[k] c) = (a ⊗ₜ[k] c) ⊗ₜ[k] b := by
  simp [swapLast]

/-- Exchanging the first two legs twice is the identity. -/
theorem swapFirst_swapFirst (x : (H ⊗[k] H) ⊗[k] H) : swapFirst k H (swapFirst k H x) = x := by
  induction x with
  | zero => simp
  | tmul y c =>
    induction y with
    | zero => simp
    | tmul a b => simp
    | add y z hy hz => simp only [add_tmul, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Exchanging the last two legs twice is the identity. -/
theorem swapLast_swapLast (x : (H ⊗[k] H) ⊗[k] H) : swapLast k H (swapLast k H x) = x := by
  induction x with
  | zero => simp
  | tmul y c =>
    induction y with
    | zero => simp
    | tmul a b => simp
    | add y z hy hz => simp only [add_tmul, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

end Swap

namespace FunAlg

variable {k : Type u} [CommRing k] {M : Type v} [Fintype M] [DecidableEq M]

omit [Fintype M] [DecidableEq M] in
/-- Evaluating after the exchange of the first two legs exchanges the first two points. -/
@[simp]
theorem evalThree_swapFirst (a b c : M) (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalThree k a b c (swapFirst k (M → k) x) = evalThree k b a c x := by
  induction x with
  | zero => simp
  | tmul y h =>
    induction y with
    | zero => simp
    | tmul f g => simp [mul_comm]
    | add y z hy hz => simp only [add_tmul, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype M] [DecidableEq M] in
/-- Evaluating after the exchange of the last two legs exchanges the last two points. -/
@[simp]
theorem evalThree_swapLast (a b c : M) (x : ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) :
    evalThree k a b c (swapLast k (M → k) x) = evalThree k a c b x := by
  induction x with
  | zero => simp
  | tmul y h =>
    induction y with
    | zero => simp
    | tmul f g => simp [mul_comm, mul_left_comm]
    | add y z hy hz => simp only [add_tmul, map_add, hy, hz]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype M] [DecidableEq M] in
/-- Evaluating the flip of a two-fold tensor exchanges the two points. -/
@[simp]
theorem evalTwo_comm_apply (a b : M) (x : (M → k) ⊗[k] (M → k)) :
    evalTwo k a b (Algebra.TensorProduct.comm k (M → k) (M → k) x) = evalTwo k b a x := by
  induction x with
  | zero => simp
  | tmul f g => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- On a function algebra, an invertible two-fold tensor `R` satisfies `R Δ(f) = Δᵒᵖ(f) R` for
all `f` exactly when the operation is commutative. -/
theorem mul_comul_iff [Nontrivial k] (m : M → M → M) (R : ((M → k) ⊗[k] (M → k))ˣ) :
    (∀ f : M → k, R.val * comul k m f =
      (Algebra.TensorProduct.comm k (M → k) (M → k)).toAlgHom (comul k m f) * R.val) ↔
    ∀ a b, m a b = m b a := by
  constructor
  · intro h a b
    by_contra hne
    have h1 := congrArg (evalTwo k a b) (h (Pi.single (m a b) 1))
    have hu : IsUnit (evalTwo k a b R.val) := R.isUnit.map _
    simp [Ne.symm hne] at h1
    exact hu.ne_zero h1
  · intro h f
    refine ext_evalTwo fun a b => ?_
    simp [h a b, mul_comm]

/-- On a function algebra, the law `(Δ ⊗ id)(R) = Φ₃₁₂ R₁₃ Φ₁₃₂⁻¹ R₂₃ Φ` in terms of the values
of `R` and `Φ`: `R(ab, c) = Φ(c, a, b) R(a, c) Φ(a, c, b)⁻¹ R(b, c) Φ(a, b, c)`. -/
theorem hexagon_fst_iff (m : M → M → M) (Φ : (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))ˣ)
    (R : ((M → k) ⊗[k] (M → k))ˣ) :
    Algebra.TensorProduct.map (comul k m) (AlgHom.id k (M → k)) R.val =
      swapLast k (M → k) (swapFirst k (M → k) Φ.val) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft :
          (M → k) →ₐ[k] (M → k) ⊗[k] (M → k)) (AlgHom.id k (M → k)) R.val *
        swapLast k (M → k) (Φ⁻¹).val *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight :
          (M → k) →ₐ[k] (M → k) ⊗[k] (M → k)) (AlgHom.id k (M → k)) R.val * Φ.val ↔
    ∀ a b c, evalTwo k (m a b) c R.val = evalThree k c a b Φ.val * evalTwo k a c R.val *
      evalThree k a c b (Φ⁻¹).val * evalTwo k b c R.val * evalThree k a b c Φ.val := by
  constructor
  · intro h a b c
    simpa using congrArg (evalThree k a b c) h
  · intro h
    refine ext_evalThree fun a b c => ?_
    simpa using h a b c

/-- On a function algebra, the law `(id ⊗ Δ)(R) = Φ₂₃₁⁻¹ R₁₃ Φ₂₁₃ R₁₂ Φ⁻¹` in terms of the
values of `R` and `Φ`: `R(a, bc) = Φ(b, c, a)⁻¹ R(a, c) Φ(b, a, c) R(a, b) Φ(a, b, c)⁻¹`. -/
theorem hexagon_snd_iff (m : M → M → M) (Φ : (((M → k) ⊗[k] (M → k)) ⊗[k] (M → k))ˣ)
    (R : ((M → k) ⊗[k] (M → k))ˣ) :
    comulLast (M → k) (comul k m) R.val =
      swapFirst k (M → k) (swapLast k (M → k) (Φ⁻¹).val) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft :
          (M → k) →ₐ[k] (M → k) ⊗[k] (M → k)) (AlgHom.id k (M → k)) R.val *
        swapFirst k (M → k) Φ.val *
        (Algebra.TensorProduct.includeLeft :
          (M → k) ⊗[k] (M → k) →ₐ[k] ((M → k) ⊗[k] (M → k)) ⊗[k] (M → k)) R.val * (Φ⁻¹).val ↔
    ∀ a b c, evalTwo k a (m b c) R.val = evalThree k b c a (Φ⁻¹).val * evalTwo k a c R.val *
      evalThree k b a c Φ.val * evalTwo k a b R.val * evalThree k a b c (Φ⁻¹).val := by
  constructor
  · intro h a b c
    simpa using congrArg (evalThree k a b c) h
  · intro h
    refine ext_evalThree fun a b c => ?_
    simpa using h a b c

end FunAlg

end Hopf
