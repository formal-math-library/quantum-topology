/-
Lemmas on the adjoint action of a Hopf algebra on itself.
-/
import Canon.Hopf.Adjoint
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The adjoint action: first properties

Writing `x ▷ y` for `Hopf.adjoint R x y = ∑ x₁ * y * S x₂`:

* `1 ▷ y = y` and `(x * x') ▷ y = x ▷ (x' ▷ y)`: it is an action of the algebra `A` on itself;
* `x ▷ 1 = ε x`;
* a group-like element acts by conjugation;
* `∑ (x₁ ▷ y) * x₂ = x * y`;
* `y` is invariant (`x ▷ y = ε x • y` for all `x`) exactly when `y` is central;
* ad-invariant functionals: the counit is one, they are closed under sums and scalar multiples,
  and they take the same value on `y` and on its conjugate by a group-like element;
* an element with `Δ x = x ⊗ g + 1 ⊗ x`, for a group-like `g`, has `ε x = 0`, `S x = -(x * S g)` and
  acts by `x ▷ y = (x * y - y * x) * S g`;
* on a commutative Hopf algebra the action is trivial and every functional is ad-invariant;
* on a group algebra, whose antipode is an involution, group elements act by conjugation and
  the ad-invariant functionals are the class functions.
-/

open HopfAlgebra
open scoped Coalgebra TensorProduct

namespace Hopf

section GroupAlgebra

variable {R G : Type*} [CommSemiring R] [Group G]

/-- The antipode of a group algebra is an involution. -/
theorem monoidAlgebra_antipode_antipode (x : MonoidAlgebra R G) :
    antipode R (antipode R x) = x := by
  induction x using MonoidAlgebra.induction_on with
  | of g => simp [MonoidAlgebra.of_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, hx]

end GroupAlgebra

variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

variable (R) in
/-- The linear map `a ⊗ b ↦ a * y * S b`, whose value at the coproduct of `x` is `x ▷ y`. -/
noncomputable def adjointAux (y : A) : A ⊗[R] A →ₗ[R] A :=
  LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y) (antipode R)

/-- The auxiliary map on pure tensors. -/
@[simp]
theorem adjointAux_tmul (y a b : A) : adjointAux R y (a ⊗ₜ[R] b) = a * y * antipode R b := by
  simp [adjointAux]

/-- The adjoint action is the auxiliary map evaluated at the coproduct. -/
theorem adjoint_apply (x y : A) :
    adjoint R x y = adjointAux R y (Coalgebra.comul x) := rfl

/-- The adjoint action as a sum over a representation `∑ x₁ ⊗ x₂` of the coproduct of `x`:
`x ▷ y = ∑ x₁ * y * S x₂`. -/
theorem adjoint_eq_sum (x y : A) :
    adjoint R x y = ∑ i ∈ (ℛ R x).index, (ℛ R x).left i * y * antipode R ((ℛ R x).right i) := by
  rw [adjoint_apply]
  conv_lhs => rw [← (ℛ R x).eq]
  simp [map_sum]

/-- The auxiliary map turns products of tensors into iterated actions. -/
theorem adjointAux_mul (y : A) (s t : A ⊗[R] A) :
    adjointAux R y (s * t) = adjointAux R (adjointAux R y t) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp [add_mul, hs, hs']
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero =>
      have : adjointAux R (0 : A) (a ⊗ₜ[R] b) = 0 := by simp
      simp [this]
    | add t t' ht ht' =>
      rw [mul_add, map_add, ht, ht', map_add]
      simp [mul_add, add_mul]
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib, mul_assoc]

/-- The adjoint action is multiplicative in the acting element: `(x * x') ▷ y = x ▷ (x' ▷ y)`. -/
theorem adjoint_mul_left (x x' y : A) : adjoint R (x * x') y = adjoint R x (adjoint R x' y) := by
  rw [adjoint_apply, Bialgebra.comul_mul, adjointAux_mul, ← adjoint_apply, ← adjoint_apply]

/-- The unit acts trivially: `1 ▷ y = y`. -/
theorem adjoint_one_left (y : A) : adjoint R (1 : A) y = y := by
  rw [adjoint_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def, adjointAux_tmul]
  simp

/-- Acting on the unit gives the counit: `x ▷ 1 = ε x`. -/
theorem adjoint_one_right (x : A) :
    adjoint R x (1 : A) = algebraMap R A (Coalgebra.counit x) := by
  rw [adjoint_apply, ← mul_antipode_lTensor_comul_apply]
  have h : adjointAux R (1 : A) = LinearMap.mul' R A ∘ₗ (antipode R).lTensor A := by
    ext a b
    simp
  rw [h, LinearMap.comp_apply]

/-- A group-like element acts by conjugation: `g ▷ y = g * y * S g`. -/
theorem adjoint_of_isGroupLikeElem {g : A} (hg : IsGroupLikeElem R g) (y : A) :
    adjoint R g y = g * y * antipode R g := by
  rw [adjoint_apply, hg.comul_eq_tmul_self, adjointAux_tmul]

/-- Multiplication is recovered from the adjoint action: `∑ (x₁ ▷ y) * x₂ = x * y`. -/
theorem mul_map_adjoint_comul (x y : A) :
    LinearMap.mul' R A (TensorProduct.map ((adjoint R).flip y) LinearMap.id (Coalgebra.comul x)) =
      x * y := by
  have h1 : LinearMap.mul' R A ∘ₗ TensorProduct.map ((adjoint R).flip y) LinearMap.id =
      (LinearMap.mul' R A ∘ₗ TensorProduct.map (adjointAux R y) LinearMap.id) ∘ₗ
        (Coalgebra.comul (R := R) (A := A)).rTensor A := by
    ext a c
    simp [adjoint_apply]
  have h2 : (LinearMap.mul' R A ∘ₗ TensorProduct.map (adjointAux R y) LinearMap.id) ∘ₗ
      (TensorProduct.assoc R A A A).symm.toLinearMap =
      LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y)
        (LinearMap.mul' R A ∘ₗ (antipode R).rTensor A) := by
    ext a b c
    simp [mul_assoc]
  have h3 : LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y)
        (LinearMap.mul' R A ∘ₗ (antipode R).rTensor A) ∘ₗ
        (Coalgebra.comul (R := R) (A := A)).lTensor A =
      LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y)
        (Algebra.linearMap R A ∘ₗ Coalgebra.counit) := by
    rw [← mul_antipode_rTensor_comul]
    ext a b
    simp
  have h4 : LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y)
        (Algebra.linearMap R A ∘ₗ Coalgebra.counit) =
      (LinearMap.mulRight R y ∘ₗ (TensorProduct.rid R A).toLinearMap) ∘ₗ
        (Coalgebra.counit (R := R) (A := A)).lTensor A := by
    ext a b
    simp [Algebra.smul_def, mul_assoc, Algebra.commutes]
  calc LinearMap.mul' R A (TensorProduct.map ((adjoint R).flip y) LinearMap.id (Coalgebra.comul x))
      = (LinearMap.mul' R A ∘ₗ TensorProduct.map (adjointAux R y) LinearMap.id)
          ((Coalgebra.comul (R := R) (A := A)).rTensor A (Coalgebra.comul x)) := by
        rw [← LinearMap.comp_apply, h1, LinearMap.comp_apply]
    _ = (LinearMap.mul' R A ∘ₗ TensorProduct.map (LinearMap.mulRight R y)
          (LinearMap.mul' R A ∘ₗ (antipode R).rTensor A))
          ((Coalgebra.comul (R := R) (A := A)).lTensor A (Coalgebra.comul x)) := by
        rw [← Coalgebra.coassoc_symm_apply, ← h2]; rfl
    _ = (LinearMap.mulRight R y ∘ₗ (TensorProduct.rid R A).toLinearMap)
          ((Coalgebra.counit (R := R) (A := A)).lTensor A (Coalgebra.comul x)) :=
        LinearMap.congr_fun (h3.trans h4) (Coalgebra.comul x)
    _ = x * y := by simp

/-- An element is invariant under the adjoint action exactly when it is central. -/
theorem adjoint_eq_counit_smul_iff_central (y : A) :
    (∀ x : A, adjoint R x y = Coalgebra.counit (R := R) x • y) ↔ ∀ x : A, x * y = y * x := by
  constructor
  · intro h x
    have h1 : (adjoint R).flip y = (LinearMap.toSpanSingleton R A y) ∘ₗ Coalgebra.counit := by
      ext a
      simp [h a]
    have h2 := mul_map_adjoint_comul (R := R) x y
    rw [h1] at h2
    rw [← h2]
    have h3 : LinearMap.mul' R A ∘ₗ TensorProduct.map
        ((LinearMap.toSpanSingleton R A y) ∘ₗ Coalgebra.counit) LinearMap.id =
        (LinearMap.mulLeft R y ∘ₗ (TensorProduct.lid R A).toLinearMap) ∘ₗ
          (Coalgebra.counit (R := R) (A := A)).rTensor A := by
      ext a b
      simp
    rw [← LinearMap.comp_apply, h3]
    simp
  · intro h x
    have h1 : adjointAux R y = LinearMap.mulLeft R y ∘ₗ adjointAux R (1 : A) := by
      ext a b
      simp [← mul_assoc, h a]
    rw [adjoint_apply, h1, LinearMap.comp_apply, ← adjoint_apply, adjoint_one_right]
    simp [Algebra.smul_def, Algebra.commutes]

/-- The counit is an ad-invariant functional. -/
theorem isAdInvariant_counit : IsAdInvariant R (Coalgebra.counit (R := R) (A := A)) := by
  intro x y
  have h : Coalgebra.counit (R := R) (A := A) ∘ₗ adjointAux R y =
      (LinearMap.mulRight R (Coalgebra.counit (R := R) y) ∘ₗ (TensorProduct.rid R R).toLinearMap) ∘ₗ
        TensorProduct.map (Coalgebra.counit (R := R) (A := A))
          (Coalgebra.counit (R := R) (A := A)) := by
    ext a b
    simp [mul_comm, mul_left_comm]
  rw [adjoint_apply, ← LinearMap.comp_apply, h]
  have h' : TensorProduct.map (Coalgebra.counit (R := R) (A := A))
      (Coalgebra.counit (R := R) (A := A)) (Coalgebra.comul x) =
      Coalgebra.counit (R := R) x ⊗ₜ[R] (1 : R) := by
    have := Coalgebra.lTensor_counit_comul (R := R) x
    have h2 : TensorProduct.map (Coalgebra.counit (R := R) (A := A))
        (Coalgebra.counit (R := R) (A := A)) =
        (Coalgebra.counit (R := R) (A := A)).rTensor R ∘ₗ
          (Coalgebra.counit (R := R) (A := A)).lTensor A := by
      ext a b
      simp
    rw [h2, LinearMap.comp_apply, this]
    simp
  simp [h']

section Invariant

variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- The sum of two ad-invariant functionals is ad-invariant. -/
theorem IsAdInvariant.add {f f' : A →ₗ[R] R} (hf : IsAdInvariant R f) (hf' : IsAdInvariant R f') :
    IsAdInvariant R (f + f') := fun x y => by
  rw [LinearMap.add_apply, LinearMap.add_apply, hf x y, hf' x y, mul_add]

/-- A scalar multiple of an ad-invariant functional is ad-invariant. -/
theorem IsAdInvariant.smul {f : A →ₗ[R] R} (hf : IsAdInvariant R f) (c : R) :
    IsAdInvariant R (c • f) := fun x y => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hf x y, smul_eq_mul, smul_eq_mul, mul_left_comm]

/-- An ad-invariant functional takes the same value on `g * y * g⁻¹` and on `y`, for a group-like
element `g`. -/
theorem IsAdInvariant.apply_conj {f : A →ₗ[R] R} (hf : IsAdInvariant R f) {g : A}
    (hg : IsGroupLikeElem R g) (y : A) : f (g * y * antipode R g) = f y := by
  rw [← adjoint_of_isGroupLikeElem hg, hf g y, hg.counit_eq_one, one_mul]

end Invariant

section SkewPrimitive

variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- For an element with `Δ x = x ⊗ g + 1 ⊗ x`, the adjoint action is
`x ▷ y = x * y * S g + y * S x`. -/
theorem adjoint_of_comul_eq {g x : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) (y : A) :
    adjoint R x y = x * y * antipode R g + y * antipode R x := by
  rw [adjoint_apply, hx, map_add, adjointAux_tmul, adjointAux_tmul, one_mul]

/-- For an element with `Δ x = x ⊗ g + 1 ⊗ x`, the antipode axiom reads `x * S g + S x = ε x`. -/
theorem mul_antipode_add_antipode_of_comul_eq {g x : A}
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) :
    x * antipode R g + antipode R x = algebraMap R A (Coalgebra.counit x) := by
  have h := mul_antipode_lTensor_comul_apply (R := R) x
  rw [hx, map_add, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, map_add, LinearMap.mul'_apply,
    LinearMap.mul'_apply, one_mul] at h
  exact h

end SkewPrimitive

section SkewPrimitiveRing

variable {R : Type*} {A : Type*} [CommRing R] [Ring A] [HopfAlgebra R A]

/-- The counit vanishes on an element with `Δ x = x ⊗ g + 1 ⊗ x`, for a group-like `g`. -/
theorem counit_eq_zero_of_comul_eq {g x : A} (hg : IsGroupLikeElem R g)
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) :
    Coalgebra.counit (R := R) x = 0 := by
  have h := Coalgebra.rTensor_counit_comul (R := R) (a := x)
  rw [hx, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Bialgebra.counit_one] at h
  have h2 := congrArg (TensorProduct.lid R A) h
  simp only [map_add, TensorProduct.lid_tmul, one_smul] at h2
  have h3 : Coalgebra.counit (R := R) x • g = 0 := by
    simpa using h2
  have h4 := congrArg (Coalgebra.counit (R := R)) h3
  rwa [map_smul, hg.counit_eq_one, smul_eq_mul, mul_one, map_zero] at h4

/-- The antipode of an element with `Δ x = x ⊗ g + 1 ⊗ x`, for a group-like `g`, is
`-(x * S g)`. -/
theorem antipode_of_comul_eq {g x : A} (hg : IsGroupLikeElem R g)
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) :
    antipode R x = -(x * antipode R g) := by
  have h := mul_antipode_add_antipode_of_comul_eq hx
  rw [counit_eq_zero_of_comul_eq hg hx, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- For a group-like `g` and an element with `Δ x = x ⊗ g + 1 ⊗ x`, the adjoint action of `x` is
the commutator followed by multiplication by the inverse of `g`:
`x ▷ y = (x * y - y * x) * S g`. -/
theorem adjoint_of_skewPrimitive {g x : A} (hg : IsGroupLikeElem R g)
    (hx : Coalgebra.comul (R := R) x = x ⊗ₜ[R] g + 1 ⊗ₜ[R] x) (y : A) :
    adjoint R x y = (x * y - y * x) * antipode R g := by
  rw [adjoint_of_comul_eq hx, antipode_of_comul_eq hg hx, mul_neg, sub_mul, sub_eq_add_neg,
    mul_assoc y x]

end SkewPrimitiveRing

section Comm

variable {R : Type*} {A : Type*} [CommSemiring R] [CommSemiring A] [HopfAlgebra R A]

/-- On a commutative Hopf algebra the adjoint action is trivial: `x ▷ y = ε x • y`. -/
theorem adjoint_of_commutative (x y : A) : adjoint R x y = Coalgebra.counit (R := R) x • y :=
  (adjoint_eq_counit_smul_iff_central y).2 (fun x => mul_comm x y) x

/-- On a commutative Hopf algebra every linear functional is ad-invariant. -/
theorem isAdInvariant_of_commutative (f : A →ₗ[R] R) : IsAdInvariant R f := fun x y => by
  rw [adjoint_of_commutative, map_smul, smul_eq_mul]

end Comm

section GroupAlgebra

variable {R G : Type*} [CommSemiring R] [Group G]

/-- In a group algebra a group element acts on a group element by conjugation. -/
theorem adjoint_of_of (g h : G) :
    adjoint R (MonoidAlgebra.of R G g) (MonoidAlgebra.of R G h) =
      MonoidAlgebra.of R G (g * h * g⁻¹) := by
  rw [adjoint_of_isGroupLikeElem (MonoidAlgebra.isGroupLikeElem_of g)]
  simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single]

/-- The ad-invariant functionals on a group algebra are the class functions: those taking the
same value on conjugate group elements. -/
theorem isAdInvariant_monoidAlgebra_iff (f : MonoidAlgebra R G →ₗ[R] R) :
    IsAdInvariant R f ↔
      ∀ g h : G, f (MonoidAlgebra.of R G (g * h * g⁻¹)) = f (MonoidAlgebra.of R G h) := by
  constructor
  · intro hf g h
    have := hf (MonoidAlgebra.of R G g) (MonoidAlgebra.of R G h)
    rwa [adjoint_of_of, (MonoidAlgebra.isGroupLikeElem_of g).counit_eq_one, one_mul] at this
  · intro H x y
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      induction y using MonoidAlgebra.induction_on with
      | of h =>
        rw [adjoint_of_of, H, (MonoidAlgebra.isGroupLikeElem_of g).counit_eq_one, one_mul]
      | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy', mul_add]
      | smul r y hy =>
        rw [map_smul, map_smul, map_smul, hy, smul_eq_mul, smul_eq_mul, mul_left_comm]
    | add x x' hx hx' =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, hx, hx', add_mul]
    | smul r x hx =>
      rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, hx, smul_eq_mul, smul_eq_mul,
        mul_assoc]

end GroupAlgebra

end Hopf
