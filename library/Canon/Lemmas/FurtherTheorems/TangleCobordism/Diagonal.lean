import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The diagonal of a matrix factorization with internal variables

Let `M` be a free module over the polynomials `R = S[y₁, …, yₖ]` with an odd endomorphism `d` whose
square is an element of `S`, such that a power of every `yᵢ` is null-homotopic.  Over `S` the module
has infinite rank, and its endomorphisms over `S` are not the maps from `M` to `M` over `R`.  They
are, up to homotopy, the maps over `R` from `M` to `R ⊗ M`, where `M` is seen over `S` in the second
factor: the identity corresponds to a diagonal, the iterated divided difference of `d`.

## Main definitions

* `FurtherTheorems.TangleCobordism.dividedDifference`: the divided difference of a linear map.
* `FurtherTheorems.TangleCobordism.IsNull`: null-homotopic maps.
* `FurtherTheorems.TangleCobordism.IsDiagonal`: the diagonals.

## Main results

* `FurtherTheorems.TangleCobordism.exists_isDiagonal`: there is a diagonal.
* `FurtherTheorems.TangleCobordism.IsDiagonal.exists_isNull_sub`: a map of complexes of factorizations
  whose composite with the diagonal is null-homotopic is null-homotopic.
-/

open TensorProduct

namespace FurtherTheorems.TangleCobordism

noncomputable section

variable {S R : Type} [CommRing S] [CommRing R] [Algebra S R]

/-- The quotient of a polynomial in `y` by the power `y ^ n`, without remainder. -/
def powerQuotient (y : R) (β : Module.Basis ℕ S R) (n : ℕ) : R →ₗ[S] R :=
  β.constr S fun j => if n ≤ j then y ^ (j - n) else 0

section quotient

variable {y : R} {β : Module.Basis ℕ S R} (hβ : ∀ k, β k = y ^ k)

include hβ

theorem powerQuotient_pow (n j : ℕ) :
    powerQuotient y β n (y ^ j) = if n ≤ j then y ^ (j - n) else 0 := by
  rw [← hβ, powerQuotient, Module.Basis.constr_basis]

theorem powerQuotient_pow_mul (n : ℕ) (r : R) : powerQuotient y β n (y ^ n * r) = r := by
  have : powerQuotient y β n ∘ₗ LinearMap.mulLeft S (y ^ n) = LinearMap.id := by
    refine β.ext fun j => ?_
    rw [hβ, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, powerQuotient_pow hβ,
      if_pos (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
    rfl
  exact LinearMap.congr_fun this r

theorem powerQuotient_succ_mul (n : ℕ) (r : R) :
    powerQuotient y β (n + 1) (y * r) =
      algebraMap S R (β.repr r n) + y * powerQuotient y β (n + 1) r := by
  have : powerQuotient y β (n + 1) ∘ₗ LinearMap.mulLeft S y =
      Algebra.linearMap S R ∘ₗ β.coord n + LinearMap.mulLeft S y ∘ₗ powerQuotient y β (n + 1) := by
    refine β.ext fun j => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
      Module.Basis.coord_apply, Algebra.linearMap_apply, Module.Basis.repr_self]
    rw [hβ, ← pow_succ', powerQuotient_pow hβ, powerQuotient_pow hβ, Finsupp.single_apply]
    rcases lt_trichotomy j n with h | h | h
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    · subst h
      simp
    · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), map_zero, zero_add, ← pow_succ']
      congr 1
      omega
  exact LinearMap.congr_fun this r

end quotient

section Module

variable {M M' M'' : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
  [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower S R M']
  [AddCommGroup M''] [Module R M''] [Module S M''] [IsScalarTower S R M'']

variable (S) in
/-- A linear map over `R` on the coefficients of `R ⊗ M`, where `M` is seen over `S`. -/
abbrev inner (g : M →ₗ[R] M') : R ⊗[S] M →ₗ[R] R ⊗[S] M' :=
  (g.restrictScalars S).baseChange R

variable (S M) in
/-- The product `r ⊗ m ↦ r m`. -/
def evaluate : R ⊗[S] M →ₗ[S] M :=
  TensorProduct.lift (Algebra.lsmul S S M).toLinearMap

@[simp]
theorem evaluate_tmul (r : R) (m : M) : evaluate S M (r ⊗ₜ m) = r • m := rfl

variable (M) in
/-- The product with the quotient by `y ^ n`: `r ⊗ m ↦ (r / y ^ n) m`. -/
def evaluateQuotient (y : R) (β : Module.Basis ℕ S R) (n : ℕ) : R ⊗[S] M →ₗ[S] M :=
  TensorProduct.lift ((Algebra.lsmul S S M).toLinearMap ∘ₗ powerQuotient y β n)

@[simp]
theorem evaluateQuotient_tmul (y : R) (β : Module.Basis ℕ S R) (n : ℕ) (r : R) (m : M) :
    evaluateQuotient M y β n (r ⊗ₜ m) = powerQuotient y β n r • m := rfl

variable (M) in
/-- The difference of the two actions of `y` on `R ⊗ M`. -/
def difference (y : R) : R ⊗[S] M →ₗ[R] R ⊗[S] M :=
  LinearMap.lsmul R _ y - inner S (LinearMap.lsmul R M y)

@[simp]
theorem difference_tmul (y r : R) (m : M) :
    difference (S := S) M y (r ⊗ₜ m) = (y * r) ⊗ₜ m - r ⊗ₜ (y • m) := by
  simp [difference, TensorProduct.smul_tmul']

theorem difference_inner (y : R) (g : M →ₗ[R] M') (z : R ⊗[S] M) :
    difference (S := S) M' y (inner S g z) = inner S g (difference (S := S) M y z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

end Module

section Quotients

variable {M M' M'' : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
  [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower S R M']
  [AddCommGroup M''] [Module R M''] [Module S M''] [IsScalarTower S R M'']

variable (M) in
/-- The quotient by the difference of the two actions of `y`, up to a constant: the element
`y ^ k ⊗ m` goes to the sum of the `y ^ i ⊗ y ^ j m` with `i + j = k - 1`. -/
def divide (y : R) (β : Module.Basis ℕ S R) : R ⊗[S] M →ₗ[S] R ⊗[S] M :=
  TensorProduct.lift (β.constr S fun k => ∑ i ∈ Finset.range k,
    TensorProduct.mk S R M (y ^ i) ∘ₗ Algebra.lsmul S S M (y ^ (k - 1 - i)))

variable {y : R} {β : Module.Basis ℕ S R}

theorem divide_tmul (hβ : ∀ k, β k = y ^ k) (k : ℕ) (m : M) :
    divide M y β ((y ^ k) ⊗ₜ[S] m) =
      ∑ i ∈ Finset.range k, (y ^ i) ⊗ₜ[S] (y ^ (k - 1 - i) • m) := by
  rw [← hβ, divide, TensorProduct.lift.tmul, Module.Basis.constr_basis, LinearMap.sum_apply]
  rfl

theorem difference_divide (hβ : ∀ k, β k = y ^ k) (z : R ⊗[S] M) :
    difference (S := S) M y (divide M y β z) = z - (1 : R) ⊗ₜ[S] evaluate S M z := by
  have : (difference (S := S) M y).restrictScalars S ∘ₗ divide M y β =
      LinearMap.id - TensorProduct.mk S R M 1 ∘ₗ evaluate S M := by
    refine TensorProduct.ext (β.ext fun k => LinearMap.ext fun m => ?_)
    show difference (S := S) M y (divide M y β (β k ⊗ₜ[S] m)) =
      β k ⊗ₜ[S] m - (1 : R) ⊗ₜ[S] evaluate S M (β k ⊗ₜ[S] m)
    have h : ∀ i ∈ Finset.range k, difference (S := S) M y
        ((y ^ i) ⊗ₜ[S] (y ^ (k - 1 - i) • m)) =
        (y ^ (i + 1)) ⊗ₜ[S] (y ^ (k - (i + 1)) • m) - (y ^ i) ⊗ₜ[S] (y ^ (k - i) • m) := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [difference_tmul, ← pow_succ', smul_smul, ← pow_succ',
        show k - 1 - i = k - (i + 1) by omega, show k - (i + 1) + 1 = k - i by omega]
    rw [hβ, divide_tmul hβ, map_sum, Finset.sum_congr rfl h,
      Finset.sum_range_sub fun i => (y ^ i) ⊗ₜ[S] (y ^ (k - i) • m)]
    simp
  exact LinearMap.congr_fun this z

theorem evaluateQuotient_difference (hβ : ∀ k, β k = y ^ k) (n : ℕ) (z : R ⊗[S] M) :
    evaluateQuotient M y β (n + 1) (difference (S := S) M y z) =
      TensorProduct.lid S M ((β.coord n).rTensor M z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r m =>
    rw [difference_tmul, map_sub, evaluateQuotient_tmul, evaluateQuotient_tmul,
      powerQuotient_succ_mul hβ, add_smul, smul_smul, mul_comm y, add_sub_cancel_right]
    simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem difference_injective (hβ : ∀ k, β k = y ^ k) :
    Function.Injective (difference (S := S) M y) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  refine (TensorProduct.equivFinsuppOfBasisLeft β).injective (Finsupp.ext fun n => ?_)
  have h := evaluateQuotient_difference (M := M) hβ n z
  rw [hz, map_zero] at h
  rw [map_zero, Finsupp.zero_apply]
  refine Eq.trans ?_ h.symm
  clear h hz
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]

variable {G G' G'' : Type} (b : Module.Basis G R M) (b' : Module.Basis G' R M')
  (b'' : Module.Basis G'' R M'')

variable (S) in
/-- The embedding of a free module `M` into `R ⊗ M` that takes a basis element `b` to `1 ⊗ b`,
linear for the action of `R` on the first factor. -/
def embed : M →ₗ[R] R ⊗[S] M :=
  b.constr ℤ fun i => 1 ⊗ₜ b i

omit [IsScalarTower S R M] in
@[simp]
theorem embed_basis (i : G) : embed S b (b i) = 1 ⊗ₜ b i := b.constr_basis _ _ _

theorem evaluate_smul (r : R) (z : R ⊗[S] M) : evaluate S M (r • z) = r • evaluate S M z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul s m => simp [TensorProduct.smul_tmul', mul_smul]
  | add a b ha hb => rw [smul_add, map_add, map_add, ha, hb, smul_add]

@[simp]
theorem evaluate_embed (m : M) : evaluate S M (embed S b m) = m := by
  let e : M →ₗ[R] M :=
    { toFun := fun m => evaluate S M (embed S b m)
      map_add' := fun _ _ => by rw [map_add, map_add]
      map_smul' := fun r m => by rw [map_smul, evaluate_smul]; rfl }
  have : e = LinearMap.id := b.ext fun i => by
    show evaluate S M (embed S b (b i)) = b i
    rw [embed_basis, evaluate_tmul, one_smul]
  exact LinearMap.congr_fun this m

/-- The divided difference of a linear map between free modules over the polynomials in `y`: the
difference of its matrices at the outer and at the inner variable, divided by the difference of
these variables. -/
def dividedDifference (y : R) (β : Module.Basis ℕ S R) (g : M →ₗ[R] M') : M →ₗ[R] R ⊗[S] M' :=
  b.constr ℤ fun i => divide M' y β (embed S b' (g (b i)))

theorem difference_dividedDifference (hβ : ∀ k, β k = y ^ k) (g : M →ₗ[R] M') (m : M) :
    difference (S := S) M' y (dividedDifference b b' y β g m) =
      embed S b' (g m) - inner S g (embed S b m) := by
  have : difference (S := S) M' y ∘ₗ dividedDifference b b' y β g =
      embed S b' ∘ₗ g - inner S g ∘ₗ embed S b := b.ext fun i => by
    simp only [LinearMap.comp_apply, dividedDifference, Module.Basis.constr_basis,
      LinearMap.sub_apply, embed_basis, LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars]
    rw [difference_divide hβ, evaluate_embed]
  exact LinearMap.congr_fun this m

theorem dividedDifference_comp (hβ : ∀ k, β k = y ^ k) (g : M →ₗ[R] M') (h : M' →ₗ[R] M'') :
    dividedDifference b b'' y β (h ∘ₗ g) =
      dividedDifference b' b'' y β h ∘ₗ g + inner S h ∘ₗ dividedDifference b b' y β g := by
  refine LinearMap.ext fun m => difference_injective hβ ?_
  rw [LinearMap.add_apply, map_add, LinearMap.comp_apply, LinearMap.comp_apply,
    difference_dividedDifference _ _ hβ, difference_dividedDifference _ _ hβ, difference_inner,
    difference_dividedDifference _ _ hβ, map_sub, LinearMap.comp_apply]
  have : inner S (h ∘ₗ g) (embed S b m) = inner S h (inner S g (embed S b m)) := by
    show ((h ∘ₗ g).restrictScalars S).baseChange R _ = _
    rw [show (h ∘ₗ g).restrictScalars S = h.restrictScalars S ∘ₗ g.restrictScalars S from rfl,
      LinearMap.baseChange_comp]
    rfl
  rw [this]
  abel

theorem dividedDifference_smul_id (hβ : ∀ k, β k = y ^ k) (w : S) :
    dividedDifference b b y β (w • LinearMap.id) = 0 := by
  refine LinearMap.ext fun m => difference_injective hβ ?_
  rw [difference_dividedDifference _ _ hβ, LinearMap.zero_apply, map_zero, sub_eq_zero]
  have : inner S (w • LinearMap.id : M →ₗ[R] M) (embed S b m) = w • embed S b m := by
    generalize embed S b m = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul s m => simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add a b ha hb => rw [map_add, ha, hb, smul_add]
  rw [this, LinearMap.smul_apply, LinearMap.id_apply, ← algebraMap_smul R w m, map_smul,
    algebraMap_smul]

omit [Module S M] [IsScalarTower S R M] in
theorem dividedDifference_zsmul (y : R) (β : Module.Basis ℕ S R) (g : M →ₗ[R] M') (t : ℤ) :
    dividedDifference b b' y β (t • g) = t • dividedDifference b b' y β g :=
  b.ext fun i => by
    rw [dividedDifference, dividedDifference, Module.Basis.constr_basis, LinearMap.smul_apply,
      LinearMap.smul_apply, Module.Basis.constr_basis, map_zsmul, map_zsmul]

/-- An operator that is diagonal with integral entries passes the divided difference as it passes
the map itself. -/
theorem inner_dividedDifference (hβ : ∀ k, β k = y ^ k) {g θ : M →ₗ[R] M} {t : ℤ}
    (hθ : ∀ i, ∃ c : ℤ, θ (b i) = c • b i) (h : ∀ m, θ (g m) = t • g (θ m)) (m : M) :
    inner S θ (dividedDifference b b y β g m) = t • dividedDifference b b y β g (θ m) := by
  have h₀ : dividedDifference b b y β θ = 0 := by
    refine LinearMap.ext fun m => difference_injective hβ ?_
    rw [difference_dividedDifference _ _ hβ, LinearMap.zero_apply, map_zero, sub_eq_zero]
    suffices e : embed S b ∘ₗ θ = inner S θ ∘ₗ embed S b from LinearMap.congr_fun e m
    refine b.ext fun i => ?_
    obtain ⟨c, hc⟩ := hθ i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hc, map_zsmul, embed_basis,
      LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars, hc]
    exact (map_zsmul (TensorProduct.mk S R M 1) c _).symm
  have e₁ := dividedDifference_comp b b b hβ g θ
  have e₂ := dividedDifference_comp b b b hβ θ g
  rw [h₀, LinearMap.zero_comp, zero_add] at e₁
  rw [h₀, LinearMap.comp_zero, add_zero] at e₂
  have e₃ : θ ∘ₗ g = t • g ∘ₗ θ := LinearMap.ext h
  rw [e₃, dividedDifference_zsmul, e₂] at e₁
  exact (LinearMap.congr_fun e₁ m).symm

end Quotients

section Step

variable {M N : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
  [AddCommGroup N] [Module S N]

variable (N) in
/-- The coefficient of `y ^ n` of an element of `R ⊗ N`. -/
def coefficient (β : Module.Basis ℕ S R) (n : ℕ) : R ⊗[S] N →ₗ[S] N :=
  TensorProduct.lid S N ∘ₗ (β.coord n).rTensor N

@[simp]
theorem coefficient_tmul (β : Module.Basis ℕ S R) (n : ℕ) (r : R) (x : N) :
    coefficient N β n (r ⊗ₜ x) = β.repr r n • x := by
  simp [coefficient]

theorem coefficient_baseChange {N' : Type} [AddCommGroup N'] [Module S N']
    (β : Module.Basis ℕ S R) (n : ℕ) (f : N →ₗ[S] N') (z : R ⊗[S] N) :
    coefficient N' β n (f.baseChange R z) = f (coefficient N β n z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp
  | add a b ha hb => simp only [map_add, ha, hb]

variable {y : R} {β : Module.Basis ℕ S R}

theorem repr_pow_mul (hβ : ∀ k, β k = y ^ k) (n : ℕ) (r : R) :
    β.repr (y ^ (n + 1) * r) n = 0 := by
  have : β.coord n ∘ₗ LinearMap.mulLeft S (y ^ (n + 1)) = 0 := β.ext fun j => by
    rw [LinearMap.comp_apply, hβ, LinearMap.mulLeft_apply, ← pow_add, ← hβ,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, if_neg (by omega)]
    rfl
  exact LinearMap.congr_fun this r

theorem coefficient_pow_smul (hβ : ∀ k, β k = y ^ k) (n : ℕ) (z : R ⊗[S] N) :
    coefficient N β n (y ^ (n + 1) • z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => rw [TensorProduct.smul_tmul', coefficient_tmul, smul_eq_mul, repr_pow_mul hβ,
      zero_smul]
  | add a b ha hb => rw [smul_add, map_add, ha, hb, add_zero]

theorem evaluateQuotient_inner {M' : Type} [AddCommGroup M'] [Module R M'] [Module S M']
    [IsScalarTower S R M'] (n : ℕ) (g : M →ₗ[R] M') (z : R ⊗[S] M) :
    evaluateQuotient M' y β n (inner S g z) = g (evaluateQuotient M y β n z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem evaluateQuotient_pow_smul (hβ : ∀ k, β k = y ^ k) (n : ℕ) (z : R ⊗[S] M) :
    evaluateQuotient M y β n (y ^ n • z) = evaluate S M z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r m => rw [TensorProduct.smul_tmul', evaluateQuotient_tmul, smul_eq_mul,
      powerQuotient_pow_mul hβ, evaluate_tmul]
  | add a b ha hb => rw [smul_add, map_add, ha, hb, map_add]

variable {G : Type} (b : Module.Basis G R M) {d H : M →ₗ[R] M} {n : ℕ}

/-- **The residue formula.**  When `y ^ (n + 1)` is null-homotopic on `M` by `H`, the coefficient
of `y ^ n` of the divided difference of `d` after `H` is the identity up to homotopy. -/
theorem coefficient_dividedDifference (hβ : ∀ k, β k = y ^ k)
    (hH : ∀ m, d (H m) + H (d m) = y ^ (n + 1) • m) (m : M) :
    coefficient M β n (dividedDifference b b y β d (H m)) =
      m - evaluateQuotient M y β (n + 1) (embed S b (H (d m))) -
        d (evaluateQuotient M y β (n + 1) (embed S b (H m))) := by
  have h := evaluateQuotient_difference (M := M) hβ n (dividedDifference b b y β d (H m))
  rw [difference_dividedDifference _ _ hβ, map_sub, evaluateQuotient_inner,
    eq_sub_of_add_eq (hH m), map_sub, map_smul, map_sub, evaluateQuotient_pow_smul hβ,
    evaluate_embed] at h
  exact h.symm

end Step

theorem sign_smul_smul {A : Type} [AddCommGroup A] {σ : ℤ} (hσ : σ * σ = 1) (x : A) :
    σ • σ • x = x := by
  rw [smul_smul, hσ, one_smul]

/-- The map `f` between modules with the endomorphisms `d` and `e` is null-homotopic, `σ` being
the sign with which it passes `d`. -/
def IsNull {T A B : Type} [CommRing T] [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
    (σ : ℤ) (d : A →ₗ[T] A) (e : B →ₗ[T] B) (f : A →ₗ[T] B) : Prop :=
  ∃ k : A →ₗ[T] B, ∀ a, f a = e (k a) + σ • k (d a)

section Transfer

variable {M N : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
  [AddCommGroup N] [Module S N] {y : R} {β : Module.Basis ℕ S R} {G : Type}
  (b : Module.Basis G R M) {d H : M →ₗ[R] M} {n : ℕ} {e : N →ₗ[S] N} {τ : ℤ}

/-- A map is null-homotopic over `S` when its composite with the divided difference is so over
the polynomials in `y`. -/
theorem IsNull.of_dividedDifference (hβ : ∀ k, β k = y ^ k) (hτ : τ * τ = 1)
    (hH : ∀ m, d (H m) + H (d m) = y ^ (n + 1) • m) {f : M →ₗ[S] N}
    (hf : ∀ m, f (d m) = τ • e (f m))
    (h : IsNull (-τ) d (e.baseChange R) (f.baseChange R ∘ₗ dividedDifference b b y β d)) :
    IsNull τ (d.restrictScalars S) e f := by
  obtain ⟨k, hk⟩ := h
  let s : M →ₗ[S] M := evaluateQuotient M y β (n + 1) ∘ₗ
    (embed S b ∘ₗ H).restrictScalars S
  let t : M →ₗ[S] N := coefficient N β n ∘ₗ (k ∘ₗ H).restrictScalars S
  have hs : ∀ m, s m = evaluateQuotient M y β (n + 1) (embed S b (H m)) := fun _ => rfl
  have ht : ∀ m, t m = coefficient N β n (k (H m)) := fun _ => rfl
  refine ⟨t + τ • f ∘ₗ s, fun m => ?_⟩
  have h₁ := congrArg f (coefficient_dividedDifference b hβ hH m)
  rw [← hs, ← hs, map_sub, map_sub, hf, ← coefficient_baseChange] at h₁
  have h₂ := congrArg (coefficient N β n) (hk (H m))
  rw [LinearMap.comp_apply, h₁, map_add, coefficient_baseChange, ← ht, map_zsmul,
    eq_sub_of_add_eq (hH m), map_sub, map_smul, map_sub,
    coefficient_pow_smul hβ, ← ht, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at h₂
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add,
    LinearMap.coe_restrictScalars, smul_add, sign_smul_smul hτ, map_zsmul]
  rw [h₂, zero_sub, neg_smul, smul_neg, neg_neg]
  abel

variable (N) in
/-- The product with the quotient by `y ^ n` in a second factor: `p ⊗ (r ⊗ x)` goes to
`p (r / y ^ n) ⊗ x`. -/
def mergeQuotient (y : R) (β : Module.Basis ℕ S R) (n : ℕ) :
    R ⊗[S] (R ⊗[S] N) →ₗ[R] R ⊗[S] N :=
  ((powerQuotient y β n).rTensor N).liftBaseChange R

@[simp]
theorem mergeQuotient_tmul (y : R) (β : Module.Basis ℕ S R) (n : ℕ) (p : R) (z : R ⊗[S] N) :
    mergeQuotient N y β n (p ⊗ₜ z) = p • (powerQuotient y β n).rTensor N z := by
  simp [mergeQuotient]

theorem mergeQuotient_difference (hβ : ∀ k, β k = y ^ k) (z : R ⊗[S] (R ⊗[S] N)) :
    mergeQuotient N y β (n + 1) (difference (S := S) (R ⊗[S] N) y z) =
      -(coefficient N β n).baseChange R z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r x =>
      have h : (algebraMap S R (β.repr r n)) ⊗ₜ[S] x = (1 : R) ⊗ₜ[S] (β.repr r n • x) := by
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
      rw [difference_tmul, map_sub, mergeQuotient_tmul, mergeQuotient_tmul,
        TensorProduct.smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, smul_eq_mul,
        powerQuotient_succ_mul hβ, LinearMap.baseChange_tmul, coefficient_tmul,
        TensorProduct.add_tmul, h, smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
        mul_comm y p, mul_assoc]
      abel
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb, neg_add]
  | add a b ha hb => simp only [map_add, ha, hb, neg_add]

theorem mergeQuotient_inner {N' : Type} [AddCommGroup N'] [Module S N'] (e : N →ₗ[S] N')
    (z : R ⊗[S] (R ⊗[S] N)) :
    mergeQuotient N' y β n (inner S (e.baseChange R) z) =
      e.baseChange R (mergeQuotient N y β n z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r x => simp [TensorProduct.smul_tmul']
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- Every map over the polynomials in `y` is, up to homotopy, the composite of a map over `S` with
the divided difference. -/
theorem exists_isNull_baseChange_sub (hβ : ∀ k, β k = y ^ k) (hτ : τ * τ = 1)
    (hH : ∀ m, d (H m) + H (d m) = y ^ (n + 1) • m) (a : M →ₗ[R] R ⊗[S] N)
    (ha : ∀ m, a (d m) = -τ • e.baseChange R (a m)) :
    ∃ f : M →ₗ[S] N, (∀ m, f (d m) = τ • e (f m)) ∧
      IsNull (-τ) d (e.baseChange R) (f.baseChange R ∘ₗ dividedDifference b b y β d - a) := by
  let c : M →ₗ[R] R ⊗[S] N := mergeQuotient N y β (n + 1) ∘ₗ inner S (a ∘ₗ H) ∘ₗ embed S b
  have hc : ∀ m, c m = mergeQuotient N y β (n + 1) (inner S (a ∘ₗ H) (embed S b m)) :=
    fun _ => rfl
  refine ⟨coefficient N β n ∘ₗ (a ∘ₗ H).restrictScalars S, fun m => ?_, τ • c, fun m => ?_⟩
  · show coefficient N β n (a (H (d m))) = τ • e (coefficient N β n (a (H m)))
    rw [← sub_eq_of_eq_add' (hH m).symm, map_sub, map_smul, map_sub, coefficient_pow_smul hβ, ha,
      map_zsmul, coefficient_baseChange, zero_sub, neg_smul, neg_neg]
  · have h₁ : (coefficient N β n ∘ₗ (a ∘ₗ H).restrictScalars S).baseChange R
        (dividedDifference b b y β d m) =
        (coefficient N β n).baseChange R (inner S (a ∘ₗ H) (dividedDifference b b y β d m)) := by
      rw [LinearMap.baseChange_comp]
      rfl
    have h₂ : ∀ m, mergeQuotient N y β (n + 1)
        (inner S (a ∘ₗ LinearMap.lsmul R M (y ^ (n + 1))) (embed S b m)) = a m := by
      have : mergeQuotient N y β (n + 1) ∘ₗ
          inner S (a ∘ₗ LinearMap.lsmul R M (y ^ (n + 1))) ∘ₗ embed S b = a := b.ext fun i => by
        have h₃ : ∀ z : R ⊗[S] N, (powerQuotient y β (n + 1)).rTensor N (y ^ (n + 1) • z) = z := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul r x => rw [TensorProduct.smul_tmul', LinearMap.rTensor_tmul, smul_eq_mul,
              powerQuotient_pow_mul hβ]
          | add a b ha hb => rw [smul_add, map_add, ha, hb]
        simp only [LinearMap.comp_apply, embed_basis, LinearMap.baseChange_tmul,
          LinearMap.coe_restrictScalars, LinearMap.lsmul_apply, map_smul, mergeQuotient_tmul,
          one_smul, h₃]
      exact fun m => LinearMap.congr_fun this m
    have h₄ : ∀ z, inner S (a ∘ₗ H) (inner S d z) =
        inner S (a ∘ₗ LinearMap.lsmul R M (y ^ (n + 1))) z +
          τ • inner S (e.baseChange R) (inner S (a ∘ₗ H) z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r m =>
        simp only [LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars, LinearMap.comp_apply,
          LinearMap.lsmul_apply]
        rw [← sub_eq_of_eq_add' (hH m).symm, map_sub, ha, neg_smul, sub_neg_eq_add,
          TensorProduct.tmul_add]
        congr 1
        exact map_zsmul (TensorProduct.mk S R (R ⊗[S] N) r) τ _
      | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add, map_add, smul_add]; abel
    have h₅ := mergeQuotient_difference (N := N) (n := n) hβ
      (inner S (a ∘ₗ H) (dividedDifference b b y β d m))
    rw [difference_inner, difference_dividedDifference _ _ hβ, map_sub, map_sub, ← hc, h₄, map_add,
      h₂, map_zsmul, mergeQuotient_inner, ← hc, eq_neg_iff_add_eq_zero, ← eq_neg_iff_add_eq_zero,
      ← neg_eq_iff_eq_neg] at h₅
    rw [LinearMap.sub_apply, LinearMap.comp_apply, h₁, ← h₅, LinearMap.smul_apply,
      LinearMap.smul_apply, map_zsmul, smul_smul, neg_mul, hτ, neg_smul, one_smul]
    abel

end Transfer

/-- The map `u` from `M` to `R ⊗ M`, where `M` is seen over `S` in the second factor, is a diagonal
of the module `M` with the endomorphism `d`: it passes `d` with the sign `σ`, up to homotopy it
passes the endomorphisms that commute with `d`, and composition with it identifies the homotopy
classes of maps over `S` from `M` to `N` with those of maps over `R` from `M` to `R ⊗ N`. -/
structure IsDiagonal {M : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
    (σ : ℤ) (d : M →ₗ[R] M) (u : M →ₗ[R] R ⊗[S] M) : Prop where
  sign : σ * σ = 1
  apply_d : ∀ m, u (d m) = σ • inner S d (u m)
  isNull_comm : ∀ δ : M →ₗ[R] M, (∀ m, δ (d m) = d (δ m)) →
    IsNull σ d (inner S d) (inner S δ ∘ₗ u - u ∘ₗ δ)
  isNull_of : ∀ {N : Type} [AddCommGroup N] [Module S N] (e : N →ₗ[S] N) (τ : ℤ), τ * τ = 1 →
    ∀ f : M →ₗ[S] N, (∀ m, f (d m) = τ • e (f m)) →
      IsNull (σ * τ) d (e.baseChange R) (f.baseChange R ∘ₗ u) → IsNull τ (d.restrictScalars S) e f
  exists_of : ∀ {N : Type} [AddCommGroup N] [Module S N] (e : N →ₗ[S] N) (τ : ℤ), τ * τ = 1 →
    ∀ a : M →ₗ[R] R ⊗[S] N, (∀ m, a (d m) = (σ * τ) • e.baseChange R (a m)) →
      ∃ f : M →ₗ[S] N, (∀ m, f (d m) = τ • e (f m)) ∧
        IsNull (σ * τ) d (e.baseChange R) (f.baseChange R ∘ₗ u - a)

/-- The divided difference of `d` is a diagonal. -/
theorem isDiagonal_dividedDifference {M : Type} [AddCommGroup M] [Module R M] [Module S M]
    [IsScalarTower S R M] {y : R} {β : Module.Basis ℕ S R} (hβ : ∀ k, β k = y ^ k) {G : Type}
    (b : Module.Basis G R M) {d H : M →ₗ[R] M} {n : ℕ} {w : S} (hw : ∀ m, d (d m) = w • m)
    (hH : ∀ m, d (H m) + H (d m) = y ^ (n + 1) • m) :
    IsDiagonal (-1) d (dividedDifference b b y β d) where
  sign := by norm_num
  apply_d m := by
    have h₁ : d ∘ₗ d = w • LinearMap.id := LinearMap.ext hw
    have h₂ := LinearMap.congr_fun (dividedDifference_comp b b b hβ d d) m
    rw [h₁, dividedDifference_smul_id b hβ] at h₂
    rw [neg_smul, one_smul]
    exact eq_neg_of_add_eq_zero_left h₂.symm
  isNull_comm δ hδ := by
    have h₁ : δ ∘ₗ d = d ∘ₗ δ := LinearMap.ext hδ
    have h₂ := dividedDifference_comp b b b hβ d δ
    rw [h₁, dividedDifference_comp b b b hβ δ d] at h₂
    refine ⟨dividedDifference b b y β δ, fun m => ?_⟩
    have h₃ := LinearMap.congr_fun h₂ m
    simp only [LinearMap.add_apply, LinearMap.comp_apply] at h₃
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, neg_smul, one_smul]
    rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add'.2 h₃]
    abel
  isNull_of e τ hτ f hf h := by
    rw [neg_one_mul] at h
    exact h.of_dividedDifference b hβ hτ hH hf
  exists_of e τ hτ a ha := by
    rw [neg_one_mul] at ha ⊢
    exact exists_isNull_baseChange_sub b hβ hτ hH a ha

section Null

variable {T A B C : Type} [CommRing T] [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
  [AddCommGroup C] [Module T C] {σ τ : ℤ} {d : A →ₗ[T] A} {e : B →ₗ[T] B} {c : C →ₗ[T] C}

theorem IsNull.add {f g : A →ₗ[T] B} (hf : IsNull σ d e f) (hg : IsNull σ d e g) :
    IsNull σ d e (f + g) := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨l, hl⟩ := hg
  refine ⟨k + l, fun a => ?_⟩
  rw [LinearMap.add_apply, hk, hl, LinearMap.add_apply, LinearMap.add_apply, map_add, smul_add]
  abel

theorem IsNull.zsmul {f : A →ₗ[T] B} (hf : IsNull σ d e f) (z : ℤ) : IsNull σ d e (z • f) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨z • k, fun a => ?_⟩
  rw [LinearMap.smul_apply, hk, LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, smul_add,
    smul_comm σ]

theorem IsNull.neg {f : A →ₗ[T] B} (hf : IsNull σ d e f) : IsNull σ d e (-f) := by
  have := hf.zsmul (-1)
  rwa [neg_smul, one_smul] at this

theorem IsNull.sub {f g : A →ₗ[T] B} (hf : IsNull σ d e f) (hg : IsNull σ d e g) :
    IsNull σ d e (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem IsNull.comp_left {f : A →ₗ[T] B} (hf : IsNull σ d e f) (hτ : τ * τ = 1) {h : B →ₗ[T] C}
    (hh : ∀ b, h (e b) = τ • c (h b)) : IsNull (τ * σ) d c (h ∘ₗ f) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨τ • h ∘ₗ k, fun a => ?_⟩
  rw [LinearMap.comp_apply, hk, map_add, hh, map_zsmul, LinearMap.smul_apply, LinearMap.smul_apply,
    map_zsmul, smul_smul, mul_right_comm, hτ, one_mul]
  rfl

theorem IsNull.comp_right {f : A →ₗ[T] B} (hf : IsNull σ d e f) (hτ : τ * τ = 1) {h : C →ₗ[T] A}
    (hh : ∀ b, h (c b) = τ • d (h b)) : IsNull (σ * τ) c e (f ∘ₗ h) := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k ∘ₗ h, fun a => ?_⟩
  rw [LinearMap.comp_apply, hk, LinearMap.comp_apply, LinearMap.comp_apply, hh, map_zsmul,
    smul_smul, mul_assoc, hτ, mul_one]

theorem IsNull.baseChange {f : A →ₗ[T] B} (hf : IsNull σ d e f) (T' : Type) [CommRing T']
    [Algebra T T'] : IsNull σ (d.baseChange T') (e.baseChange T') (f.baseChange T') := by
  obtain ⟨k, hk⟩ := hf
  refine ⟨k.baseChange T', fun a => ?_⟩
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    simp only [LinearMap.baseChange_tmul]
    rw [hk, TensorProduct.tmul_add]
    congr 1
    exact map_zsmul (TensorProduct.mk T T' B r) σ _
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]; abel

end Null

section Composite

variable {S' : Type} [CommRing S'] [Algebra S S'] [Algebra S' R] [IsScalarTower S S' R]

variable (S S' R) in
/-- The identification of `R ⊗ (S' ⊗ N)` with `R ⊗ N`. -/
abbrev cancel (N : Type) [AddCommGroup N] [Module S N] :
    R ⊗[S'] (S' ⊗[S] N) ≃ₗ[R] R ⊗[S] N :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange S S' R R N

theorem cancel_baseChange {N N' : Type} [AddCommGroup N] [Module S N] [AddCommGroup N']
    [Module S N'] (f : N →ₗ[S] N') (z : R ⊗[S'] (S' ⊗[S] N)) :
    cancel S R S' N' ((f.baseChange S').baseChange R z) = f.baseChange R (cancel S R S' N z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul p z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r x => simp
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | add a b ha hb => simp only [map_add, ha, hb]

variable {M : Type} [AddCommGroup M] [Module R M] [Module S' M] [Module S M] [IsScalarTower S R M]
  [IsScalarTower S S' M] [IsScalarTower S' R M] {σ₁ σ₂ : ℤ} {d : M →ₗ[R] M}
  {u₁ : M →ₗ[S'] S' ⊗[S] M} {u₂ : M →ₗ[R] R ⊗[S'] M}

omit [Algebra S R] [IsScalarTower S S' R] [IsScalarTower S R M] in
theorem IsDiagonal.baseChange_apply_d (h₁ : IsDiagonal σ₁ (d.restrictScalars S') u₁)
    (z : R ⊗[S'] M) : u₁.baseChange R (inner S' d z) =
      σ₁ • (inner S (d.restrictScalars S')).baseChange R (u₁.baseChange R z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r x =>
    simp only [LinearMap.baseChange_tmul]
    rw [h₁.apply_d]
    exact map_zsmul (TensorProduct.mk S' R (S' ⊗[S] M) r) σ₁ _
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]

/-- Diagonals compose along a tower of rings. -/
theorem IsDiagonal.comp (h₁ : IsDiagonal σ₁ (d.restrictScalars S') u₁) (h₂ : IsDiagonal σ₂ d u₂) :
    IsDiagonal (σ₁ * σ₂) d ((cancel S R S' M).toLinearMap ∘ₗ u₁.baseChange R ∘ₗ u₂) where
  sign := by rw [mul_mul_mul_comm, h₁.sign, h₂.sign, one_mul]
  apply_d m := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [h₂.apply_d, map_zsmul, map_zsmul, h₁.baseChange_apply_d, map_zsmul, cancel_baseChange,
      smul_smul, mul_comm]
    rfl
  isNull_comm δ hδ := by
    have hc : ∀ z, cancel S R S' M ((inner S (d.restrictScalars S')).baseChange R z) =
        (1 : ℤ) • inner S d (cancel S R S' M z) := fun z => by
      rw [one_smul]
      exact cancel_baseChange _ z
    have k₁ := (((h₁.isNull_comm (δ.restrictScalars S') hδ).baseChange R).comp_right h₂.sign
      h₂.apply_d).comp_left (h := (cancel S R S' M).toLinearMap) (one_mul 1) hc
    have k₂ := ((h₂.isNull_comm δ hδ).comp_left h₁.sign h₁.baseChange_apply_d).comp_left
      (h := (cancel S R S' M).toLinearMap) (one_mul 1) hc
    rw [one_mul] at k₁ k₂
    have k := k₁.add k₂
    refine (congrArg (IsNull (σ₁ * σ₂) d (inner S d)) (LinearMap.ext fun m => ?_)).mp k
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.baseChange_sub, LinearMap.baseChange_comp, map_sub]
    have : cancel S R S' M
        ((inner S (δ.restrictScalars S')).baseChange R (u₁.baseChange R (u₂ m))) =
          inner S δ (cancel S R S' M (u₁.baseChange R (u₂ m))) := cancel_baseChange _ _
    rw [this]
    abel
  isNull_of {N} _ _ e τ hτ f hf h := by
    have hf' : ∀ m, (f.baseChange S' ∘ₗ u₁) (d m) =
        (σ₁ * τ) • e.baseChange S' ((f.baseChange S' ∘ₗ u₁) m) := fun m => by
      have : ∀ z, f.baseChange S' (inner S (d.restrictScalars S') z) =
          τ • e.baseChange S' (f.baseChange S' z) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul r x =>
          simp only [LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars]
          rw [hf]
          exact map_zsmul (TensorProduct.mk S S' N r) τ _
        | add x y hx hy => simp only [map_add, hx, hy, smul_add]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, mul_smul, ← this, ← map_zsmul]
      exact congrArg _ (h₁.apply_d m)
    have hs : σ₁ * τ * (σ₁ * τ) = 1 := by rw [mul_mul_mul_comm, h₁.sign, hτ, one_mul]
    refine h₁.isNull_of e τ hτ f hf (h₂.isNull_of _ _ hs _ hf' ?_)
    have hc : ∀ z, (cancel S R S' N).symm (e.baseChange R z) =
        (1 : ℤ) • (e.baseChange S').baseChange R ((cancel S R S' N).symm z) := fun z => by
      rw [one_smul, LinearEquiv.symm_apply_eq, cancel_baseChange, LinearEquiv.apply_symm_apply]
    have k := h.comp_left (h := (cancel S R S' N).symm.toLinearMap) (one_mul 1) hc
    rw [one_mul, mul_comm σ₁, mul_assoc] at k
    refine (congrArg (IsNull (σ₂ * (σ₁ * τ)) d _) (LinearMap.ext fun m => ?_)).mp k
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_comp]
    rw [LinearEquiv.symm_apply_eq, cancel_baseChange]
  exists_of {N} _ _ e τ hτ a ha := by
    have hs : σ₁ * τ * (σ₁ * τ) = 1 := by rw [mul_mul_mul_comm, h₁.sign, hτ, one_mul]
    have hc : ∀ z, (cancel S R S' N).symm (e.baseChange R z) =
        (e.baseChange S').baseChange R ((cancel S R S' N).symm z) := fun z => by
      rw [LinearEquiv.symm_apply_eq, cancel_baseChange, LinearEquiv.apply_symm_apply]
    obtain ⟨g, hg, k₂⟩ := h₂.exists_of (e.baseChange S') (σ₁ * τ) hs
      ((cancel S R S' N).symm.toLinearMap ∘ₗ a) fun m => by
        rw [LinearMap.comp_apply, ha, map_zsmul, LinearMap.comp_apply, ← mul_assoc, mul_comm σ₂]
        exact congrArg _ (hc _)
    obtain ⟨f, hf, k₁⟩ := h₁.exists_of e τ hτ g hg
    have hc' : ∀ z, cancel S R S' N ((e.baseChange S').baseChange R z) =
        (1 : ℤ) • e.baseChange R (cancel S R S' N z) := fun z => by
      rw [one_smul, cancel_baseChange]
    have k₁' := (k₁.baseChange R).comp_right h₂.sign h₂.apply_d
    rw [mul_comm _ σ₂] at k₁'
    have k := (k₁'.add k₂).comp_left (h := (cancel S R S' N).toLinearMap) (one_mul 1) hc'
    rw [one_mul, ← mul_assoc, mul_comm σ₂] at k
    refine ⟨f, hf, (congrArg (IsNull (σ₁ * σ₂ * τ) d _) (LinearMap.ext fun m => ?_)).mp k⟩
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.baseChange_sub, LinearMap.baseChange_comp, map_sub, map_add, cancel_baseChange,
      LinearEquiv.apply_symm_apply]
    abel

end Composite

section Variables

open MvPolynomial

variable {ι : Type} (i₀ : ι)

/-- The polynomials in the variables `ι` as polynomials in `i₀` over the other variables. -/
def variableEquiv [DecidableEq ι] :
    MvPolynomial ι ℚ ≃ₐ[ℚ] Polynomial (MvPolynomial {i // i ≠ i₀} ℚ) :=
  (renameEquiv ℚ (Equiv.optionSubtypeNe i₀).symm).trans (optionEquivLeft ℚ _)

theorem variableEquiv_X [DecidableEq ι] : variableEquiv i₀ (X i₀) = Polynomial.X := by
  simp [variableEquiv]

theorem variableEquiv_rename [DecidableEq ι] (p : MvPolynomial {i // i ≠ i₀} ℚ) :
    variableEquiv i₀ (rename Subtype.val p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [variableEquiv]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, rename_X]
    congr 1
    have : (Equiv.optionSubtypeNe i₀).symm i.1 = some i := by
      rw [Equiv.symm_apply_eq]; simp
    simp [variableEquiv, this]

/-- The powers of one variable are a basis over the other variables. -/
theorem exists_basis_pow [Algebra (MvPolynomial {i // i ≠ i₀} ℚ) (MvPolynomial ι ℚ)]
    (h : ∀ p, algebraMap (MvPolynomial {i // i ≠ i₀} ℚ) (MvPolynomial ι ℚ) p =
      rename Subtype.val p) :
    ∃ β : Module.Basis ℕ (MvPolynomial {i // i ≠ i₀} ℚ) (MvPolynomial ι ℚ),
      ∀ k, β k = X i₀ ^ k := by
  classical
  let e : MvPolynomial ι ℚ ≃ₗ[MvPolynomial {i // i ≠ i₀} ℚ]
      Polynomial (MvPolynomial {i // i ≠ i₀} ℚ) :=
    { (variableEquiv i₀).toAddEquiv with
      map_smul' := fun p q => by
        show variableEquiv i₀ (p • q) = p • variableEquiv i₀ q
        rw [Algebra.smul_def, h, map_mul, variableEquiv_rename, Polynomial.smul_eq_C_mul] }
  refine ⟨(Polynomial.basisMonomials _).map e.symm, fun k => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.symm_apply_eq]
  show _ = variableEquiv i₀ (X i₀ ^ k)
  rw [map_pow, variableEquiv_X]
  simp [Polynomial.X_pow_eq_monomial]

end Variables

section Base

variable {M : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]

/-- When the two rings agree, the diagonal is the identity. -/
theorem exists_isDiagonal_of_bijective (h : Function.Bijective (algebraMap S R))
    (d : M →ₗ[R] M) : ∃ u : M →ₗ[R] R ⊗[S] M, IsDiagonal 1 d u ∧ ∀ m, u m = 1 ⊗ₜ m := by
  let ρ : R ≃ₗ[S] S := (LinearEquiv.ofBijective (Algebra.linearMap S R) h).symm
  have hρ : ∀ s, ρ (algebraMap S R s) = s := fun s =>
    (LinearEquiv.ofBijective (Algebra.linearMap S R) h).symm_apply_apply s
  have hρ' : ∀ r, algebraMap S R (ρ r) = r := fun r =>
    (LinearEquiv.ofBijective (Algebra.linearMap S R) h).apply_symm_apply r
  let u : M →ₗ[R] R ⊗[S] M :=
    { toFun := fun m => 1 ⊗ₜ m
      map_add' := fun _ _ => TensorProduct.tmul_add _ _ _
      map_smul' := fun r m => by
        obtain ⟨s, rfl⟩ := h.2 r
        rw [algebraMap_smul, TensorProduct.tmul_smul, RingHom.id_apply, algebraMap_smul] }
  have hu : ∀ m, u m = 1 ⊗ₜ m := fun _ => rfl
  refine ⟨u, ⟨one_mul 1, fun m => ?_, fun δ hδ => ⟨0, fun m => ?_⟩, ?_, ?_⟩, hu⟩
  · rw [one_smul, hu, hu, LinearMap.baseChange_tmul]
    rfl
  · simp [hu]
  · intro N _ _ e τ hτ f hf hn
    obtain ⟨k, hk⟩ := hn
    let v : R ⊗[S] N →ₗ[S] N := TensorProduct.lid S N ∘ₗ ρ.toLinearMap.rTensor N
    have hv : ∀ z, v (e.baseChange R z) = e (v z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r x => simp [v]
      | add a b ha hb => simp only [map_add, ha, hb]
    refine ⟨v ∘ₗ k.restrictScalars S, fun m => ?_⟩
    have h₁ := hk m
    rw [LinearMap.comp_apply, hu, LinearMap.baseChange_tmul, one_mul] at h₁
    have h₂ := congrArg v h₁
    rw [map_add, map_zsmul, hv] at h₂
    refine Eq.trans ?_ h₂
    show _ = ρ 1 • f m
    rw [← map_one (algebraMap S R), hρ, one_smul]
  · intro N _ _ e τ hτ a ha
    let v : R ⊗[S] N →ₗ[S] N := TensorProduct.lid S N ∘ₗ ρ.toLinearMap.rTensor N
    have hv : ∀ z, v (e.baseChange R z) = e (v z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r x => simp [v]
      | add a b ha hb => simp only [map_add, ha, hb]
    have hv' : ∀ z, (1 : R) ⊗ₜ[S] v z = z := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r x =>
        show (1 : R) ⊗ₜ[S] (ρ r • x) = _
        rw [← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, hρ']
      | add a b ha hb => rw [map_add, TensorProduct.tmul_add, ha, hb]
    refine ⟨v ∘ₗ a.restrictScalars S, fun m => ?_, 0, fun m => ?_⟩
    · show v (a (d m)) = τ • e (v (a m))
      rw [ha, one_mul, map_zsmul, hv]
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, hu, LinearMap.baseChange_tmul,
        LinearMap.coe_restrictScalars, hv', sub_self, LinearMap.zero_apply, map_zero, smul_zero,
        add_zero]

end Base

section Induction

open MvPolynomial

/-- A factorization over the polynomials in finitely many variables, on which a power of every
variable outside a subset is null-homotopic, has a diagonal over the polynomials in that subset. -/
theorem exists_isDiagonal {n : ℕ} (k : ℕ) : ∀ {κ ι : Type} [Finite ι] (f : κ → ι)
    (_ : Function.Injective f) (_ : Nat.card {i // i ∉ Set.range f} = k)
    [Algebra (MvPolynomial κ ℚ) (MvPolynomial ι ℚ)]
    (_ : ∀ p, algebraMap (MvPolynomial κ ℚ) (MvPolynomial ι ℚ) p = rename f p) {M G : Type}
    [AddCommGroup M] [Module (MvPolynomial ι ℚ) M] [Module (MvPolynomial κ ℚ) M]
    [IsScalarTower (MvPolynomial κ ℚ) (MvPolynomial ι ℚ) M]
    (b : Module.Basis G (MvPolynomial ι ℚ) M) (d : M →ₗ[MvPolynomial ι ℚ] M)
    (w : MvPolynomial κ ℚ) (_ : ∀ m, d (d m) = w • m)
    (_ : ∀ i ∉ Set.range f, ∃ H : M →ₗ[MvPolynomial ι ℚ] M,
      ∀ m, d (H m) + H (d m) = (X i : MvPolynomial ι ℚ) ^ (n + 1) • m),
    ∃ u : M →ₗ[MvPolynomial ι ℚ] MvPolynomial ι ℚ ⊗[MvPolynomial κ ℚ] M,
      IsDiagonal ((-1) ^ k) d u ∧ ∀ (θ : M →ₗ[MvPolynomial ι ℚ] M) (t : ℤ),
        (∀ i, ∃ c : ℤ, θ (b i) = c • b i) → (∀ m, θ (d m) = t • d (θ m)) →
          ∀ m, inner (MvPolynomial κ ℚ) θ (u m) = t ^ k • u (θ m) := by
  induction k with
  | zero =>
    intro κ ι _ f hf hk _ hfa M G _ _ _ _ b d w hw hH
    have hs : Function.Surjective f := by
      intro i
      by_contra hi
      have : Nonempty {i // i ∉ Set.range f} := ⟨⟨i, hi⟩⟩
      exact (Nat.card_pos (α := {i // i ∉ Set.range f})).ne' hk
    have ha : Function.Bijective (algebraMap (MvPolynomial κ ℚ) (MvPolynomial ι ℚ)) := by
      have : ⇑(algebraMap (MvPolynomial κ ℚ) (MvPolynomial ι ℚ)) = rename f := funext hfa
      rw [this]
      exact ⟨rename_injective f hf, rename_surjective f hs⟩
    obtain ⟨u, hu, hu'⟩ := exists_isDiagonal_of_bijective ha d
    refine ⟨u, hu, fun θ t _ _ m => ?_⟩
    rw [hu', hu', pow_zero, one_smul, LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars]
  | succ k ih =>
    intro κ ι _ f hf hk _ hfa M G _ _ _ _ b d w hw hH
    classical
    have hne : Nonempty {i // i ∉ Set.range f} :=
      (Nat.card_pos_iff.1 (hk ▸ Nat.succ_pos k)).1
    obtain ⟨i₀, hi₀⟩ := hne
    let κ' := {i // i ≠ i₀}
    let f' : κ → κ' := fun j => ⟨f j, fun h => hi₀ ⟨j, h⟩⟩
    let : Algebra (MvPolynomial κ' ℚ) (MvPolynomial ι ℚ) :=
      (rename Subtype.val : MvPolynomial κ' ℚ →ₐ[ℚ] MvPolynomial ι ℚ).toRingHom.toAlgebra
    let : Algebra (MvPolynomial κ ℚ) (MvPolynomial κ' ℚ) :=
      (rename f' : MvPolynomial κ ℚ →ₐ[ℚ] MvPolynomial κ' ℚ).toRingHom.toAlgebra
    let : Module (MvPolynomial κ' ℚ) M := Module.compHom M (algebraMap _ (MvPolynomial ι ℚ))
    have h₁ : ∀ p, algebraMap (MvPolynomial κ' ℚ) (MvPolynomial ι ℚ) p = rename Subtype.val p :=
      fun _ => rfl
    have h₂ : ∀ p, algebraMap (MvPolynomial κ ℚ) (MvPolynomial κ' ℚ) p = rename f' p :=
      fun _ => rfl
    have h₃ : ∀ p : MvPolynomial κ ℚ, rename Subtype.val (rename f' p) = rename f p := fun p =>
      rename_rename _ _ _
    have : IsScalarTower (MvPolynomial κ ℚ) (MvPolynomial κ' ℚ) (MvPolynomial ι ℚ) :=
      IsScalarTower.of_algebraMap_eq fun p => by rw [h₁, h₂, h₃, hfa]
    have : IsScalarTower (MvPolynomial κ' ℚ) (MvPolynomial ι ℚ) M :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower (MvPolynomial κ ℚ) (MvPolynomial κ' ℚ) M :=
      IsScalarTower.of_algebraMap_smul fun p m => by
        rw [← algebraMap_smul (MvPolynomial ι ℚ) (algebraMap _ (MvPolynomial κ' ℚ) p) m, h₁, h₂,
          h₃, ← hfa, algebraMap_smul]
    obtain ⟨β, hβ⟩ := exists_basis_pow i₀ h₁
    obtain ⟨H, hH₀⟩ := hH i₀ hi₀
    have D₂ := isDiagonal_dividedDifference (S := MvPolynomial κ' ℚ) hβ b
      (w := algebraMap (MvPolynomial κ ℚ) (MvPolynomial κ' ℚ) w) 
      (fun m => (hw m).trans (algebraMap_smul (MvPolynomial κ' ℚ) w m).symm) hH₀
    have hf' : Function.Injective f' := fun i j h => hf (congrArg Subtype.val h)
    have hk' : Nat.card {i // i ∉ Set.range f'} = k := by
      let e : Option {i // i ∉ Set.range f'} → {i // i ∉ Set.range f} := fun o =>
        o.elim ⟨i₀, hi₀⟩ fun i => ⟨i.1.1, fun ⟨j, hj⟩ => i.2 ⟨j, Subtype.ext hj⟩⟩
      have he : Function.Bijective e := by
        constructor
        · rintro (_ | i) (_ | j) h
          · rfl
          · exact absurd (congrArg Subtype.val h).symm j.1.2
          · exact absurd (congrArg Subtype.val h) i.1.2
          · have h' := congrArg (fun z : {i // i ∉ Set.range f} => (z : ι)) h
            exact congrArg some (Subtype.ext (Subtype.ext h'))
        · rintro ⟨i, hi⟩
          by_cases h : i = i₀
          · subst h
            exact ⟨none, rfl⟩
          · exact ⟨some ⟨⟨i, h⟩, fun ⟨j, hj⟩ => hi ⟨j, congrArg Subtype.val hj⟩⟩, rfl⟩
      have := Nat.card_congr (Equiv.ofBijective e he)
      rw [hk, Finite.card_option] at this
      omega
    obtain ⟨u, D₁, hu⟩ := ih f' hf' hk' h₂ (β.smulTower b) (d.restrictScalars _) w hw fun i hi => by
      obtain ⟨H, hH⟩ := hH i.1 fun ⟨j, hj⟩ => hi ⟨j, Subtype.ext hj⟩
      refine ⟨H.restrictScalars _, fun m => (hH m).trans ?_⟩
      rw [← algebraMap_smul (MvPolynomial ι ℚ) (X i ^ (n + 1) : MvPolynomial κ' ℚ) m, h₁, map_pow,
        rename_X]
    refine ⟨_, (pow_succ (-1 : ℤ) k) ▸ D₁.comp D₂, fun θ t hθ ht m => ?_⟩
    have e₂ := inner_dividedDifference b hβ hθ ht m
    have e₁ := hu (θ.restrictScalars _) t (fun i => by
      obtain ⟨c, hc⟩ := hθ i.2
      exact ⟨c, by rw [Module.Basis.smulTower_apply, LinearMap.coe_restrictScalars,
        LinearMap.map_smul_of_tower, hc, smul_comm]⟩) ht
    have e₃ : ∀ z, ((θ.restrictScalars (MvPolynomial κ ℚ)).baseChange
        (MvPolynomial κ' ℚ)).baseChange (MvPolynomial ι ℚ) (u.baseChange (MvPolynomial ι ℚ) z) =
          t ^ k • u.baseChange (MvPolynomial ι ℚ) (inner (MvPolynomial κ' ℚ) θ z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r x =>
        simp only [LinearMap.baseChange_tmul]
        refine (congrArg (fun y => r ⊗ₜ[MvPolynomial κ' ℚ] y) (e₁ x)).trans ?_
        exact map_zsmul (TensorProduct.mk (MvPolynomial κ' ℚ) (MvPolynomial ι ℚ) _ r) (t ^ k) _
      | add x y hx hy => simp only [map_add, hx, hy, smul_add]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← cancel_baseChange, e₃, e₂, map_zsmul, map_zsmul, map_zsmul, smul_smul, pow_succ]

end Induction

section Complexes

variable {M N : Type} [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower S R M]
  [AddCommGroup N] [Module S N] {σ τ ν : ℤ} {d δ : M →ₗ[R] M} {u : M →ₗ[R] R ⊗[S] M}
  {e ε : N →ₗ[S] N}

/-- Complexes of factorizations: a map over `S` whose composite with the diagonal is a boundary is
itself one.  Here `d` and `e` are the differentials of the factorizations, `δ` and `ε` those of
the complexes. -/
theorem IsDiagonal.exists_isNull_sub (hu : IsDiagonal σ d u) (hτ : τ * τ = 1)
    (hδ : ∀ m, δ (d m) = d (δ m)) (hε : ∀ x, ε (e x) = e (ε x)) {f : M →ₗ[S] N}
    (hf : ∀ m, f (d m) = τ • e (f m)) {a : M →ₗ[R] R ⊗[S] N}
    (ha : ∀ m, a (d m) = (σ * τ) • e.baseChange R (a m))
    (h : IsNull (σ * τ) d (e.baseChange R)
      (f.baseChange R ∘ₗ u - (ε.baseChange R ∘ₗ a + ν • a ∘ₗ δ))) :
    ∃ k : M →ₗ[S] N, (∀ m, k (d m) = τ • e (k m)) ∧
      IsNull τ (d.restrictScalars S) e (f - (ε ∘ₗ k + ν • k ∘ₗ δ.restrictScalars S)) := by
  obtain ⟨k, hk, hn⟩ := hu.exists_of e τ hτ a ha
  refine ⟨k, hk, hu.isNull_of e τ hτ _ (fun m => ?_) ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.coe_restrictScalars, map_sub, map_add, map_zsmul]
    rw [hf, hk, hδ, hk, map_zsmul, hε, smul_comm ν, smul_sub, smul_add]
  · have hεR : ∀ z, ε.baseChange R (e.baseChange R z) =
        (1 : ℤ) • e.baseChange R (ε.baseChange R z) := by
      intro z
      rw [one_smul]
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r x => simp only [LinearMap.baseChange_tmul, hε]
      | add a b ha hb => simp only [map_add, ha, hb]
    have hkR : ∀ z, k.baseChange R (inner S d z) = τ • e.baseChange R (k.baseChange R z) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r x =>
        simp only [LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars, hk]
        exact map_zsmul (TensorProduct.mk S R N r) τ _
      | add a b ha hb => simp only [map_add, ha, hb, smul_add]
    have n₁ := hn.comp_left (one_mul 1) hεR
    have n₂ := (hn.comp_right (h := δ) (one_mul 1) fun m => by rw [one_smul, hδ]).zsmul ν
    have n₃ := ((hu.isNull_comm δ hδ).comp_left hτ hkR).zsmul ν
    rw [one_mul] at n₁
    rw [mul_one] at n₂
    rw [mul_comm] at n₃
    refine (congrArg (IsNull (σ * τ) d _) (LinearMap.ext fun m => ?_)).mp
      (((h.sub n₁).sub n₂).sub n₃)
    have h₁ : ∀ z, (f - (ε ∘ₗ k + ν • k ∘ₗ δ.restrictScalars S)).baseChange R z =
        f.baseChange R z - (ε.baseChange R (k.baseChange R z) +
          ν • k.baseChange R (inner S δ z)) := by
      intro z
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul r x =>
        simp only [LinearMap.baseChange_tmul, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.coe_restrictScalars,
          TensorProduct.tmul_sub, TensorProduct.tmul_add]
        congr 2
        exact map_zsmul (TensorProduct.mk S R N r) ν _
      | add a b ha hb => simp only [map_add, ha, hb, smul_add]; abel
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      map_sub, smul_sub, h₁]
    abel

end Complexes

end

end FurtherTheorems.TangleCobordism
