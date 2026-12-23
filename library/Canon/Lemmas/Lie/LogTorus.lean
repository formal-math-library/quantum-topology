/-
The log-canonical torus with the scaling action of the multiplicative group, as a Hamiltonian
space.
-/
import Canon.Algebra.Lie.Bialgebra.Dressing
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# The log-canonical torus as a Hamiltonian space

The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]` acts on the log-canonical torus
`(𝔾_m², {x, y} = x y)` by scaling `x`, and the map `μ(x, y) = y` is equivariant.  This file builds
the example: the group `Gm` with its tangent vector `x = T d/dT`, which spans the Lie algebra, the
zero Poisson structure `zeroPoissonGm` on the group, the Poisson variety `logPoisson` and the
maps `momentGm`, `momentInv` and `momentX` from the torus to the group.

The Lie algebra of `𝔾_m` has rank one, so every element of `𝔤 ⊗ 𝔤` is a multiple `s • x ⊗ x`; the
nonzero ones are the nondegenerate invariant symmetric elements, each with the classical twist
`0` only (`isClassicalTwist_iff`).  The moment-map identity of
`HopfAlgebra.IsMomentMapOfTensor` for `r = s • x ⊗ x` and `μ = y` fixes the bracket of `y`
and `x` to be `2 s • x y`, for any bilinear bracket
(`bracket_single_of_isMomentMapOfTensor`); for the log-canonical bracket this singles out
`s = -1/2` (`isMomentMapOfTensor_smul_iff`), while `(x, y) ↦ y⁻¹` satisfies the identity
for `s = 1/2` (`isMomentMapOfTensor_momentInv`).

The same objects, with the same names, are built in the test file of
`Canon.Algebra.Lie.Bialgebra.QuasiPoisson`, which other files cannot import; they are repeated
here for the tests and counter-proofs of `Canon.Algebra.Lie.Bialgebra.MomentMap`.
-/

noncomputable section

open TensorProduct HopfAlgebra LaurentPolynomial

namespace HopfAlgebra.LogTorus

section General

variable {R : Type*} [CommRing R]

/-- Conjugation on the abelian `𝔾_m` is trivial: `conj (T n) = 1 ⊗ T n`. -/
theorem conjCoaction_T (n : ℤ) : conjCoaction (R := R) (H := R[T;T⁻¹]) (T n) = 1 ⊗ₜ T n := by
  have h : (T n * T (-n) : R[T;T⁻¹]) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
  simp [conjCoaction, comul_T, h]

/-- Instance: if `O(G)` is cocommutative (`G` abelian) then `∂ = ∂'`, so every `c` is
`Ad(G)`-invariant. -/
theorem isAdInvariant_of_comm_comul (G : CategoryTheory.Grp (CommAlgCat R)ᵒᵖ)
    (hG : (TensorProduct.comm R _ _).toLinearMap ∘ₗ Coalgebra.comul =
      (Coalgebra.comul : FunctionAlgebra R G →ₗ[R] FunctionAlgebra R G ⊗[R] FunctionAlgebra R G))
    (c : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G) : IsAdInvariant G c := by
  have h : leftInvariantField G = rightInvariantField G := by
    unfold leftInvariantField rightInvariantField
    rw [hG]
  intro f g
  rw [h]

end General

open CategoryTheory Opposite

/-- The multiplicative group `𝔾_m = Spec ℚ[T, T⁻¹]`. -/
abbrev Gm : Grp (CommAlgCat.{0} ℚ)ᵒᵖ := Grp.mk (op (CommAlgCat.of ℚ ℚ[T;T⁻¹]))

/-- `O(𝔾_m) = ℚ[T, T⁻¹]`. -/
abbrev O : Type := FunctionAlgebra ℚ Gm

/-- `Δ T^n = T^n ⊗ T^n` in `O(𝔾_m)`. -/
theorem comul_T' (n : ℤ) : Coalgebra.comul (R := ℚ) (A := O) (T n) = T n ⊗ₜ T n :=
  comul_T n

/-- `ε T^n = 1` in `O(𝔾_m)`. -/
theorem counit_T' (n : ℤ) : Coalgebra.counit (R := ℚ) (A := O) (T n) = 1 :=
  counit_T n

/-- `S T^n = T^(-n)` in `O(𝔾_m)`. -/
theorem antipode_T' (n : ℤ) : antipode ℚ (A := O) (T n) = T (-n) :=
  antipode_T n

/-- Induction on `O(𝔾_m)` over sums of monomials `c T^n`. -/
theorem O_induction {motive : O → Prop} (f : O)
    (add : ∀ p q, motive p → motive q → motive (p + q))
    (smul : ∀ (c : ℚ) (n : ℤ), motive (c • T n)) : motive f := by
  refine LaurentPolynomial.induction_on' (R := ℚ) f add fun n c => ?_
  have : (LaurentPolynomial.C c * T n : ℚ[T;T⁻¹]) = c • T n := by
    rw [← LaurentPolynomial.smul_eq_C_mul]
  rw [this]; exact smul c n

/-- Linear maps out of `O(𝔾_m)` agree if they agree on the monomials. -/
theorem O_lhom_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {φ ψ : O →ₗ[ℚ] M}
    (h : ∀ n : ℤ, φ (T n) = ψ (T n)) : φ = ψ := by
  refine LinearMap.ext fun f => ?_
  induction f using O_induction with
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | smul c n => rw [map_smul, map_smul, h]

/-- Instance: every `c ∈ Lie 𝔾_m ⊗ Lie 𝔾_m` is `Ad(𝔾_m)`-invariant (`O(𝔾_m)` is cocommutative). -/
theorem isAdInvariant_Gm (c : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) :
    IsAdInvariant Gm c :=
  isAdInvariant_of_comm_comul Gm (O_lhom_ext fun n => by
    show TensorProduct.comm ℚ O O (Coalgebra.comul (T n)) = Coalgebra.comul (T n)
    erw [comul_T', TensorProduct.comm_tmul]) c

/-- `f ↦ f'(1)`: `T n ↦ n`. -/
def derivOne : O →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- `(T^n)'(1) = n`. -/
@[simp] theorem derivOne_T (n : ℤ) : derivOne (T n) = n := by
  show Finsupp.linearCombination ℚ (fun n : ℤ => (n : ℚ)) (Finsupp.single n 1) = n
  simp

/-- `f ↦ f'(1)` is an `ε`-derivation. -/
theorem derivOne_mul (a b : O) : derivOne (a * b) =
    Coalgebra.counit (R := ℚ) a * derivOne b + derivOne a * Coalgebra.counit (R := ℚ) b := by
  induction a using O_induction with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]; ring
  | smul c m =>
    induction b using O_induction with
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]; ring
    | smul d n =>
      rw [smul_mul_smul_comm, ← T_add (R := ℚ)]
      simp only [map_smul, derivOne_T, counit_T', smul_eq_mul]
      push_cast; ring

/-- The tangent vector `x = T d/dT` at `1 ∈ 𝔾_m`, spanning `Lie 𝔾_m`. -/
def x : TangentLieAlgebra ℚ Gm := ⟨WithConv.toConv derivOne, derivOne_mul⟩

/-- `x` as a functional is `f ↦ f'(1)`. -/
@[simp] theorem toDual_x (f : O) : TangentLieAlgebra.toDual ℚ Gm x f = derivOne f := rfl

/-- A tangent vector at `1 ∈ 𝔾_m` is determined by its value on `T`. -/
theorem tangent_T (X : TangentLieAlgebra ℚ Gm) (n : ℤ) :
    TangentLieAlgebra.toDual ℚ Gm X (T n) = n * TangentLieAlgebra.toDual ℚ Gm X (T 1) := by
  have hD : ∀ a b : O, TangentLieAlgebra.toDual ℚ Gm X (a * b) =
      Coalgebra.counit (R := ℚ) a * TangentLieAlgebra.toDual ℚ Gm X b +
        TangentLieAlgebra.toDual ℚ Gm X a * Coalgebra.counit (R := ℚ) b := X.2
  induction n using Int.induction_on with
  | zero => have := hD 1 1; simp only [mul_one, Bialgebra.counit_one, one_mul] at this
            simp [T_zero]; linarith
  | succ k ih =>
    rw [T_add, hD, counit_T', counit_T', ih]; push_cast; ring
  | pred k ih =>
    have h := hD (T (-(k : ℤ) - 1)) (T 1)
    rw [← T_add, counit_T', counit_T', show -(k : ℤ) - 1 + 1 = -k by ring, ih] at h
    push_cast at h ⊢; linarith

/-- `Lie 𝔾_m = ℚ x`: `X = X(T) x`. -/
theorem tangent_eq (X : TangentLieAlgebra ℚ Gm) :
    X = TangentLieAlgebra.toDual ℚ Gm X (T 1) • x := by
  have hinj : Function.Injective (TangentLieAlgebra.toDual ℚ Gm) := by
    intro a b h
    exact Subtype.ext (congrArg WithConv.toConv h)
  apply hinj
  rw [map_smul]
  refine O_lhom_ext fun n => ?_
  rw [LinearMap.smul_apply, toDual_x, derivOne_T, tangent_T, smul_eq_mul, mul_comm]

/-- `r = -½ x ⊗ x`, symmetric part `c = -½ x ⊗ x`. -/
def rGm : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm := (-(1 / 2) : ℚ) • (x ⊗ₜ x)

/-- `ξ(X) = X(T)`, with `ξ(x) = 1`. -/
def evT : Module.Dual ℚ (TangentLieAlgebra ℚ Gm) :=
  LinearMap.applyₗ (T 1 : O) ∘ₗ TangentLieAlgebra.toDual ℚ Gm

/-- `evT X = X(T)`. -/
theorem evT_apply (X : TangentLieAlgebra ℚ Gm) :
    evT X = TangentLieAlgebra.toDual ℚ Gm X (T 1) := rfl

/-- `O(𝔾_m²) = ℚ[x^±, y^±]`, the monomial `x^a y^b` being `single (a, b) 1`. -/
abbrev A2 : Type := AddMonoidAlgebra ℚ (ℤ × ℤ)

/-- The log-canonical form `ω((a, b), (c, d)) = a d - b c`. -/
def omega (α β : ℤ × ℤ) : ℚ := ((α.1 * β.2 - α.2 * β.1 : ℤ) : ℚ)

/-- `ω` is additive in the second slot. -/
theorem omega_add_right (α β γ : ℤ × ℤ) : omega α (β + γ) = omega α β + omega α γ := by
  simp only [omega, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- `ω` is additive in the first slot. -/
theorem omega_add_left (α β γ : ℤ × ℤ) : omega (α + β) γ = omega α γ + omega β γ := by
  simp only [omega, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- `ω` is skew. -/
theorem omega_swap (α β : ℤ × ℤ) : omega β α = -omega α β := by
  simp only [omega]; push_cast; ring

/-- A linear map out of `A2` by its values on monomials. -/
def A2lift {M : Type*} [AddCommGroup M] [Module ℚ M] (v : ℤ × ℤ → M) : A2 →ₗ[ℚ] M :=
  Finsupp.linearCombination ℚ v ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- `A2lift v` on a monomial. -/
theorem A2lift_single {M : Type*} [AddCommGroup M] [Module ℚ M] (v : ℤ × ℤ → M) (α : ℤ × ℤ)
    (a : ℚ) : A2lift v (AddMonoidAlgebra.single α a) = a • v α := by
  show Finsupp.linearCombination ℚ v (Finsupp.single α a) = _
  simp

/-- The log-canonical bracket `{x^α, x^β} = ω(α, β) x^(α + β)`. -/
def logBracket : A2 →ₗ[ℚ] A2 →ₗ[ℚ] A2 :=
  A2lift fun α => A2lift fun β => AddMonoidAlgebra.single (α + β) (omega α β)

/-- `{a x^α, b x^β} = ω(α, β) a b x^(α + β)`. -/
theorem logBracket_single (α β : ℤ × ℤ) (a b : ℚ) :
    logBracket (AddMonoidAlgebra.single α a) (AddMonoidAlgebra.single β b) =
      AddMonoidAlgebra.single (α + β) (omega α β * a * b) := by
  simp only [logBracket, A2lift_single, LinearMap.smul_apply, AddMonoidAlgebra.smul_single']
  congr 1; ring

/-- The log-canonical bracket is skew. -/
theorem logBracket_skew (f g : A2) : logBracket f g = -logBracket g f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, neg_add]
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, neg_add]
    | single β b =>
      rw [logBracket_single, logBracket_single, ← AddMonoidAlgebra.single_neg, add_comm β,
        omega_swap]
      congr 1; ring

/-- The log-canonical bracket is alternating. -/
theorem logBracket_self (f : A2) : logBracket f f = 0 := by
  have h := logBracket_skew f f
  have h2 : (2 : ℚ) • logBracket f f = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- The log-canonical bracket is a derivation in its second argument. -/
theorem logBracket_leibniz (f g h : A2) :
    logBracket f (g * h) = logBracket f g * h + g * logBracket f h := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_mul, mul_add]; abel
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]; abel
    | single β b =>
      induction h using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, mul_add, hp, hq]; abel
      | single γ c =>
        simp only [AddMonoidAlgebra.single_mul_single, logBracket_single]
        rw [show α + (β + γ) = α + β + γ by abel, show β + (α + γ) = α + β + γ by abel,
          ← AddMonoidAlgebra.single_add, omega_add_right]
        congr 1; ring

/-- The Jacobi identity of the log-canonical bracket, in Leibniz form. -/
theorem logBracket_jacobi (f g h : A2) : logBracket f (logBracket g h) =
    logBracket (logBracket f g) h + logBracket g (logBracket f h) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; abel
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]; abel
    | single β b =>
      induction h using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]; abel
      | single γ c =>
        simp only [logBracket_single]
        rw [show α + (β + γ) = α + β + γ by abel, show β + (α + γ) = α + β + γ by abel,
          ← AddMonoidAlgebra.single_add, omega_add_right, omega_add_right,
          omega_add_left]
        congr 1
        have := omega_swap α β
        linear_combination (-(a * b * c * omega α γ)) * this

/-- Linear maps out of `O(𝔾_m²)` agree if they agree on the monomials. -/
theorem A2_lhom_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {φ ψ : A2 →ₗ[ℚ] M}
    (h : ∀ α, φ (AddMonoidAlgebra.single α 1) = ψ (AddMonoidAlgebra.single α 1)) : φ = ψ := by
  refine LinearMap.ext fun f => ?_
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single α a =>
    rw [show AddMonoidAlgebra.single α a = a • AddMonoidAlgebra.single α (1 : ℚ) by
      rw [AddMonoidAlgebra.smul_single', mul_one], map_smul, map_smul, h]

/-- The monomials of the scaling coaction, `x^a y^b ↦ T^a ⊗ x^a y^b`. -/
def scaleHom : Multiplicative (ℤ × ℤ) →* O ⊗[ℚ] A2 where
  toFun m := T m.toAdd.1 ⊗ₜ AddMonoidAlgebra.single m.toAdd 1
  map_one' := by
    simp only [toAdd_one, Prod.fst_zero, T_zero]
    rfl
  map_mul' m n := by
    simp only [toAdd_mul, Prod.fst_add, T_add, Algebra.TensorProduct.tmul_mul_tmul,
      AddMonoidAlgebra.single_mul_single, mul_one]

/-- The coaction of `𝔾_m` scaling the first coordinate of `𝔾_m²`: `t · (x, y) = (t x, y)`. -/
def scaleCoaction : A2 →ₐ[ℚ] O ⊗[ℚ] A2 := AddMonoidAlgebra.lift ℚ (O ⊗[ℚ] A2) (ℤ × ℤ) scaleHom

/-- `ρ (a x^α) = T^(α₁) ⊗ a x^α`. -/
theorem scaleCoaction_single (α : ℤ × ℤ) (a : ℚ) :
    scaleCoaction (AddMonoidAlgebra.single α a) = T α.1 ⊗ₜ AddMonoidAlgebra.single α a := by
  rw [scaleCoaction, AddMonoidAlgebra.lift_single]
  show a • (T α.1 ⊗ₜ AddMonoidAlgebra.single α 1) = _
  rw [← TensorProduct.tmul_smul, AddMonoidAlgebra.smul_single', mul_one]

/-- `𝔾_m` acting on `𝔾_m²` by scaling the first coordinate. -/
def scaleVariety : GVariety Gm A2 where
  coaction := scaleCoaction
  coassoc := A2_lhom_ext fun α => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      scaleCoaction_single, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, LinearEquiv.coe_coe]
    erw [comul_T']
    rfl
  counit := A2_lhom_ext fun α => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      scaleCoaction_single, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, LinearMap.id_apply]
    erw [counit_T']
    simp

/-- The log-canonical bracket is invariant under the scaling coaction. -/
theorem scaleCoaction_logBracket (f g : A2) : scaleCoaction (logBracket f g) =
    TensorProduct.map (LinearMap.mul' ℚ O) (TensorProduct.lift logBracket)
      (tensorTensorTensorComm ℚ _ _ _ _ (scaleCoaction f ⊗ₜ scaleCoaction g)) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, TensorProduct.add_tmul, hp, hq]
  | single α a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, TensorProduct.tmul_add, hp, hq]
    | single β b =>
      simp only [logBracket_single, scaleCoaction_single, tensorTensorTensorComm_tmul,
        TensorProduct.map_tmul, LinearMap.mul'_apply, TensorProduct.lift.tmul, Prod.fst_add,
        T_add]

/-- The zero Poisson structure on `𝔾_m` (the only multiplicative one: `dim 𝔤 = 1`). -/
def zeroPoissonGm : PoissonGroup ℚ Gm where
  bracket := 0
  bracket_self _ := rfl
  jacobi _ _ _ := by simp
  leibniz _ _ _ := by simp
  comul_bracket _ _ := by
    have h0 : TensorProduct.lift (0 : O →ₗ[ℚ] O →ₗ[ℚ] O) = 0 :=
      TensorProduct.ext' fun _ _ => by simp
    simp [PoissonAlgebra.tensorBracket, h0, TensorProduct.map_zero_left,
      TensorProduct.map_zero_right]

/-- The log-canonical Poisson torus `(𝔾_m², {x, y} = x y)` with `𝔾_m` scaling `x`, a Poisson
`(𝔾_m, 0)`-variety. -/
def logPoisson : PoissonGVariety Gm A2 zeroPoissonGm where
  toGVariety := scaleVariety
  bracket := logBracket
  bracket_self := logBracket_self
  jacobi := logBracket_jacobi
  leibniz := logBracket_leibniz
  poissonAction f g := by
    have h0 : TensorProduct.lift zeroPoissonGm.bracket = 0 :=
      TensorProduct.ext' fun _ _ => by simp [zeroPoissonGm]
    rw [h0, TensorProduct.map_zero_left, add_zero]
    exact scaleCoaction_logBracket f g

/-- The monomials of the moment map, `T^n ↦ y^n`. -/
def momentHom : Multiplicative ℤ →* A2 where
  toFun n := AddMonoidAlgebra.single ((0 : ℤ), n.toAdd) 1
  map_one' := rfl
  map_mul' m n := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one, Prod.mk_add_mk, add_zero, toAdd_mul]

/-- The moment map `μ : 𝔾_m² → 𝔾_m`, `(x, y) ↦ y`. -/
def momentGm : O →ₐ[ℚ] A2 := AddMonoidAlgebra.lift ℚ A2 ℤ momentHom

/-- `μ (T^n) = y^n`. -/
theorem momentGm_T (n : ℤ) : momentGm (T n) = AddMonoidAlgebra.single ((0 : ℤ), n) 1 := by
  show AddMonoidAlgebra.lift ℚ A2 ℤ momentHom (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- Conjugation on the abelian `𝔾_m` is trivial. -/
theorem conjCoaction_Gm (n : ℤ) : conjCoaction (R := ℚ) (H := O) (T n) = 1 ⊗ₜ T n :=
  conjCoaction_T n

/-- `a(x) (b x^β) = β₁ b x^β`: `x` acts by `x ∂ₓ`. -/
theorem action_x_single (β : ℤ × ℤ) (b : ℚ) :
    coactionField scaleCoaction.toLinearMap (TangentLieAlgebra.toDual ℚ Gm x)
      (AddMonoidAlgebra.single β b) = AddMonoidAlgebra.single β ((β.1 : ℚ) * b) := by
  simp only [coactionField, LinearMap.mk₂_apply, AlgHom.toLinearMap_apply, scaleCoaction_single,
    LinearMap.rTensor_tmul, toDual_x, derivOne_T, TensorProduct.lid_tmul,
    AddMonoidAlgebra.smul_single']

/-- `∂_x T^n = n T^n`. -/
theorem rightField_x_T (n : ℤ) : rightInvariantField Gm x (T n) = (n : ℚ) • T n := by
  simp only [rightInvariantField, LinearMap.coe_comp, Function.comp_apply, coactionField,
    LinearMap.mk₂_apply]
  erw [comul_T']
  simp

/-- `∂'_x T^n = n T^n`. -/
theorem leftField_x_T (n : ℤ) : leftInvariantField Gm x (T n) = (n : ℚ) • T n := by
  simp only [leftInvariantField, LinearMap.coe_comp, Function.comp_apply, coactionField,
    LinearMap.mk₂_apply, LinearEquiv.coe_coe]
  erw [comul_T']
  simp

/-- Instance (moment map): on the log-canonical torus `μ = y` is a moment map for
`r = -½ x ⊗ x`: `{y, f} = -(x ∂ₓ f) y = -½ (a(x) f · μ(∂_x T) + μ(∂'_x T) · a(x) f)`. -/
theorem isMomentMapOfTensor_logTorus :
    IsMomentMapOfTensor scaleCoaction logBracket rGm momentGm := by
  refine ⟨O_lhom_ext fun n => ?_, fun h f => ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
    erw [conjCoaction_Gm]
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, momentGm_T, scaleCoaction_single,
      T_zero]
  · rw [rGm, map_smul, TensorProduct.lift.tmul]
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply]
    show logBracket (momentGm h) f = (-(1 / 2) : ℚ) • (coactionField scaleCoaction.toLinearMap
        (TangentLieAlgebra.toDual ℚ Gm x) f * momentGm (rightInvariantField Gm x h) +
      momentGm (leftInvariantField Gm x h) *
        coactionField scaleCoaction.toLinearMap (TangentLieAlgebra.toDual ℚ Gm x) f)
    induction h using O_induction with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, mul_add, add_mul]; module
    | smul c n =>
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq, mul_add, add_mul]; module
      | single β b =>
        simp only [map_smul, rightField_x_T, leftField_x_T, momentGm_T,
          action_x_single, AddMonoidAlgebra.smul_single', AddMonoidAlgebra.single_mul_single,
          logBracket_single, smul_add]
        rw [add_comm ((0 : ℤ), n) β, ← AddMonoidAlgebra.single_add]
        congr 1
        simp only [omega]; push_cast; ring

/-- The monomials of `μ = x`, `T^n ↦ x^n`. -/
def momentXHom : Multiplicative ℤ →* A2 where
  toFun n := AddMonoidAlgebra.single (n.toAdd, (0 : ℤ)) 1
  map_one' := rfl
  map_mul' m n := by
    rw [AddMonoidAlgebra.single_mul_single, mul_one, Prod.mk_add_mk, add_zero, toAdd_mul]

/-- The map `μ : 𝔾_m² → 𝔾_m`, `(x, y) ↦ x`. -/
def momentX : O →ₐ[ℚ] A2 := AddMonoidAlgebra.lift ℚ A2 ℤ momentXHom

/-- `μ (T^n) = x^n`. -/
theorem momentX_T (n : ℤ) : momentX (T n) = AddMonoidAlgebra.single (n, (0 : ℤ)) 1 := by
  show AddMonoidAlgebra.lift ℚ A2 ℤ momentXHom (AddMonoidAlgebra.single n 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- `x(T) = 1`: the spanning tangent vector of `𝔾_m` is not zero. -/
theorem evT_x : evT x = 1 := by
  rw [evT_apply, toDual_x, derivOne_T]; norm_num

/-- `Lie 𝔾_m` is abelian: `⁅X, Y⁆ = 0`. -/
theorem lie_tangent_Gm (X Y : TangentLieAlgebra ℚ Gm) : ⁅X, Y⁆ = 0 := by
  rw [tangent_eq X, tangent_eq Y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- Every tangent vector of `𝔾_m` kills every `c ∈ Lie 𝔾_m ⊗ Lie 𝔾_m`. -/
theorem lie_tensor_Gm (X : TangentLieAlgebra ℚ Gm)
    (c : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) : ⁅X, c⁆ = 0 := by
  induction c using TensorProduct.induction_on with
  | zero => exact lie_zero X
  | tmul a b =>
    rw [TensorProduct.LieModule.lie_tmul_right, lie_tangent_Gm, lie_tangent_Gm,
      TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  | add p q hp hq => rw [lie_add, hp, hq, add_zero]

/-- The moment-map identity for `r = s • x ⊗ x` on the torus, with the scaling action and
`μ = y`, forces `{y, x} = 2 s • x y`, for any bilinear bracket. -/
theorem bracket_single_of_isMomentMapOfTensor (br : A2 →ₗ[ℚ] A2 →ₗ[ℚ] A2) (s : ℚ)
    (h : IsMomentMapOfTensor scaleCoaction br (s • (x ⊗ₜ[ℚ] x)) momentGm) :
    br (AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) 1)
        (AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) 1) =
      AddMonoidAlgebra.single ((1 : ℤ), (1 : ℤ)) (2 * s) := by
  have h2 := h.2 (T 1) (AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) 1)
  rw [map_smul, TensorProduct.lift.tmul] at h2
  simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply]
    at h2
  rw [momentGm_T] at h2
  rw [h2]
  erw [action_x_single, rightField_x_T, leftField_x_T]
  simp only [map_smul, momentGm_T, AddMonoidAlgebra.smul_single',
    AddMonoidAlgebra.single_mul_single, smul_add]
  rw [show ((0 : ℤ), (1 : ℤ)) + ((1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (1 : ℤ)) from rfl,
    show ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (1 : ℤ)) from rfl,
    ← AddMonoidAlgebra.single_add]
  congr 1
  push_cast
  ring

/-- With the scaling action and `μ = y`, the moment-map identity for `r = s • x ⊗ x` holds for the
log-canonical bracket exactly when `s = -1/2`. -/
theorem isMomentMapOfTensor_smul_iff (s : ℚ) :
    IsMomentMapOfTensor scaleCoaction logBracket (s • (x ⊗ₜ[ℚ] x)) momentGm ↔
      s = -(1 / 2) := by
  constructor
  · intro h
    have h1 := bracket_single_of_isMomentMapOfTensor logBracket s h
    rw [logBracket_single,
      show ((0 : ℤ), (1 : ℤ)) + ((1 : ℤ), (0 : ℤ)) = ((1 : ℤ), (1 : ℤ)) from rfl,
      AddMonoidAlgebra.single_right_inj] at h1
    simp only [omega] at h1
    norm_num at h1
    linarith
  · rintro rfl
    exact isMomentMapOfTensor_logTorus

/-- With the arguments of the log-canonical bracket exchanged, `μ = y` is not a moment map for
`r = -½ x ⊗ x`. -/
theorem not_isMomentMapOfTensor_flip :
    ¬ IsMomentMapOfTensor scaleCoaction logBracket.flip rGm momentGm := by
  intro h
  have h1 := bracket_single_of_isMomentMapOfTensor logBracket.flip (-(1 / 2)) h
  rw [LinearMap.flip_apply, logBracket_single,
    show ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = ((1 : ℤ), (1 : ℤ)) from rfl,
    AddMonoidAlgebra.single_right_inj] at h1
  simp only [omega] at h1
  norm_num at h1

/-- The map `μ = y` is not equivariant for the action of `𝔾_m` on itself by translation: the
function `y` is invariant under the scaling of `x`. -/
theorem scaleCoaction_comp_momentGm_ne :
    scaleCoaction.toLinearMap ∘ₗ momentGm.toLinearMap ≠
      momentGm.toLinearMap.lTensor O ∘ₗ (Coalgebra.comul : O →ₗ[ℚ] O ⊗[ℚ] O) := by
  intro h
  have h1 := LinearMap.congr_fun h (T 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply] at h1
  rw [momentGm_T, scaleCoaction_single, comul_T', LinearMap.lTensor_tmul,
    AlgHom.toLinearMap_apply, momentGm_T] at h1
  have h2 := congrArg (TensorProduct.lid ℚ A2 ∘ derivOne.rTensor A2) h1
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, derivOne_T, TensorProduct.lid_tmul]
    at h2
  simp only [Int.cast_zero, zero_smul, Int.cast_one, one_smul] at h2
  exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.mp h2.symm)

/-- Every element of `𝔤 ⊗ 𝔤`, for the Lie algebra `𝔤` of `𝔾_m`, is a multiple of `x ⊗ x`. -/
theorem exists_eq_smul_tmul (c : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) :
    ∃ s : ℚ, c = s • (x ⊗ₜ[ℚ] x) := by
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨0, (zero_smul ℚ _).symm⟩
  | tmul a b =>
    refine ⟨TangentLieAlgebra.toDual ℚ Gm a (T 1) * TangentLieAlgebra.toDual ℚ Gm b (T 1), ?_⟩
    conv_lhs => rw [tangent_eq a, tangent_eq b]
    rw [TensorProduct.smul_tmul_smul]
  | add c d hc hd =>
    obtain ⟨s, rfl⟩ := hc
    obtain ⟨s', rfl⟩ := hd
    exact ⟨s + s', (add_smul s s' _).symm⟩

/-- The Lie algebra of `𝔾_m` has rank one, so its only antisymmetric two-tensor is `0`. -/
theorem eq_zero_of_mem_span_skew {t : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm}
    (ht : t ∈ Submodule.span ℚ {s | ∃ a b : TangentLieAlgebra ℚ Gm, s = a ⊗ₜ[ℚ] b - b ⊗ₜ[ℚ] a}) :
    t = 0 := by
  induction ht using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨a, b, rfl⟩ := hs
    rw [tangent_eq a, tangent_eq b, TensorProduct.smul_tmul_smul, TensorProduct.smul_tmul_smul,
      mul_comm, sub_self]
  | zero => rfl
  | add u v _ _ hu hv => rw [hu, hv, add_zero]
  | smul a u _ hu => rw [hu, smul_zero]

/-- A nonzero multiple of `x ⊗ x` is a nondegenerate invariant symmetric element of the Lie
algebra of `𝔾_m`, and `0` is a classical twist of it. -/
theorem isClassicalTwist_smul_tmul {s : ℚ} (hs : s ≠ 0) :
    LieAlgebra.IsClassicalTwist ℚ (s • (x ⊗ₜ[ℚ] x)) 0 := by
  have hval : ∀ ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm),
      TensorProduct.lid ℚ _ (ξ.rTensor _ (s • (x ⊗ₜ[ℚ] x))) = (s * ξ x) • x := fun ξ => by
    simp [mul_smul]
  refine ⟨⟨by simp, fun X => lie_tensor_Gm X _, ?_, ?_⟩, Submodule.zero_mem _, ?_⟩
  · intro ξ η h
    simp only [hval] at h
    have h1 := congrArg evT h
    rw [map_smul, map_smul, evT_x, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    have hx : ξ x = η x := mul_left_cancel₀ hs h1
    refine LinearMap.ext fun X => ?_
    rw [tangent_eq X, map_smul, map_smul, hx]
  · intro Y
    refine ⟨(s⁻¹ * evT Y) • evT, ?_⟩
    simp only [hval, LinearMap.smul_apply, evT_x, smul_eq_mul, mul_one]
    rw [mul_inv_cancel_left₀ hs, evT_apply, ← tangent_eq Y]
  · have h0 : LieAlgebra.cartanTrivector ℚ ((s • x) ⊗ₜ[ℚ] x) = 0 := by
      simp [LieAlgebra.cartanTrivector]
    rw [TensorProduct.smul_tmul', h0, neg_zero]
    simp [LieAlgebra.classicalYangBaxter]

/-- The zero element of `𝔤 ⊗ 𝔤`, for the Lie algebra of `𝔾_m`, is degenerate: it has no
classical twist. -/
theorem not_isClassicalTwist_zero (t : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) :
    ¬ LieAlgebra.IsClassicalTwist ℚ (0 : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) t := by
  rintro ⟨⟨-, -, hinj, -⟩, -⟩
  have h := @hinj evT 0 (by simp)
  have h1 := LinearMap.congr_fun h x
  rw [evT_x, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- The classical twist data of the Lie algebra of `𝔾_m`: any nonzero `c`, with the twist `0`. -/
theorem isClassicalTwist_iff (c t : TangentLieAlgebra ℚ Gm ⊗[ℚ] TangentLieAlgebra ℚ Gm) :
    LieAlgebra.IsClassicalTwist ℚ c t ↔ c ≠ 0 ∧ t = 0 := by
  constructor
  · intro h
    refine ⟨?_, eq_zero_of_mem_span_skew h.2.1⟩
    rintro rfl
    exact not_isClassicalTwist_zero t h
  · rintro ⟨hc, rfl⟩
    obtain ⟨s, rfl⟩ := exists_eq_smul_tmul c
    exact isClassicalTwist_smul_tmul fun hs => hc (by rw [hs, zero_smul])

/-- The dressing vector field of `𝔾_m` for `r = s • x ⊗ x`: the linear form `ξ` acts on the
coordinate `T` as `2 s ξ(x) • T ∂_T`. -/
theorem dressingField_smul_tmul_T (s : ℚ) (ξ : Module.Dual ℚ (TangentLieAlgebra ℚ Gm)) (n : ℤ) :
    dressingField Gm (s • (x ⊗ₜ[ℚ] x)) ξ (T n) = (2 * s * ξ x * n) • T n := by
  rw [dressingField_apply, dressingEmbedding_apply]
  simp only [map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.lid_tmul,
    TensorProduct.rid_tmul, LinearMap.sub_apply, map_neg, LinearMap.neg_apply,
    LinearMap.smul_apply, rightField_x_T, leftField_x_T, smul_smul]
  module

/-- The Lie algebra of `𝔾_m` is finitely generated: it is spanned by `x`. -/
instance finite_tangent_Gm : Module.Finite ℚ (TangentLieAlgebra ℚ Gm) :=
  ⟨⟨{x}, eq_top_iff.mpr fun X _ => by
    rw [tangent_eq X, Finset.coe_singleton]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)⟩⟩

/-- The map `(x, y) ↦ y⁻¹` of the torus to `𝔾_m`, the map `μ = y` followed by the inversion. -/
noncomputable def momentInv : O →ₐ[ℚ] A2 := momentGm.comp (antipodeAlgHom ℚ O)

/-- `momentInv` sends `T^n` to `y^(-n)`. -/
theorem momentInv_T (n : ℤ) :
    momentInv (T n) = AddMonoidAlgebra.single ((0 : ℤ), -n) 1 := by
  have h1 : antipodeAlgHom ℚ O (T n) = T (-n) := antipode_T' n
  rw [momentInv, AlgHom.comp_apply, h1, momentGm_T]

/-- On the log-canonical torus, with the scaling action, `(x, y) ↦ y⁻¹` satisfies the moment-map
identity for `r = ½ x ⊗ x`, the classical r-matrix of `GL₁` in the normalisation of Ganev, Jordan
and Safronov. -/
theorem isMomentMapOfTensor_momentInv :
    IsMomentMapOfTensor scaleCoaction logBracket ((1 / 2 : ℚ) • (x ⊗ₜ[ℚ] x)) momentInv := by
  refine ⟨O_lhom_ext fun n => ?_, fun h f => ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply]
    erw [conjCoaction_Gm]
    rw [LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, momentInv_T, scaleCoaction_single,
      T_zero]
  · rw [map_smul, TensorProduct.lift.tmul]
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply', AlgHom.toLinearMap_apply]
    show logBracket (momentInv h) f = (1 / 2 : ℚ) • (coactionField scaleCoaction.toLinearMap
        (TangentLieAlgebra.toDual ℚ Gm x) f * momentInv (rightInvariantField Gm x h) +
      momentInv (leftInvariantField Gm x h) *
        coactionField scaleCoaction.toLinearMap (TangentLieAlgebra.toDual ℚ Gm x) f)
    induction h using O_induction with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, mul_add, add_mul]; module
    | smul c n =>
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq, mul_add, add_mul]; module
      | single β b =>
        simp only [map_smul, rightField_x_T, leftField_x_T, momentInv_T,
          action_x_single, AddMonoidAlgebra.smul_single', AddMonoidAlgebra.single_mul_single,
          logBracket_single, smul_add]
        rw [add_comm ((0 : ℤ), -n) β, ← AddMonoidAlgebra.single_add]
        congr 1
        simp only [omega]; push_cast; ring

/-- The map `(x, y) ↦ x` is not equivariant for the action of `𝔾_m` on itself by conjugation,
which is trivial: the function `x` is not invariant under the scaling of `x`. -/
theorem scaleCoaction_comp_momentX_ne :
    scaleCoaction.toLinearMap ∘ₗ momentX.toLinearMap ≠
      momentX.toLinearMap.lTensor O ∘ₗ (conjCoaction : O →ₗ[ℚ] O ⊗[ℚ] O) := by
  intro h
  have h1 := LinearMap.congr_fun h (T 1)
  simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply] at h1
  erw [conjCoaction_Gm] at h1
  rw [momentX_T, scaleCoaction_single, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
    momentX_T] at h1
  have h2 := congrArg (TensorProduct.lid ℚ A2 ∘ derivOne.rTensor A2) h1
  have h0 : derivOne (1 : O) = 0 := by rw [← T_zero, derivOne_T]; simp
  simp only [Function.comp_apply, LinearMap.rTensor_tmul, derivOne_T, TensorProduct.lid_tmul,
    h0, Int.cast_one, one_smul, zero_smul] at h2
  exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.mp h2)

end HopfAlgebra.LogTorus
