import Canon.Lemmas.LieSuper.Ladder.GlTensor
import Canon.Lemmas.LieSuper.Classical
import Mathlib.RingTheory.Flat.Basic

/-!
# The rung operator on the matrices of supertrace zero

Let `I` index a homogeneous basis of a super vector space `V` with degrees `p`, and let `S` be
the space of the matrices of supertrace zero, the underlying space of `sl(V)`. The operator

`x ⊗ y ↦ ∑ a b, (-1)^|b| [E a b, P^(|a| + |b|) x] ⊗ [E b a, y]`

on `S ⊗ S`, where `E a b` are the matrix units and `P` is the parity operator, is the rung
operator of `gl(V)` with its supertrace form, restricted to `S ⊗ S`. In the coordinates of the
matrix units it is the operator `LieSuper.GlTensor.rungOp` on tensors with four indices, so it
satisfies the cubic relation of that file on the symmetric tensors.

## Main definitions

* `LieSuper.GlTensor.adS`, `LieSuper.GlTensor.parS`: the supercommutator with a matrix and the
  parity operator on the matrices of supertrace zero.
* `LieSuper.GlTensor.pureS`: the coordinates of a tensor in `S ⊗ S`.
* `LieSuper.GlTensor.rungS`: the rung operator on `S ⊗ S`.

## Main results

* `LieSuper.GlTensor.pureS_injective`: the coordinates determine the tensor.
* `LieSuper.GlTensor.pureS_rungS`: the rung operator in coordinates.
-/

noncomputable section

open LieSuper Matrix TensorProduct LieSuperalgebraB

namespace LieSuper.GlTensor

variable {K : Type*} [Field K] {I : Type*} [Fintype I] [DecidableEq I] (p : I → ZMod 2)

/-- The matrices of supertrace zero for the degrees `p` of the basis vectors. -/
abbrev kerStr (K : Type*) [Field K] (p : I → ZMod 2) : Submodule K (Matrix I I K) :=
  LinearMap.ker (Matrix.supertrace p)

/-- The supercommutator with a matrix, as an endomorphism of the matrices of supertrace zero,
linear in the matrix. -/
def adS : Matrix I I K →ₗ[K] Module.End K (kerStr K p) :=
  LinearMap.mk₂ K
    (fun u x => ⟨superCommutator (parityPart p) u x,
      LinearMap.mem_ker.2 (supertrace_superCommutator p u x)⟩)
    (fun u u' x => Subtype.ext (by
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add]))
    (fun c u x => Subtype.ext (by
      simp only [map_smul, LinearMap.smul_apply, Submodule.coe_smul]))
    (fun u x x' => Subtype.ext (by simp only [Submodule.coe_add, map_add]))
    (fun c u x => Subtype.ext (by simp only [Submodule.coe_smul, map_smul]))

/-- The supercommutator on the matrices of supertrace zero is the supercommutator of
matrices. -/
theorem coe_adS (u : Matrix I I K) (x : kerStr K p) :
    ((adS p u x : kerStr K p) : Matrix I I K) = superCommutator (parityPart p) u x :=
  rfl

omit [DecidableEq I] in
/-- The parity operator preserves the matrices of supertrace zero. -/
theorem parity_mem_kerStr {x : Matrix I I K} (hx : x ∈ kerStr K p) :
    (Matrix.of fun i j => sign K (p i + p j) * x i j) ∈ kerStr K p := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [LinearMap.mem_ker, Matrix.supertrace_apply] at hx ⊢
  rw [← hx]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases zmod_two_cases (p a) with ha | ha <;> simp [ha, h11]

/-- The parity operator on the matrices of supertrace zero: it multiplies the entry at `(i, j)`
by `(-1)^(|i| + |j|)`. -/
def parS : Module.End K (kerStr K p) where
  toFun x := ⟨Matrix.of fun i j => sign K (p i + p j) * (x : Matrix I I K) i j,
    parity_mem_kerStr p x.2⟩
  map_add' x y := Subtype.ext (by
    ext i j
    simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply, mul_add])
  map_smul' c x := Subtype.ext (by
    ext i j
    simp only [Submodule.coe_smul, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      RingHom.id_apply]
    ring)

omit [DecidableEq I] in
/-- The entries of a power of the parity operator with exponent a degree. -/
theorem coe_parS_pow (k : ZMod 2) (x : kerStr K p) (i j : I) :
    (((parS p ^ k.val) x : kerStr K p) : Matrix I I K) i j =
      sign K (k * (p i + p j)) * (x : Matrix I I K) i j := by
  rcases zmod_two_cases k with rfl | rfl
  · simp
  · rw [ZMod.val_one, pow_one, one_mul]
    rfl

/-- The odd component of a matrix of supertrace zero. -/
def oddS (x : kerStr K p) : kerStr K p :=
  ⟨parityComponent p 1 x,
    LinearMap.mem_ker.2
      (supertrace_of_mem_parityPart_one p (parityComponent_mem p 1 (x : Matrix I I K)))⟩

/-- The projection of the matrices onto the matrices of supertrace zero along a matrix `θ` of
supertrace one. -/
def toKer (θ : Matrix I I K) (hθ : Matrix.supertrace p θ = 1) :
    Matrix I I K →ₗ[K] kerStr K p :=
  (LinearMap.id - (Matrix.supertrace p).smulRight θ).codRestrict (kerStr K p) fun u => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      map_sub, map_smul, hθ, smul_eq_mul, mul_one, sub_self]

omit [DecidableEq I] in
/-- The projection onto the matrices of supertrace zero along `θ`, as a matrix. -/
theorem coe_toKer (θ : Matrix I I K) (hθ : Matrix.supertrace p θ = 1) (u : Matrix I I K) :
    ((toKer p θ hθ u : kerStr K p) : Matrix I I K) = u - Matrix.supertrace p u • θ :=
  rfl

/-- The coordinates of the tensors in `S ⊗ S`, for the space `S` of the matrices of supertrace
zero: `x ⊗ y` has the coefficients `x i j * y k l`. -/
def pureS : kerStr K p ⊗[K] kerStr K p →ₗ[K] Ten I K :=
  TensorProduct.lift (LinearMap.mk₂ K
    (fun x y => pureTen (x : Matrix I I K) (y : Matrix I I K))
    (fun x x' y => by
      funext i j k l
      simp only [pureTen_apply, Submodule.coe_add, Matrix.add_apply, Pi.add_apply, add_mul])
    (fun c x y => by
      funext i j k l
      simp only [pureTen_apply, Submodule.coe_smul, Matrix.smul_apply, Pi.smul_apply,
        smul_eq_mul, mul_assoc])
    (fun x y y' => by
      funext i j k l
      simp only [pureTen_apply, Submodule.coe_add, Matrix.add_apply, Pi.add_apply, mul_add])
    (fun c x y => by
      funext i j k l
      simp only [pureTen_apply, Submodule.coe_smul, Matrix.smul_apply, Pi.smul_apply,
        smul_eq_mul]
      ring))

omit [DecidableEq I] in
/-- The coordinates of `x ⊗ y`. -/
theorem pureS_tmul (x y : kerStr K p) :
    pureS p (x ⊗ₜ[K] y) = pureTen (x : Matrix I I K) (y : Matrix I I K) :=
  rfl

/-- A tensor in `S ⊗ S` is determined by its coordinates. -/
theorem pureS_injective : Function.Injective (pureS (K := K) p) := by
  let Ψ : Ten I K →ₗ[K] Matrix I I K ⊗[K] Matrix I I K :=
    { toFun := fun T => ∑ i, ∑ j, ∑ k, ∑ l,
        T i j k l • (single i j (1 : K) ⊗ₜ[K] single k l (1 : K))
      map_add' := fun T T' => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c T => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hs : ∀ (i j : I) (c : K), single i j c = c • single i j (1 : K) := fun i j c => by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have h1 : Ψ ∘ₗ pureS p =
      TensorProduct.map (kerStr K p).subtype (kerStr K p).subtype := by
    refine TensorProduct.ext' fun x y => ?_
    rw [LinearMap.comp_apply, pureS_tmul, TensorProduct.map_tmul, Submodule.subtype_apply,
      Submodule.subtype_apply]
    conv_rhs => rw [Matrix.matrix_eq_sum_single (x : Matrix I I K),
      Matrix.matrix_eq_sum_single (y : Matrix I I K)]
    simp only [TensorProduct.sum_tmul]
    simp only [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    conv_rhs => rw [hs i j, hs k l, TensorProduct.smul_tmul_smul]
    rfl
  have h2 : Function.Injective
      (TensorProduct.map (kerStr K p).subtype (kerStr K p).subtype) :=
    TensorProduct.map_injective_of_flat_flat _ _ (Submodule.injective_subtype _)
      (Submodule.injective_subtype _)
  intro z z' hz
  apply h2
  rw [← h1, LinearMap.comp_apply, LinearMap.comp_apply, hz]

/-! ### The rung operator -/

/-- The entries of the supercommutator of a matrix unit with a matrix. -/
theorem superCommutator_single_apply (a b : I) (z : Matrix I I K) (i j : I) :
    superCommutator (parityPart p) (single a b (1 : K)) z i j =
      (if a = i then z b j else 0) -
        (if b = j then sign K ((p i + p a) * (p a + p j)) * z i a else 0) := by
  rw [superCommutator_matrix_apply, Finset.sum_sub_distrib]
  congr 1
  · by_cases h : a = i
    · subst h
      simp [Matrix.single_apply]
    · simp [h]
  · by_cases h : b = j
    · subst h
      simp [Matrix.single_apply, sign_mul]
    · simp [h]

omit [DecidableEq I] in
/-- A double sum of products of two differences of terms that each vanish unless one of the two
summation indices has a given value. -/
theorem sum_sum_delta_mul [DecidableEq I] (w : I → K) (X X' Y Y' : I → I → K) (i j k l : I) :
    ∑ a, ∑ b, w b * (((if a = i then X a b else 0) - (if b = j then X' a b else 0)) *
        ((if b = k then Y a b else 0) - (if a = l then Y' a b else 0))) =
      w k * (X i k * Y i k) - (if i = l then ∑ b, w b * (X i b * Y' i b) else 0) -
        (if j = k then w j * ∑ a, X' a j * Y a j else 0) + w j * (X' l j * Y' l j) := by
  have e : ∀ a b, w b * (((if a = i then X a b else 0) - (if b = j then X' a b else 0)) *
        ((if b = k then Y a b else 0) - (if a = l then Y' a b else 0))) =
      (if a = i then (if b = k then w b * (X a b * Y a b) else 0) else 0) -
        (if a = i then (if a = l then w b * (X a b * Y' a b) else 0) else 0) -
        (if b = j then (if b = k then w b * (X' a b * Y a b) else 0) else 0) +
        (if b = j then (if a = l then w b * (X' a b * Y' a b) else 0) else 0) := by
    intro a b
    split_ifs <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · congr 1
      · rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
        split_ifs <;> simp
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      split_ifs
      · rw [Finset.mul_sum]
      · simp
  · simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The rung operator on `S ⊗ S`, for the space `S` of the matrices of supertrace zero: it
sends `x ⊗ y` to `∑ a b, (-1)^|b| [E a b, P^(|a| + |b|) x] ⊗ [E b a, y]`, where `E a b` are the
matrix units and `P` is the parity operator. It is the rung operator of the general linear Lie
superalgebra with its supertrace form. -/
def rungS : Module.End K (kerStr K p ⊗[K] kerStr K p) :=
  ∑ a, ∑ b, sign K (p b) • TensorProduct.map
    (adS p (single a b 1) ∘ₗ parS p ^ (p a + p b).val) (adS p (single b a 1))

/-- The rung operator on `S ⊗ S` in coordinates is the rung operator on tensors with four
indices. -/
theorem pureS_rungS (z : kerStr K p ⊗[K] kerStr K p) :
    pureS p (rungS p z) = rungOp p (pureS p z) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have key : pureS (K := K) p ∘ₗ rungS p = rungOp p ∘ₗ pureS p := by
    refine TensorProduct.ext' fun x y => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pureS_tmul]
    funext i j k l
    have e1 : pureS p (rungS p (x ⊗ₜ[K] y)) i j k l =
        ∑ a, ∑ b, sign K (p b) *
          (superCommutator (parityPart p) (single a b (1 : K))
              (((parS p ^ (p a + p b).val) x : kerStr K p) : Matrix I I K) i j *
            superCommutator (parityPart p) (single b a (1 : K)) (y : Matrix I I K) k l) := by
      simp only [rungS, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
        map_sum, map_smul, pureS_tmul, Finset.sum_apply, Pi.smul_apply, pureTen_apply,
        smul_eq_mul, LinearMap.comp_apply, coe_adS]
    rw [e1]
    simp only [superCommutator_single_apply, coe_parS_pow]
    rw [sum_sum_delta_mul (fun b => sign K (p b))
      (fun a b => sign K ((p a + p b) * (p b + p j)) * (x : Matrix I I K) b j)
      (fun a b => sign K ((p i + p a) * (p a + p j)) *
        (sign K ((p a + p b) * (p i + p a)) * (x : Matrix I I K) i a))
      (fun a b => (y : Matrix I I K) a l)
      (fun a b => sign K ((p k + p b) * (p b + p l)) * (y : Matrix I I K) k b) i j k l]
    simp only [rungOp_apply, Pi.add_apply, Pi.sub_apply, flipL_apply, flipR_apply, contrL_apply,
      contrR_apply, pureTen_apply]
    have t1 : sign K (p k) * (sign K ((p i + p k) * (p k + p j)) * (x : Matrix I I K) k j *
        (y : Matrix I I K) i l) =
        sign K (p i * p j + p i * p k + p j * p k) *
          ((x : Matrix I I K) k j * (y : Matrix I I K) i l) := by
      rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
        rcases zmod_two_cases (p k) with hk | hk <;> simp [hi, hj, hk, h11]
    have t4 : sign K (p j) * (sign K ((p i + p l) * (p l + p j)) *
        (sign K ((p l + p j) * (p i + p l)) * (x : Matrix I I K) i l) *
        (sign K ((p k + p j) * (p j + p l)) * (y : Matrix I I K) k j)) =
        sign K (p j * p k + p j * p l + p k * p l) *
          ((x : Matrix I I K) i l * (y : Matrix I I K) k j) := by
      rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
        rcases zmod_two_cases (p k) with hk | hk <;> rcases zmod_two_cases (p l) with hl | hl <;>
        simp [hi, hj, hk, hl, h11]
    have t2 : (if i = l then ∑ b, sign K (p b) * (sign K ((p i + p b) * (p b + p j)) *
        (x : Matrix I I K) b j * (sign K ((p k + p b) * (p b + p l)) * (y : Matrix I I K) k b))
        else 0) =
        if i = l then sign K (p i * p j + p i * p k) *
          ∑ b, sign K (p b + p b * p j + p b * p k) *
            ((x : Matrix I I K) b j * (y : Matrix I I K) k b) else 0 := by
      split_ifs with h
      · subst h
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
          rcases zmod_two_cases (p k) with hk | hk <;>
          rcases zmod_two_cases (p b) with hb | hb <;> simp [hi, hj, hk, hb, h11]
      · rfl
    have t3 : (if j = k then sign K (p j) * ∑ a, sign K ((p i + p a) * (p a + p j)) *
        (sign K ((p a + p j) * (p i + p a)) * (x : Matrix I I K) i a) * (y : Matrix I I K) a l
        else 0) =
        if j = k then sign K (p j) * ∑ a, (x : Matrix I I K) i a * (y : Matrix I I K) a l
        else 0 := by
      split_ifs with h
      · congr 1
        refine Finset.sum_congr rfl fun a _ => ?_
        rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
          rcases zmod_two_cases (p a) with ha | ha <;> simp [hi, hj, ha, h11]
      · rfl
    rw [t1, t2, t3, t4]
    ring
  exact LinearMap.congr_fun key z

/-! ### The symmetric tensors -/

/-- The symmetric tensor `x ⊗ y + (-1)^(|x| |y|) y ⊗ x` of two matrices of supertrace zero, as
an element of `S ⊗ S`. -/
def symS (x y : kerStr K p) : kerStr K p ⊗[K] kerStr K p :=
  x ⊗ₜ[K] y + (y ⊗ₜ[K] x - (2 : K) • (oddS p y ⊗ₜ[K] oddS p x))

omit [DecidableEq I] in
/-- The coordinates of the symmetric tensor of two matrices of supertrace zero. -/
theorem pureS_symS (x y : kerStr K p) :
    pureS p (symS p x y) = symTen p (x : Matrix I I K) (y : Matrix I I K) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [symS, map_add, map_sub, map_smul, pureS_tmul, pureS_tmul, pureS_tmul]
  funext i j k l
  simp only [symTen, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, pureTen_apply, swap_apply,
    smul_eq_mul, oddS, parityComponent, Matrix.of_apply]
  rcases zmod_two_cases (p i) with hi | hi <;> rcases zmod_two_cases (p j) with hj | hj <;>
    rcases zmod_two_cases (p k) with hk | hk <;> rcases zmod_two_cases (p l) with hl | hl <;>
    simp [hi, hj, hk, hl, h11] <;> ring

/-- The cubic relation for the rung operator `H` on the symmetric tensors of matrices of
supertrace zero: `(H³ + δ H² - 4 H - 4 δ) (x ⊗ y ± y ⊗ x) = -8 str (x y) ω` for every tensor `ω`
with the coordinates of `δ Ω - 1 ⊗ 1`. -/
theorem rungS_cubic (x y : kerStr K p) {ω : kerStr K p ⊗[K] kerStr K p}
    (hω : pureS p ω =
      Matrix.supertrace p (1 : Matrix I I K) • crossR p (1 : Matrix I I K) - leftTen 1) :
    rungS p (rungS p (rungS p (symS p x y))) +
        Matrix.supertrace p (1 : Matrix I I K) • rungS p (rungS p (symS p x y)) -
        (4 : K) • rungS p (symS p x y) -
        (4 * Matrix.supertrace p (1 : Matrix I I K)) • symS p x y =
      (-8 * Matrix.supertrace p ((x : Matrix I I K) * (y : Matrix I I K))) • ω := by
  apply pureS_injective p
  have h := rungOp_cubic p (LinearMap.mem_ker.1 x.2) (LinearMap.mem_ker.1 y.2)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, pow_succ, pow_zero,
    one_mul, Module.End.mul_apply, Module.End.one_apply] at h
  rw [map_sub, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [pureS_rungS]
  rw [pureS_symS, hω]
  exact h

/-! ### Sums over the matrix units -/

/-- The supertrace of a matrix unit. -/
theorem supertrace_single (a b : I) :
    Matrix.supertrace p (single a b (1 : K)) = if a = b then sign K (p a) else 0 := by
  rw [Matrix.supertrace_apply]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single a]
    · rw [Matrix.single_apply_same, mul_one, sign]
    · intro c _ hc
      rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun hh => hc hh.1.symm), mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Matrix.single_apply, if_neg (fun hc => h (hc.1.trans hc.2.symm)), mul_zero]

/-- The supertrace of the product of a matrix with a matrix unit. -/
theorem supertrace_mul_single (M : Matrix I I K) (a b : I) :
    Matrix.supertrace p (M * single a b (1 : K)) = sign K (p b) * M b a := by
  rw [Matrix.supertrace_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_single_apply_same, mul_one, sign]
  · intro c _ hc
    rw [Matrix.mul_single_apply_of_ne (1 : K) a b c c hc M, mul_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

/-- The diagonal matrix units add up to the identity matrix. -/
theorem sum_single_self : ∑ a, single a a (1 : K) = (1 : Matrix I I K) := by
  ext i j
  rw [Matrix.sum_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single i]
    · rw [Matrix.single_apply_same]
    · intro c _ hc
      rw [Matrix.single_apply_of_ne _ _ _ _ _ (fun hh => hc hh.1)]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Matrix.single_apply, if_neg (fun hc => h (hc.1.symm.trans hc.2))]

/-- The sum over the matrix units `E a b` of a bilinear map that depends on the degree, on the
projections of `E a b` and `E b a` to the matrices of supertrace zero along a matrix `θ`, in
terms of the sum on the matrix units themselves. -/
theorem sum_sum_single_sub {M : Type*} [AddCommGroup M] [Module K M] (θ : Matrix I I K)
    (F : ZMod 2 → Matrix I I K →ₗ[K] Matrix I I K →ₗ[K] M) :
    ∑ a, ∑ b, sign K (p b) • F (p a + p b)
        (single a b 1 - Matrix.supertrace p (single a b (1 : K)) • θ)
        (single b a 1 - Matrix.supertrace p (single b a (1 : K)) • θ) =
      (∑ a, ∑ b, sign K (p b) • F (p a + p b) (single a b 1) (single b a 1)) - F 0 1 θ -
        F 0 θ 1 + Matrix.supertrace p (1 : Matrix I I K) • F 0 θ θ := by
  have h00 : ∀ a : I, p a + p a = 0 := fun a => CharTwo.add_self_eq_zero (p a)
  have e : ∀ a b, sign K (p b) • F (p a + p b)
        (single a b 1 - Matrix.supertrace p (single a b (1 : K)) • θ)
        (single b a 1 - Matrix.supertrace p (single b a (1 : K)) • θ) =
      sign K (p b) • F (p a + p b) (single a b 1) (single b a 1) -
        (if a = b then F 0 (single a a 1) θ else 0) -
        (if a = b then F 0 θ (single a a 1) else 0) +
        (if a = b then sign K (p a) • F 0 θ θ else 0) := by
    intro a b
    rw [supertrace_single, supertrace_single]
    by_cases h : a = b
    · subst h
      have hsq : sign K (p a) * sign K (p a) = 1 := sign_mul_self K (p a)
      simp only [if_true, h00, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_sub, smul_smul, hsq, one_smul]
      abel
    · simp only [if_neg h, if_neg (Ne.symm h), zero_smul, sub_zero, add_zero]
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [← LinearMap.sum_apply, ← map_sum, sum_single_self, ← map_sum, sum_single_self,
    ← Finset.sum_smul]
  congr 2
  rw [Matrix.supertrace_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.one_apply_eq, mul_one, sign]

/-- The completeness relation of the matrix units for the supertrace form: a matrix `x` of
supertrace zero is recovered from its pairings with the projections of the matrix units, up to
a multiple of the projection of the identity matrix. -/
theorem sum_supertrace_mul_toKer (θ : Matrix I I K) (hθ : Matrix.supertrace p θ = 1)
    (x : kerStr K p) :
    ∑ a, ∑ b, (sign K (p b) * Matrix.supertrace p
        ((x : Matrix I I K) * ((toKer p θ hθ (single a b 1) : kerStr K p) : Matrix I I K))) •
        toKer p θ hθ (single b a 1) =
      x - Matrix.supertrace p ((x : Matrix I I K) * θ) • toKer p θ hθ 1 := by
  apply Subtype.ext
  have h := sum_sum_single_sub p θ (fun _ : ZMod 2 => (LinearMap.lsmul K (Matrix I I K)) ∘ₗ
    (Matrix.supertrace p ∘ₗ LinearMap.mulLeft K (x : Matrix I I K)))
  simp only [LinearMap.comp_apply, LinearMap.lsmul_apply, LinearMap.mulLeft_apply,
    supertrace_mul_single, smul_smul] at h
  have hx0 : Matrix.supertrace p ((x : Matrix I I K) * 1) = 0 := by
    rw [mul_one]
    exact LinearMap.mem_ker.1 x.2
  have hsum : ∑ a, ∑ b, (sign K (p b) * (sign K (p b) * (x : Matrix I I K) b a)) •
      single b a (1 : K) = (x : Matrix I I K) := by
    have e : ∀ a b, (sign K (p b) * (sign K (p b) * (x : Matrix I I K) b a)) •
        single b a (1 : K) = single b a ((x : Matrix I I K) b a) := by
      intro a b
      rw [← mul_assoc, sign_mul_self, one_mul, Matrix.smul_single, smul_eq_mul, mul_one]
    simp only [e]
    rw [Finset.sum_comm]
    exact (Matrix.matrix_eq_sum_single _).symm
  simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_sub, coe_toKer]
  rw [h, hsum, hx0]
  module

/-- The supercommutator with the identity matrix is zero. -/
theorem adS_one : adS p (1 : Matrix I I K) = 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [coe_adS, superCommutator_one_left]
  rfl

/-- The rung operator on `S ⊗ S` written with the projections of the matrix units to the
matrices of supertrace zero along a matrix `θ` of supertrace one. -/
theorem sum_map_adS_toKer (θ : Matrix I I K) (hθ : Matrix.supertrace p θ = 1)
    (z : kerStr K p ⊗[K] kerStr K p) :
    ∑ a, ∑ b, sign K (p b) • TensorProduct.map
        (adS p (toKer p θ hθ (single a b 1) : kerStr K p) ∘ₗ parS p ^ (p a + p b).val)
        (adS p (toKer p θ hθ (single b a 1) : kerStr K p)) z =
      rungS p z - TensorProduct.map (adS p (toKer p θ hθ 1 : kerStr K p)) (adS p θ) z := by
  let F : ZMod 2 → Matrix I I K →ₗ[K] Matrix I I K →ₗ[K] kerStr K p ⊗[K] kerStr K p :=
    fun k => LinearMap.mk₂ K
      (fun u v => TensorProduct.map (adS p u ∘ₗ parS p ^ k.val) (adS p v) z)
      (fun u u' v => by
        rw [map_add, LinearMap.add_comp, TensorProduct.map_add_left, LinearMap.add_apply])
      (fun c u v => by
        rw [map_smul, LinearMap.smul_comp, TensorProduct.map_smul_left, LinearMap.smul_apply])
      (fun u v v' => by rw [map_add, TensorProduct.map_add_right, LinearMap.add_apply])
      (fun c u v => by rw [map_smul, TensorProduct.map_smul_right, LinearMap.smul_apply])
  have h := sum_sum_single_sub (M := kerStr K p ⊗[K] kerStr K p) p θ F
  simp only [F, LinearMap.mk₂_apply] at h
  have hζ : adS p ((toKer p θ hθ 1 : kerStr K p) : Matrix I I K) =
      (-Matrix.supertrace p (1 : Matrix I I K)) • adS p θ := by
    have e : (1 : Matrix I I K) - Matrix.supertrace p (1 : Matrix I I K) • θ =
        1 + (-Matrix.supertrace p (1 : Matrix I I K)) • θ := by
      rw [neg_smul, sub_eq_add_neg]
    rw [coe_toKer, e, map_add, map_smul, adS_one, zero_add]
  simp only [coe_toKer] at hζ ⊢
  rw [h, hζ, adS_one, LinearMap.zero_comp, TensorProduct.map_zero_left,
    TensorProduct.map_zero_right, LinearMap.zero_apply,
    TensorProduct.map_smul_left, LinearMap.smul_apply, ZMod.val_zero, pow_zero,
    Module.End.one_eq_id, LinearMap.comp_id]
  simp only [rungS, LinearMap.sum_apply, LinearMap.smul_apply]
  module

/-! ### The Killing form -/

/-- The entries of the supercommutator of a matrix with a matrix unit. -/
theorem superCommutator_single_right_apply (y : Matrix I I K) (b a i j : I) :
    superCommutator (parityPart p) y (single b a (1 : K)) i j =
      (if a = j then y i b else 0) -
        (if b = i then sign K ((p i + p a) * (p a + p j)) * y a j else 0) := by
  rw [superCommutator_matrix_apply, Finset.sum_sub_distrib]
  congr 1
  · by_cases h : a = j
    · subst h
      simp [Matrix.single_apply]
    · simp [h]
  · by_cases h : b = i
    · subst h
      simp [Matrix.single_apply, sign_mul]
    · simp [h]

/-- The entry at `(b, a)` of the double supercommutator `[x, [y, E b a]]` with a matrix unit. -/
theorem superCommutator_superCommutator_single_apply (x y : Matrix I I K) (a b : I) :
    superCommutator (parityPart p) x
        (superCommutator (parityPart p) y (single b a (1 : K))) b a =
      (x * y) b b - x b b * y a a - y b b * x a a +
        ∑ c, sign K (p a + p c) * (y a c * x c a) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rw [superCommutator_matrix_apply]
  simp only [superCommutator_single_right_apply, if_true]
  have e : ∀ c, x b c * (y c b -
        (if b = c then sign K ((p c + p a) * (p a + p a)) * y a a else 0)) -
      (-1 : K) ^ ((p b + p c).val * (p c + p a).val) *
        (((if a = c then y b b else 0) - sign K ((p b + p a) * (p a + p c)) * y a c) * x c a) =
      x b c * y c b - (if b = c then x b b * y a a else 0) -
        (if a = c then y b b * x a a else 0) + sign K (p a + p c) * (y a c * x c a) := by
    intro c
    rw [← sign_mul]
    by_cases h1 : b = c <;> by_cases h2 : a = c
    · subst h1
      subst h2
      rcases zmod_two_cases (p a) with ha | ha <;> simp [ha, h11]
    · subst h1
      rcases zmod_two_cases (p a) with ha | ha <;> rcases zmod_two_cases (p b) with hb | hb <;>
        simp [h2, ha, hb, h11] <;> ring
    · subst h2
      rcases zmod_two_cases (p a) with ha | ha <;> rcases zmod_two_cases (p b) with hb | hb <;>
        simp [h1, ha, hb, h11] <;> ring
    · rcases zmod_two_cases (p a) with ha | ha <;> rcases zmod_two_cases (p b) with hb | hb <;>
        rcases zmod_two_cases (p c) with hc | hc <;> simp [h1, h2, ha, hb, hc, h11] <;> ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Matrix.mul_apply]

/-- The Killing form of the general linear Lie superalgebra, as a sum over the matrix units:
`∑ a b, (-1)^|a| str ([x, [y, E b a]] E a b) = 2 δ str (x y) - 2 str x str y`. -/
theorem sum_supertrace_superCommutator_single (x y : Matrix I I K) :
    ∑ a, ∑ b, sign K (p a) * Matrix.supertrace p
        (superCommutator (parityPart p) x
          (superCommutator (parityPart p) y (single b a (1 : K))) * single a b (1 : K)) =
      2 * Matrix.supertrace p (1 : Matrix I I K) * Matrix.supertrace p (x * y) -
        2 * Matrix.supertrace p x * Matrix.supertrace p y := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hD : Matrix.supertrace p (1 : Matrix I I K) = ∑ a, sign K (p a) := by
    rw [Matrix.supertrace_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [Matrix.one_apply_eq, mul_one, sign]
  have hS : ∀ z : Matrix I I K, Matrix.supertrace p z = ∑ a, sign K (p a) * z a a :=
    fun z => Matrix.supertrace_apply p z
  have h1 : ∑ a, ∑ b, sign K (p a) * (sign K (p b) * (x * y) b b) =
      (∑ a, sign K (p a)) * ∑ b, sign K (p b) * (x * y) b b :=
    (Finset.sum_mul_sum _ _ _ _).symm
  have h2 : ∑ a, ∑ b, sign K (p a) * (sign K (p b) * (x b b * y a a)) =
      (∑ a, sign K (p a) * x a a) * ∑ b, sign K (p b) * y b b := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h3 : ∑ a, ∑ b, sign K (p a) * (sign K (p b) * (y b b * x a a)) =
      (∑ a, sign K (p a) * x a a) * ∑ b, sign K (p b) * y b b := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h4 : ∑ a, ∑ b, sign K (p a) *
      (sign K (p b) * ∑ c, sign K (p a + p c) * (y a c * x c a)) =
      (∑ a, sign K (p a)) * ∑ b, sign K (p b) * (x * y) b b := by
    have e4 : ∀ a b, sign K (p a) * (sign K (p b) * ∑ c, sign K (p a + p c) * (y a c * x c a)) =
        sign K (p b) * ∑ c, sign K (p c) * (x c a * y a c) := by
      intro a b
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rcases zmod_two_cases (p a) with ha | ha <;> rcases zmod_two_cases (p c) with hc | hc <;>
        simp [ha, hc, h11, mul_comm]
    simp only [e4, ← Finset.sum_mul, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Finset.mul_sum]
  have e : ∀ a b, sign K (p a) * (sign K (p b) * ((x * y) b b - x b b * y a a - y b b * x a a +
        ∑ c, sign K (p a + p c) * (y a c * x c a))) =
      sign K (p a) * (sign K (p b) * (x * y) b b) -
        sign K (p a) * (sign K (p b) * (x b b * y a a)) -
        sign K (p a) * (sign K (p b) * (y b b * x a a)) +
        sign K (p a) * (sign K (p b) * ∑ c, sign K (p a + p c) * (y a c * x c a)) := by
    intro a b
    ring
  simp only [supertrace_mul_single, superCommutator_superCommutator_single_apply, e,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, h4]
  rw [hD, hS (x * y), hS x, hS y]
  ring

/-- The Killing sum over the projections of the matrix units to the matrices of supertrace zero
along a matrix `θ` of supertrace one. -/
theorem sum_supertrace_superCommutator_toKer (θ : Matrix I I K)
    (hθ : Matrix.supertrace p θ = 1) (x y : Matrix I I K) :
    ∑ a, ∑ b, sign K (p a) * Matrix.supertrace p
        (superCommutator (parityPart p) x (superCommutator (parityPart p) y
            ((toKer p θ hθ (single b a 1) : kerStr K p) : Matrix I I K)) *
          ((toKer p θ hθ (single a b 1) : kerStr K p) : Matrix I I K)) =
      2 * Matrix.supertrace p (1 : Matrix I I K) * Matrix.supertrace p (x * y) -
        2 * Matrix.supertrace p x * Matrix.supertrace p y -
        Matrix.supertrace p (superCommutator (parityPart p) x
            (superCommutator (parityPart p) y θ) *
          ((toKer p θ hθ 1 : kerStr K p) : Matrix I I K)) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let G : Matrix I I K →ₗ[K] Matrix I I K →ₗ[K] K :=
    LinearMap.mk₂ K
      (fun u v => Matrix.supertrace p
        (superCommutator (parityPart p) x (superCommutator (parityPart p) y v) * u))
      (fun u u' v => by rw [mul_add, map_add])
      (fun c u v => by rw [Matrix.mul_smul, map_smul])
      (fun u v v' => by rw [map_add, map_add, add_mul, map_add])
      (fun c u v => by rw [map_smul, map_smul, Matrix.smul_mul, map_smul])
  have hsg : ∀ a b, sign K (p b) * sign K (p a + p b) = sign K (p a) := by
    intro a b
    rcases zmod_two_cases (p a) with ha | ha <;> rcases zmod_two_cases (p b) with hb | hb <;>
      simp [ha, hb, h11]
  have h := sum_sum_single_sub p θ (fun k => sign K k • G)
  simp only [LinearMap.smul_apply, G, LinearMap.mk₂_apply, smul_eq_mul, sign_zero, one_mul,
    ← mul_assoc, hsg] at h
  simp only [coe_toKer]
  rw [h, sum_supertrace_superCommutator_single, mul_one, supertrace_superCommutator,
    superCommutator_one_right, map_zero, zero_mul, map_zero, mul_sub, map_sub, mul_one,
    supertrace_superCommutator, Matrix.mul_smul, map_smul, smul_eq_mul]
  ring

end LieSuper.GlTensor
