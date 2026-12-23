import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.BialgHomAntipode
import Canon.RingTheory.HopfAlgebra.TwistedExponent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Elementary properties of the exponent of Etingof and Gelaki

The twisted Sweedler power of index `m + n` is the convolution product of the powers of index `m`
and `n`, the second composed with `S⁻²ᵐ`. So the powers that are trivial are those whose index the
exponent divides.

## Main results

* `Hopf.twistedSweedlerPower_add`, `Hopf.twistedExponent_dvd_iff`.
* `Hopf.orderOf_dvd_twistedExponent`: the orders of group-like elements divide the exponent.
* `Hopf.twistedExponent_tensor`: the exponent of a tensor product is the least common multiple.
* `Hopf.twistedExponent_dvd_of_injective`, `Hopf.twistedExponent_dvd_of_surjective`.
* `Hopf.mul_comm_of_twistedExponent_dvd_two`, `Hopf.isCocomm_of_twistedExponent_dvd_two`.
-/

open Coalgebra HopfAlgebra TensorProduct WithConv

namespace Hopf

variable {R A B : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A] [Semiring B]
  [HopfAlgebra R B] (hA : Function.Bijective (antipode R : A → A))
  (hB : Function.Bijective (antipode R : B → B))

/-- The inverse of the antipode reverses products. -/
theorem symm_antipode_mul (a b : A) :
    (LinearEquiv.ofBijective (antipode R) hA).symm (a * b) =
      (LinearEquiv.ofBijective (antipode R) hA).symm b *
        (LinearEquiv.ofBijective (antipode R) hA).symm a := by
  rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, antipode_mul_antidistrib]
  exact congrArg₂ _ ((LinearEquiv.ofBijective _ hA).apply_symm_apply a).symm
    ((LinearEquiv.ofBijective _ hA).apply_symm_apply b).symm

/-- The even negative powers of the antipode are maps of algebras. -/
theorem exists_algHom_symm_antipode_pow (n : ℕ) :
    ∃ φ : A →ₐ[R] A, φ.toLinearMap =
      ((LinearEquiv.ofBijective (antipode R) hA).symm.toLinearMap : Module.End R A) ^ (2 * n) := by
  have h1 : (LinearEquiv.ofBijective (antipode R) hA).symm (1 : A) = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply, antipode_one]
  let ψ : A →ₐ[R] A := AlgHom.ofLinearMap
    (((LinearEquiv.ofBijective (antipode R) hA).symm.toLinearMap : Module.End R A) ^ 2)
    (by simp [pow_two, h1]) fun a b => by simp [pow_two, symm_antipode_mul]
  refine ⟨ψ ^ n, ?_⟩
  rw [pow_mul]
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; rfl

/-- **Powers of a sum of indices.** -/
theorem twistedSweedlerPower_add (m n : ℕ) :
    toConv (twistedSweedlerPower R A hA (m + n)) = toConv (twistedSweedlerPower R A hA m) *
      toConv ((((LinearEquiv.ofBijective (antipode R) hA).symm.toLinearMap : Module.End R A) ^
        (2 * m)) ∘ₗ twistedSweedlerPower R A hA n) := by
  obtain ⟨φ, hφ⟩ := exists_algHom_symm_antipode_pow hA m
  rw [← hφ]
  induction n with
  | zero =>
    have h : toConv (φ.toLinearMap ∘ₗ twistedSweedlerPower R A hA 0) = 1 :=
      WithConv.ext (LinearMap.ext fun a => φ.commutes (counit (R := R) a))
    rw [h, mul_one, add_zero]
  | succ n ih =>
    rw [← add_assoc, twistedSweedlerPower, twistedSweedlerPower,
      LinearMap.algHom_comp_convMul_distrib, toConv_ofConv, toConv_ofConv, ih, mul_assoc]
    congr 3
    rw [mul_add, pow_add, ← hφ]
    rfl

/-- A composition with an even negative power of the antipode is trivial exactly when the map is. -/
theorem symm_antipode_pow_comp_eq_one_iff (m : ℕ) (f : A →ₗ[R] A) :
    toConv ((((LinearEquiv.ofBijective (antipode R) hA).symm.toLinearMap : Module.End R A) ^
      (2 * m)) ∘ₗ f) = 1 ↔ toConv f = 1 := by
  obtain ⟨φ, hφ⟩ := exists_algHom_symm_antipode_pow hA m
  have hi : Function.Injective φ := by
    convert (LinearEquiv.ofBijective (antipode R) hA).symm.injective.iterate (2 * m) using 1
    funext a
    exact (LinearMap.congr_fun hφ a).trans (Module.End.pow_apply _ _ _)
  rw [← hφ]
  refine ⟨fun h => WithConv.ext (LinearMap.ext fun a => hi ?_),
    fun h => WithConv.ext (LinearMap.ext fun a => ?_)⟩
  · exact (LinearMap.congr_fun (congrArg ofConv h) a).trans (φ.commutes _).symm
  · exact (congrArg φ (LinearMap.congr_fun (congrArg ofConv h) a)).trans (φ.commutes _)

/-- **The trivial powers** are those whose index the exponent divides. -/
theorem twistedExponent_dvd_iff {n : ℕ} :
    twistedExponent R A hA ∣ n ↔
      ∀ a : A, twistedSweedlerPower R A hA n a = counit (R := R) a • (1 : A) := by
  have h1 (n : ℕ) : (∀ a : A, twistedSweedlerPower R A hA n a = counit (R := R) a • (1 : A)) ↔
      toConv (twistedSweedlerPower R A hA n) = 1 :=
    ⟨fun h => WithConv.ext (LinearMap.ext fun a =>
      (h a).trans (Algebra.algebraMap_eq_smul_one _).symm), fun h a =>
      (LinearMap.congr_fun (congrArg ofConv h) a).trans (Algebra.algebraMap_eq_smul_one _)⟩
  have hdef : twistedExponent R A hA =
      sInf {n : ℕ | 0 < n ∧ toConv (twistedSweedlerPower R A hA n) = 1} := by
    simp only [twistedExponent, h1]
  have he : toConv (twistedSweedlerPower R A hA (twistedExponent R A hA)) = 1 := by
    rcases Set.eq_empty_or_nonempty {n : ℕ | 0 < n ∧ toConv (twistedSweedlerPower R A hA n) = 1}
      with h | h
    · rw [hdef, h, Nat.sInf_empty]
      rfl
    · rw [hdef]
      exact (Nat.sInf_mem h).2
  have hmul (q r : ℕ) : toConv (twistedSweedlerPower R A hA (twistedExponent R A hA * q + r)) = 1 ↔
      toConv (twistedSweedlerPower R A hA r) = 1 := by
    induction q with
    | zero => rw [mul_zero, zero_add]
    | succ q ih =>
      rw [mul_add_one, add_comm _ (twistedExponent R A hA), add_assoc, twistedSweedlerPower_add, he,
        one_mul, symm_antipode_pow_comp_eq_one_iff, ih]
  have hmod := hmul (n / twistedExponent R A hA) (n % twistedExponent R A hA)
  rw [Nat.div_add_mod] at hmod
  rw [h1, hmod]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [Nat.mod_eq_zero_of_dvd h]
    rfl
  · by_contra hn
    have hm : n % twistedExponent R A hA ∈
        {n : ℕ | 0 < n ∧ toConv (twistedSweedlerPower R A hA n) = 1} :=
      ⟨Nat.pos_of_ne_zero fun h0 => hn (Nat.dvd_of_mod_eq_zero h0), h⟩
    have hpos : 0 < twistedExponent R A hA := hdef ▸ (Nat.sInf_mem ⟨_, hm⟩).1
    exact (Nat.mod_lt n hpos).not_ge (hdef.le.trans (Nat.sInf_le hm))

/-- The even negative powers of the antipode fix what its square fixes. -/
theorem symm_antipode_pow_apply_eq_self {a : A} (ha : antipode R (antipode R a) = a) (n : ℕ) :
    (((LinearEquiv.ofBijective (antipode R) hA).symm.toLinearMap : Module.End R A) ^ (2 * n)) a =
      a := by
  have h : (((LinearEquiv.ofBijective (antipode R) hA).symm.toLinearMap : Module.End R A) ^ 2) a =
      a := by
    rw [pow_two]
    exact (LinearEquiv.symm_apply_eq _).2 ((LinearEquiv.symm_apply_eq _).2 ha.symm)
  rw [pow_mul, Module.End.pow_apply]
  exact Function.iterate_fixed h n

/-- The twisted powers of a group-like element are its powers. -/
theorem twistedSweedlerPower_groupLike {g : A} (hg : IsGroupLikeElem R g) (n : ℕ) :
    twistedSweedlerPower R A hA n g = g ^ n := by
  induction n with
  | zero =>
    exact (congrArg (algebraMap R A) hg.counit_eq_one).trans ((map_one _).trans (pow_zero g).symm)
  | succ n ih =>
    rw [pow_succ, ← ih]
    refine (congrArg (LinearMap.mul' R A ∘ₗ TensorProduct.map _ _) hg.comul_eq_tmul_self).trans ?_
    exact congrArg (_ * ·) (symm_antipode_pow_apply_eq_self hA hg.antipode_antipode n)

/-- **The order of a group-like element divides the exponent.** -/
theorem orderOf_dvd_twistedExponent {g : A} (hg : IsGroupLikeElem R g) :
    orderOf g ∣ twistedExponent R A hA := by
  rw [orderOf_dvd_iff_pow_eq_one, ← twistedSweedlerPower_groupLike hA hg,
    (twistedExponent_dvd_iff hA).1 dvd_rfl, hg.counit_eq_one, one_smul]

/-- The twisted powers of a tensor product are the tensor products of the twisted powers. -/
theorem twistedSweedlerPower_tensor
    (hAB : Function.Bijective (antipode R : A ⊗[R] B → A ⊗[R] B)) (n : ℕ) :
    twistedSweedlerPower R (A ⊗[R] B) hAB n =
      TensorProduct.map (twistedSweedlerPower R A hA n) (twistedSweedlerPower R B hB n) := by
  have hS : ((LinearEquiv.ofBijective (antipode R) hAB).symm.toLinearMap :
      Module.End R (A ⊗[R] B)) = TensorProduct.map
        (LinearEquiv.ofBijective (antipode R) hA).symm.toLinearMap
        (LinearEquiv.ofBijective (antipode R) hB).symm.toLinearMap := by
    refine TensorProduct.ext' fun a b => (LinearEquiv.symm_apply_eq _).2 ?_
    exact (congrArg₂ (· ⊗ₜ[R] ·) ((LinearEquiv.ofBijective _ hA).apply_symm_apply a)
      ((LinearEquiv.ofBijective _ hB).apply_symm_apply b)).symm
  induction n with
  | zero =>
    refine TensorProduct.ext' fun a b => ?_
    simp [twistedSweedlerPower, Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def,
      ← TensorProduct.smul_tmul', smul_smul, mul_comm]
  | succ n ih =>
    rw [twistedSweedlerPower, ih, hS, TensorProduct.map_pow]
    exact congrArg ofConv TensorProduct.map_convMul_map

/-- **The exponent of a tensor product** is the least common multiple of the exponents. -/
theorem twistedExponent_tensor (hAB : Function.Bijective (antipode R : A ⊗[R] B → A ⊗[R] B)) :
    twistedExponent R (A ⊗[R] B) hAB =
      (twistedExponent R A hA).lcm (twistedExponent R B hB) := by
  have key (n : ℕ) : twistedExponent R (A ⊗[R] B) hAB ∣ n ↔
      (twistedExponent R A hA).lcm (twistedExponent R B hB) ∣ n := by
    rw [Nat.lcm_dvd_iff, twistedExponent_dvd_iff, twistedExponent_dvd_iff, twistedExponent_dvd_iff,
      twistedSweedlerPower_tensor hA hB]
    have hA1 := (twistedSweedlerPower_groupLike hA .one n).trans (one_pow n)
    have hB1 := (twistedSweedlerPower_groupLike hB .one n).trans (one_pow n)
    refine ⟨fun h => ⟨fun a => ?_, fun b => ?_⟩, fun h => ?_⟩
    · simpa [hB1, Algebra.TensorProduct.one_def] using congrArg
        (TensorProduct.rid R A ∘ LinearMap.lTensor A (counit (R := R))) (h (a ⊗ₜ 1))
    · simpa [hA1, Algebra.TensorProduct.one_def] using congrArg
        (TensorProduct.lid R B ∘ LinearMap.rTensor B (counit (R := R))) (h (1 ⊗ₜ b))
    · refine fun x => LinearMap.congr_fun (f := TensorProduct.map _ _)
        (g := (counit (R := R) (A := A ⊗[R] B)).smulRight 1) (TensorProduct.ext' fun a b => ?_) x
      simp [h.1, h.2, Algebra.TensorProduct.one_def, ← TensorProduct.smul_tmul', smul_smul,
        mul_comm]
  exact Nat.dvd_antisymm ((key _).2 dvd_rfl) ((key _).1 dvd_rfl)

/-- Maps of Hopf algebras keep the twisted powers. -/
theorem map_twistedSweedlerPower (f : A →ₐc[R] B) (n : ℕ) (a : A) :
    f (twistedSweedlerPower R A hA n a) = twistedSweedlerPower R B hB n (f a) := by
  have hS (m : ℕ) (a : A) : f ((((LinearEquiv.ofBijective (antipode R) hA).symm.toLinearMap :
      Module.End R A) ^ m) a) =
        (((LinearEquiv.ofBijective (antipode R) hB).symm.toLinearMap : Module.End R B) ^ m)
          (f a) := by
    rw [Module.End.pow_apply, Module.End.pow_apply]
    refine Function.Semiconj.iterate_right (f := f) (fun a => ?_) m a
    refine ((LinearEquiv.symm_apply_eq _).2 ?_).symm
    exact (congrArg f ((LinearEquiv.ofBijective _ hA).apply_symm_apply a)).symm.trans
      (bialgHom_antipode f _)
  suffices h : (f : A →ₐ[R] B).toLinearMap ∘ₗ twistedSweedlerPower R A hA n =
      twistedSweedlerPower R B hB n ∘ₗ (f : A →ₗc[R] B).toLinearMap from LinearMap.congr_fun h a
  induction n with
  | zero =>
    refine LinearMap.ext fun a => ((f : A →ₐ[R] B).commutes _).trans ?_
    exact congrArg (algebraMap R B) (CoalgHomClass.counit_comp_apply f a).symm
  | succ n ih =>
    rw [twistedSweedlerPower, twistedSweedlerPower, LinearMap.algHom_comp_convMul_distrib,
      LinearMap.convMul_comp_coalgHom_distrib, ofConv_toConv, ofConv_toConv, ih]
    congr 3
    exact LinearMap.ext fun a => hS _ a

/-- The exponent of a Hopf subalgebra divides the exponent. -/
theorem twistedExponent_dvd_of_injective (f : A →ₐc[R] B) (hf : Function.Injective f) :
    twistedExponent R A hA ∣ twistedExponent R B hB := by
  refine (twistedExponent_dvd_iff hA).2 fun a => hf ?_
  rw [map_twistedSweedlerPower hA hB, (twistedExponent_dvd_iff hB).1 dvd_rfl, map_smul, map_one,
    CoalgHomClass.counit_comp_apply]

/-- The exponent of a quotient Hopf algebra divides the exponent. -/
theorem twistedExponent_dvd_of_surjective (f : A →ₐc[R] B) (hf : Function.Surjective f) :
    twistedExponent R B hB ∣ twistedExponent R A hA := by
  refine (twistedExponent_dvd_iff hB).2 fun b => ?_
  obtain ⟨a, rfl⟩ := hf b
  rw [← map_twistedSweedlerPower hA hB, (twistedExponent_dvd_iff hA).1 dvd_rfl, map_smul, map_one,
    CoalgHomClass.counit_comp_apply]

/-- If the exponent divides two, the third power of the antipode is the identity. -/
theorem antipode_antipode_antipode_of_twistedExponent_dvd_two (h : twistedExponent R A hA ∣ 2)
    (a : A) : antipode R (antipode R (antipode R a)) = a := by
  have h1 : twistedSweedlerPower R A hA 1 = LinearMap.id := by
    rw [twistedSweedlerPower, twistedSweedlerPower, toConv_ofConv, one_mul]
    rfl
  have h2 : toConv LinearMap.id * toConv
      (((LinearEquiv.ofBijective (antipode R) hA).symm.toLinearMap : Module.End R A) ^ 2) = 1 := by
    rw [← h1]
    exact WithConv.ext (LinearMap.ext fun a => ((twistedExponent_dvd_iff hA).1 h a).trans
      (Algebra.algebraMap_eq_smul_one _).symm)
  have hS : antipode R a = (LinearEquiv.ofBijective (antipode R) hA).symm
      ((LinearEquiv.ofBijective (antipode R) hA).symm a) :=
    LinearMap.congr_fun (congrArg ofConv (left_inv_eq_right_inv LinearMap.antipode_mul_id h2)) a
  rw [hS]
  exact (congrArg (antipode R) ((LinearEquiv.ofBijective _ hA).apply_symm_apply _)).trans
    ((LinearEquiv.ofBijective _ hA).apply_symm_apply a)

/-- **A Hopf algebra of exponent two is commutative.** -/
theorem mul_comm_of_twistedExponent_dvd_two (h : twistedExponent R A hA ∣ 2) (a b : A) :
    a * b = b * a := by
  have hS := antipode_antipode_antipode_of_twistedExponent_dvd_two hA h
  rw [← hS (a * b), antipode_mul_antidistrib, antipode_mul_antidistrib, antipode_mul_antidistrib,
    hS, hS]

/-- **A Hopf algebra of exponent two is cocommutative.** -/
theorem isCocomm_of_twistedExponent_dvd_two (h : twistedExponent R A hA ∣ 2) :
    IsCocomm R A := by
  have hS := antipode_antipode_antipode_of_twistedExponent_dvd_two hA h
  refine ⟨LinearMap.ext fun a => ?_⟩
  have key : TensorProduct.map (antipode R) (antipode R) ∘ₗ TensorProduct.map (antipode R)
      (antipode R) ∘ₗ TensorProduct.map (antipode R) (antipode R) =
      (LinearMap.id : A ⊗[R] A →ₗ[R] A ⊗[R] A) :=
    TensorProduct.ext' fun a b => congrArg₂ (· ⊗ₜ[R] ·) (hS a) (hS b)
  have hc (x : A ⊗[R] A) : TensorProduct.comm R A A
      (TensorProduct.map (antipode R) (antipode R) x) =
      TensorProduct.map (antipode R) (antipode R) (TensorProduct.comm R A A x) :=
    (TensorProduct.map_comm _ _ _).symm
  conv_rhs => rw [← hS a]
  rw [comul_antipode, comul_antipode, comul_antipode, hc, hc, hc, TensorProduct.comm_comm]
  exact (LinearMap.congr_fun key _).symm

end Hopf
