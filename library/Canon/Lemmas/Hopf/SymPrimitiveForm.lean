/-
Linear forms on the symmetric algebra obeying the Leibniz rule at the counit.
-/
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra

/-!
# Leibniz forms on the symmetric algebra

The symmetric algebra `S(M)` is a bialgebra with primitive generators; its counit `ε` kills the
generators.  A linear form `a` on `S(M)` obeys the Leibniz rule at the counit when
`a(xy) = a(x) ε(y) + ε(x) a(y)`.  Every linear form `f` on `M` extends to such a form
`SymmetricAlgebra.derivAt f`, the derivative at the origin in the direction `f`; and a form
obeying the rule is supported on the words of length one: it vanishes on the scalars and on the
powers `(range ι) ^ m`, `m ≥ 2`.
-/

namespace SymmetricAlgebra

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The algebra map `S(M) → R ⊕ R ε`, `ε² = 0`, sending a generator `v` to `f(v) ε`. -/
noncomputable def toDualNumber (f : Module.Dual R M) :
    SymmetricAlgebra R M →ₐ[R] TrivSqZeroExt R R :=
  lift (TrivSqZeroExt.inrHom R R ∘ₗ f)

/-- The linear form on `S(M)` that extends the form `f` on the generators and obeys the Leibniz
rule at the counit: the `ε`-coefficient of `SymmetricAlgebra.toDualNumber f`. -/
noncomputable def derivAt (f : Module.Dual R M) : Module.Dual R (SymmetricAlgebra R M) :=
  TrivSqZeroExt.sndHom R R ∘ₗ (toDualNumber f).toLinearMap

/-- The value of `derivAt f` at `x` is the `ε`-coefficient of `toDualNumber f x`. -/
theorem derivAt_apply (f : Module.Dual R M) (x : SymmetricAlgebra R M) :
    derivAt f x = (toDualNumber f x).snd :=
  rfl

/-- The constant coefficient of `SymmetricAlgebra.toDualNumber f` is the counit. -/
theorem fst_toDualNumber (f : Module.Dual R M) (x : SymmetricAlgebra R M) :
    (toDualNumber f x).fst = Coalgebra.counit (R := R) x := by
  have h : (TrivSqZeroExt.fstHom R R R).comp (toDualNumber f) = algebraMapInv := by
    refine algHom_ext (LinearMap.ext fun v => ?_)
    change ((toDualNumber f) (ι R M v)).fst = algebraMapInv (ι R M v)
    rw [toDualNumber, lift_ι_apply, algebraMapInv_ι, LinearMap.comp_apply,
      TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.fst_inr]
  exact congrArg (fun g : SymmetricAlgebra R M →ₐ[R] R => g x) h

/-- On a generator, `SymmetricAlgebra.derivAt f` is `f`. -/
@[simp]
theorem derivAt_ι (f : Module.Dual R M) (v : M) : derivAt f (ι R M v) = f v := by
  simp only [derivAt_apply, toDualNumber, lift_ι_apply, LinearMap.comp_apply,
    TrivSqZeroExt.inrHom_apply, TrivSqZeroExt.snd_inr]

/-- The Leibniz rule at the counit for `SymmetricAlgebra.derivAt f`. -/
theorem derivAt_mul (f : Module.Dual R M) (x y : SymmetricAlgebra R M) :
    derivAt f (x * y) = derivAt f x * Coalgebra.counit (R := R) y +
      Coalgebra.counit (R := R) x * derivAt f y := by
  simp only [derivAt_apply, map_mul, TrivSqZeroExt.snd_mul, fst_toDualNumber, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  ring

/-- The counit of `S(M)` vanishes on the words of positive length. -/
theorem counit_eq_zero_of_mem_pow {m : ℕ} (hm : m ≠ 0) {x : SymmetricAlgebra R M}
    (hx : x ∈ LinearMap.range (ι R M) ^ m) : Coalgebra.counit (R := R) x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [pow_succ'] at hx
  refine Submodule.mul_induction_on hx (fun u hu w _ => ?_) (fun u w hu hw => ?_)
  · obtain ⟨v, rfl⟩ := hu
    rw [Bialgebra.counit_mul, counit_ι, zero_mul]
  · rw [map_add, hu, hw, add_zero]

/-- A linear form obeying the Leibniz rule at the counit vanishes at `1`. -/
theorem apply_one_of_leibniz {a : Module.Dual R (SymmetricAlgebra R M)}
    (ha : ∀ x y, a (x * y) = a x * Coalgebra.counit (R := R) y +
      Coalgebra.counit (R := R) x * a y) : a 1 = 0 := by
  have h := ha 1 1
  rw [mul_one, Bialgebra.counit_one, mul_one, one_mul] at h
  exact left_eq_add.mp h

/-- A linear form obeying the Leibniz rule at the counit vanishes on the words of length at
least two, and on the scalars: it is supported on the words of length one. -/
theorem apply_eq_zero_of_leibniz {a : Module.Dual R (SymmetricAlgebra R M)}
    (ha : ∀ x y, a (x * y) = a x * Coalgebra.counit (R := R) y +
      Coalgebra.counit (R := R) x * a y) {m : ℕ} (hm : m ≠ 1) {x : SymmetricAlgebra R M}
    (hx : x ∈ LinearMap.range (ι R M) ^ m) : a x = 0 := by
  rcases m with _ | _ | j
  · rw [pow_zero, Submodule.mem_one] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [Algebra.algebraMap_eq_smul_one, map_smul, apply_one_of_leibniz ha, smul_zero]
  · exact absurd rfl hm
  · rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun u hu w hw => ?_) (fun u w hu hw => ?_)
    · obtain ⟨v, rfl⟩ := hu
      rw [ha, counit_ι, zero_mul, add_zero, counit_eq_zero_of_mem_pow (Nat.succ_ne_zero j) hw,
        mul_zero]
    · rw [map_add, hu, hw, add_zero]

/-- The words of all lengths span the symmetric algebra. -/
theorem iSup_pow_range_ι : ⨆ m : ℕ, LinearMap.range (ι R M) ^ m = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  clear * - x
  induction x using SymmetricAlgebra.induction with
  | algebraMap r =>
    refine Submodule.mem_iSup_of_mem 0 ?_
    rw [pow_zero, Submodule.mem_one]
    exact ⟨r, rfl⟩
  | ι v =>
    refine Submodule.mem_iSup_of_mem 1 ?_
    rw [pow_one]
    exact LinearMap.mem_range_self _ v
  | mul x y hx hy =>
    have h : (⨆ m : ℕ, LinearMap.range (ι R M) ^ m) * (⨆ m : ℕ, LinearMap.range (ι R M) ^ m) ≤
        ⨆ m : ℕ, LinearMap.range (ι R M) ^ m := by
      rw [Submodule.iSup_mul]
      refine iSup_le fun i => ?_
      rw [Submodule.mul_iSup]
      refine iSup_le fun j => ?_
      rw [← pow_add]
      exact le_iSup (fun m : ℕ => LinearMap.range (ι R M) ^ m) (i + j)
    exact h (Submodule.mul_mem_mul hx hy)
  | add x y hx hy => exact add_mem hx hy

/-- A linear form on `S(M)` vanishing on the words of every length is zero. -/
theorem eq_zero_of_forall_pow {a : Module.Dual R (SymmetricAlgebra R M)}
    (ha : ∀ m : ℕ, ∀ x ∈ LinearMap.range (ι R M) ^ m, a x = 0) : a = 0 := by
  have h : (⊤ : Submodule R (SymmetricAlgebra R M)) ≤ LinearMap.ker a := by
    rw [← iSup_pow_range_ι]
    exact iSup_le fun m x hx => ha m x hx
  exact LinearMap.ext fun x => h Submodule.mem_top

end SymmetricAlgebra
