/-
The spins of the twisted doubles of the finite cyclic groups.
-/
import Canon.Lemmas.FurtherTheory.CrossedTwist.Example
import Canon.Lemmas.FurtherNotions.EquivariantSpin

/-!
# The spins of the twisted doubles of `ℤ/n`

The lines of `ℤ/n` with trivial associativity constraint extend vector spaces. The equivariant
objects of their twist by the carry cocycle of an `n`th root of unity `ζ` are the objects of the
twisted double of `ℤ/n`.

* `FurtherNotions.TwistedDouble.exists_selfBraiding_twist_iff`: the spins on one simple object of an
  extension by `ℤ/n` after the twist.
* `FurtherNotions.TwistedDouble.exists_selfBraiding_lines_iff`: those of the twisted double.
* `FurtherNotions.TwistedDouble.exists_root_iff_exp`: these numbers for `ζ = exp (2πi p / n)`.
-/

noncomputable section

namespace FurtherNotions.TwistedDouble

open CategoryTheory MonoidalCategory groupCohomology TensorCat FurtherTheory.CrossedTwist
open EquivariantSpin

universe w v u

section Twist

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {n : ℕ} [NeZero n] (E : BraidedGCrossedExtension k (Multiplicative (ZMod n)) C.carrier)
  {ζ : kˣ} (hζ : ζ ^ n = 1)

/-- The twist of an extension by the carry cocycle of `ζ`. -/
abbrev twist : BraidedGCrossedExtension k (Multiplicative (ZMod n)) C.carrier :=
  E.cocycleTwist _ (isNormalizedMulCocycle₃_carryCocycle₃ hζ)

/-- **The spins on one object after the twist.** If a simple object of degree `a` carries an
equivariant structure of spin `θ₀`, the spins of the equivariant structures on it after the twist
by the carry cocycle of `ζ` are the `t ^ a * θ₀` with `t ^ n = ζ ^ (-a)`. -/
theorem exists_selfBraiding_twist_iff [IsAlgClosed k] {a : ZMod n}
    (Y₀ : Equivariant E.total.crossed.action)
    (hY₀ : E.total.crossed.grading.component (Multiplicative.ofAdd a) Y₀.obj) [Simple Y₀.obj]
    {θ₀ : k} (h₀ : selfBraiding E.total.crossed Y₀ = θ₀ • 𝟙 (Y₀.obj ⊗ Y₀.obj)) (θ : k) :
    (∃ Y : Equivariant (twist E hζ).total.crossed.action,
      Nonempty (@Iso E.total.carrier _ Y₀.obj Y.obj) ∧
        selfBraiding (twist E hζ).total.crossed Y = θ • 𝟙 (Y.obj ⊗ Y.obj)) ↔
      ∃ t : kˣ, t ^ n * ζ ^ a.val = 1 ∧ θ = ((t ^ a.val : kˣ) : k) * θ₀ :=
  letI : DecidableEq (Multiplicative (ZMod n)) := fun _ _ => Classical.propDecidable _
  exists_selfBraiding_carryTwist_iff E hζ Y₀ hY₀ h₀ θ

end Twist

section Lines

attribute [local instance] VecG.pointBraided

variable {n : ℕ} [NeZero n]

variable (n) in
/-- The lines of `ℤ/n`, an extension of vector spaces. -/
abbrev lines : BraidedGCrossedExtension ℂ (Multiplicative (ZMod n)) VecG.pointCat.carrier :=
  (VecG.bicharacterExtension 1).extension

/-- The line of degree `a` with trivial charge. -/
def flux (a : ZMod n) : Equivariant (lines n).total.crossed.action where
  obj := VecG.single ℂ _ (Multiplicative.ofAdd a)
  u _ := Iso.refl _
  comm _ _ := rfl

/-- Its spin is `1`. -/
theorem selfBraiding_flux (a : ZMod n) :
    selfBraiding (lines n).total.crossed (flux a) = (1 : ℂ) • 𝟙 ((flux a).obj ⊗ (flux a).obj) := by
  rw [selfBraiding_eq _ (flux a) (g := Multiplicative.ofAdd a) fun _ => rfl]
  refine (congrArg (_ ≫ ·) (id_whiskerRight _ _)).trans ((Category.comp_id _).trans ?_)
  exact VecG.braiding_single_self (mulAbelianCocycles₃.ofBicharacter
    (fun a b => (1 : Multiplicative (ZMod n) →* Multiplicative (ZMod n) →* ℂˣ) a b)
    (fun a b d => by simp) (fun a b d => by simp)) (Multiplicative.ofAdd a)

variable {ζ : ℂˣ} (hζ : ζ ^ n = 1)

/-- **The spins of the twisted double.** The spins on the line of degree `a` after the twist by the
carry cocycle of `ζ` are the `a`th powers of the `n`th roots of `ζ ^ (-a)`. -/
theorem exists_selfBraiding_lines_iff (a : ZMod n) (θ : ℂ) :
    (∃ Y : Equivariant (twist (lines n) hζ).total.crossed.action,
      Nonempty (@Iso (lines n).total.carrier _ (flux a).obj Y.obj) ∧
        selfBraiding (twist (lines n) hζ).total.crossed Y = θ • 𝟙 (Y.obj ⊗ Y.obj)) ↔
      ∃ t : ℂˣ, t ^ n * ζ ^ a.val = 1 ∧ θ = ((t ^ a.val : ℂˣ) : ℂ) := by
  have : Simple (flux a).obj := VecG.single_simple (k := ℂ) (Multiplicative.ofAdd a)
  simpa using exists_selfBraiding_twist_iff (lines n) hζ (flux a) (fun _ => rfl)
    (selfBraiding_flux a) θ

open Complex in
/-- The `a`th powers of the `n`th roots of `ζ ^ (-a)` for `ζ = exp (2πi p / n)`. -/
theorem exists_root_iff_exp {p : ℤ} (hp : (ζ : ℂ) = exp (2 * Real.pi * I * p / n)) (a : ℕ)
    (θ : ℂ) : (∃ t : ℂˣ, t ^ n * ζ ^ a = 1 ∧ θ = ((t ^ a : ℂˣ) : ℂ)) ↔
      ∃ m : ℕ, θ = exp (-(2 * Real.pi * I * p * a ^ 2 / n ^ 2)) *
        exp (2 * Real.pi * I * m * a / n) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  let t₀ : ℂˣ := Units.mk0 (exp (-(2 * Real.pi * I * p * a / n ^ 2))) (exp_ne_zero _)
  have h₀ : t₀ ^ n * ζ ^ a = 1 := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hp, Units.val_mk0,
      ← exp_nat_mul, ← exp_nat_mul, ← exp_add, Units.val_one, ← exp_zero]
    congr 1
    field_simp
    ring
  have h (m : ℕ) {s : ℂˣ} (hs : exp (2 * Real.pi * I * (m / n)) = s) :
      (((t₀ * s) ^ a : ℂˣ) : ℂ) = exp (-(2 * Real.pi * I * p * a ^ 2 / n ^ 2)) *
        exp (2 * Real.pi * I * m * a / n) := by
    rw [Units.val_pow_eq_pow_val, Units.val_mul, ← hs, Units.val_mk0, mul_pow, ← exp_nat_mul,
      ← exp_nat_mul]
    congr 2 <;> ring
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hr : t₀⁻¹ * t ∈ rootsOfUnity n ℂ := by
      rw [_root_.mem_rootsOfUnity, mul_pow, inv_pow, inv_mul_eq_one]
      exact mul_right_cancel (h₀.trans ht.symm)
    obtain ⟨m, -, hm⟩ := (Complex.mem_rootsOfUnity n _).1 hr
    exact ⟨m, by rw [← h m hm, mul_inv_cancel_left]⟩
  · rintro ⟨m, rfl⟩
    let s : ℂˣ := Units.mk0 (exp (2 * Real.pi * I * (m / n))) (exp_ne_zero _)
    refine ⟨t₀ * s, ?_, (h m rfl).symm⟩
    have hs : s ^ n = 1 := by
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← exp_nat_mul, Units.val_one]
      exact exp_eq_one_iff.2 ⟨m, by field_simp; norm_cast⟩
    rw [mul_pow, hs, mul_one, h₀]

end Lines

end FurtherNotions.TwistedDouble

end
