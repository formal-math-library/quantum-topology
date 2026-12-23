import Canon.Lemmas.FurtherTheory.Faithful.Locus.Relator

/-!
# Second-order jets of special unitary matrices

A family of special unitary matrices through `k` has the form `(1 + D + (D² + C) / 2) k` up to terms
of third order, with `D` and `C` in the Lie algebra.  The triples `(k, D, C)` form a group.  Hence
the jets at the generators of a free group determine the jets at all words.

## Main definitions

* `FurtherTheory.Faithful.Relator.bracket`: the bracket of the Lie algebra of `SU(n)`.
* `FurtherTheory.Faithful.Relator.Jet`: the group of jets.
* `FurtherTheory.Faithful.Relator.wordJet`: the jets at the words.
-/

open Matrix

noncomputable section

namespace FurtherTheory.Faithful.Relator

variable {n : ℕ}

variable (n) in
/-- The bracket of the Lie algebra of `SU(n)`. -/
def bracket : suAlgebra n →ₗ[ℝ] suAlgebra n →ₗ[ℝ] suAlgebra n :=
  LinearMap.mk₂ ℝ (fun X Y => ⟨X.1 * Y.1 - Y.1 * X.1, by
      rw [star_sub, StarMul.star_mul, StarMul.star_mul, X.2.1, Y.2.1]
      noncomm_ring, by
      rw [trace_sub, trace_mul_comm, sub_self]⟩)
    (fun X X' Y => Subtype.ext (by simp only [Submodule.coe_add]; noncomm_ring))
    (fun r X Y => Subtype.ext (by simp [smul_sub]))
    (fun X Y Y' => Subtype.ext (by simp only [Submodule.coe_add]; noncomm_ring))
    (fun r X Y => Subtype.ext (by simp [smul_sub]))

/-- The bracket is the commutator of matrices. -/
theorem coe_bracket (X Y : suAlgebra n) : (bracket n X Y).1 = X.1 * Y.1 - Y.1 * X.1 := rfl

/-- The bracket of a matrix with itself vanishes. -/
theorem bracket_self (X : suAlgebra n) : bracket n X X = 0 := Subtype.ext (sub_self _)

/-- The bracket is antisymmetric. -/
theorem bracket_swap (X Y : suAlgebra n) : bracket n X Y = -bracket n Y X :=
  Subtype.ext (neg_sub _ _).symm

/-- The bracket is invariant under the adjoint representation. -/
theorem bracket_suAd (k : specialUnitaryGroup (Fin n) ℂ) (X Y : suAlgebra n) :
    bracket n (suAd n k X) (suAd n k Y) = suAd n k (bracket n X Y) := by
  have h : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      k.1 * X * star k.1 * (k.1 * Y * star k.1) = k.1 * (X * Y) * star k.1 := fun X Y => by
    simp only [mul_assoc]
    rw [← mul_assoc (star k.1), su_star_mul, one_mul]
  refine Subtype.ext ?_
  rw [coe_bracket, coe_suAd, coe_suAd, coe_suAd, coe_bracket, h, h, mul_sub, sub_mul]

/-- The invariant form moves a bracket to the other side. -/
theorem suForm_bracket (X Y Z : suAlgebra n) :
    suForm n (bracket n X Y) Z = suForm n Y (bracket n Z X) := by
  rw [suForm_apply, suForm_apply, coe_bracket, coe_bracket, sub_mul, mul_sub, trace_sub, trace_sub,
    ← mul_assoc Y.1 X.1, ← mul_assoc Y.1 Z.1, mul_assoc X.1, trace_mul_comm X.1]

variable (n) in
/-- The second-order jets of special unitary matrices: `(k, D, C)` stands for
`(1 + D + (D² + C) / 2) k`. -/
@[ext] structure Jet where
  /-- The value. -/
  val : specialUnitaryGroup (Fin n) ℂ
  /-- The term of first order. -/
  fst : suAlgebra n
  /-- The term of second order beyond the square of the first. -/
  snd : suAlgebra n

namespace Jet

instance : Group (Jet n) where
  mul x y := ⟨x.val * y.val, x.fst + suAd n x.val y.fst,
    x.snd + suAd n x.val y.snd + bracket n x.fst (suAd n x.val y.fst)⟩
  one := ⟨1, 0, 0⟩
  inv x := ⟨x.val⁻¹, -suAd n x.val⁻¹ x.fst, -suAd n x.val⁻¹ x.snd⟩
  mul_assoc x y z := by
    refine Jet.ext (mul_assoc _ _ _) ?_ ?_
    · show x.fst + suAd n x.val y.fst + suAd n (x.val * y.val) z.fst =
        x.fst + suAd n x.val (y.fst + suAd n y.val z.fst)
      rw [map_mul, map_add, add_assoc]
      rfl
    · show x.snd + suAd n x.val y.snd + bracket n x.fst (suAd n x.val y.fst) +
          suAd n (x.val * y.val) z.snd +
          bracket n (x.fst + suAd n x.val y.fst) (suAd n (x.val * y.val) z.fst) =
        x.snd + suAd n x.val (y.snd + suAd n y.val z.snd +
          bracket n y.fst (suAd n y.val z.fst)) +
          bracket n x.fst (suAd n x.val (y.fst + suAd n y.val z.fst))
      simp only [map_mul, Module.End.mul_apply, map_add, LinearMap.add_apply, ← bracket_suAd]
      abel
  one_mul x := Jet.ext (one_mul _) (by
    show 0 + suAd n 1 x.fst = x.fst
    simp) (by
    show 0 + suAd n 1 x.snd + bracket n 0 (suAd n 1 x.fst) = x.snd
    simp)
  mul_one x := Jet.ext (mul_one _) (by
    show x.fst + suAd n x.val 0 = x.fst
    simp) (by
    show x.snd + suAd n x.val 0 + bracket n x.fst (suAd n x.val 0) = x.snd
    simp)
  inv_mul_cancel x := Jet.ext (inv_mul_cancel _) (by
    show -suAd n x.val⁻¹ x.fst + suAd n x.val⁻¹ x.fst = 0
    simp) (by
    show -suAd n x.val⁻¹ x.snd + suAd n x.val⁻¹ x.snd +
      bracket n (-suAd n x.val⁻¹ x.fst) (suAd n x.val⁻¹ x.fst) = 0
    simp [bracket_self])

@[simp] theorem val_mul (x y : Jet n) : (x * y).val = x.val * y.val := rfl

@[simp] theorem fst_mul (x y : Jet n) : (x * y).fst = x.fst + suAd n x.val y.fst := rfl

@[simp] theorem snd_mul (x y : Jet n) : (x * y).snd =
    x.snd + suAd n x.val y.snd + bracket n x.fst (suAd n x.val y.fst) := rfl

@[simp] theorem val_one : (1 : Jet n).val = 1 := rfl

@[simp] theorem fst_one : (1 : Jet n).fst = 0 := rfl

@[simp] theorem snd_one : (1 : Jet n).snd = 0 := rfl

@[simp] theorem val_inv (x : Jet n) : x⁻¹.val = x.val⁻¹ := rfl

@[simp] theorem fst_inv (x : Jet n) : x⁻¹.fst = -suAd n x.val⁻¹ x.fst := rfl

@[simp] theorem snd_inv (x : Jet n) : x⁻¹.snd = -suAd n x.val⁻¹ x.snd := rfl

end Jet

variable {S : Type*}

/-- The jets at the words of a family of special unitary matrices that are moved by the exponentials
of elements of the Lie algebra. -/
def wordJet (a : S → specialUnitaryGroup (Fin n) ℂ) (X : S → suAlgebra n) :
    FreeGroup S →* Jet n :=
  FreeGroup.lift fun s => ⟨a s, X s, 0⟩

/-- The jet at a generator. -/
@[simp] theorem wordJet_of (a : S → specialUnitaryGroup (Fin n) ℂ) (X : S → suAlgebra n) (s : S) :
    wordJet a X (FreeGroup.of s) = ⟨a s, X s, 0⟩ :=
  FreeGroup.lift_apply_of

/-- The value of the jet at a word. -/
@[simp] theorem val_wordJet (a : S → specialUnitaryGroup (Fin n) ℂ) (X : S → suAlgebra n)
    (w : FreeGroup S) : (wordJet a X w).val = FreeGroup.lift a w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of s => simp
  | inv_of s _ => simp
  | mul v w hv hw => simp [hv, hw]

end FurtherTheory.Faithful.Relator
