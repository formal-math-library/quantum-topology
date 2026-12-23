/-
The character given by linking with a torsion class.
-/
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic

/-!
# Characters from a linking pairing

For a finite abelian group with a pairing into `ℚ/ℤ` and a class `x` killed by `s`, linking with
`x` is a character into `ℤ/s`, the only one whose value `j` at `y` has `j / s = l(y, x)`.  It
kills every subgroup to which `x` is orthogonal, and a nonsingular pairing gives every character
in this way.

## Main results

* `FurtherTheory.CassonGordonTau.existsUnique_linkingCharacter`.
* `FurtherTheory.CassonGordonTau.exists_eq_linkingCharacter`.
-/

noncomputable section

namespace FurtherTheory.CassonGordonTau

/-- The residue `j` of `ℤ/s` as the element `j / s` of `ℚ/ℤ`. -/
def fraction (s : ℕ) [NeZero s] : ZMod s →+ AddCircle (1 : ℚ) :=
  ZMod.lift s ⟨zmultiplesHom _ (((s : ℚ)⁻¹ : ℚ) : AddCircle (1 : ℚ)), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne s)), AddCircle.coe_period]⟩

theorem fraction_apply (s : ℕ) [NeZero s] (j : ℤ) :
    fraction s (j : ZMod s) = (((j : ℚ) / s : ℚ) : AddCircle (1 : ℚ)) := by
  rw [fraction, ZMod.lift_coe, zmultiplesHom_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul,
    div_eq_mul_inv]

theorem fraction_injective (s : ℕ) [NeZero s] : Function.Injective (fraction s) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
  rw [fraction_apply, AddCircle.coe_eq_zero_iff] at hx
  obtain ⟨k, hk⟩ := hx
  rw [zsmul_one, eq_div_iff (Nat.cast_ne_zero.2 (NeZero.ne s))] at hk
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd j s).2
    ⟨k, by exact_mod_cast hk.symm.trans (mul_comm _ _)⟩

theorem exists_fraction_eq (s : ℕ) [NeZero s] {u : AddCircle (1 : ℚ)} (hu : s • u = 0) :
    ∃ x, fraction s x = u := by
  induction u using QuotientAddGroup.induction_on with | H q =>
  rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at hu
  obtain ⟨k, hk⟩ := hu
  refine ⟨(k : ZMod s), (fraction_apply s k).trans ?_⟩
  rw [zsmul_one, nsmul_eq_mul] at hk
  congr 1
  rw [hk, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (NeZero.ne s))]

variable {H : Type*} [AddCommGroup H] (hH : ∀ y : H, IsOfFinAddOrder y)
  (l : AddCommGroup.torsion H →+ AddCommGroup.torsion H →+ AddCircle (1 : ℚ))

include hH in
/-- **Linking with `x` is one character into `ℤ/s`**, where `s x = 0`. -/
theorem existsUnique_linkingCharacter {s : ℕ} [NeZero s] {x : AddCommGroup.torsion H}
    (hx : s • x = 0) :
    ∃! χ : H →+ ZMod s, ∀ y : AddCommGroup.torsion H, fraction s (χ y) = l y x := by
  have hmem : ∀ y : AddCommGroup.torsion H, ∃ j, fraction s j = l y x := fun y =>
    exists_fraction_eq s (by rw [← map_nsmul, hx, map_zero])
  choose φ hφ using hmem
  have hadd : ∀ y y', φ (y + y') = φ y + φ y' := fun y y' => fraction_injective s (by
    rw [map_add, hφ, hφ, hφ, map_add, AddMonoidHom.add_apply])
  let χ : H →+ ZMod s := AddMonoidHom.mk' (fun y => φ ⟨y, hH y⟩) fun y y' =>
    hadd ⟨y, hH y⟩ ⟨y', hH y'⟩
  refine ⟨χ, fun y => hφ y, fun χ' hχ' => AddMonoidHom.ext fun y => fraction_injective s ?_⟩
  exact (hχ' ⟨y, hH y⟩).trans (hφ ⟨y, hH y⟩).symm

/-- Linking with a class of an isotropic subgroup kills the subgroup. -/
theorem eq_zero_of_linkingCharacter {s : ℕ} [NeZero s] {x : AddCommGroup.torsion H}
    {χ : H →+ ZMod s} (hχ : ∀ y : AddCommGroup.torsion H, fraction s (χ y) = l y x)
    {P : AddSubgroup (AddCommGroup.torsion H)} (hP : ∀ y ∈ P, l y x = 0) :
    ∀ y ∈ P, χ y = 0 := fun y hy =>
  fraction_injective s (by rw [hχ, hP y hy, map_zero])

/-- With a nonsingular symmetric pairing every character is linking with a class. -/
theorem exists_eq_linkingCharacter (hl : Function.Surjective l) (hsymm : ∀ x y, l x y = l y x)
    {s : ℕ} [NeZero s] (χ : H →+ ZMod s) :
    ∃ x, ∀ y : AddCommGroup.torsion H, fraction s (χ y) = l y x := by
  obtain ⟨x, hx⟩ := hl (((fraction s).comp χ).comp (AddCommGroup.torsion H).subtype)
  exact ⟨x, fun y => by rw [hsymm, hx]; rfl⟩

end FurtherTheory.CassonGordonTau
