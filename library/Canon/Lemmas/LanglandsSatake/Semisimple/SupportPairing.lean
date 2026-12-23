/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.LanglandsStatement.CompactSupportDeRham

/-!
# Restriction to a closed subset as a pairing

A class restricts to zero on a closed subset exactly if it pairs to zero with all the extensions
of the restriction of its module.

## Main results

* `LanglandsSatake.ofExt_eq_zero_of_forall`, `LanglandsSatake.comp_eq_zero_of_ofExt_eq_zero`.
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement TopologicalSpace Opposite SheafOfModules

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra SheafOfModules.hasExt

section Pairing

variable {k : Type*} [CommRing k] {T : TopCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} [Linear k (SheafOfModules.{u} R)]
  [HasExt (SheafOfModules.{u} R)] {O M : SheafOfModules.{u} R} {Z : Set T} (hZ : IsClosed Z)
  {n : ℕ} {e : ℤ} (a : IntExt O M ((n : ℤ) + e))

/-- The pairing of extensions in integer degrees, at given natural degrees. -/
theorem intExt_comp_eq {O A : SheafOfModules.{u} R} {p q : ℤ} {r : ℕ} (h : p + q = r)
    (a : IntExt O A p) (b : IntExt A O q) (l : { l : ℕ // (l : ℤ) = p })
    (i : { i : ℕ // (i : ℤ) = q }) :
    IntExt.comp (k := k) O A p q r h a b =
      (a l).comp (b i) (show l.1 + i.1 = r by have := l.2; have := i.2; omega) := by
  obtain ⟨l, rfl⟩ := l
  obtain ⟨i, rfl⟩ := i
  simp [IntExt.comp]

/-- A class restricts to zero on a closed subset if it pairs to zero with all the extensions of
the restriction of the module. -/
theorem ofExt_eq_zero_of_forall
    (h : ∀ (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e }) (i : ℕ) (hli : l.1 + i = 2 * n)
      (ψ : Ext ((extendByZero hZ.isLocallyClosed).obj M) O i),
      (a l).comp ((Ext.mk₀ (restrictToClosed M hZ)).comp ψ (zero_add i)) hli = 0) :
    SupportDual.ofExt (k := k) O M hZ n e a = 0 := by
  refine LinearMap.ext fun b => ?_
  change IntExt.comp (k := k) O M ((n : ℤ) + e) ((n : ℤ) - e) (2 * n)
    (by push_cast; ring) a (IntExt.precomp (restrictToClosed M hZ) _ _ b) = 0
  by_cases hpos : 0 ≤ (n : ℤ) + e ∧ 0 ≤ (n : ℤ) - e
  swap
  · simp only [IntExt.comp, LinearMap.mk₂_apply, dif_neg hpos]
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hpos.1
  obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hpos.2
  exact (intExt_comp_eq _ _ _ ⟨l, hl.symm⟩ ⟨i, hi.symm⟩).trans
    (h ⟨l, hl.symm⟩ i (by dsimp only; omega) (b ⟨i, hi.symm⟩))

/-- A class that restricts to zero on a closed subset pairs to zero with all the extensions of
the restriction of the module. -/
theorem comp_eq_zero_of_ofExt_eq_zero (h : SupportDual.ofExt (k := k) O M hZ n e a = 0)
    (l : { l : ℕ // (l : ℤ) = (n : ℤ) + e }) (i : ℕ) (hli : l.1 + i = 2 * n)
    (ψ : Ext ((extendByZero hZ.isLocallyClosed).obj M) O i) :
    (a l).comp ((Ext.mk₀ (restrictToClosed M hZ)).comp ψ (zero_add i)) hli = 0 := by
  let b : IntExt ((extendByZero hZ.isLocallyClosed).obj M) O ((n : ℤ) - e) := fun m =>
    ψ.comp (Ext.mk₀ (𝟙 O)) (show i + 0 = m.1 by have := m.2; have := l.2; omega)
  have hb : b ⟨i, by have := l.2; omega⟩ = ψ := Ext.comp_mk₀_id ψ
  rw [← hb]
  exact (intExt_comp_eq (k := k) (by push_cast; ring) a (IntExt.precomp (k := k) _ _ _ b) l
    ⟨i, by have := l.2; omega⟩).symm.trans (LinearMap.congr_fun h b)

end Pairing

end LanglandsSatake

end
