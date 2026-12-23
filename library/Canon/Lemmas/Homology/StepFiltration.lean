import Canon.Lemmas.Homology.Subquotient
import Mathlib.LinearAlgebra.Prod
import Mathlib.Data.Rat.Defs

/-!
# A two-dimensional filtered differential module, and criteria for subquotients

The plane `ℚ × ℚ` with the differential `(x, y) ↦ (0, x)` has vanishing homology. Filtered by
a chain `plane ⊇ axis ⊇ 0` whose middle term is repeated `k` times, it gives a spectral sequence
whose only nonzero differential is `d_k`; this is the smallest example in which every page can
be computed by hand. This file sets up the differential, the filtration and a few general
facts on quotients `M / (N ∩ M)` of submodules that are used to compute with it.

## Main definitions

* `FilteredComplex.shiftMap`: the differential `(x, y) ↦ (0, x)`.
* `FilteredComplex.stepFiltration`: the decreasing filtration with a step of length `k`.
-/

namespace Submodule

variable {k V : Type*} [Ring k] [AddCommGroup V] [Module k V]

/-- A quotient `M / (N ∩ M)` is not trivial as soon as some element of `M` is not in `N`. -/
theorem not_subsingleton_subquotient {M N : Submodule k V} {m : V} (hm : m ∈ M) (hn : m ∉ N) :
    ¬ Subsingleton (↥M ⧸ N.submoduleOf M) := by
  intro h
  have h0 : (Submodule.Quotient.mk ⟨m, hm⟩ : ↥M ⧸ N.submoduleOf M) = 0 := Subsingleton.elim _ _
  rw [Submodule.Quotient.mk_eq_zero] at h0
  exact hn h0

/-- A quotient `M / (N ∩ M)` is trivial when `M` is contained in `N`. -/
theorem subsingleton_subquotient_of_le {M N : Submodule k V} (h : M ≤ N) :
    Subsingleton (↥M ⧸ N.submoduleOf M) :=
  subsingleton_subquotient fun _ hw => h hw

/-- Equal numerators and equal denominators give isomorphic quotients `M / (N ∩ M)`. -/
theorem nonempty_subquotient_congr {M M' N N' : Submodule k V} (hM : M = M') (hN : N = N') :
    Nonempty ((↥M ⧸ N.submoduleOf M) ≃ₗ[k] (↥M' ⧸ N'.submoduleOf M')) := by
  subst hM hN
  exact ⟨LinearEquiv.refl _ _⟩

/-- The second isomorphism theorem in the form used for the terms of a spectral sequence: if
`I ≤ Z`, then `Z / ((Z ∩ F) + I)` is isomorphic to `(Z + F) / (I + F)`. -/
theorem nonempty_subquotient_sup_equiv {Z I F : Submodule k V} (hI : I ≤ Z) :
    Nonempty ((↥Z ⧸ ((Z ⊓ F) ⊔ I).submoduleOf Z) ≃ₗ[k]
      (↥(Z ⊔ F) ⧸ (I ⊔ F).submoduleOf (Z ⊔ F))) := by
  have h1 : ((Z ⊓ F) ⊔ I).submoduleOf Z = (Z ⊓ (I ⊔ F)).comap Z.subtype := by
    ext ⟨z, hz⟩
    simp only [submoduleOf, mem_comap, subtype_apply, mem_inf]
    constructor
    · intro h
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.1 h
      exact ⟨hz, mem_sup.2 ⟨v, hv, u, hu.2, add_comm v u⟩⟩
    · rintro ⟨-, h⟩
      obtain ⟨v, hv, u, hu, rfl⟩ := mem_sup.1 h
      have hu' : u ∈ Z := by
        have := Z.sub_mem hz (hI hv)
        simpa using this
      exact mem_sup.2 ⟨u, ⟨hu', hu⟩, v, hv, add_comm u v⟩
  have h2 : Z ⊔ (I ⊔ F) = Z ⊔ F := by
    rw [← sup_assoc, sup_eq_left.2 hI]
  have e1 : (↥Z ⧸ ((Z ⊓ F) ⊔ I).submoduleOf Z) ≃ₗ[k] (↥Z ⧸ (Z ⊓ (I ⊔ F)).comap Z.subtype) :=
    Submodule.quotEquivOfEq _ _ h1
  have e2 := LinearMap.quotientInfEquivSupQuotient Z (I ⊔ F)
  obtain ⟨e3⟩ : Nonempty ((↥(Z ⊔ (I ⊔ F)) ⧸ (I ⊔ F).submoduleOf (Z ⊔ (I ⊔ F))) ≃ₗ[k]
      (↥(Z ⊔ F) ⧸ (I ⊔ F).submoduleOf (Z ⊔ F))) := nonempty_subquotient_congr h2 rfl
  exact ⟨(e1.trans e2).trans e3⟩

end Submodule

namespace FilteredComplex

/-- The endomorphism `(x, y) ↦ (0, x)` of the rational plane. -/
def shiftMap : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ :=
  LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ

/-- The value of `shiftMap`. -/
theorem shiftMap_apply (z : ℚ × ℚ) : shiftMap z = (0, z.1) := rfl

/-- `shiftMap` is a differential. -/
theorem shiftMap_comp_shiftMap : shiftMap ∘ₗ shiftMap = 0 := by
  ext <;> simp [shiftMap]

/-- The decreasing filtration of the rational plane by the whole plane in degrees `≤ 0`, the
second coordinate axis in degrees `1, …, k`, and zero above `k` (for `k ≥ 0`). -/
def stepFiltration (k p : ℤ) : Submodule ℚ (ℚ × ℚ) where
  carrier := {z | (0 < p → z.1 = 0) ∧ (k < p → z.2 = 0)}
  add_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact ⟨fun h => by simp [ha1 h, hb1 h], fun h => by simp [ha2 h, hb2 h]⟩
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨ha1, ha2⟩
    exact ⟨fun h => by simp [ha1 h], fun h => by simp [ha2 h]⟩

/-- Membership in a term of the step filtration. -/
theorem mem_stepFiltration {k p : ℤ} {z : ℚ × ℚ} :
    z ∈ stepFiltration k p ↔ (0 < p → z.1 = 0) ∧ (k < p → z.2 = 0) := Iff.rfl

/-- The step filtration decreases. -/
theorem stepFiltration_antitone (k : ℤ) : Antitone (stepFiltration k) := by
  intro p q hpq z hz
  exact ⟨fun h => hz.1 (lt_of_lt_of_le h hpq), fun h => hz.2 (lt_of_lt_of_le h hpq)⟩

/-- `shiftMap` respects the step filtration when `k ≥ 0`. -/
theorem shiftMap_mem_stepFiltration {k p : ℤ} (hk : 0 ≤ k) {z : ℚ × ℚ}
    (hz : z ∈ stepFiltration k p) : shiftMap z ∈ stepFiltration k p := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  rw [shiftMap_apply]
  exact hz.1 (lt_of_le_of_lt hk h)

end FilteredComplex
