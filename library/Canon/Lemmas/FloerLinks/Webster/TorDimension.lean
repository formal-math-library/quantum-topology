/-
Tor vanishes above the projective dimension.
-/
import Canon.Lemmas.FloerLinks.Webster.TorAcyclic
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Tor above the projective dimension

A module of projective dimension at most `d` has no `Tor` in degrees above `d`, with any right
module.

## Main results

* `FloerLinks.Webster.torVanishes_of_hasProjectiveDimensionLT`
* `FloerLinks.Webster.exists_forall_torVanishes`
-/

noncomputable section

universe u

open CategoryTheory

namespace FloerLinks.Webster

variable {A : Type u} [Ring A]

/-- A module of projective dimension at most `d` has no `Tor_{n + 1}` for `n ≥ d`. -/
theorem torVanishes_of_hasProjectiveDimensionLT {d : ℕ} :
    ∀ (N : Type u) [AddCommGroup N] [Module A N],
      HasProjectiveDimensionLT (ModuleCat.of A N) (d + 1) →
      ∀ (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M], ∀ n, d ≤ n → TorVanishes A M n N := by
  induction d with
  | zero =>
    intro N _ _ hN M _ _ n _
    have : Module.Projective A N :=
      (IsProjective.iff_projective _).2 (projective_iff_hasProjectiveDimensionLT_one.2 hN)
    exact isTorAcyclic_of_projective_right n
  | succ d ih =>
    intro N _ _ hN M _ _ n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hS := LinearMap.shortExact_shortComplexKer (cover_surjective A N)
    exact ih _ ((hS.hasProjectiveDimensionLT_X₃_iff d
      ((IsProjective.iff_projective _).1 inferInstance)).1 hN) M m (by omega)

/-- A module of finite projective dimension has no `Tor` from some degree on. -/
theorem exists_forall_torVanishes (N : Type u) [AddCommGroup N] [Module A N]
    (h : ∃ d, HasProjectiveDimensionLT (ModuleCat.of A N) d) :
    ∃ r, ∀ (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M], ∀ n, r ≤ n → TorVanishes A M n N := by
  obtain ⟨d, hd⟩ := h
  exact ⟨d, torVanishes_of_hasProjectiveDimensionLT N
    (hasProjectiveDimensionLT_of_ge (ModuleCat.of A N) d (d + 1) d.le_succ)⟩

end FloerLinks.Webster

end
