/-
A half of the Kirby colour depends on the winding number only through its parity.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ColouredStages
import Mathlib.CategoryTheory.Filtered.Final

/-!
# Parity of the halves of the Kirby colour

Leaving out the first term of the system of `ω_m` gives the system of `ω_(m + 2)`, so the two
colours are isomorphic.

## Main results

* `FoamCat.nonempty_kirbyColourPart_add_two`: `ω_(m + 2) ≅ ω_m`.
* `FoamCat.nonempty_kirbyColourPart_mod_two`: `ω_m ≅ ω_(m % 2)`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace FoamCat

variable {k : Type} [Field k] [CharZero k]

/-- Leaving out the first index. -/
def shiftIndex : ℕ ⥤ ℕ :=
  Monotone.functor (f := fun i : ℕ => i + 1) fun _ _ h => Nat.add_le_add_right h 1

/-- Leaving out the first index is final. -/
instance : shiftIndex.Final :=
  Functor.final_of_exists_of_isFiltered _ (fun d => ⟨d, ⟨homOfLE (Nat.le_succ d)⟩⟩)
    fun {_ c} _ _ => ⟨c, 𝟙 c, Subsingleton.elim _ _⟩

/-- The maps `U` at renamed numbers of strands. -/
theorem symPowerStep_cast {n n' : ℕ} (h : n = n') (p : -((n : ℕ) : ℤ) - -((n + 2 : ℕ) : ℤ) = 2)
    (p' : -((n' : ℕ) : ℤ) - -((n' + 2 : ℕ) : ℤ) = 2)
    (e₁ : symPower k (-(n : ℤ)) n = symPower k (-(n' : ℤ)) n')
    (e₂ : symPower k (-((n + 2 : ℕ) : ℤ)) (n + 2) = symPower k (-((n' + 2 : ℕ) : ℤ)) (n' + 2)) :
    symPowerStep n p ≫ eqToHom e₂ = eqToHom e₁ ≫ symPowerStep n' p' := by
  subst h
  simp

variable (k)

/-- The system of `ω_(m + 2)` is that of `ω_m` without its first term. -/
theorem nonempty_kirbySystem_shift (m : ℕ) :
    Nonempty (shiftIndex ⋙ kirbySystem k m ≅ kirbySystem k (m + 2)) := by
  let e : ∀ i, (shiftIndex ⋙ kirbySystem k m).obj i ≅ (kirbySystem k (m + 2)).obj i := fun i =>
    eqToIso (congrArg (fun n : ℕ => symPower k (-(n : ℤ)) n)
      (show m + 2 * (i + 1) = m + 2 + 2 * i by omega))
  let η : shiftIndex ⋙ kirbySystem k m ⟶ kirbySystem k (m + 2) :=
    NatTrans.ofSequence (fun i => (e i).hom) fun i => by
      refine (congrArg (CategoryStruct.comp · _)
        (kirbySystem_map_succ m (i + 1) (by push_cast; ring))).trans
          (Eq.trans ?_ (congrArg (CategoryStruct.comp _)
            (kirbySystem_map_succ (m + 2) i (by push_cast; ring))).symm)
      have h : m + 2 * (i + 1) = m + 2 + 2 * i := by omega
      exact symPowerStep_cast h (by push_cast; ring) (by push_cast; ring)
        (congrArg (fun n : ℕ => symPower k (-(n : ℤ)) n) h)
        (congrArg (fun n : ℕ => symPower k (-((n + 2 : ℕ) : ℤ)) (n + 2)) h)
  have : ∀ i, IsIso (η.app i) := fun i => inferInstanceAs (IsIso (e i).hom)
  have := NatIso.isIso_of_isIso_app η
  exact ⟨asIso η⟩

/-- **Parity**: `ω_(m + 2) ≅ ω_m`. -/
theorem nonempty_kirbyColourPart_add_two (m : ℕ) :
    Nonempty (kirbyColourPart k (m + 2) ≅ kirbyColourPart k m) := by
  obtain ⟨e⟩ := nonempty_kirbySystem_shift k m
  exact ⟨(HasColimit.isoOfNatIso (Functor.isoWhiskerRight e Ind.yoneda)).symm ≪≫
    Functor.Final.colimitIso shiftIndex (kirbySystem k m ⋙ Ind.yoneda)⟩

/-- `ω_m` is the half of the parity of `m`. -/
theorem nonempty_kirbyColourPart_mod_two :
    ∀ m : ℕ, Nonempty (kirbyColourPart k m ≅ kirbyColourPart k (m % 2))
  | 0 => ⟨Iso.refl _⟩
  | 1 => ⟨Iso.refl _⟩
  | m + 2 => by
    obtain ⟨e⟩ := nonempty_kirbyColourPart_add_two k m
    obtain ⟨f⟩ := nonempty_kirbyColourPart_mod_two m
    rw [Nat.add_mod_right]
    exact ⟨e ≪≫ f⟩

end FoamCat

end
