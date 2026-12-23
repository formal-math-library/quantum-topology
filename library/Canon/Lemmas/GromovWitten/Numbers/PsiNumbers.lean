/-
The integrals of the cotangent line classes in genus zero and one.
-/
import Canon.Lemmas.GromovWitten.Numbers.LowGenus

/-!
# Integrals of cotangent line classes in genus zero and one

The case without inserted classes of `GromovWitten.insertedIntegral_eq_of_genus_le_one`.

## Main results

* `GromovWitten.integral_psiProduct_of_genus_le_one`: in genus zero and one the integrals are the
  numbers of Witten and Kontsevich.
-/

open StableMappingClass.Moduli
open Finset

noncomputable section

namespace GromovWitten

variable {M : ModuliIntersectionData.{1}}

/-- The classes zero behave like a Chern character. -/
theorem isHodgeCharacter_zero : IsHodgeCharacter M fun _ _ => 0 where
  forget _ _ _ := map_zero _
  labelGlue _ _ _ _ _ _ _ _ _ _ := by rw [map_zero, map_zero, map_zero, add_zero]
  glueNonsep _ _ _ _ _ := map_zero _

/-- **The integrals of cotangent line classes in genus zero and one**, from `∫ ψ_1 = 1 / 24`. -/
theorem integral_psiProduct_of_genus_le_one (hM : M.IsDeligneMumford) {g n : ℕ} (hg : g ≤ 1)
    (h1 : g = 1 → M.integral 1 1 (M.psiClass 0) = 1 / 24) (h : 2 < 2 * g + n) (k : Fin n → ℕ) :
    M.integral g n (psiProduct M k) = psiNumber g (univ.val.map k) := by
  have := insertedIntegral_eq_of_genus_le_one hM hg (c := 0) (y := fun _ _ _ => 0)
    (fun _ => isHodgeCharacter_zero) (fun _ _ _ _ => map_zero _)
    (fun _ _ _ => ⟨0, (map_zero _).symm⟩) (fun hg _ => h1 hg) (fun _ h => by simp at h) h k
  rwa [insertedIntegral, insertedClass, Multiset.map_zero, Multiset.prod_zero, mul_one,
    coe_prod_evenPsi_pow, hodgeCharNumber_zero] at this

end GromovWitten
