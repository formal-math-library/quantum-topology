import Canon.Lemmas.Braid.Arnold.Generators
import Canon.Lemmas.Links3.Braid.ArnoldLift

/-!
# Arnold's algebra represents the families that satisfy Arnold's relations

## Main result

* `Published3.isArnoldFamily_iff_existsUnique_algHom`: the elements of a ring satisfy Arnold's
  relations exactly when they are the images of the generators of Arnold's algebra.
-/

open Braid

namespace Published3

/-- **The universal property of Arnold's algebra.**  The elements `ω i j` of a ring satisfy Arnold's
relations exactly when a homomorphism from Arnold's algebra takes the generators to them, and then
there is only one such homomorphism. -/
theorem isArnoldFamily_iff_existsUnique_algHom {n : ℕ} {A : Type*} [Ring A]
    (ω : Fin n → Fin n → A) :
    IsArnoldFamily ω ↔
      ∃! Φ : ArnoldAlgebra n →ₐ[ℤ] A, ∀ i j, Φ (ArnoldAlgebra.gen i j) = ω i j := by
  refine ⟨fun hω => ⟨hω.lift, hω.lift_gen, fun Ψ hΨ => arnoldAlgebra_algHom_ext fun i j _ =>
    (hΨ i j).trans (hω.lift_gen i j).symm⟩, fun ⟨Φ, hΦ, _⟩ => ?_⟩
  have h := ArnoldAlgebra.gen_isArnoldFamily (n := n)
  obtain rfl : (fun i j => Φ (ArnoldAlgebra.gen i j)) = ω := funext₂ hΦ
  exact
    { symm i j := congrArg Φ (h.symm i j)
      diag i := (congrArg Φ (h.self i)).trans (map_zero Φ)
      sq i j := by rw [← map_mul, h.sq, map_zero]
      anticomm i j k l := by
        rw [← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_left (h.comm i j k l)]
      threeTerm i j k _ _ _ := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add, h.arnold, map_zero] }

end Published3
