import Canon.Braid.KimRolfsenOrder
import Canon.Braid.PureCombing
import Canon.Lemmas.Braid.Combing.Increasing

/-!
# Artin's combed normal form of a pure braid

Every pure braid on `m` strands is in exactly one way a product `β_0 β_1 ⋯ β_(m-1)` in which `β_j`
comes from the free group on the strands to the left of the strand `j`. `Braid.incProd` is this
product and `Braid.incForm` reads off its factors; the product is also
`Braid.PureBraidGroup.combedProduct`, and the factors of the inverse braid in the opposite order are
`Braid.PureBraidGroup.combing`.

## Main results

* `Published.Links.IncreasingCombing.incProd_eq`: the two products are equal.
* `Published.Links.IncreasingCombing.incForm_eq_iff`: `Braid.incForm` is the inverse of
  `Braid.PureBraidGroup.combedProduct`.
* `Published.Links.IncreasingCombing.strandHom_incForm`: the factors by
  `Braid.PureBraidGroup.combing`.
-/

namespace Published.Links.IncreasingCombing

open Braid Braid.PureBraidGroup

variable {m : ℕ}

/-- **Artin's product of free factors.** `Braid.incProd` and `Braid.PureBraidGroup.combedProduct`
are the same map from families of elements of the free groups to pure braids. -/
theorem incProd_eq : @incProd = @combedProduct := rfl

/-- **Artin's combed normal form.** `Braid.incForm` is the inverse of
`Braid.PureBraidGroup.combedProduct`: the normal form of a pure braid `β` is `b` exactly when `β` is
the combed product of `b`. -/
theorem incForm_eq_iff (β : ↥(PureBraidGroup m)) (b : (j : Fin m) → FreeGroup (Fin j)) :
    incForm m β = b ↔ combedProduct m b = β :=
  (incForm m).eq_symm_apply.symm.trans eq_comm

/-- Each factor of the normal form of `β` is the inverse of the factor of `β⁻¹` in
`Braid.PureBraidGroup.combing`, whose product has the opposite order. -/
theorem strandHom_incForm (β : ↥(PureBraidGroup m)) (j : Fin m) :
    strandHom m j (incForm m β j) = (PureBraidGroup.combing m β⁻¹ j)⁻¹ := by
  obtain ⟨b, rfl⟩ := (incProd_bijective m).2 β
  have h : (incProd m b)⁻¹ = combProd m fun j => (b j)⁻¹ := by
    rw [incProd, combProd, List.prod_inv_reverse, List.map_map, ← List.map_reverse]
    exact congrArg _ (List.map_congr_left fun j _ => (map_inv _ _).symm)
  rw [incForm_incProd, h, PureBraidGroup.combing, combedForm_combProd, map_inv, inv_inv]

end Published.Links.IncreasingCombing
