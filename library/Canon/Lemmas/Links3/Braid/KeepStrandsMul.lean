import Canon.Published3.Braid.KeepStrands

/-!
# Products of braids some of whose strands are kept

The strands that are kept of a product `β γ` are those of `β` followed by the strands of `γ` that
start where the kept strands of `β` end.

## Main results

* `Published3.Braid.keepStrands_mul`: the product.
* `Published3.Braid.keepStrands_σ`, `Published3.Braid.keepStrands_σ_inv`: the generators.
-/

open Finset

namespace Published3.Braid

open _root_.Braid BraidGroup Combing

variable {n k : ℕ}

/-- The action of a product. -/
theorem unop_keepHom_mul (β γ : BraidGroup n)
    (x : {S : Finset (Fin n) // S.card = k} × BraidGroup k) :
    (keepHom n k (β * γ)).unop x = (keepHom n k γ).unop ((keepHom n k β).unop x) := by
  rw [map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]

/-- The kept strands end at the places that the permutation of the braid takes to their start. -/
theorem mem_unop_keepHom (β : BraidGroup n) (x : {S : Finset (Fin n) // S.card = k} × BraidGroup k)
    (a : Fin n) : a ∈ ((keepHom n k β).unop x).1.1 ↔ toPerm n β a ∈ x.1.1 := by
  induction β using gen_induction generalizing a with
  | one => simp
  | mul_gen g i hi ih =>
    rw [unop_keepHom_mul, gen_of_lt hi, unop_keepHom_σ]
    change a ∈ movedPlaces _ _ ↔ _
    rw [mem_movedPlaces, ih, map_mul, toPerm, lift_σ, Equiv.Perm.mul_apply]
  | mul_gen_inv g i hi ih =>
    rw [unop_keepHom_mul, gen_of_lt hi, map_inv, MulOpposite.unop_inv, unop_keepHom_σ]
    change a ∈ movedPlaces _ _ ↔ _
    rw [mem_movedPlaces, ih, map_mul, map_inv, toPerm, lift_σ, Equiv.Perm.mul_apply, adjSwap,
      Equiv.swap_inv]

/-- The crossings that are left are appended on the right. -/
theorem unop_keepHom_apply (β : BraidGroup n) (S : {S : Finset (Fin n) // S.card = k})
    (y : BraidGroup k) :
    (keepHom n k β).unop (S, y) =
      (((keepHom n k β).unop (S, 1)).1, y * keepStrands S.1 S.2 β) := by
  refine Prod.ext (Subtype.ext (Finset.ext fun a => ?_)) ?_
  · rw [mem_unop_keepHom, mem_unop_keepHom]
  induction β using gen_induction with
  | one => simp [keepStrands]
  | mul_gen g i hi ih =>
    have h1 : ((keepHom n k g).unop (S, y)).1 = ((keepHom n k g).unop (S, 1)).1 :=
      Subtype.ext (Finset.ext fun a => by rw [mem_unop_keepHom, mem_unop_keepHom])
    rw [keepStrands, unop_keepHom_mul, unop_keepHom_mul, gen_of_lt hi, unop_keepHom_σ]
    change _ * keptCrossing k _ _ = y * (_ * keptCrossing k _ _)
    rw [ih, h1, mul_assoc]
    rfl
  | mul_gen_inv g i hi ih =>
    have h1 : ((keepHom n k g).unop (S, y)).1 = ((keepHom n k g).unop (S, 1)).1 :=
      Subtype.ext (Finset.ext fun a => by rw [mem_unop_keepHom, mem_unop_keepHom])
    rw [keepStrands, unop_keepHom_mul, unop_keepHom_mul, gen_of_lt hi, map_inv,
      MulOpposite.unop_inv, unop_keepHom_σ]
    change _ * (keptCrossing k (movedPlaces _ _) _)⁻¹ =
      y * (_ * (keptCrossing k (movedPlaces _ _) _)⁻¹)
    rw [ih, h1, mul_assoc]
    rfl

/-- The kept strands of a product: those of the second factor start where those of the first one
end. -/
theorem keepStrands_mul {S T : Finset (Fin n)} (hS : S.card = k) (hT : T.card = k)
    (β γ : BraidGroup n) (h : ∀ a, a ∈ T ↔ toPerm n β a ∈ S) :
    keepStrands S hS (β * γ) = keepStrands S hS β * keepStrands T hT γ := by
  have h1 : ((keepHom n k β).unop (⟨S, hS⟩, 1)).1 = ⟨T, hT⟩ :=
    Subtype.ext (Finset.ext fun a => (mem_unop_keepHom β _ a).trans (h a).symm)
  rw [keepStrands, unop_keepHom_mul, unop_keepHom_apply β, one_mul, unop_keepHom_apply γ, h1]

/-- The trivial braid. -/
theorem keepStrands_one {S : Finset (Fin n)} (hS : S.card = k) : keepStrands S hS 1 = 1 := by
  simp [keepStrands]

/-- What is kept of a generator. -/
theorem keepStrands_σ {S : Finset (Fin n)} (hS : S.card = k) (i : Fin (n - 1)) :
    keepStrands S hS (σ i) = keptCrossing k S i := by
  rw [keepStrands, unop_keepHom_σ]
  exact one_mul _

/-- What is kept of the inverse of a generator. -/
theorem keepStrands_σ_inv {S : Finset (Fin n)} (hS : S.card = k) (i : Fin (n - 1)) :
    keepStrands S hS (σ i)⁻¹ = (keptCrossing k (movedPlaces S i) i)⁻¹ := by
  rw [keepStrands, map_inv, MulOpposite.unop_inv, unop_keepHom_σ]
  exact one_mul _

end Published3.Braid
