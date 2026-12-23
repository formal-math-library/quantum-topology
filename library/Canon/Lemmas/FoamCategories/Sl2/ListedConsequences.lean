/-
The local relations of sl2 foams are the consequences of the relations that the source lists.
-/
import Canon.Lemmas.FurtherTheory.Sl2Foam.Faithful

/-!
# The local relations of foams follow from the list

The local relations of `sl_2` foams are the combinations that evaluate to zero however they are
closed off.  They are the homogeneous consequences of isotopies and of the list of local relations.

## Main result

* `FoamCat.Sl2.localRelation_iff_listed`.
-/

open PresentedBicategory FurtherTheory.Sl2Foam

namespace FoamCat.Sl2

variable {m : ℕ} {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m}

/-- **The local relations are the homogeneous consequences of the listed relations**: of isotopies,
of the ten local relations of the list and of the vanishing of the zero object. -/
theorem localRelation_iff_listed : LocalRelation x u v ρ ↔
    ρ ∈ ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod listedRelations x u v ∧
      ∃ d, ρ ∈ PreCell.homogeneousPart ℤ Gen.degree d := by
  rw [ideal_listedRelations]
  constructor
  · rintro ⟨ρ, hρ, hd, h, rfl⟩
    rw [FurtherTheory.PresentedBaseChange.toRing_int]
    exact ⟨mem_ideal_of_mem (Or.inr (Or.inl ⟨ρ, hρ, hd, h,
      FurtherTheory.PresentedBaseChange.toRing_int ρ⟩)) hρ, hd⟩
  · rintro ⟨h, hd⟩
    let _ := FoamRelations.all (m := m)
    have hρ : ρ ∈ foamCells x u v := ideal_le_cells _ _ _ h
    exact ⟨ρ, hρ, hd, fun s hs => (Colouring.evaluation_eq_zero_iff Colouring.genericVar_ne hρ hs).2
      ((mem_foamIdeal_iff_invisible Colouring.genericVar_ne Colouring.genericVar_add
        (fun _ => Colouring.eq_zero_of_eval₂_genericVar) hρ).1 h s hs),
      FurtherTheory.PresentedBaseChange.toRing_int ρ⟩

end FoamCat.Sl2
