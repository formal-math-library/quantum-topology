import Canon.Lemmas.HigherCat.ContractibleDiagonal

/-!
# Deformations into a part of a simplicial set

If the identity of a simplicial set is joined to a map into a part of it by homotopies that keep
this part, then the part is weakly equivalent to the whole simplicial set.

## Main definitions

* `HigherCat.IsPartHomotopic S f g`: homotopies that keep the part `S` join the maps `f` and `g`.

## Main results

* `HigherCat.isWeakEquivalence_ι_of_isPartHomotopic`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {X : SSet.{u}} (S : X.Subcomplex)

/-- The maps of a simplicial set to itself that take the part `S` to itself. -/
abbrev PartMap : Type u := {f : X ⟶ X // S ≤ S.preimage f}

variable {S}

/-- Homotopies that keep the part `S` join the two maps. -/
def IsPartHomotopic (f g : PartMap S) : Prop :=
  Relation.EqvGen (fun f g : PartMap S => ∃ H : X ⊗ Δ[1] ⟶ X, SSet.ι₀ ≫ H = f.1 ∧
    SSet.ι₁ ≫ H = g.1 ∧ S.preimage (fst X Δ[1]) ≤ S.preimage H) f g

/-- The map of the part. -/
def PartMap.onPart (f : PartMap S) : (S : SSet.{u}) ⟶ S :=
  SSet.Subcomplex.lift (S.ι ≫ f.1) (by
    rintro L _ ⟨x, rfl⟩
    exact f.2 L x.2)

/-- Homotopies that keep a part join the maps and the maps of the part. -/
theorem IsPartHomotopic.mk_eq {f g : PartMap S} (h : IsPartHomotopic f g) :
    HomotopyClass.mk f.1 = HomotopyClass.mk g.1 ∧
      HomotopyClass.mk f.onPart = HomotopyClass.mk g.onPart := by
  induction h with
  | rel f g h =>
    obtain ⟨H, h₀, h₁, hH⟩ := h
    refine ⟨HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds H h₀ h₁),
      HomotopyClass.mk_eq_of_homotopy (homotopyOfEnds
        (SSet.Subcomplex.lift ((S.ι ▷ Δ[1]) ≫ H) ?_) ?_ ?_)⟩
    · rintro L _ ⟨x, rfl⟩
      exact hH L (a := (x.1.1, x.2)) x.1.2
    · refine (cancel_mono S.ι).1 ?_
      exact (SSet.ι₀_comp_assoc _ _).trans (congrArg (S.ι ≫ ·) h₀)
    · refine (cancel_mono S.ι).1 ?_
      exact (SSet.ι₁_comp_assoc _ _).trans (congrArg (S.ι ≫ ·) h₁)
  | refl f => exact ⟨rfl, rfl⟩
  | symm f g _ h => exact ⟨h.1.symm, h.2.symm⟩
  | trans f g k _ _ h h' => exact ⟨h.1.trans h'.1, h.2.trans h'.2⟩

/-- **A part into which the identity deforms, while the part is kept, is weakly equivalent to the
whole simplicial set.** -/
theorem isWeakEquivalence_ι_of_isPartHomotopic {f : PartMap S}
    (h : IsPartHomotopic ⟨𝟙 X, le_rfl⟩ f) (hf : ∀ L x, f.1.app L x ∈ S.obj L) :
    IsWeakEquivalence S.ι := by
  obtain ⟨h₁, h₂⟩ := h.mk_eq
  refine isWeakEquivalence_of_homotopyInverse _ (SSet.Subcomplex.lift f.1 ?_) ?_ h₁.symm
  · rintro L _ ⟨x, rfl⟩
    exact hf L x
  · exact h₂.symm

end HigherCat
