import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# The unit of a pulled back adjunction

An adjunction relative to a base pulls back along maps to the base (Lurie, *Higher algebra*,
Proposition 7.3.2.5).  Functors that restrict to the given ones are adjoint, with the restricted
unit.

## Main results

* `FurtherTheory.exists_adjunction_of_isPullback`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FurtherTheory

variable {B B' : SSet.{u}} {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
  {adj : InfinityCat.Adjunction F G} {m : C.obj ⟶ B} {n : D.obj ⟶ B} {g : B' ⟶ B}
  {tC : C'.obj ⟶ C.obj} {m' : C'.obj ⟶ B'} {tD : D'.obj ⟶ D.obj} {n' : D'.obj ⟶ B'}

/-- **The unit of a pulled back adjunction** is the pullback of the unit. -/
theorem exists_adjunction_of_isPullback (h : adj.IsOver m n) (sC : IsPullback tC m' m g)
    (sD : IsPullback tD n' n g) {F' : C' ⟶ D'} {G' : D' ⟶ C'} (hF : F'.hom ≫ tD = tC ≫ F.hom)
    (hF' : F'.hom ≫ n' = m') (hG : G'.hom ≫ tC = tD ≫ G.hom) (hG' : G'.hom ≫ m' = n') :
    ∃ adj' : InfinityCat.Adjunction F' G', adj'.unit ≫ tC = tC ▷ Δ[1] ≫ adj.unit ∧
      adj'.unit ≫ m' = fst _ _ ≫ m' := by
  obtain ⟨-, -, hu, hc, ⟨σ, hσ, hσ₂, hσ₀, hσ₁⟩, τ, hτ, hτ₂, hτ₀, hτ₁⟩ := h
  let η := sC.lift (tC ▷ Δ[1] ≫ adj.unit) (fst _ _ ≫ m')
    (by rw [Category.assoc, hu, whiskerRight_fst_assoc, sC.w, Category.assoc])
  let ε := sD.lift (tD ▷ Δ[1] ≫ adj.counit) (fst _ _ ≫ n')
    (by rw [Category.assoc, hc, whiskerRight_fst_assoc, sD.w, Category.assoc])
  let σ' := sD.lift (tC ▷ Δ[2] ≫ σ) (fst _ _ ≫ m')
    (by rw [Category.assoc, hσ, whiskerRight_fst_assoc, sC.w, Category.assoc])
  let τ' := sC.lift (tD ▷ Δ[2] ≫ τ) (fst _ _ ≫ n')
    (by rw [Category.assoc, hτ, whiskerRight_fst_assoc, sD.w, Category.assoc])
  refine ⟨{
    unit := η
    counit := ε
    ι₀_unit := sC.hom_ext ?_ ?_
    ι₁_unit := sC.hom_ext ?_ ?_
    ι₀_counit := sD.hom_ext ?_ ?_
    ι₁_counit := sD.hom_ext ?_ ?_
    left_triangle := ⟨σ', sD.hom_ext ?_ ?_, sD.hom_ext ?_ ?_, sD.hom_ext ?_ ?_⟩
    right_triangle := ⟨τ', sC.hom_ext ?_ ?_, sC.hom_ext ?_ ?_, sC.hom_ext ?_ ?_⟩ },
    sC.lift_fst _ _ _, sC.lift_snd _ _ _⟩
  all_goals simp only [η, ε, σ', τ', Category.assoc, IsPullback.lift_fst, IsPullback.lift_snd,
    IsPullback.lift_fst_assoc, hF, hF', hG, hG', reassoc_of% hF, reassoc_of% hG, ι₀_comp_assoc,
    ι₁_comp_assoc, ι₀_fst_assoc, ι₁_fst_assoc, adj.ι₀_unit, adj.ι₁_unit, adj.ι₀_counit,
    adj.ι₁_counit, Category.comp_id, Category.id_comp, whiskerLeft_fst_assoc,
    whiskerRight_fst_assoc, ← comp_whiskerRight_assoc]
  · rw [whisker_exchange_assoc, hσ₂]
  · rw [whisker_exchange_assoc, hσ₀, comp_whiskerRight_assoc]
  · rw [whisker_exchange_assoc, hσ₁, whiskerRight_fst_assoc]
  · rw [whisker_exchange_assoc, hτ₂, comp_whiskerRight_assoc]
  · rw [whisker_exchange_assoc, hτ₀]
  · rw [whisker_exchange_assoc, hτ₁, whiskerRight_fst_assoc]

end FurtherTheory
