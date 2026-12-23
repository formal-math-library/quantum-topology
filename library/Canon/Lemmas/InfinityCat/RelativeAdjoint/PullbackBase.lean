import Canon.Lemmas.InfinityCat.SectionPrecomposition

/-!
# Base change of relative adjunctions

An adjunction relative to a base `B` pulls back along any map `B' ⟶ B` to an adjunction relative
to `B'` (Lurie, *Higher algebra*, Proposition 7.3.2.5).

## Main results

* `InfinityCat.Adjunction.IsOver.exists_of_isPullback`: the adjunction of pullbacks.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {B B' : SSet.{u}} {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
  {adj : Adjunction F G} {m : C.obj ⟶ B} {n : D.obj ⟶ B} {g : B' ⟶ B} {tC : C'.obj ⟶ C.obj}
  {m' : C'.obj ⟶ B'} {tD : D'.obj ⟶ D.obj} {n' : D'.obj ⟶ B'}

/-- **Base change of a relative adjunction.**  The counit is the pullback of the counit. -/
theorem Adjunction.IsOver.exists_of_isPullback (h : adj.IsOver m n)
    (sC : IsPullback tC m' m g) (sD : IsPullback tD n' n g) :
    ∃ (F' : C' ⟶ D') (G' : D' ⟶ C') (adj' : Adjunction F' G'), adj'.IsOver m' n' ∧
      F'.hom ≫ tD = tC ≫ F.hom ∧ G'.hom ≫ tC = tD ≫ G.hom ∧
        adj'.counit ≫ tD = (tD ▷ Δ[1]) ≫ adj.counit := by
  obtain ⟨hF, hG, hu, hc, ⟨σ, hσ, hσ₂, hσ₀, hσ₁⟩, τ, hτ, hτ₂, hτ₀, hτ₁⟩ := h
  let f' : C'.obj ⟶ D'.obj := sD.lift (tC ≫ F.hom) m' (by rw [Category.assoc, hF, sC.w])
  let g' : D'.obj ⟶ C'.obj := sC.lift (tD ≫ G.hom) n' (by rw [Category.assoc, hG, sD.w])
  let η : C'.obj ⊗ Δ[1] ⟶ C'.obj := sC.lift ((tC ▷ Δ[1]) ≫ adj.unit) (fst _ _ ≫ m')
    (by rw [Category.assoc, hu, whiskerRight_fst_assoc, sC.w, Category.assoc])
  let ε : D'.obj ⊗ Δ[1] ⟶ D'.obj := sD.lift ((tD ▷ Δ[1]) ≫ adj.counit) (fst _ _ ≫ n')
    (by rw [Category.assoc, hc, whiskerRight_fst_assoc, sD.w, Category.assoc])
  let σ' : C'.obj ⊗ Δ[2] ⟶ D'.obj := sD.lift ((tC ▷ Δ[2]) ≫ σ) (fst _ _ ≫ m')
    (by rw [Category.assoc, hσ, whiskerRight_fst_assoc, sC.w, Category.assoc])
  let τ' : D'.obj ⊗ Δ[2] ⟶ C'.obj := sC.lift ((tD ▷ Δ[2]) ≫ τ) (fst _ _ ≫ n')
    (by rw [Category.assoc, hτ, whiskerRight_fst_assoc, sD.w, Category.assoc])
  have hσ'2 : (C'.obj ◁ stdSimplex.δ 2) ≫ σ' = η ≫ f' := by
    refine sD.hom_ext ?_ ?_
    · simp only [σ', η, f', Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst_assoc]
      rw [whisker_exchange_assoc, hσ₂]
    · simp [σ', η, f']
  have hσ'0 : (C'.obj ◁ stdSimplex.δ 0) ≫ σ' = (f' ▷ Δ[1]) ≫ ε := by
    refine sD.hom_ext ?_ ?_
    · simp only [σ', ε, f', Category.assoc, IsPullback.lift_fst, ← comp_whiskerRight_assoc]
      rw [whisker_exchange_assoc, hσ₀, ← comp_whiskerRight_assoc]
    · simp [σ', ε, f']
  have hσ'1 : (C'.obj ◁ stdSimplex.δ 1) ≫ σ' = fst _ _ ≫ f' := by
    refine sD.hom_ext ?_ ?_
    · simp only [σ', f', Category.assoc, IsPullback.lift_fst]
      rw [whisker_exchange_assoc, hσ₁, whiskerRight_fst_assoc]
    · simp [σ', f']
  have hτ'2 : (D'.obj ◁ stdSimplex.δ 2) ≫ τ' = (g' ▷ Δ[1]) ≫ η := by
    refine sC.hom_ext ?_ ?_
    · simp only [τ', η, g', Category.assoc, IsPullback.lift_fst, ← comp_whiskerRight_assoc]
      rw [whisker_exchange_assoc, hτ₂, ← comp_whiskerRight_assoc]
    · simp [τ', η, g']
  have hτ'0 : (D'.obj ◁ stdSimplex.δ 0) ≫ τ' = ε ≫ g' := by
    refine sC.hom_ext ?_ ?_
    · simp only [τ', ε, g', Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst_assoc]
      rw [whisker_exchange_assoc, hτ₀]
    · simp [τ', ε, g']
  have hτ'1 : (D'.obj ◁ stdSimplex.δ 1) ≫ τ' = fst _ _ ≫ g' := by
    refine sC.hom_ext ?_ ?_
    · simp only [τ', g', Category.assoc, IsPullback.lift_fst]
      rw [whisker_exchange_assoc, hτ₁, whiskerRight_fst_assoc]
    · simp [τ', g']
  refine ⟨ObjectProperty.homMk f', ObjectProperty.homMk g',
    { unit := η
      counit := ε
      ι₀_unit := ?_
      ι₁_unit := ?_
      ι₀_counit := ?_
      ι₁_counit := ?_
      left_triangle := ⟨σ', hσ'2, hσ'0, hσ'1⟩
      right_triangle := ⟨τ', hτ'2, hτ'0, hτ'1⟩ },
    ⟨sD.lift_snd _ _ _, sC.lift_snd _ _ _, sC.lift_snd _ _ _, sD.lift_snd _ _ _,
      ⟨σ', sD.lift_snd _ _ _, hσ'2, hσ'0, hσ'1⟩, τ', sC.lift_snd _ _ _, hτ'2, hτ'0, hτ'1⟩,
    sD.lift_fst _ _ _, sC.lift_fst _ _ _, sD.lift_fst _ _ _⟩
  · refine sC.hom_ext ?_ ?_
    · simp [η, ι₀_comp_assoc, adj.ι₀_unit]
    · simp [η, ι₀_fst_assoc]
  · refine sC.hom_ext ?_ ?_
    · simp only [η, f', g', ObjectProperty.homMk_hom, Category.assoc, IsPullback.lift_fst]
      rw [ι₁_comp_assoc, adj.ι₁_unit, IsPullback.lift_fst_assoc, Category.assoc]
    · simp [η, f', g', ι₁_fst_assoc]
  · refine sD.hom_ext ?_ ?_
    · simp only [ε, f', g', ObjectProperty.homMk_hom, Category.assoc, IsPullback.lift_fst]
      rw [ι₀_comp_assoc, adj.ι₀_counit, IsPullback.lift_fst_assoc, Category.assoc]
    · simp [ε, f', g', ι₀_fst_assoc]
  · refine sD.hom_ext ?_ ?_
    · simp [ε, ι₁_comp_assoc, adj.ι₁_counit]
    · simp [ε, ι₁_fst_assoc]

end InfinityCat
