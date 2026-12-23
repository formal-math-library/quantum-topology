import Canon.Lemmas.InfinityCat.PathFibreProduct.SectionFibre

/-!
# Equivalences from trivially fibred path replacements

A map of left fibrations over a quasicategory factors as the constant paths at its values
followed by the projection of its path replacement.  The constant paths are a section of a trivial
fibration, so when the projection is a trivial fibration the map is an equivalence over the base;
`rlp_monomorphisms_fst_id_of_isEquivalenceOver` is the converse.

## Main results

* `InfinityCat.pathFibreProduct.isEquivalenceOver_of_rlp_monomorphisms_fst_id`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

noncomputable section

namespace InfinityCat.pathFibreProduct

variable {B : SSet.{u}} {U V : Over B}

/-- **A map with trivially fibred path replacement is an equivalence over the base.** -/
theorem isEquivalenceOver_of_rlp_monomorphisms_fst_id [Quasicategory B] (g : U ⟶ V)
    (hU : leftFibrations U.hom) (hV : leftFibrations V.hom)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (fst (𝟙 V) g).left) :
    IsEquivalenceOver U.hom V.hom g.left := by
  let W := pathFibreProduct (𝟙 V) g
  let c : U ⟶ W := lift g (𝟙 U) (by simp)
  obtain ⟨hc₁, hc₂, -⟩ := lift_projections (f := 𝟙 V) (g := g) g (𝟙 U) (by simp)
  have hc₁' : c.left ≫ (fst (𝟙 V) g).left = g.left := hc₁
  have hc₂' : c.left ≫ (snd (𝟙 V) g).left = 𝟙 U.left := hc₂
  obtain ⟨τ, -, hτ⟩ := exists_lift_of_rlp_mono h (⊥ : V.left.Subcomplex).ι
    (SSet.Subcomplex.isInitialBot.to W.left) (𝟙 V.left)
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  obtain ⟨H, hH, hH₀, hH₁, -⟩ := LeftStraighten.exists_contraction_of_section h hτ
  obtain ⟨K, hK, hK₀, hK₁, -⟩ :=
    LeftStraighten.exists_contraction_of_section (trivialFibrations_snd_id g hV) hc₂'
  have hτh : τ ≫ W.hom = V.hom := by rw [← Over.w (fst (𝟙 V) g), reassoc_of% hτ]
  refine ⟨Over.w g, τ ≫ (snd (𝟙 V) g).left,
    by rw [Category.assoc, Over.w (snd (𝟙 V) g), hτh], ?_,
    CatTransfer.areNaturallyEquivalentOver_symm (leftFibrations.isCoCartesianFibration hV) ?_⟩
  · refine areNaturallyEquivalentOver_of_overHomotopy (T := U) hU
      (c.left ▷ Δ[1] ≫ H ≫ (snd (𝟙 V) g).left) ?_ ?_ ?_
    · rw [ι₀_comp_assoc, reassoc_of% hH₀, hc₂']
    · rw [ι₁_comp_assoc, reassoc_of% hH₁, reassoc_of% hc₁']
    · rw [Category.assoc, Category.assoc, Over.w (snd (𝟙 V) g), ← Over.w (fst (𝟙 V) g),
        reassoc_of% hH, whiskerRight_fst_assoc, Over.w (fst (𝟙 V) g), Over.w c]
  · refine areNaturallyEquivalentOver_of_overHomotopy (T := V) hV
      (τ ▷ Δ[1] ≫ K ≫ (fst (𝟙 V) g).left) ?_ ?_ ?_
    · rw [ι₀_comp_assoc, reassoc_of% hK₀, hτ]
    · rw [ι₁_comp_assoc, reassoc_of% hK₁]
      simp [hc₁']
    · rw [Category.assoc, Category.assoc, Over.w (fst (𝟙 V) g), ← Over.w (snd (𝟙 V) g),
        reassoc_of% hK, whiskerRight_fst_assoc, Over.w (snd (𝟙 V) g), hτh]

end InfinityCat.pathFibreProduct

end
