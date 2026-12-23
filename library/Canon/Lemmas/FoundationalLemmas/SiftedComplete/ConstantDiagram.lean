import Canon.Lemmas.FoundationalLemmas.Sifted.Contractible
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.CofinalRestriction
import Canon.Lemmas.InfinityCat.EdgeColimit

/-!
# Constant diagrams on sifted shapes

A sifted simplicial set is weakly contractible, so its map to the point is cofinal.  As colimit
cocones restrict along cofinal maps, the constant cocone under a constant diagram of sifted shape
is a colimit cocone (Lurie, *Higher topos theory*, Proposition 4.1.1.8 and Corollary 4.4.4.10).

## Main results

* `FoundationalLemmas.isCofinal_toPoint_of_isSifted`: the map to the point is cofinal.
* `FoundationalLemmas.isColimitCocone_const_of_isSifted`: the constant cocone.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite
open InfinityCat HigherCat

noncomputable section

namespace FoundationalLemmas

variable {K E : SSet.{u}} [Quasicategory E]

omit [Quasicategory E] in
/-- The map from a sifted simplicial set to the point is cofinal. -/
theorem isCofinal_toPoint_of_isSifted (hK : IsSifted K) (p : K ⟶ Δ[0]) : IsCofinal p := by
  intro Q q hq
  obtain ⟨v⟩ := hK.1
  let j : (Δ[0] : SSet.{u}) ⟶ K := SSet.const v
  have hj : j ≫ p = 𝟙 (Δ[0] : SSet.{u}) := stdSimplex.isTerminalObj₀.hom_ext _ _
  let g := mapOver.precomp j hj q
  have hQ : SSet.KanComplex Q := by
    have := Cofinal.kanComplex_mapOver hq (𝟙 (Δ[0] : SSet.{u}))
    let a : mapOver (𝟙 (Δ[0] : SSet.{u})) q ⟶ Q :=
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ mapOver.ev _ q
    let b : Q ⟶ mapOver (𝟙 (Δ[0] : SSet.{u})) q :=
      mapOver.curry _ q (snd _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    have hba : b ≫ a = 𝟙 Q := by
      simp only [a, b, comp_lift_assoc, comp_const, Category.comp_id]
      rw [← Category.id_comp (mapOver.curry _ q _ _), ← lift_whiskerLeft_assoc,
        mapOver.whiskerLeft_curry_ev, lift_snd]
    have hab : a ≫ b = 𝟙 _ := by
      refine mapOver.hom_ext _ _ ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
        whiskerLeft_snd, MonoidalCategory.whiskerLeft_id, Category.id_comp, ← Category.assoc]
      refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
      exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    have : IsIso b := ⟨a, hba, hab⟩
    exact kanComplex_of_isIso b
  let ev := mapOver.ev p q
  let f : K ⟶ (ihom (mapOver p q)).obj Q := curry ((β_ (mapOver p q) K).hom ≫ ev)
  obtain ⟨H⟩ := Sifted.nonempty_homotopy_const_of_isSifted hK f v
  refine ⟨g, ⟨?_⟩, ⟨?_⟩⟩
  · refine homotopyMk (fst _ _) ?_ ?_
    · rw [ι₀_fst]
      refine (mapOver.hom_ext _ _ ?_).symm
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
        whisker_exchange_assoc, mapOver.whiskerLeft_restrict_ev, ← comp_whiskerRight_assoc, hj,
        id_whiskerRight, Category.id_comp, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    · rw [ι₁_fst]
  · let Φ : K ⊗ (mapOver p q ⊗ Δ[1]) ⟶ Q :=
      lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ uncurry H.h
    refine homotopyMk (mapOver.curry p q Φ (stdSimplex.isTerminalObj₀.hom_ext _ _)) ?_ ?_
    · refine mapOver.hom_ext _ _ ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
      have e : (K ◁ (ι₀ : mapOver p q ⟶ _)) ≫
          lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) =
          (β_ K (mapOver p q)).hom ≫ (mapOver p q ◁ (ι₀ : K ⟶ K ⊗ Δ[1])) := by
        ext <;> simp
      rw [reassoc_of% e, ← uncurry_natural_left, H.h₀, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, mapOver.whiskerLeft_restrict_ev, whisker_exchange_assoc,
        mapOver.whiskerLeft_precomp_ev, ← comp_whiskerRight_assoc, comp_const, ← const_comp v f,
        uncurry_natural_left, uncurry_curry, ← BraidedCategory.braiding_naturality_left_assoc,
        SymmetricCategory.symmetry_assoc]
    · refine mapOver.hom_ext _ _ ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
      have e : (K ◁ (ι₁ : mapOver p q ⟶ _)) ≫
          lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) =
          (β_ K (mapOver p q)).hom ≫ (mapOver p q ◁ (ι₁ : K ⟶ K ⊗ Δ[1])) := by
        ext <;> simp
      rw [reassoc_of% e, ← uncurry_natural_left, H.h₁, uncurry_curry,
        SymmetricCategory.symmetry_assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The constant cocone under a constant diagram of sifted shape is a colimit cocone. -/
theorem isColimitCocone_const_of_isSifted (hK : IsSifted K) (c : E _⦋0⦌) :
    IsColimitCocone (SSet.const c : K ⊗ Δ[1] ⟶ E) c := by
  have h := (isColimitCocone_whiskerRight_iff_of_isCofinal (isCofinal_toPoint_of_isSifted hK
    (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (h := (SSet.const c : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ E))
    (comp_const _ _)).2 (isColimitCocone_const_stdSimplex_zero c)
  rwa [comp_const] at h

end FoundationalLemmas
