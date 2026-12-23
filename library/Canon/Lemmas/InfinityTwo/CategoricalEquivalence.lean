import Canon.Lemmas.InfinityTwo.NerveUnit

/-!
# Categorical equivalences of quasicategories have inverses

A map of quasicategories is a categorical equivalence when composition with it is an equivalence of
the homotopy categories of the maps out of every simplicial set. Then it has an inverse up to
natural equivalence.

## Main results

* `AdditionalLemmas.isEquivalence_of_isCategoricalEquivalence`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SimplicialCategory Opposite SSet InfinityCat Limits

namespace AdditionalLemmas

/-- A categorical equivalence of quasicategories has an inverse up to natural equivalence. -/
theorem isEquivalence_of_isCategoricalEquivalence {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {F : X ⟶ Y} (hF : SSet.IsCategoricalEquivalence F) : IsEquivalence F := by
  have hY := hF Y
  obtain ⟨G, ⟨i⟩⟩ : ∃ G : Y ⟶ X, Nonempty ((hoEHomMap Y F).obj (Truncated.HomotopyCategory.mk
      (V := (truncation 2).obj (sHom Y X)) (MapEdge.mapVertex G)) ≅ Truncated.HomotopyCategory.mk
        (V := (truncation 2).obj (sHom Y Y)) (MapEdge.mapVertex (𝟙 Y))) := by
    obtain ⟨v, hv⟩ := Truncated.HomotopyCategory.mk_surjective ((hoEHomMap Y F).objPreimage
      (Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom Y Y))
        (MapEdge.mapVertex (𝟙 Y))))
    refine ⟨(homEquiv' Y X).symm v, ?_⟩
    have : MapEdge.mapVertex ((homEquiv' Y X).symm v) = v := (homEquiv' Y X).apply_symm_apply v
    rw [this, hv]
    exact ⟨(hoEHomMap Y F).objObjPreimageIso _⟩
  have hGF : AreNaturallyEquivalent (G ≫ F) (𝟙 Y) := areNaturallyEquivalent_iff_nonempty_iso.2 ⟨i⟩
  refine ⟨inferInstance, inferInstance, G, ?_, hGF⟩
  have hX := hF X
  have e : AreNaturallyEquivalent ((F ≫ G) ≫ F) (𝟙 X ≫ F) := by
    simpa using hGF.comp_left F
  obtain ⟨j⟩ := areNaturallyEquivalent_iff_nonempty_iso.1 e
  exact areNaturallyEquivalent_iff_nonempty_iso.2 ⟨((hoEHomMap X F).preimageIso
    (X := Truncated.HomotopyCategory.mk (MapEdge.mapVertex (F ≫ G)))
    (Y := Truncated.HomotopyCategory.mk (MapEdge.mapVertex (𝟙 X))) j).symm⟩

end AdditionalLemmas
