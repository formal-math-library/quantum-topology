import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Homotopy fibre products over weakly equivalent bases

The homotopy fibre product of Kan complexes does not change, up to weak homotopy equivalence,
when the base is replaced along a weak homotopy equivalence of Kan complexes.

The route is the following. The homotopy fibre product of `f : X ⟶ Z` and `g : Y ⟶ Z` is the
pullback along `f` of the space of paths in `Z` ending at a value of `g`, which is a Kan
fibration over `Z` and is weakly equivalent to `Y`. Over a weakly equivalent base `Z'` the
corresponding pullback is taken of the paths in `Z'` from a value of `e : Z ⟶ Z'` to a value of
`g ≫ e`, again a Kan fibration over `Z` weakly equivalent to `Y`. A weak homotopy equivalence
between Kan fibrations over the same base induces weak homotopy equivalences on base changes.

## Main statements

* `HigherCat.isWeakEquivalence_hoPullback_map_base`: invariance of homotopy fibre products
  under weak homotopy equivalences of the base.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {X Y Z Z' : SSet.{u}}

/-- Invariance of the homotopy fibre product under a weak homotopy equivalence of the base. Let
`e : Z ⟶ Z'` be a weak homotopy equivalence between Kan complexes, and let `f : X ⟶ Z` and
`g : Y ⟶ Z` be maps from Kan complexes. Then the map from the homotopy fibre product of `f` and
`g` to that of `f ≫ e` and `g ≫ e` that applies `e` to the paths is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_hoPullback_map_base {e : Z ⟶ Z'} (he : IsWeakEquivalence e)
    {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X ⟶ Z'} {g' : Y ⟶ Z'} (hf : f ≫ e = 𝟙 X ≫ f')
    (hg : g ≫ e = 𝟙 Y ≫ g') [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]
    [SSet.KanComplex Z'] :
    IsWeakEquivalence (hoPullback.map (𝟙 X) (𝟙 Y) e hf hg) := by
  obtain rfl : f' = f ≫ e := by rw [hf, Category.id_comp]
  obtain rfl : g' = g ≫ e := by rw [hg, Category.id_comp]
  have : Fibration (hoPullback.fst e (g ≫ e)) := fibration_hoPullback_fst _ _
  have : Fibration (hoPullback.fst (𝟙 Z) g) := fibration_hoPullback_fst _ _
  have : SSet.KanComplex (hoPullback e (g ≫ e)) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback (𝟙 Z) g) := kanComplex_hoPullback _ _
  -- the map between the two path fibrations over `Z`
  let φ : hoPullback (𝟙 Z) g ⟶ hoPullback e (g ≫ e) :=
    hoPullback.map (𝟙 Z) (𝟙 Y) e (by simp) (by simp)
  have hν : IsWeakEquivalence (hoPullback.map (f := e) (g := g ≫ e) (f' := 𝟙 Z')
      (g' := g ≫ e) e (𝟙 Y) (𝟙 Z') rfl (by simp)) :=
    isWeakEquivalence_hoPullback_map he (isWeakEquivalence_id Y) _ _
  have hφ : IsWeakEquivalence φ := by
    refine IsWeakEquivalence.of_comp_right
      (hν.comp (isWeakEquivalence_hoPullback_snd_id (g ≫ e))) ?_
    have h : φ ≫ hoPullback.map (f := e) (g := g ≫ e) (f' := 𝟙 Z') (g' := g ≫ e) e (𝟙 Y)
        (𝟙 Z') rfl (by simp) ≫ hoPullback.snd (𝟙 Z') (g ≫ e) = hoPullback.snd (𝟙 Z) g := by
      simp [φ]
    rw [h]
    exact isWeakEquivalence_hoPullback_snd_id g
  have sq := isPullback_hoPullback_map_fst f e (g ≫ e)
  have sq' : IsPullback (hoPullback.map (f := f) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z)
      (by simp) (by simp)) (hoPullback.fst f g) (hoPullback.fst (𝟙 Z) g) f := by
    have key : ∀ (f₁ : X ⟶ Z) (h₁ : f₁ ≫ 𝟙 Z = f ≫ 𝟙 Z),
        IsPullback (hoPullback.map (f := f₁) (g := g) (f' := 𝟙 Z) (g' := g) f (𝟙 Y) (𝟙 Z)
          h₁ (by simp)) (hoPullback.fst f₁ g) (hoPullback.fst (𝟙 Z) g) f := by
      intro f₁ h₁
      obtain rfl : f₁ = f ≫ 𝟙 Z := by rw [← h₁, Category.comp_id]
      exact isPullback_hoPullback_map_fst f (𝟙 Z) g
    exact key f rfl
  exact isWeakEquivalence_of_isPullback_of_isPullback hφ (by simp [φ]) sq sq'
    (hoPullback.hom_ext (by simp [φ]) (by simp [φ]) (by simp [φ])) (by simp)

end HigherCat
