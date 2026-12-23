/-
Homotopy fibre products with the factors exchanged.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairArrow
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.Suspension

/-!
# Homotopy fibre products with the factors exchanged

The path-space model of the homotopy fibre product of `f` and `g` has paths from the image of the
first factor to that of the second, so exchanging the factors reverses the paths, and the two
models are not isomorphic. Two weak homotopy equivalences join them: both map to the homotopy
fibre product of `g` and the end point map of the mapping path space of `f`. The maps lie over
both factors.

## Main definitions and results

* `Published2.Links.HigherCat.pathEnd f`: the end point of a path that starts on the image of `f`.
* `Published2.Links.HigherCat.withEnd f g`, `Published2.Links.HigherCat.reversedWithEnd f g`: the
  two maps.
* `Published2.Links.HigherCat.isWeakEquivalence_withEnd`,
  `Published2.Links.HigherCat.isWeakEquivalence_reversedWithEnd`: for diagrams of Kan complexes
  they are weak homotopy equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace Published2.Links.HigherCat

open _root_.HigherCat

variable {J : Type*} [Category J]

section Projections

variable {W F G H F' G' H' : J ⥤ SSet.{u}} {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}

/-- The components of the map given by a commuting square. -/
theorem hoPullbackFunctor_lift_comp {a : W ⟶ F} {b : W ⟶ G} (w : a ≫ f = b ≫ g) :
    hoPullbackFunctor.lift w ≫ hoPullbackFunctor.fst f g = a ∧
      hoPullbackFunctor.lift w ≫ hoPullbackFunctor.snd f g = b :=
  ⟨NatTrans.ext (funext fun j => hoPullback.lift_fst (congr_app w j)),
    NatTrans.ext (funext fun j => hoPullback.lift_snd (congr_app w j))⟩

/-- The components of the map given by a map of cospans. -/
theorem hoPullbackFunctor_map_comp (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H') (h₁ : f ≫ c = a ≫ f')
    (h₂ : g ≫ c = b ≫ g') :
    hoPullbackFunctor.map a b c h₁ h₂ ≫ hoPullbackFunctor.fst f' g' =
        hoPullbackFunctor.fst f g ≫ a ∧
      hoPullbackFunctor.map a b c h₁ h₂ ≫ hoPullbackFunctor.snd f' g' =
        hoPullbackFunctor.snd f g ≫ b :=
  ⟨NatTrans.ext (funext fun j => hoPullback.map_fst _ _ _ (congr_app h₁ j) (congr_app h₂ j)),
    NatTrans.ext (funext fun j => hoPullback.map_snd _ _ _ (congr_app h₁ j) (congr_app h₂ j))⟩

end Projections

variable {F G H : J ⥤ SSet.{u}} (f : F ⟶ H) (g : G ⟶ H)

/-- The end point of a path that starts on the image of `f`. -/
noncomputable abbrev pathEnd : hoPullbackFunctor f (𝟙 H) ⟶ H :=
  hoPullbackFunctor.snd f (𝟙 H)

/-- A pair with a path between the images, read as a path that starts on the image of `f`
together with the constant path at its end point. -/
noncomputable def withEnd : hoPullbackFunctor f g ⟶ hoPullbackFunctor g (pathEnd f) :=
  hoPullbackFunctor.lift (a := hoPullbackFunctor.snd f g)
    (b := hoPullbackFunctor.map (𝟙 F) g (𝟙 H) (by simp) (by simp))
    (hoPullbackFunctor_map_comp _ _ _ _ _).2.symm

/-- A pair with a path between the images in the other direction, read as a path to the end point
of a constant path. -/
noncomputable def reversedWithEnd : hoPullbackFunctor g f ⟶ hoPullbackFunctor g (pathEnd f) :=
  hoPullbackFunctor.map (𝟙 G)
    (hoPullbackFunctor.lift (a := 𝟙 F) (b := f) (f := f) (g := 𝟙 H) (by simp)) (𝟙 H) (by simp)
    ((Category.comp_id _).trans (hoPullbackFunctor_lift_comp _).2.symm)

/-- The first map keeps both points. -/
theorem withEnd_comp :
    withEnd f g ≫ hoPullbackFunctor.fst g (pathEnd f) = hoPullbackFunctor.snd f g ∧
      withEnd f g ≫ hoPullbackFunctor.snd g (pathEnd f) ≫ hoPullbackFunctor.fst f (𝟙 H) =
        hoPullbackFunctor.fst f g := by
  refine ⟨(hoPullbackFunctor_lift_comp _).1, ?_⟩
  rw [withEnd, reassoc_of% (hoPullbackFunctor_lift_comp _).2,
    (hoPullbackFunctor_map_comp _ _ _ _ _).1, Category.comp_id]

/-- The second map keeps both points. -/
theorem reversedWithEnd_comp :
    reversedWithEnd f g ≫ hoPullbackFunctor.fst g (pathEnd f) = hoPullbackFunctor.fst g f ∧
      reversedWithEnd f g ≫ hoPullbackFunctor.snd g (pathEnd f) ≫ hoPullbackFunctor.fst f (𝟙 H) =
        hoPullbackFunctor.snd g f := by
  refine ⟨(hoPullbackFunctor_map_comp _ _ _ _ _).1.trans (Category.comp_id _), ?_⟩
  rw [reversedWithEnd, reassoc_of% (hoPullbackFunctor_map_comp _ _ _ _ _).2,
    (hoPullbackFunctor_lift_comp _).1, Category.comp_id]

variable [∀ j, SSet.KanComplex (F.obj j)] [∀ j, SSet.KanComplex (H.obj j)]

/-- The first map is a weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_withEnd (j : J) : IsWeakEquivalence ((withEnd f g).app j) := by
  have : Fibration (hoPullback.snd (f.app j) (𝟙 (H.obj j))) := fibration_hoPullback_snd _ _
  exact isWeakEquivalence_hoPullback_lift_of_isPullback
    (isPullback_hoPullback_map_snd_of_eq (g.app j) (f.app j) (𝟙 (H.obj j))
      (g' := g.app j) (by simp))

/-- The second map is a weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_reversedWithEnd [∀ j, SSet.KanComplex (G.obj j)] (j : J) :
    IsWeakEquivalence ((reversedWithEnd f g).app j) := by
  have := kanComplex_hoPullback (f.app j) (𝟙 (H.obj j))
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_hoPullback_lift_id (f.app j)) (isWeakEquivalence_id _)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans
      (hoPullback.lift_snd (a := 𝟙 (F.obj j)) (b := f.app j) (f := f.app j)
        (g := 𝟙 (H.obj j)) (by simp)).symm)

end Published2.Links.HigherCat
