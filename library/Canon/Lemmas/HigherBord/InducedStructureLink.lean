import Canon.Bordism.Higher.FieldTheory
import Canon.Lemmas.FurtherTheory.BordismLooping.InducedStructureUnique
import Canon.FieldTheoryResults.ConformalNets.FramedTheory

/-!
# Two descriptions of the induced symmetric monoidal structure

A map of symmetric monoidal Segal spaces induces a symmetric monoidal structure on its functor of
homotopy categories. The structure that it induces on the composite with the identity functor is
this one, and it is given by its comparisons of tensor products alone.

## Main results

* `HigherBord.isInducedStructure_id_iff_isInducedBraided`
-/

open CategoryTheory MonoidalCategory HigherCat FurtherTheory StatementNotions.ConformalNets

namespace HigherBord

variable {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
  [MonoidalCategory (hoCat (A.obj (1 : ℕ)))] [SymmetricCategory (hoCat (A.obj (1 : ℕ)))]
  [MonoidalCategory (hoCat (B.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B.obj (1 : ℕ)))]

/-- A braided structure that carries the comparisons of tensor products and of the units of `A` to
those of `B` carries those of the tensor products, and conversely. -/
theorem isInducedBraided_iff_isInducedMonoidal (cA : InducedComparisons A)
    (cB : InducedComparisons B) (f : A ⟶ B) (s : (hoCat.map (f.app (1 : ℕ))).Braided) :
    IsInducedBraided cA cB f s ↔ @IsInducedMonoidal _ _ _ _ _ _ cA cB f s.toLaxMonoidal := by
  have key : ∀ b : (hoCat.map (f.app (1 : ℕ))).Braided,
      @IsInducedMonoidal _ _ _ _ _ _ cA cB f b.toLaxMonoidal → IsInducedBraided cA cB f b :=
    fun b hb T => (hb.1 T).trans (by simp only [hoNatIso, eqToIso.hom, eqToIso.inv, eqToHom_app])
  refine ⟨fun h => ?_, key s⟩
  obtain ⟨b, hb⟩ := exists_isInducedMonoidal cA cB f
  have e : s = b := braided_ext cA.isSymmetricMonoidal fun T =>
    (cancel_mono ((hoCat.map (f.app (1 : ℕ))).map (cA.tensorIso.hom.app T))).1
      ((h T).trans (key b hb T).symm)
  exact e ▸ hb

/-- The structure that a map `f` induces on the composite of the identity functor and the functor of
homotopy categories of `f` is the braided structure that `f` induces on this functor. -/
theorem isInducedStructure_id_iff_isInducedBraided (cA : InducedComparisons A)
    (cB : InducedComparisons B) (f : A ⟶ B) (s : (hoCat.map (f.app (1 : ℕ))).Braided) :
    IsInducedStructure cA cB f (𝟭 _) s ↔ IsInducedBraided cA cB f s := by
  have e : ∀ b : (hoCat.map (f.app (1 : ℕ))).Braided,
      Functor.Braided.instComp (𝟭 _) (hoCat.map (f.app (1 : ℕ))) = b := fun b =>
    Functor.Braided.toMonoidal_injective _ (Functor.Monoidal.toLaxMonoidal_injective _
      (Functor.LaxMonoidal.ext
        ((congrArg (b.ε ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))
        (funext₂ fun X Y => (congrArg (b.μ X Y ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.comp_id _))))
  rw [isInducedBraided_iff_isInducedMonoidal]
  exact ⟨fun ⟨b, hb, hs⟩ => (hs.trans (e b)) ▸ hb, fun h => ⟨s, h, (e s).symm⟩⟩

end HigherBord
