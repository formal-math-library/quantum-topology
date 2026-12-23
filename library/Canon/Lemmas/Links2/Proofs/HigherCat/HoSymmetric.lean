import Canon.Bridge.Proofs.HigherCat.HoMonoidal.Existence

/-!
# The symmetric monoidal homotopy category of a symmetric monoidal Segal space

The homotopy category of a symmetric monoidal Segal space `A` gets a symmetric monoidal structure in
two ways.  `HigherCat.Bridge.hoSymmetric` reads it off the diagram of the homotopy categories of the
values of `A`; the official `HigherCat.hoSymmMonoidal` is a chosen structure that the span of the
two Segal morphisms of `⟨2⟩` and the fold induces.  The two agree in the only sense in which the
structure is determined: the identity functor is a symmetric monoidal functor between them, in both
directions.

## Main results

* `Published2.Links.HigherCat.nonempty_braided_hoSymmetric_hoSymmMonoidal`,
  `Published2.Links.HigherCat.nonempty_braided_hoSymmMonoidal_hoSymmetric`
-/

open CategoryTheory HigherCat HigherCat.Bridge

namespace Published2.Links.HigherCat

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)} (hA : IsSymmetricMonoidal A)

/-- The identity of the homotopy category of a symmetric monoidal Segal space is a symmetric
monoidal functor from the structure `HigherCat.Bridge.hoSymmetric` to the official one. -/
theorem nonempty_braided_hoSymmetric_hoSymmMonoidal :
    Nonempty (@Functor.Braided _ _ (hoMonoidal hA) (hoSymmetric hA).toBraidedCategory
      _ _ (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2.toBraidedCategory
      (𝟭 (hoCat (A.obj (1 : ℕ))))) := by
  have h := @InducedComparisons.nonempty_braided_map A A (hoMonoidal hA) (hoSymmetric hA)
    hA.nonempty_inducedComparisons_hoMonoidal hA (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2
    (hoSymmMonoidal_nonempty_comparisons hA) (𝟙 A)
  rwa [NatTrans.id_app, hoCat.map_id] at h

/-- The identity of the homotopy category of a symmetric monoidal Segal space is a symmetric
monoidal functor from the official structure to the structure `HigherCat.Bridge.hoSymmetric`. -/
theorem nonempty_braided_hoSymmMonoidal_hoSymmetric :
    Nonempty (@Functor.Braided _ _ (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2.toBraidedCategory
      _ _ (hoMonoidal hA) (hoSymmetric hA).toBraidedCategory (𝟭 (hoCat (A.obj (1 : ℕ))))) := by
  have h := @InducedComparisons.nonempty_braided_map A A (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2
    (hoSymmMonoidal_nonempty_comparisons hA) hA (hoMonoidal hA) (hoSymmetric hA)
    hA.nonempty_inducedComparisons_hoMonoidal (𝟙 A)
  rwa [NatTrans.id_app, hoCat.map_id] at h

end Published2.Links.HigherCat
