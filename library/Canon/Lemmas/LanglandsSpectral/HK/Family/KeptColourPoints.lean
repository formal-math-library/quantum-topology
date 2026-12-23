import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.NerveSubcomplex

/-!
# The kept colour points are among the global points

A point of the local spaces under an operation with a colour as output is determined by the point
of the spaces over the operations of Hecke actions that it gives.

## Main results

* `LanglandsSpectral.mono_keptColourDgPoints`: the map of dg points is a monomorphism.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The kept colour points are global points. -/
theorem keptColour_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((globalAutomorphicPoints.keptColour χ hχ).app d) := by
  intro x y h
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
    (globalAutomorphicPoints.keptColour_toAlgebras χ hχ) d)
  have hs : globalAutomorphicPoints.keptColour χ hχ ≫ globalAutomorphicPoints.toChains χ hχ =
      keptColourChains k H X ≫ nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) :=
    pullback.lift_snd _ _ _
  have h₃ := ConcreteCategory.congr_hom (NatTrans.congr_app hs d)
  have : (Collage.inclRight (P := partMaps χ hχ)).Faithful := ⟨fun {_ _} _ _ e => e⟩
  have : (CategoryTheory.Sum.inl_ (RootedColourChain.{u, u + 1} k H X) (ScalarPoint k)).Faithful :=
    ⟨fun {_ _} f g e => congrArg ULift.down e⟩
  have hc : (keptColourChains k H X).app d x = (keptColourChains k H X).app d y :=
    nerveMap_app_injective _ (fun a b e => by
      cases e
      rfl) d ((h₃ x).symm.trans ((congrArg _ h).trans (h₃ y)))
  have hop : (pullback.fst (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X)).app d x =
      (pullback.fst (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X)).app d y :=
    congrArg (fun c => c ⋙ RootedColourChain.toOperation k H X) hc
  have hch : (pullback.snd (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) ≫ automorphicPoints.toChains k H X).app d x =
      (pullback.snd (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) ≫ automorphicPoints.toChains k H X).app d y :=
    congrArg (fun c => c ⋙ RootedColourChain.toPoint k H X) hc
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) hop ?_
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (Prod.ext ?_ ?_) hch
  · have e := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (g := automorphicPoints.toOperation k H X)) d) z
    exact (e x).symm.trans ((congrArg
      ((nerveMap (ColourOperation.toFactorisation.{u + 1})).app d) hop).trans (e y))
  · exact (h₂ x).symm.trans ((congrArg
      ((globalAutomorphicPoints.toAlgebras χ hχ).app d) h).trans (h₂ y))

/-- The kept colour points are monomorphic among the global dg points. -/
theorem mono_keptColourDgPoints [CharZero k] : Mono (keptColourDgPoints χ hχ) := by
  rw [NatTrans.mono_iff_mono_app]
  refine fun d => (mono_iff_injective _).2 fun x y h => ?_
  let j := pullback.lift (pullback.fst (nerveMap (KeptOperation.toKept
      HeckeActionOperad.algebraEmbedding.{u + 1})) _)
    (pullback.snd _ (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) ≫ pullback.fst _ _)
    (pullback.condition.trans (Category.assoc _ _ _).symm)
  have h₁ : keptColourDgPoints χ hχ ≫ pullback.fst _ _ =
      j ≫ globalAutomorphicPoints.keptColour χ hχ := pullback.lift_fst _ _ _
  have h₂ : keptColourDgPoints χ hχ ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have e₁ := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) z
  have e₂ := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) z
  have hj : j.app d x = j.app d y :=
    keptColour_app_injective χ hχ d ((e₁ x).symm.trans ((congrArg _ h).trans (e₁ y)))
  have j₁ := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app
    (show j ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _) d) z
  have j₂ := fun z => ConcreteCategory.congr_hom (NatTrans.congr_app
    (show j ≫ pullback.snd _ _ = _ from pullback.lift_snd _ _ _) d) z
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
    ((j₁ x).symm.trans ((congrArg _ hj).trans (j₁ y))) ?_
  exact app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
    ((j₂ x).symm.trans ((congrArg _ hj).trans (j₂ y)))
    ((e₂ x).symm.trans ((congrArg _ h).trans (e₂ y)))

end LanglandsSpectral
