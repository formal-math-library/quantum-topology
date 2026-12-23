import Canon.Lemmas.HigherCat.CartesianGoodCover
import Canon.Lemmas.SimplicialPresheaf.SheafDescent
import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal

/-!
# A local object that separates the line from the point

The presheaf of all functions of the points with two values is a sheaf for good open covers, so,
made levelwise discrete, it is local for their Čech augmentations. It is not constant, so the map
from the line to the point is no weak equivalence of the Čech localisation, although both have
weakly contractible shape.

## Main results

* `CartesianSpace.not_localWeakEquivalences_toPoint`
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial SimplicialPresheaf DiscretePresheaf
open scoped Manifold ContDiff

namespace CartesianSpace

/-- The presheaf of all functions of the points with values in `Bool`. -/
def pointSheaf : CartesianSpaceᵒᵖ ⥤ Type where
  obj U := U.unop.carrier → Bool
  map f := ↾fun a u => a (f.unop u)

/-- The functions of the points form a sheaf for good open covers. -/
theorem isSheafFor_pointSheaf {A : CartesianSpace} {R : Presieve A}
    (hR : R ∈ goodOpenCover.coverings A) : Presieve.IsSheafFor pointSheaf R := by
  intro x hx
  choose B φ hφ hp using hR.2.1
  choose b hb using hp
  have key : ∀ ⦃C : CartesianSpace⦄ (χ : C ⟶ A) (hχ : R χ) (c : C.carrier),
      x (φ (χ c)) (hφ (χ c)) (b (χ c)) = x χ hχ c := fun C χ hχ c =>
    congrFun (hx (Y₁ := B (χ c)) (Z := euclideanSpace 0)
      (⟨fun _ => b (χ c), contMDiff_const⟩ : euclideanSpace 0 ⟶ B (χ c))
      (⟨fun _ => c, contMDiff_const⟩ : euclideanSpace 0 ⟶ C) (hφ (χ c)) hχ
      (ContMDiffMap.ext fun _ => hb (χ c))) ⟨0, trivial⟩
  refine ⟨fun a => x (φ a) (hφ a) (b a), fun C χ hχ => funext (key χ hχ), fun t ht =>
    funext fun a => ?_⟩
  exact (congrArg t (hb a).symm).trans (congrFun (ht (φ a) (hφ a)) (b a))

/-- The map from the line to the point, as a map of representable simplicial presheaves, is no
weak equivalence of a localisation at Čech augmentations of good open covers. -/
theorem not_localWeakEquivalences_toPoint
    (S : MorphismProperty (CartesianSpaceᵒᵖ ⥤ SSet.{0}))
    (hS : S ≤ .ofHoms fun p : Σ V : CartesianSpace, {U // U ∈ goodOpenCover.coverings V} =>
      Presheaf.cechNerveAugmentation fun i : p.2.1.uncurry => i.1.2) :
    ¬ localWeakEquivalences S (Functor.whiskerRight
      (yoneda.map (⟨fun _ => ⟨0, trivial⟩, contMDiff_const⟩ : euclideanSpace 1 ⟶ euclideanSpace 0))
      (Functor.const SimplexCategoryᵒᵖ)) := by
  intro h
  have hZ : IsLocal S (discFunctor pointSheaf) := by
    refine ⟨injectiveFibrations_disc pointSheaf, fun A B s hs => ?_⟩
    obtain ⟨p⟩ := hS _ hs
    exact (weakEquivalences_mappingSpacePrecomp_iff _ pointSheaf).2
      (bijective_cechNerveAugmentation_comp (isSheafFor_pointSheaf p.2.2))
  have hb := (weakEquivalences_mappingSpacePrecomp_whiskerRight_iff _ pointSheaf).1 (h _ hZ)
  let a : pointSheaf.obj (op (euclideanSpace 1)) := fun u => decide (u.1 0 = 0)
  obtain ⟨α, hα⟩ := hb.2 (yonedaEquiv.symm a)
  let u : (euclideanSpace 1).carrier := ⟨EuclideanSpace.single 0 1, trivial⟩
  let z : (euclideanSpace 1).carrier := ⟨0, trivial⟩
  have e := congrArg yonedaEquiv hα
  rw [Equiv.apply_symm_apply] at e
  have hval : ∀ v : (euclideanSpace 1).carrier,
      a v = yonedaEquiv α ⟨0, trivial⟩ := fun v => by
    exact (congrFun e v).symm.trans (congrFun (yonedaEquiv_naturality α
      (⟨fun _ => ⟨0, trivial⟩, contMDiff_const⟩ : euclideanSpace 1 ⟶ euclideanSpace 0)).symm v)
  have := (hval u).trans (hval z).symm
  simp [a, u, z] at this

end CartesianSpace
