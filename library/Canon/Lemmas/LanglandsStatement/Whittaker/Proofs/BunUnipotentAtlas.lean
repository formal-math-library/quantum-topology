import Canon.Lemmas.DerivedGeometry.SmoothDescent.Bridge
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasPoint
import Canon.Lemmas.LanglandsStatement.Whittaker.AtlasRetraction
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasFreeInvariance
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AtlasPullback

/-!
# The atlas of `Bun_{N,F}` sees all maps out of the structure sheaf

For a connected reductive group and a smooth projective curve `Bun_{N,F}` has an affine space as
atlas with affine spaces as levels.  So maps out of the structure sheaf of its de Rham prestack
are those on the atlas, as pullback along free extensions of polynomial algebras is bijective on
maps out of structure sheaves.

## Main results

* `LanglandsStatement.exists_atlasPullback_bunUnipotent`.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry SSet ClassicalLanglands HopfAlgebra
  DerivedGeometry InfinityCat
open BunUnipotent (IsFreeExtension)
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)

namespace LanglandsStatement

/-- **Maps out of the structure sheaf on the de Rham prestack of `Bun_{N,F}` are computed on an
affine space**. -/
theorem exists_atlasPullback_bunUnipotent {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [Algebra ℚ k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k (A := H))
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) (C : Over (Spec (CommRingCat.of k)))
    [IsSmoothProjectiveCurve C.hom] (F : SchemeTorsor P.torusGroup C) :
    ∃ (n : ℕ) (a₀ : (bunUnipotentStack P C F).obj)
      (e : (algSpec (CommRingCat.of k)).obj (op ((bunUnipotentStack P C F).p.obj a₀)) ⟶
        (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k (MvPolynomial (Fin n) k))))
      (_ : IsIso e),
      ∀ G : (Prestack.QCoh (bunUnipotentStack P C F).deRham : SSet.{u + 1}) _⦋0⦌,
        InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap (Prestack.underlyingPullback
          (ClassicalPrestack.deRhamMap
            (ClassicalPrestack.pointFunctor (bunUnipotentStack P C F) e)))
          (Prestack.structureSheaf _) G) := by
  obtain ⟨n, N, a₀, ha₀, hpairs⟩ := BunUnipotentPoint.exists_atlasPoint_curve hG P C F
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_dgPoints (bunUnipotentStack P C F).deRham
  let R : ObjectProperty (bunUnipotentStack P C F).obj := fun a =>
    ∃ m, Nonempty ((bunUnipotentStack P C F).p.obj a ≅ CommAlgCat.of k (MvPolynomial (Fin m) k))
  let Q : MorphismProperty (bunUnipotentStack P C F).obj := fun a b m =>
    ∃ x : Fin N → (bunUnipotentStack P C F).p.obj b,
      IsFreeExtension ((bunUnipotentStack P C F).p.map m) x
  refine ⟨n, a₀, eqToHom (congrArg (fun A => (algSpec (CommRingCat.of k)).obj (op A)) ha₀),
    inferInstance, fun G =>
    ClassicalPrestack.isHomotopyEquivalence_underlyingPullback_pointFunctor
      (bunUnipotentStack P C F) _ (isCoCartesianFibration_moduleFamilyProj k) R
      ⟨n, ⟨eqToIso ha₀⟩⟩ Q (fun a hRa => ?_) (fun y => ?_) (fun {a b} m hRa hm => ?_) G⟩
  · obtain ⟨b, m₁, m₀, x, hx, hu⟩ := hpairs a
    obtain ⟨m, ⟨σ⟩⟩ := hRa
    exact ⟨b, m₁, m₀, ⟨_, (hx.exists_iso_mvPolynomial_append σ).nonempty⟩, ⟨x, hx⟩,
      fun f₁ f₀ => hu f₁ f₀⟩
  · obtain ⟨b, m₁, m₀, x, hx, -⟩ := hpairs
      (((ClassicalPrestack.classicalPoints (bunUnipotentStack P C F)).app _ y :
        ComposableArrows (bunUnipotentStack P C F).obj 0).obj 0)
    exact ClassicalPrestack.nonempty_hom_of_freePairs _ m₁ m₀ hx
  · obtain ⟨m', ⟨σ⟩⟩ := hRa
    obtain ⟨x, hx⟩ := hm
    exact isHomotopyEquivalence_underlyingPullback_of_isFreeExtension σ _ x hx

end LanglandsStatement

end
