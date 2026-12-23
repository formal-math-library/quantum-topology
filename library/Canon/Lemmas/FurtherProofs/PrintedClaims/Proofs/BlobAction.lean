/-
The action of chains on homeomorphisms on the blob complex, in every dimension.
-/
import Canon.BlobComplex.Action.Proofs
import Canon.Lemmas.FurtherProofs.BlobAction.EveryDimension

/-!
# Chains on homeomorphisms act on the blob complex, in every dimension

The library proves this for manifolds of positive dimension.  The printed claim is about manifolds
of any dimension; here it is stated and proved as printed.

## Main results

* `FurtherProofs.EveryDimension.exists_homeoChains_action`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial PLBlob
open StatementNotions.SimplicialMonoid FurtherProofs.BlobAction
open scoped TensorProduct MonObj

universe w

namespace FurtherProofs.EveryDimension

variable {n : ℕ} {S : SystemOfFields n} {K : Type w} [CommRing K] (U : Relations S K)

/-- **Chains on homeomorphisms act on the blob complex.**  Let `S` be an `n`-dimensional system of
fields with local relations `U`, for any `n`.  For every compact `n`-manifold `X` and boundary
condition `c` there is a chain map `e X c : C_*(Homeo_∂(X)) ⊗ B_*(X; c) ⟶ B_*(X; c)` such that

1. a vertex `f` acts as the homeomorphism `f` does;
2. `e` commutes up to homotopy with gluing: if `X` is glued to itself with result `Z` and `c` glues
   to `c'`, then acting with the induced homeomorphisms of `Z` after gluing is homotopic to gluing
   after acting;
3. acting with a product and acting twice are homotopic;
4. this homotopy belongs to a coherent system: `e X c` is the operation with one input from the
   algebra `C_*(Homeo_∂(X))` of an A∞ module structure on `B_*(X; c)`.

Route: in positive dimension this is `PLBlob.exists_homeoChains_action_proved`.  In dimension `0`
every family of homeomorphisms is constant (`BlobAction.member_eq_member`), so the simplicial group
acts strictly on the blob complex (`StrictAction.exists_isAction`). -/
theorem exists_homeoChains_action :
    ∃ e : ∀ (X : Manifold n) (c : BoundaryCondition S X),
        ((chainAlgebra.{0, w} K).obj (homeoGroup X ⋙ forget₂ GrpCat MonCat)).X ⊗
            blobComplex U c ⟶ blobComplex U c,
      (∀ (X : Manifold n) (c : BoundaryCondition S X) (f : (homeoGroup X).obj (op ⦋0⦌)) (m : ℕ)
          (b : (blobComplex U c).X m),
        (e X c).f m ((HomologicalComplex.ιTensorObj
            ((chainAlgebra.{0, w} K).obj (homeoGroup X ⋙ forget₂ GrpCat MonCat)).X
            (blobComplex U c) 0 m m (zero_add m)).hom
          ((SSet.ιChainComplex (R := ModuleCat.of K K)
              (((SimplicialObject.whiskering _ _).obj (MonCat.uliftFunctor.{w} ⋙ forget MonCat)).obj
                (homeoGroup X ⋙ forget₂ GrpCat MonCat)) (n := 0) ⟨f⟩).hom (1 : K) ⊗ₜ[K] b)) =
          HomologicalComplex.Hom.f (homeoAction U c f) m b) ∧
      (∀ (X Z : Manifold n) (g : SelfGluing X Z) (c : BoundaryCondition S X)
          (c' : BoundaryCondition S Z) (h : g.GluesTo c c'),
        Nonempty (Homotopy
          ((((chainAlgebra.{0, w} K).map
              (Functor.whiskerRight g.homeoGroupMap (forget₂ GrpCat MonCat))).hom ⊗ₘ
            g.glue U h) ≫ e Z c')
          (e X c ≫ g.glue U h))) ∧
      (∀ (X : Manifold n) (c : BoundaryCondition S X),
        Nonempty (Homotopy (μ ▷ blobComplex U c ≫ e X c)
          ((α_ _ _ _).hom ≫ _ ◁ e X c ≫ e X c))) ∧
      ∀ (X : Manifold n) (c : BoundaryCondition S X), IsCoherentAction (e X c) := by
  cases n with
  | zero =>
    choose e he hv using fun X => (PointRelations.strictAction U X).exists_isAction
    exact ⟨fun X _ => e X, fun X _ f m b => congr(HomologicalComplex.Hom.f $(hv X f) m b),
      fun X Z g _ _ _ => (he X).naturality (he Z)
        (Functor.whiskerRight (conjugate g) (forget₂ GrpCat MonCat)) _
          (PointRelations.homeoAction_conjugate U g),
      fun X _ => (he X).isCoherentAction.1, fun X _ => (he X).isCoherentAction.2⟩
  | succ n =>
    obtain ⟨e, h₁, h₂, h₃, h₄⟩ := PLBlob.exists_homeoChains_action_proved (S := S) U
    refine ⟨fun X c => e X {c}, fun X c f m b => ?_,
      fun X Z g c c' h => h₂ X Z g {c} {c'} fun _ hd => ⟨c', rfl, hd ▸ h⟩,
      fun X c => h₃ X {c}, fun X c => h₄ X {c}⟩
    obtain ⟨f, rfl⟩ := (homeoGroup.vertexEquiv X).symm.surjective f
    exact h₁ X {c} f m b

end FurtherProofs.EveryDimension
