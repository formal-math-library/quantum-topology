import Canon.Lemmas.Braid.Homological.Rel.DeckModule
import Canon.Published3.Braid.RelativeCoverHomology

/-!
# The covering transformations on the homology of the Lawrence–Krammer cover

The lemmas on the Lawrence–Krammer cover have the action of the covering group on its homology and
on its relative homology, and this relative homology as a module over the ring of Laurent
polynomials.  They agree with the official ones: the actions on relative homology are equal, those
on the homology of the cover correspond under the isomorphism between the two forms of this
homology, and the two modules are the same.
-/

open Braid AlgebraicTopology

namespace Published3.Links.LawrenceKrammer

variable (P : Finset (Metric.ball (0 : ℂ) 1)) (B : Set (PairConfig P)) (k : ℕ)

/-- **The actions on relative homology are equal.** -/
theorem relRep_eq :
    LKCover.relRep P ℤ B k = Published3.LawrenceKrammer.relativeDeckAction P B k :=
  MonoidHom.ext fun _ => rfl

/-- **The actions on the homology of the cover agree**: the isomorphism from the homology of the
cover to the homology of its subspace `univ` carries the official action of a covering
transformation to the other action. -/
theorem totIso_deckAction (g : Multiplicative (ℤ × ℤ))
    (z : ((singularHomologyFunctor (ModuleCat ℤ) k).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (LKCover P))) :
    (LKCover.totIso P ℤ k).hom.hom (Published3.LawrenceKrammer.deckAction P k g z) =
      LKCover.totRep P ℤ k g ((LKCover.totIso P ℤ k).hom.hom z) :=
  congrArg (fun φ => φ.hom z) (LKCover.totIso_naturality P ℤ (LKCover.deckMap P g) k)

/-- **The relative homology modules are the same**: the identity is linear over the ring of Laurent
polynomials. -/
noncomputable def relHomologyEquiv :
    LKCover.relHomology P B k ≃ₗ[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
      Published3.LawrenceKrammer.RelativeHomology P B k :=
  LinearEquiv.refl _ (LKCover.relHomology P B k)

end Published3.Links.LawrenceKrammer
