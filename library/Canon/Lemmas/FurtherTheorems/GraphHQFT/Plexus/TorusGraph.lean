/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ExtendedMap
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.TorusPresentation
import Canon.Lemmas.FurtherTheorems.GraphHQFT.UnitGraph

/-!
# A coloured graph in the torus

## Main definitions

* `FurtherTheory.GraphHQFT.TorusPlexus.torusGraph`: two coupons joined by an arc in the torus, with
  scalars on the coupons.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v v' u

noncomputable section

namespace FurtherTheory.GraphHQFT.TorusPlexus

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- Two coupons joined by an arc in the torus.  The arc has the colour of the unit object, and the
coupons have scalars. -/
def torusGraph (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G)
    {f : C(TorusCobordism.Torus, X)} (hf : ∀ s (n : ℤ) z, f (wind (s, n / 3, z)) = x)
    (a : Fin 2 → k) : ColouredXGraph S φ :=
  unitGraph S φ (gGraph f hf) (GGraph.degree_eq_one φ (presentation f hf).map f fun _ => rfl) a

end FurtherTheory.GraphHQFT.TorusPlexus
end
