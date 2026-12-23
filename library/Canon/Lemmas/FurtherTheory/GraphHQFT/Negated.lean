/-
Coloured cobordisms with another identification of the colours at one end.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cobordism

/-!
# Negated identifications of colours

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.negated`: a coloured cobordism whose isomorphisms of
  colours at the outgoing end are multiplied by `-1`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

theorem map_neg_iso (S : BraidedGCrossed k G C) (b : G) {Y Z : C} (f : Y ≅ Z) :
    (S.action.F b).mapIso (-f) = -(S.action.F b).mapIso f := by
  ext
  have h := S.map_smul b (-1) f.hom
  simpa using h

variable [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : ColouredSurface S φ}

/-- The coloured cobordism `W` with the isomorphisms of the colours at the outgoing surface
multiplied by `-1`. -/
def ColouredCobordism.negated (W : ColouredCobordism M N) : ColouredCobordism M N :=
  { W with
    target :=
      { W.target with
        colourIso := fun γ τ h => -W.target.colourIso γ τ h
        colourIso_comp := fun β β' hβ γ γ' τ τ' hγ hτ h h' b hb hb' => by
          have H := congrArg Neg.neg (W.target.colourIso_comp β β' hβ γ γ' τ τ' hγ hτ h h' b hb hb')
          rw [map_neg_iso]
          ext
          simpa using congrArg Iso.hom H } }

end FurtherTheory.GraphHQFT

end
