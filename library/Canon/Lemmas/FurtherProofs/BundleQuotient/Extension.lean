/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.ClassicalLanglands.Semistable.Adjoint
import Canon.Lemmas.StatementNotions.AmpleGenerator.Restriction

/-!
# Extensions of sections over the semistable families

A section of a line bundle over the semistable families of bundles may extend to other families.

## Main definitions

* `BundleQuotient.ExtendsOverValuationRings`: it extends to families over valuation rings.
* `BundleQuotient.ExtendsTo`: it has exactly one extension to a family.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands StatementNotions
open ClassicalLanglands.BunG (TwoChartTorsor Model)
open ClassicalLanglands.Picard (TwoChartCover)

namespace BundleQuotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)
  {B : StackModule (Bun.toBase (C := X) (G := (Spec (.of H)).asOver (Spec (.of k))))}
  (s : ∀ z,
    Γ((B.pullback (ObjectProperty.ι (Bun.HasSemistableAdjoint (C := X) (H := H)))).obj z, ⊤))

/-- Over valuation rings the section `s` over the semistable families extends from the generic
member. -/
def ExtendsOverValuationRings : Prop :=
  ∀ {O K : Type u} [CommRing O] [IsDomain O] [ValuationRing O] [Algebra k O] [Field K] [Algebra k K]
    [Algebra O K] [IsScalarTower k O K] [IsFractionRing O K]
    {T : TwoChartTorsor H C.toTwoChartCurve O} (M : Model T)
    {T' : TwoChartTorsor H C.toTwoChartCurve K} (M' : Model T')
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k O K) T T')
    (hM' : Bun.HasSemistableAdjoint M'.obj),
    ∃ t : Γ(B.obj M.obj, ⊤), restrictSection B (M.map M' h) t = s ⟨M'.obj, hM'⟩

/-- The section `s` over the semistable families has exactly one extension to the family `y`. -/
def ExtendsTo (y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) : Prop :=
  ∃! t : Γ(B.obj y, ⊤),
    ∀ (z : ObjectProperty.FullSubcategory (Bun.HasSemistableAdjoint (C := X) (H := H)))
      (f : z.obj ⟶ y), restrictSection B f t = s z

end BundleQuotient

end
