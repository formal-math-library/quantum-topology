import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClosedOver
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.EquivalenceCharts

/-!
# Direct images under an equivalence

Let an open part of a quotient stack have no points over fields. Then its complement is the whole
stack: the sections with support in the complement are the given complex, and so is the restriction
to the complement. So the direct image of the constant sheaf under an equivalence is constant.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_closedPart_iso_id`: the closed parts of a complex.
* `FurtherNotions.WebsterWilliamson.ClosedOver.nonempty_image_iso`: the direct image.
-/

open CategoryTheory DerivedCategory Functor Limits Pretriangulated WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Equivalence

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] [EnoughInjectives B] {L : A ⥤ B} {G : B ⥤ A} [L.Additive] [G.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- The derived functor of the right adjoint of an equivalence is an inverse. -/
theorem nonempty_mapDerivedPlus_comp_iso (adj : L ⊣ G) [L.IsEquivalence] :
    Nonempty (L.mapDerivedPlus ⋙ G.rightDerivedFunctorPlus ≅ 𝟭 _) := by
  have := adj.isEquivalence_right_of_isEquivalence_left
  exact ⟨isoWhiskerLeft _ (rightDerivedExactIso G) ≪≫ (L.mapDerivedPlusComp G).symm ≪≫
    NatIso.mapDerivedPlus (asIso adj.unit).symm ≪≫ mapDerivedPlusId _⟩

end Equivalence

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- If an open part has no points, then the sections with support in its complement are the given
complex, and so is the restriction to its complement. -/
theorem nonempty_closedPart_iso_id (R : Type) [CommRing R] {U : OpenPart S}
    (hU : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∉ U.1 L) (b : Bool) :
    Nonempty (closedPart F R U b ≅ 𝟭 _) := by
  let adj := extensionByZeroAdjunction F R U
  let adj' := Charts.restrictionAdjunction F R U
  have h (X : Plus (WeilSheaf S F R)) (n : ℤ) :
      IsZero ((Charts.restriction F R U).obj ((Plus.homologyFunctor _ n).obj X)) :=
    isZero_restriction_of_cover (T := ∅) (fun L _ _ x hx ↦ (hU L x hx).elim) fun _ h ↦ h.elim
  cases b with
  | true =>
    have (X : Plus (WeilSheaf S F R)) : IsIso ((fromSupport F R U).app X) := by
      obtain ⟨δ, hδ⟩ := (isLocalisation_directImage adj adj').1 X
      exact (Triangle.isZero₃_iff_isIso₁ _ hδ).1 ((isZero_extension_true_iff X).2 (h X))
    have := NatIso.isIso_of_isIso_app (fromSupport F R U)
    exact ⟨asIso (fromSupport F R U)⟩
  | false =>
    have (X : Plus (WeilSheaf S F R)) : IsIso ((toClosed F R U).app X) := by
      obtain ⟨δ, hδ⟩ := (isLocalisation_extension adj adj').1 X
      exact (Triangle.isZero₁_iff_isIso₂ _ hδ).1 ((isZero_extension_iff adj adj' X).2 (h X))
    have := NatIso.isIso_of_isIso_app (toClosed F R U)
    exact ⟨(asIso (toClosed F R U)).symm⟩

/-- **The direct image under an equivalence.** On the whole source, the constant sheaf has the
constant sheaf as its direct image. -/
theorem ClosedOver.nonempty_image_iso (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] {P : ClosedOver S}
    (hP : P.map.IsEquivalence)
    (h : ∀ (L : Type) [Field L] [Algebra k L] (x : P.source.Points L), x ∉ P.support.1 L)
    (h' : ∀ (L : Type) [Field L] [Algebra k L] (x : P.source.Points L), x ∉ P.closed.1 L) :
    Nonempty (P.image F ℓ 0 ≅ (Plus.singleFunctor _ 0).obj (Charts.constantSheaf F ℓ ∅ 0)) := by
  have := hP.isLocalEquivalence.isEquivalence_inverseImage F ℤ_[ℓ]
  obtain ⟨e⟩ := nonempty_closedPart_iso_id F ℤ_[ℓ] h true
  obtain ⟨e'⟩ := nonempty_closedPart_iso_id F ℤ_[ℓ] h' false
  obtain ⟨i⟩ := nonempty_mapDerivedPlus_comp_iso
    (.ofIsLeftAdjoint (inverseImage (F := F) P.isSmooth ℤ_[ℓ]))
  exact ⟨(P.direct F ℓ).mapIso (e.app _ ≪≫ e'.app _ ≪≫
    (twistIso (constantIso F P.isSmooth ℓ) 0).symm) ≪≫ i.app _ ≪≫
      (shiftFunctorZero' _ _ (mul_zero 2)).app _⟩

end FurtherNotions.WebsterWilliamson
