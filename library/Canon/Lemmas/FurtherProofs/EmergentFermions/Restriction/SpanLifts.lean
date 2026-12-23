/-
Central homomorphisms restrict to the span of a centralizer.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingAdjoint
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingGenerator
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CommutingUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.SpanAdmits

/-!
# Central homomorphisms and the span of a centralizer

Let `N` be a nondegenerate class of endomorphisms of the unit of a connected fusion 2-category, and
`S` its centralizer. The structure 1-morphisms of a central homomorphism commute with `N`. So its
values are presented in `S`, and it restricts to the span of `S`.

* `FurtherProofs.EmergentFermions.exists_lifts`: the restriction.
-/

universe w₀ w v u w₁ v₁ u₁

open CategoryTheory Bicategory Limits TensorCat HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M}

/-- The inverse of an equivalence that commutes with `N` commutes with `N`. -/
theorem CommutesWith.inv {N : ObjectProperty (EndMonoidal MC.tensorUnit.unit)} {a a' : M}
    {h : BraidFamily MC.toTensorAssociator a} {h' : BraidFamily MC.toTensorAssociator a'}
    {n : FamilySquares MC.toTensorAssociator h} {n' : FamilySquares MC.toTensorAssociator h'}
    (e : Nonempty (h MC.tensorUnit.unit ≫ MC.tensorUnit.lApp a ≅ MC.tensorUnit.rApp a))
    (e' : Nonempty (h' MC.tensorUnit.unit ≫ MC.tensorUnit.lApp a' ≅ MC.tensorUnit.rApp a'))
    {E : Bicategory.Equivalence a a'} (hE : CommutesWith N n n' E.hom) :
    CommutesWith N n' n E.inv :=
  .of_adjunction e e' ⟨E.unit.hom, E.counit.hom, E.left_triangle_hom, E.right_triangle_hom⟩ hE

variable {k : Type w₀} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  [IsFusion k (EndMonoidal MC.tensorUnit.unit)]
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **Central homomorphisms restrict** to the span of the centralizer of a nondegenerate class `N`
of endomorphisms of the unit. -/
theorem exists_lifts (hC : IsFusionTwoCategory k MC)
    (hconn : ∀ c : M, ¬ IsZero (𝟙 c) → ∃ f : MC.tensorUnit.unit ⟶ c, ¬ IsZero f)
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    (N S : ObjectProperty (EndMonoidal MC.tensorUnit.unit)) [IsFusionSubcategory k N]
    [S.IsMonoidal] [S.IsStableUnderRetracts]
    (hN : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      HasTrivialMugerCenter N.FullSubcategory)
    (hS : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ
      S = centralizer N)
    (u : TwoHalfBraiding MC MC.tensorUnit.unit)
    (hu : CommutesWith N (tensorFamilySquares u.squares u.squares) u.squares
      (MC.tensorUnit.lApp MC.tensorUnit.unit))
    (K : CentralHomomorphism Br MC)
    (hι : CommutesWith N u.squares (K.halfBraiding MZ.tensorUnit.unit).squares K.ι.hom) :
    ∃ m : ∀ z, SpanMark S (K.obj z), (span S).Lifts K m ∧
      ∀ z, CommutesWith N u.squares (K.halfBraiding z).squares (m z).point := by
  have hprop : ∀ {p}, CommutesWith N u.squares u.squares p → S p := fun {p} hp => by
    rw [hS]
    exact (commutesWith_unit_iff θ u p).1 hp
  choose g r adj s hs hg hr using fun z => exists_commuting_generator hC hconn θ N hN u
    (K.halfBraiding z)
  let m : ∀ z, SpanMark S (K.obj z) := fun z =>
    ⟨g z, r z, hprop ((hg z).comp (hr z)), adj z, s z, hs z⟩
  have hu' := nonempty_app_lApp_iso u
  have hK := fun z => nonempty_app_lApp_iso (K.halfBraiding z)
  have hl : CommutesWith N u.squares (tensorFamilySquares u.squares u.squares)
      (MC.tensorUnit.leftUnitor.inv.app MC.tensorUnit.unit) :=
    .inv (E := appEquivalence MC.tensorUnit.leftUnitor MC.tensorUnit.unit)
      (nonempty_tensorFamily_lApp_iso hu' hu') hu' hu
  refine ⟨m, ⟨⟨fun {y z} f => ?_, fun y z => ?_, fun y z => ?_, ?_, ?_⟩, fun z => ?_⟩, hg⟩
  · exact hprop ((hg y).comp ((CommutesWith.of_cellNatural (K.cell_natural f)).comp (hr z)))
  · exact hprop ((hl.comp ((hg y).tensor (hg z))).comp
      ((CommutesWith.of_cellNatural (K.tensorLift_natural y z)).comp (hr _)))
  · exact hprop ((hg _).comp ((CommutesWith.inv (E := appEquivalence K.χ (y, z))
      (nonempty_tensorFamily_lApp_iso (hK y) (hK z)) (hK _)
      (.of_cellNatural (K.tensorLift_natural y z))).comp
        ((CommutesWith.tensor (hr y) (hr z)).comp hu)))
  · exact SpanMark.prop_of_homMk_eq (hprop (hι.comp (hr _))) (Ho.homMk_congr (λ_ _))
  · exact SpanMark.prop_of_homMk_eq (hprop ((hg _).comp (.inv hu' (hK _) hι)))
      (Ho.homMk_congr (whiskerLeftIso _ (ρ_ _)))
  · exact span_admits S _ _

end FurtherProofs.EmergentFermions
