/-
The value of two ribbon graphs side by side, with the 1-handles of both put in.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Row
import Canon.Lemmas.FurtherNotions.KirbyValue.Numbering

/-!
# The value of two ribbon graphs side by side

The colours of a ribbon graph over `N` handles and those of a ribbon graph over `M` handles are
colours over `N + M` handles.  If the value of a third graph with such colours is the tensor product
of the two values, then this remains true when all handles are put in.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Combination.beside`: combinations of Kirby tangles side by side.

## Main results

* `FurtherNotions.RelativeHandlebody.closedVal_eq_beside`: the handles of both graphs are put in.
-/

open CategoryTheory MonoidalCategory Kirby RibbonGraphB Set Function
open FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open LatticeConjectures.Skein (mapSpaceFigure)

universe w v u

noncomputable section

namespace FurtherNotions

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ} {X X' Y Y' : C}

/-- Equal morphisms between equal objects have equal parts with all handles put in. -/
theorem KirbyPlug.contract_heq {hθ : TensorCat.IsRibbon θ} {N : ℕ} (hX : X = X') (hY : Y = Y')
    {f : (handles hθ R N).Hom X Y} {f' : (handles hθ R N).Hom X' Y'} (h : f ≍ f') :
    contract f ≍ contract f' := by
  subst hX hY h
  rfl

/-- Equal morphisms between equal objects differ by the identifications of the objects. -/
theorem KirbyPlug.eq_comp_eqToHom_of_heq {E : Enlargement.{w} R} (hX : X = X') (hY : Y = Y')
    {f : E.Hom X Y} {f' : E.Hom X' Y'} (h : f ≍ f') :
    f = E.comp (E.of (eqToHom hX)) (E.comp f' (E.of (eqToHom hY.symm))) := by
  subst hX hY h
  exact ((E.id_comp _).trans (E.comp_id _)).symm

end

namespace RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory arrowMonoid

variable {s t s' t' : ℕ}

/-- Linear combinations of Kirby tangles side by side. -/
def Combination.beside (a : Combination s t) (b : Combination s' t') :
    Combination (s + s') (t + t') :=
  let E := linear kirbyRings (ULift.{1} ℤ)
  E.comp (E.of (eqToHom (tensorObj_pairs s s')))
    (E.comp (E.tensor a b) (E.of (eqToHom (tensorObj_pairs t t').symm)))

/-- Single Kirby tangles side by side, as combinations, are the combination of the one tangle that
consists of both. -/
theorem Combination.beside_of (f : KirbyTangleCat.mk (2 * s) ⟶ ⟨2 * t⟩)
    (g : KirbyTangleCat.mk (2 * s') ⟶ ⟨2 * t'⟩) :
    Combination.beside ((linear kirbyRings _).of f) ((linear kirbyRings _).of g) =
      (linear kirbyRings (ULift.{1} ℤ)).of (pairsTensor f g) := by
  simp only [Combination.beside, pairsTensor, Enlargement.of_comp, Enlargement.of_tensor]

/-- A combination that agrees with the tensor product of two others, up to the names of its ends,
is given by the two side by side. -/
theorem Combination.eq_beside_of_heq {a : Combination s t} {b : Combination s' t'}
    {c : Combination (s + s') (t + t')}
    (h : c ≍ (linear kirbyRings (ULift.{1} ℤ)).tensor a b) : c = a.beside b :=
  eq_comp_eqToHom_of_heq (tensorObj_pairs s s') (tensorObj_pairs t t') h

/-- **The value of two ribbon graphs side by side**: when the handles of both are put in, it is
still the product of the two values. -/
theorem closedVal_eq_beside {N M : ℕ}
    {F : Map (handles KirbyValue.isRibbon_twist kirbyRings N)
      (handles KirbyValue.isRibbon_twist kirbyRings (N + M))}
    {G : Map (handles KirbyValue.isRibbon_twist kirbyRings M)
      (handles KirbyValue.isRibbon_twist kirbyRings (N + M))}
    (hFG : ∀ {X Y X' Y' : KirbyTangleCat}
      (f : (handles KirbyValue.isRibbon_twist kirbyRings N).Hom X Y)
      (g : (handles KirbyValue.isRibbon_twist kirbyRings M).Hom X' Y'),
        contract ((handles KirbyValue.isRibbon_twist kirbyRings (N + M)).tensor (F.map f)
          (G.map g)) = (linear kirbyRings (ULift.{1} ℤ)).tensor (contract f) (contract g))
    {D : FeetDiagram N s t} {D' : FeetDiagram M s' t'} {D₁ : FeetDiagram (N + M) s t}
    {D₁' : FeetDiagram (N + M) s' t'} {H : FeetDiagram (N + M) (s + s') (t + t')}
    (h₁ : D₁.figure = mapSpaceFigure F.functor D.figure)
    (h₂ : D₁'.figure = mapSpaceFigure G.functor D'.figure)
    (h : Arrow.mk (H.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
          (isCentred_footBoundary _ _) (isCentred_footBoundary _ _)) =
      Arrow.mk (D₁.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
          (isCentred_footBoundary _ _) (isCentred_footBoundary _ _)) *
        Arrow.mk (D₁'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist)
          (isCentred_footBoundary _ _) (isCentred_footBoundary _ _))) :
    closedVal H = Combination.beside (closedVal D) (closedVal D') := by
  refine Combination.eq_beside_of_heq (HEq.trans ?_ (heq_of_eq (hFG _ _)))
  refine contract_heq (tensorObj_pairs s s') (tensorObj_pairs t t') ?_
  refine (eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans ?_)
  refine HEq.trans ?_ (heq_of_eq (congrArg₂ (fun a b => a ⊗ₘ b) (presentedVal_eq_map h₁)
    (presentedVal_eq_map h₂)))
  obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ (_ ⊗ₘ _)).1 h
  refine HEq.trans ((heq_of_eq e).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))
    (tensorHom_heq (evalObj_footBoundary s) (evalObj_footBoundary t)
    (evalObj_footBoundary s') (evalObj_footBoundary t')
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)

end RelativeHandlebody

end FurtherNotions

end
