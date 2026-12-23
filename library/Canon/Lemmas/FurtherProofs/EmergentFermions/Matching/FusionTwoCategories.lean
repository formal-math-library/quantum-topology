import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PresentationUniqueness
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Elementary
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Existence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationComparison

/-!
# The fusion 2-categories of a supercohomology class

Data that comparisons connect present the same fusion 2-categories. So do the data of cocycles of
one supercohomology class.

## Main results

* `FurtherProofs.EmergentFermions.nonempty_presentation_iff_of_cls_eq`
-/

universe w v u w' v' u'

open CategoryTheory Bicategory MonoidalCategory HigherFusion StatementNotions

namespace FurtherProofs.EmergentFermions

variable {M : Type 1} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {P : LineCrossing F} {d d' : FermionDatum} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- Monoidal equivalences carry presentations. -/
theorem FermionDatum.Presentation.nonempty_of_areMonoidallyEquivalent {D' : Type u'}
    [Bicategory.{w', v'} D'] [∀ a b : D', Preadditive (a ⟶ b)] [∀ a b : D', Linear ℂ (a ⟶ b)]
    {MD' : MonoidalBicategory D'} (p : d.Presentation P MD)
    (h : AreMonoidallyEquivalent ℂ MD MD') : Nonempty (d.Presentation P MD') :=
  let ⟨H, hl, he⟩ := h
  let ⟨q, _⟩ := p.exists_along H ⟨fun {a b _ _} _ _ => (hl.additive a b).map_add,
    fun {a b _ _} r η => (hl.linear a b).map_smul η r⟩ he.isBiequivalence
  ⟨q⟩

variable [TensorCat.IsFusion ℂ M] {S : FiniteSupergroup.{0}}
  {γ γ' : S.carrier → S.carrier → ZMod 2} (hF : F.IsIsing) (hD : IsFusionTwoCategory ℂ MD)
include hF hD

/-- Data that comparisons connect present the same fusion 2-categories. -/
theorem nonempty_presentation_iff_of_eqvGen
    (h : Relation.EqvGen (fun d d' : FermionDatum => Nonempty (d.Comparison d')) d d') :
    Nonempty (d.Presentation P MD) ↔ Nonempty (d'.Presentation P MD) := by
  induction h with
  | rel d d' h =>
    obtain ⟨E⟩ := h
    refine ⟨fun ⟨p⟩ => ?_, fun ⟨p⟩ => ⟨p.comap E⟩⟩
    obtain ⟨D', _, _, _, MD', hD', ⟨p'⟩⟩ := exists_fusionTwoCategory P d' hF
    exact p'.nonempty_of_areMonoidallyEquivalent
      (areMonoidallyEquivalent_of_presentation hD' hD (p'.comap E) p)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **Cocycles of one supercohomology class present the same fusion 2-categories.** -/
theorem nonempty_presentation_iff_of_cls_eq (hS : S.IsFermionic) {x : GroupCocycle S γ}
    {y : GroupCocycle S γ'} (h : x.cls = y.cls) (hd : Matches x.val d.cochain d.scalar)
    (hd' : Matches y.val d'.cochain d'.scalar) :
    Nonempty (d.Presentation P MD) ↔ Nonempty (d'.Presentation P MD) := by
  obtain ⟨z, hz, hz'⟩ := exists_cls_withParity y x
  obtain ⟨d₁, h₁⟩ := z.isInvariant.exists_matches hS
  exact nonempty_presentation_iff_of_eqvGen hF hD (.trans _ _ _
    (GroupCocycle.comparable_of_cls_eq hS (h.trans hz'.symm) hd h₁)
    (.symm _ _ (.rel _ _ (y.isInvariant.comparison_withParity hd' x.parity_move (hz ▸ h₁)))))

end FurtherProofs.EmergentFermions
