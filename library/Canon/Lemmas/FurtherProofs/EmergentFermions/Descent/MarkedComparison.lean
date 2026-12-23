import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.CentralComparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Descent.DeckBraiding
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.MarkedDatum

/-!
# Comparisons of marked data

The group of the marked objects is a double cover. A comparison of the marked data of two data that
the deck transformation passes compares the data over this cover.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum.deck`: the deck transformation.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.EmergentFermions.FermionDatum

/-- The deck transformation of the marked elements: it changes the mark alone. -/
def deck (d : FermionDatum) : CentralInvolution d.marked.group :=
  BitExtension.involution d.twistCocycle

variable {d d' : FermionDatum}

theorem markedProj_eq_one_iff (g : d.marked.group) :
    d.markedProj g = 1 ↔ g = 1 ∨ g = d.deck.elt := by
  have h := BitExtension.congruent_iff (t := d.twistCocycle) (k := g) (l := 1)
  refine h.symm.trans ⟨fun ⟨e, he⟩ => ?_, ?_⟩
  · obtain rfl | rfl := bit_cases e
    · exact .inl (he.trans (CentralInvolution.shift_zero _ _))
    · exact .inr (he.trans ((CentralInvolution.shift_one _ _).trans (mul_one _)))
  · rintro (rfl | rfl)
    exacts [.of_eq rfl, .elt_one]

/-- **A comparison of marked data that the deck transformation passes** compares the data over the
double cover of the marked elements. -/
theorem Comparison.nonempty_centralComparison (E : d.marked.Comparison d'.marked)
    (hd : d.cochain.twist 1 1 = 0) (hu : E.equiv d.deck.elt = d'.deck.elt)
    (hq : ∀ g, E.cochain.charge d.deck.elt g = E.cochain.charge g d.deck.elt)
    {κ : d.marked.group → ℂˣ} (hκ : ∀ e g, κ (d.marked.involution.shift e g) = κ g)
    (hS : ∀ g h, E.scalar d.deck.elt g h * E.scalar g h d.deck.elt * κ (g * h) =
      E.scalar g d.deck.elt h * κ g * κ h) : Nonempty (d.CentralComparison d') := by
  have h1 : d.cochain.twist 1 1 + 1 = 1 := by rw [hd, zero_add]
  exact ⟨{
    cover := d.marked.group
    involution := d.marked.involution
    deck := d.deck
    left := d.markedProj
    right := d'.markedProj.comp E.equiv.toMonoidHom
    left_surjective := fun k => ⟨⟨k, 0⟩, rfl⟩
    right_surjective := fun k => ⟨E.equiv.symm ⟨k, 0⟩,
      congrArg d'.markedProj (E.equiv.apply_symm_apply _)⟩
    left_eq_one_iff := markedProj_eq_one_iff
    right_eq_one_iff := fun g => (markedProj_eq_one_iff (E.equiv g)).trans (by
      rw [← hu, E.equiv.apply_eq_iff_eq, map_eq_one_iff E.equiv E.equiv.injective])
    left_involution := rfl
    right_involution := congrArg d'.markedProj E.map_involution
    mark := BitExtension.bit
    mark_mul := BitExtension.bit_mul
    mark_deck := h1
    mark_involution := h1
    cochain := E.cochain
    compares := E.compares
    scalar := E.scalar
    isAssocScalar := E.isAssocScalar
    isHomomorphismScalar := E.isHomomorphismScalar
    charge_deck := hq
    phase := κ
    phase_shift := hκ
    scalar_deck := hS }⟩

/-- The deck transformation has a strict half-braiding. -/
theorem isTrivialAt_deck (hd : d.cochain.IsNormal) : d.marked.cochain.IsTrivialAt d.deck.elt where
  comm k := (d.deck.comm k).symm
  left _ _ := hd.one_left _ _
  middle _ _ := hd.one_middle _ _
  right _ _ := hd.one_right _ _

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F}

/-- **A comparison of marked data that takes the half-braiding of one deck transformation to that of
the other** compares the data over the double cover of the marked elements. -/
theorem Comparison.nonempty_centralComparison_of_isImage (hF : F.IsIsing)
    (E : d.marked.Comparison d'.marked) (hd : d.cochain.IsNormal) (hd' : d'.cochain.IsNormal)
    (h : (FermionDelooping.strictCells P (isTrivialAt_deck hd)).IsImage
      (E.homomorphism P).toMonoidalHomomorphismData
        (FermionDelooping.strictCells P (isTrivialAt_deck hd'))) :
    Nonempty (d.CentralComparison d') := by
  obtain ⟨hu, hq, κ, hκ, hS⟩ :=
    E.toHom.exists_phase hF h (a := BitExtension.bit) BitExtension.bit_mul fun g => by
      change d'.cochain.twist 1 1 + 1 + g.bit + d'.cochain.twist d'.involution.elt g.elt = g.bit + 1
      rw [d'.twist_involution_left, hd'.twist_one_left]
      ring
  exact E.nonempty_centralComparison (hd.twist_one_left 1) hu hq hκ hS

end FurtherProofs.EmergentFermions.FermionDatum
