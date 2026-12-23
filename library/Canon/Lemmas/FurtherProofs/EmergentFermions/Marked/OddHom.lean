/-
1-morphisms from the marked unit and from the odd object.
-/
import Canon.Lemmas.FurtherNotions.FusionTwo.UnitUnique
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.InvolutiveSign
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Odd
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.ParityParts
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PassingSums
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Linear

/-!
# 1-morphisms from the unit and from the odd object

Among the objects of a fusion 2-category that are marked by cells over an involution `s` of the
unit, a nonzero 1-morphism from the unit below gives one from the marked unit or from the odd
object. If `s` is a fermion and the only simple endomorphism of the unit beside the identity, then
there is no nonzero 1-morphism from the marked unit to the odd object.

## Main results

* `FurtherProofs.EmergentFermions.exists_hom_unitObj_or_oddObject`
* `FurtherProofs.EmergentFermions.isZero_unitObj_oddObject`
-/

universe w₀ w v u

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {k : Type w₀} [Field k]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}

omit [∀ a b : D, Linear k (a ⟶ b)] in
/-- A 1-morphism of marked objects is zero exactly if the one below is. -/
theorem isZero_marked_iff {X Y : (marked μ).Obj} {f : X ⟶ Y} : IsZero f ↔ IsZero f.hom := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  exact ⟨congrArg Restriction.Cell.val, fun h => Restriction.Cell.ext h⟩

variable [CharZero k]

/-- **A nonzero 1-morphism from the unit below** gives one from the marked unit or from the odd
object. -/
theorem exists_hom_unitObj_or_oddObject (hD : IsFusionTwoCategory k MD) (n : (marked μ).Obj)
    {x : MD.tensorUnit.unit ⟶ n.obj} (hx : ¬ IsZero x) :
    (∃ y : (marked μ).unitObj ⟶ n, ¬ IsZero y) ∨
      ∃ y : oddObject μ hD.isLinear ⟶ n, ¬ IsZero y := by
  have := hD.isLinear.toLocallyLinear
  have := (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple MD.tensorUnit.unit n.obj).1
  obtain ⟨x₁, x₂, ι₁, π₁, ι₂, π₂, h, h₁, h₂, -⟩ :=
    exists_parity_parts hD.isLinear (two_ne_zero (α := k)) (isInvolutive_unitMark μ) n.mark.2 x
  by_cases hx₁ : IsZero x₁
  · refine .inr ⟨⟨x₂, ?_⟩, fun hy => hx ((IsZero.iff_id_eq_zero x).2 ?_)⟩
    · have h₃ := h₂.neg (k := k)
      rwa [show negCell (negCell n.mark.1) = n.mark.1 from Iso.ext (neg_neg _)] at h₃
    · have hx₂ : IsZero x₂ := isZero_marked_iff.1 hy
      rw [← h, hx₁.eq_of_src ι₁ 0, hx₂.eq_of_src ι₂ 0, comp_zero, comp_zero, add_zero]
  · exact .inl ⟨⟨x₁, h₁⟩, fun hy => hx₁ (isZero_marked_iff.1 hy)⟩

/-- **No nonzero 1-morphism goes from the marked unit to the odd object**, if `s` is a fermion and
the only simple endomorphism of the unit beside the identity. -/
theorem isZero_unitObj_oddObject (hD : IsFusionTwoCategory k MD)
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s))
    (hend : ∀ f : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, Simple f →
      Nonempty (f ≅ 𝟙 _) ∨ Nonempty (f ≅ s))
    (y : (marked μ).unitObj ⟶ oddObject μ hD.isLinear) : IsZero y := by
  have := hD.isLinear.toLocallyLinear
  have := hD.simple_unit
  have := (hD.isFiniteSemisimpleTwoCategory.isFiniteSemisimple MD.tensorUnit.unit
    MD.tensorUnit.unit).1
  by_contra hy
  obtain ⟨g, hg⟩ : ∃ g : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, g = y.hom := ⟨_, rfl⟩
  obtain ⟨f, hf, ⟨r⟩⟩ := exists_simple_retract (hg ▸ isZero_marked_iff.not.1 hy : ¬ IsZero g)
  let ε := (passing (unitBraided U) (unitBraided U) s).unitMark
  have h₁ : CellsCommute U.braiding.squares U.braiding.squares f ε (negCell ε) :=
    CellsCommute.of_sum (X := unitBraided U) (X' := unitBraided U) hD.isLinear (J := Unit)
      (fun _ => r.i) (fun _ => r.r) (by simp) fun _ => hg ▸ y.mem
  have key {g : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit} (hg : Bicategory.IsEquivalence g)
      (i : f ≅ g) (h₂ : CellsCommute U.braiding.squares U.braiding.squares g ε ε) : False := by
    have h₃ := (CellsCommute.of_iso (X := unitBraided U) (X' := unitBraided U) i h₁).neg (k := k)
    rw [show negCell (negCell ε) = ε from Iso.ext (neg_neg _)] at h₃
    have h₄ : ε.hom = -ε.hom := congrArg Iso.hom
      (CellsCommute.source_unique (X := unitBraided U) (X' := unitBraided U) hg h₂ h₃)
    have h₅ : ε.hom = 0 := (smul_eq_zero.1 ((two_smul k ε.hom).trans
      (eq_neg_iff_add_eq_zero.1 h₄))).resolve_left two_ne_zero
    have hU : Bicategory.IsEquivalence (U.braiding.app MD.tensorUnit.unit) := by
      obtain ⟨E, hE⟩ := U.braiding.isEquivalence MD.tensorUnit.unit
      exact (show Bicategory.IsEquivalence (U.braiding.braid.app _) from
        hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)
    have h₆ := id_eq_zero_of_isEquivalence (k := k)
      ((SymBicatGeneral.isEquivalence_tensorHom _ ⟨s, ⟨μ.symm⟩, ⟨μ⟩⟩ (.id _)).comp hU)
      (by rw [← ε.hom_inv_id, h₅, zero_comp]) (MD.tensorUnit.lApp MD.tensorUnit.unit)
    obtain ⟨l, -, ⟨θ⟩⟩ := FurtherNotions.UnitUnique.isEquivalence_lApp MD.tensorUnit
      MD.tensorUnit.unit
    exact Simple.not_isZero (𝟙 MD.tensorUnit.unit)
      ((isZero_comp_right k l ((IsZero.iff_id_eq_zero _).2 h₆)).of_iso θ.symm)
  rcases hend f hf with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
  · exact key (.id _) i (cellsCommute_id (X := unitBraided U) (X' := unitBraided U) ε)
  · exact key ⟨s, ⟨μ.symm⟩, ⟨μ⟩⟩ i (cellsCommute_of_endSwap hs ε)

end FurtherProofs.EmergentFermions
