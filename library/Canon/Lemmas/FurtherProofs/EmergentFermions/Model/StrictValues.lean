import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.StrictCells
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Squares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.Groups

/-!
# Values of strict half-braidings

The half-braiding of a central element at which an associator is trivial consists of units. All its
cells at lines have the value one.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.value_squares`
* `FurtherProofs.EmergentFermions.FermionDelooping.value_monoidality`
* `FurtherProofs.EmergentFermions.FermionDelooping.nonempty_isLine`: equivalences are lines.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

open StepDelooping HigherFusion FermionDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {P : LineCrossing F}

namespace AssociatorCochain.IsTrivialAt

variable {K : Type w} [Group K] {c : CentralInvolution K} {x : AssociatorCochain c} {u : K}
  (hu : x.IsTrivialAt u)

include hu

theorem twist_left (k : K) : x.twist u k = 0 := by
  have h := x.charge_shift 0 0 1 u k 1
  rw [c.shift_zero, c.shift_zero, hu.left, hu.left, zero_add, mul_one] at h
  exact h.symm

theorem twist_right (k : K) : x.twist k u = 0 := by
  have h := x.charge_shift 0 0 1 k u 1
  rw [c.shift_zero, c.shift_zero, hu.middle, hu.middle, zero_add, mul_one] at h
  exact h.symm

end AssociatorCochain.IsTrivialAt

namespace FermionDelooping

variable {K : Type w} [Group K] {c : CentralInvolution K}

section StrictCells

variable {x : AssociatorCochain c} {u : K} (hu : x.IsTrivialAt u)

noncomputable instance (k : FermionDelooping F c) : IsLine ((strictCells P hu).app k) :=
  ⟨0, F.unit⟩

@[simp] theorem charge_strictCells (k : FermionDelooping F c) :
    IsLine.charge ((strictCells P hu).app k) = 0 := rfl

theorem value_squares {k l : FermionDelooping F c} (f : k ⟶ l) [IsLine f] :
    Value ((strictCells P hu).squares f).hom 1 :=
  FermionLines.HasValue.associator F.unit (IsLine.iso (f := f)) F.unit

theorem value_monoidality (k l : FermionDelooping F c) :
    Value ((strictCells P hu).monoidality k l).hom 1 := by
  have h {a : ZMod 2} (ha : a = 0) :
      F.HasValue (Iso.refl (F.line a)) F.unit (F.unitIso ha).inv 1 := by
    subst ha
    exact ⟨rfl, by simp [FermionLines.unitIso]⟩
  have h₁ := ((h (hu.left k.elt l.elt)).tensor ((FermionLines.HasValue.id F.unit).tensor
    (h (hu.right k.elt l.elt)))).comp (FermionLines.HasValue.inv (f := (λ_ (𝟙_ M)) ⊗ᵢ
      ((F.unitIso (hu.middle k.elt l.elt)).symm ⊗ᵢ (λ_ (𝟙_ M))))
    ((FermionLines.HasValue.leftUnitor F.unit).tensor ((h (hu.middle k.elt l.elt)).tensor
      (FermionLines.HasValue.leftUnitor F.unit))) (z' := 1) (by simp))
  simp only [mul_one] at h₁
  exact h₁

end StrictCells

/-- The equivalences of the delooping of an Ising category are lines. -/
theorem nonempty_isLine [TensorCat.IsFusion ℂ M] (hF : F.IsIsing) (hc : c.elt ≠ 1)
    {A B : FermionDelooping F c} {f : A ⟶ B} (hf : Bicategory.IsEquivalence f) :
    Nonempty (IsLine f) := by
  obtain rfl := eq_of_isEquivalence hF hc hf
  have := TensorCat.IsFusion.simple_unit ℂ M
  have hs : Simple (Hom.obj f) := by
    obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := hf
    exact simple_of_tensorIso_unit (Y := Hom.obj g) (morIso i.symm) (morIso j)
  obtain ⟨δ, hδ, h⟩ := (Hom.isStep f).resolve_left (Simple.not_isZero _)
  obtain rfl : δ = 0 := c.eq_of_shift_eq hc (h.symm.trans (c.shift_zero _).symm)
  obtain ⟨σ, -, hσ, h⟩ := hF
  obtain ⟨a, ⟨i⟩⟩ | ⟨⟨i⟩⟩ := h _ hs
  · exact ⟨⟨a, i⟩⟩
  · exact absurd (hδ.eq (hσ.of_retract (.ofIso i)) (Simple.not_isZero _)) zero_ne_one

end FermionDelooping

end FurtherProofs.EmergentFermions
