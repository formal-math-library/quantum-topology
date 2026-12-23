/-
The marked objects have opposite marks.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.Odd
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.ParityParts
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.Parity

/-!
# The parity of marked objects

Let `s` be an involution of the unit with its half-braiding in a linear monoidal bicategory. The
negative of a mark is an opposite mark: every 1-morphism between marked objects is the sum of an
even and an odd one, and there are no 2-morphisms between even and odd ones.

* `FurtherProofs.EmergentFermions.eq_zero_of_cellsCommute_neg`
* `FurtherProofs.EmergentFermions.markedParity`: the opposite marks.
-/

universe w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)] {k : Type*} [Field k]
  [∀ a b : D, Linear k (a ⟶ b)]

variable (k) in
/-- A 2-morphism between two legs vanishes if a pair of 2-morphisms commutes with the squares at one
leg and up to the sign with those at the other. -/
private theorem eq_zero_of_squareComm_neg [LocallyLinear k D] (h2 : (2 : k) ≠ 0) {a b a' b' : D}
    {u u₁ : a ⟶ a'} {v v₁ : b ⟶ b'} {x y : a ⟶ b} {x' y' : a' ⟶ b'} {n : u ≫ x' ≅ x ≫ v}
    {n₁ : u₁ ≫ x' ≅ x ≫ v₁} {m : u ≫ y' ≅ y ≫ v} {m₁ : u₁ ≫ y' ≅ y ≫ v₁} {η : u ⟶ u₁}
    {θ : v ⟶ v₁} (hn : LegsComm n n₁ η θ) (hm : LegsComm m m₁ η θ) {κ : x ≅ y} {l : x' ⟶ y'}
    (h : SquareComm n m κ.hom l) (h₁ : SquareComm n₁ m₁ κ.hom (-l))
    (hx : Bicategory.IsEquivalence x) : θ = 0 := by
  unfold SquareComm LegsComm at *
  have h₂ : η ▷ x' ≫ n₁.hom ≫ κ.hom ▷ v₁ = η ▷ x' ≫ u₁ ◁ l ≫ m₁.hom := by
    rw [reassoc_of% hn, whisker_exchange, ← reassoc_of% h, ← hm, whisker_exchange_assoc]
  have h₃ : u₁ ◁ l = -(u₁ ◁ (-l)) := by
    rw [← neg_one_smul k l, LocallyLinear.whiskerLeft_smul, neg_one_smul, neg_neg]
  rw [h₃, Preadditive.neg_comp, h₁, Preadditive.comp_neg, eq_neg_iff_add_eq_zero, ← two_smul k,
    smul_eq_zero, or_iff_right h2, reassoc_of% hn] at h₂
  refine hx.whiskerLeft_injective ((cancel_mono (κ.hom ▷ v₁)).1 ((cancel_epi n.hom).1 ?_))
  have h₄ : x ◁ (0 : v ⟶ v₁) = 0 := by
    rw [← zero_smul k (0 : v ⟶ v₁), LocallyLinear.whiskerLeft_smul, zero_smul]
  rw [h₂, h₄, Limits.zero_comp, Limits.comp_zero]

variable {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj}

/-- **There are no 2-morphisms from an even to an odd 1-morphism.** -/
theorem eq_zero_of_cellsCommute_neg (hs : Bicategory.IsEquivalence s) (hD : MD.IsLinear k)
    (h2 : (2 : k) ≠ 0) {y z : D} {κ : CellAt U.braiding.app U.braiding.app s y}
    {l : CellAt U.braiding.app U.braiding.app s z} {f g : y ⟶ z}
    (hf : CellsCommute U.braiding.squares U.braiding.squares f κ l)
    (hg : CellsCommute U.braiding.squares U.braiding.squares g κ (negCell l)) (η : f ⟶ g) :
    η = 0 := by
  have := hD.toLocallyLinear
  have hn : LegsComm (U.braiding.squares f) (U.braiding.squares g)
      (leftMap₂ MD.tensorUnit.unit η) (rightMap₂ η MD.tensorUnit.unit) :=
    U.braiding.braid.naturality_naturality η
  have hU : Bicategory.IsEquivalence (U.braiding.app y) := by
    obtain ⟨E, hE⟩ := U.braiding.isEquivalence y
    exact (show Bicategory.IsEquivalence (U.braiding.braid.app y) from
      hE ▸ ⟨E.inv, ⟨E.unit⟩, ⟨E.counit⟩⟩)
  have h₀ : rightMap₂ (S := MD.toTensorAssociator) (0 : f ⟶ g) MD.tensorUnit.unit = 0 := by
    have h := hD.map₂_smul_left 0 (0 : f ⟶ g) (𝟙 (𝟙 MD.tensorUnit.unit))
    rwa [zero_smul, zero_smul] at h
  refine injective_rightMap₂_unit (C := MD) (Eq.trans ?_ h₀.symm)
  exact eq_zero_of_squareComm_neg k h2 ((legsComm_tensorInterchange_symm (s := s) η).pasteNat hn)
    (hn.pasteNat (legsComm_tensorInterchange (s := s) η)) hf hg
    ((SymBicatGeneral.isEquivalence_tensorHom MD.toTensorAssociator hs (.id y)).comp hU)

variable (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj)

/-- **The negative of a mark is an opposite mark.** -/
def markedParity (hD : MD.IsLinear k) (h2 : (2 : k) ≠ 0)
    (hi : ∀ a b : D, IsIdempotentComplete (a ⟶ b)) : (marked μ).Parity :=
  have := hD.toLocallyLinear
  { Opposite p q := q.1 = negCell p.1
    exists_opposite p := ⟨⟨negCell p.1, p.2.neg (k := k)⟩, rfl⟩
    symm {_ p q} h := by
      rw [h]
      exact Iso.ext (neg_neg _).symm
    mem {_ _ p p' q q' f} hp hq h := by
      change CellsCommute _ _ f p'.1 q'.1
      rw [hp, hq]
      exact CellsCommute.neg (k := k) h
    tensor_left {_ _ p p'} h q := by
      change (passing (unitBraided U) (unitBraided U) s).tensorMark p'.1 q.1 = _
      rw [h]
      exact passing_tensorMark_neg_left hD _ _
    tensor_right {_ _} p {q q'} h := by
      change (passing (unitBraided U) (unitBraided U) s).tensorMark p.1 q'.1 = _
      rw [h]
      exact passing_tensorMark_neg_right hD _ _
    exists_parts {y z} p {q q'} h f := by
      have := hi y z
      obtain ⟨f₁, f₂, i₁, p₁, i₂, p₂, h₁, h₂, h₃, -⟩ := exists_parity_parts hD h2 p.2 q.2 f
      exact ⟨f₁, f₂, i₁, p₁, i₂, p₂, h₂, (h ▸ h₃ : CellsCommute _ _ f₂ p.1 q'.1), h₁⟩
    eq_zero {_ _ p q q' f g} h hf hg η :=
      eq_zero_of_cellsCommute_neg ⟨s, ⟨μ.symm⟩, ⟨μ⟩⟩ hD h2 hf (h ▸ hg) η }

end FurtherProofs.EmergentFermions

end
