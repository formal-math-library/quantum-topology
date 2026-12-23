import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.WittGroup.AnisotropicUnique
import Canon.TensorCat.WittNondegenerate

/-!
# The two descriptions of Witt equivalence agree

Two non-degenerate braided fusion categories `C` and `D` over an algebraically closed field of
characteristic zero are Witt equivalent when `C ⊠ Z(A₁)` and `D ⊠ Z(A₂)` are braided equivalent for
some fusion categories `A₁` and `A₂`; this holds exactly when `C ⊠ D^rev` is braided equivalent to
`Z(A)` for some fusion category `A` (Davydov–Müger–Nikshych–Ostrik 2013, §5).

* `FurtherNotions.isWittRelated_iff_isNondegenerateWittEquivalent`: the second description,
  `TensorCat.IsWittRelated`, is the first, `TensorCat.IsNondegenerateWittEquivalent`, for
  categories in any universes.
* `FurtherNotions.isWittRelated_of_isBraidedEquivalent`: the relation passes to braided equivalent
  categories.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u₁ u₂ u₃ u₄

namespace FurtherNotions

attribute [local instance] NondegenerateBraidedFusionCat.category
  NondegenerateBraidedFusionCat.preadditive NondegenerateBraidedFusionCat.linear
  NondegenerateBraidedFusionCat.monoidalCategory NondegenerateBraidedFusionCat.braidedCategory

section Transport

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]
  {C' : Type u₃} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C']
  {D' : Type u₄} [Category.{v} D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  [BraidedCategory D']

/-- A braided fusion category is braided equivalent to one with objects in any given universe. -/
theorem exists_isBraidedEquivalent_universe [IsFusion k C] :
    ∃ (C₀ : Type u₃) (_ : Category.{v} C₀) (_ : Preadditive C₀) (_ : Linear k C₀)
      (_ : MonoidalCategory C₀) (_ : BraidedCategory C₀), IsBraidedEquivalent k C C₀ := by
  obtain ⟨C₀, iC, iP, iL, iM, -, G, _, hG, _⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, u₃} k C
  let iB : BraidedCategory C₀ := BraidedCategory.ofFullyFaithful G
  let _ : G.Braided := braidedOfFullyFaithful G
  have h : IsBraidedEquivalent k C₀ C := ⟨G, inferInstance, hG, inferInstance⟩
  exact ⟨C₀, iC, iP, iL, iM, iB, h.symm⟩

/-- The Witt relation passes to braided equivalent categories, in any universes. -/
theorem isWittRelated_of_isBraidedEquivalent [IsAlgClosed k] [CharZero k]
    (hC : IsBraidedEquivalent k C' C) (hD : IsBraidedEquivalent k D' D)
    (h : IsWittRelated k C D) : IsWittRelated k C' D' := by
  obtain ⟨hFC, hFD, hMC, hMD, P, _, _, _, _, _, T, _, hT, hb, A, a, p, l, m, mp, ml, hA, hE⟩ := h
  have hP : IsFusion k P := hE.isTensorEquivalent.isFusion_iff.2
    (DrinfeldCenter.isFusion_of_isFusion_of_charZero k)
  obtain ⟨P', i₁, i₂, i₃, i₄, i₅, hP'⟩ :=
    exists_isBraidedEquivalent_universe.{w, v, _, max u₃ u₄ (v + 1)} (k := k) (C := P)
  obtain ⟨T', hTm', hT', hb'⟩ :=
    @exists_isDeligneProduct_isProdBraided_of_isBraidedEquivalent k _ C' _ _ _ _ _ D' _ _ _ _
      (reverseBraiding D') C _ _ _ _ _ D _ _ _ _ (reverseBraiding D) P _ _ _ _ _ P' _ _ _ _ _
      T _ hT hb hC hD.reverse hP'
  exact ⟨hC.isTensorEquivalent.isFusion_iff.2 hFC, hD.isTensorEquivalent.isFusion_iff.2 hFD,
    hC.hasTrivialMugerCenter_iff.2 hMC, hD.hasTrivialMugerCenter_iff.2 hMD, P', i₁, i₂, i₃, i₄, i₅,
    T', hTm', hT', hb', A, a, p, l, m, mp, ml, hA, hP'.symm.trans hE⟩

end Transport

section Agreement

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- **The two descriptions of Witt equivalence agree.**  Over an algebraically closed field of
characteristic zero, non-degenerate braided fusion categories `C` and `D` have `C ⊠ D^rev` braided
equivalent to the Drinfeld centre of a fusion category exactly when `C ⊠ Z(A₁)` and `D ⊠ Z(A₂)` are
braided equivalent for some fusion categories `A₁` and `A₂`.  Both relations are false for other
categories.  Both pass to small models, where they are equality in the Witt group. -/
theorem isWittRelated_iff_isNondegenerateWittEquivalent :
    IsWittRelated k C D ↔ IsNondegenerateWittEquivalent k C D := by
  constructor
  · intro h
    obtain ⟨hC, hD, hMC, hMD, -⟩ := id h
    obtain ⟨C₀, eC⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k C hMC
    obtain ⟨D₀, eD⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k D hMD
    have := NondegenerateBraidedFusionCat.small C₀
    have h₀ := NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittEquivalent.1
      (NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittRelated.2
        (isWittRelated_of_isBraidedEquivalent eC.symm eD.symm h))
    exact ⟨hMC, hMD, isWittEquivalent_of_isBraidedEquivalent_small eC
      (isWittEquivalent_of_isBraidedEquivalent_small eD h₀.symm).symm⟩
  · rintro ⟨hMC, hMD, h⟩
    obtain ⟨hC, hD, -⟩ := id h
    obtain ⟨C₀, eC⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k C hMC
    obtain ⟨D₀, eD⟩ := exists_nondegenerateBraidedFusionCat_isBraidedEquivalent k D hMD
    have := NondegenerateBraidedFusionCat.small C₀
    have h₀ : IsWittEquivalent k C₀.Obj D₀.Obj := isWittEquivalent_of_isBraidedEquivalent_small
      eC.symm (isWittEquivalent_of_isBraidedEquivalent_small eD.symm h.symm).symm
    exact isWittRelated_of_isBraidedEquivalent eC eD
      (NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittRelated.1
        (NondegenerateBraidedFusionCat.wittClass_eq_iff_isWittEquivalent.2 h₀))

end Agreement

end FurtherNotions
