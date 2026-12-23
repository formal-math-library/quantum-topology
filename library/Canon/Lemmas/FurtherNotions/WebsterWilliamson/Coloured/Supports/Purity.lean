import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.FreeValues
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Space
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Single

/-!
# Purity on quotient stacks

Let the group of a quotient stack be connected, and let several functions on the space have free
values on a closed subspace. Then the sections of the constant sheaf there with support in the zeros
of the functions are the constant sheaf on the zeros, with a twist and a shift, also if the group
only preserves the zeros and not the functions.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_closedPart_closedPart_iso`: purity.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Let a faithful exact functor `P` commute with a functor `Γ` on complexes. If the image of `Γ L`
is an object in one degree, then so is `Γ L`. -/
theorem nonempty_iso_single_shift {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (P : A ⥤ B) [P.Additive] [PreservesFiniteLimits P]
    [PreservesFiniteColimits P] [P.Faithful] {Γ : Plus A ⥤ Plus A} {Γ' : Plus B ⥤ Plus B}
    (c : Γ ⋙ P.mapDerivedPlus ≅ P.mapDerivedPlus ⋙ Γ') {L M : A} {X V : B} {d : ℤ}
    (e : P.obj L ≅ X) (i : Γ'.obj (((Plus.singleFunctor B 0).obj X)⟦(0 : ℤ)⟧) ≅
      ((Plus.singleFunctor B 0).obj V)⟦d⟧) (h : ∀ G, (P.obj G ≅ V) → Nonempty (G ≅ M)) :
    Nonempty (Γ.obj ((Plus.singleFunctor A 0).obj L) ≅ ((Plus.singleFunctor A 0).obj M)⟦d⟧) := by
  let N := Γ.obj ((Plus.singleFunctor A 0).obj L)
  let e' : P.mapDerivedPlus.obj (N⟦-d⟧) ≅ (Plus.singleFunctor B 0).obj V :=
    (P.mapDerivedPlus.commShiftIso (-d)).app N ≪≫ (shiftFunctor _ (-d)).mapIso (c.app _ ≪≫
      Γ'.mapIso ((singlePlusIso P).app L ≪≫ (Plus.singleFunctor B 0).mapIso e ≪≫
        ((shiftFunctorZero _ ℤ).app _).symm) ≪≫ i) ≪≫ shiftShiftNeg _ d
  obtain ⟨G, ⟨j⟩⟩ := exists_iso_single_of_mapDerivedPlus P e'
  obtain ⟨g⟩ := h G ((Plus.singleFunctor B 0).preimageIso ((singlePlusIso P).symm.app G ≪≫
    P.mapDerivedPlus.mapIso j.symm ≪≫ e'))
  exact ⟨(shiftNegShift N d).symm ≪≫
    (shiftFunctor _ d).mapIso (j ≪≫ (Plus.singleFunctor A 0).mapIso g)⟩

variable {k : Type} [Field k] [Fintype k] {T S : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] {φ : Map T S} {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] (h : φ.IsConnectedCover F)
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O]
  [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {κ : Type*}
  [Finite κ] {Z : Set (SemiInvariant T)} {c : κ → SemiInvariant T} (hc : ∀ V, HaveFreeValues V Z c)
  {U U₁ U₂ : OpenPart S} (h₁ : φ.IsComplement U₁ (Set.range c))
  (hU : φ.IsComplement U (Z ∪ Set.range c)) {q : Oˣ} (hq : (q : O) = Nat.card k) (u : Oˣ)

include h hc h₁ hU hq

omit h hU in
/-- Purity for functions with free values. -/
theorem nonempty_closedPart_preimage_iso_shift :
    Nonempty ((Charts.closedPart F O (openPreimage φ U₁) true).obj (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z))⟦(0 : ℤ)⟧) ≅
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
          (scalarAut _ (q ^ Nat.card κ * u)) (Z ∪ Set.range c)))⟦(0 - 2 * Nat.card κ : ℤ)⟧) := by
  let e₀ := Finite.equivFin κ
  have hl : {b | b ∈ (List.ofFn (c ∘ e₀.symm)).reverse} = Set.range c := Set.ext fun b ↦ by
    simpa using (e₀.symm.surjective.exists (p := (c · = b))).symm
  let V : OpenPart T := ⟨fun _ _ _ ↦ ⊤, fun _ _ _ x ↦
    ⟨⊤, fun B _ _ f ↦ iff_of_true trivial (Ideal.map_top f)⟩⟩
  obtain ⟨e₃⟩ := nonempty_closedPart_iso_foldr (F := F) (R := O) (U := openPreimage φ U₁)
    (fun p ↦ hl ▸ h₁ p.ring p.point) (((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z))⟦(0 : ℤ)⟧)
  obtain ⟨e₄⟩ := nonempty_foldr_closedPart_locallyConstantSheaf_iso (F := F) (ℓ := ℓ) hq (Z := Z)
    (c := c ∘ e₀.symm) (fun p i ↦ by
      rw [Set.image_comp]
      exact (hc V).isSmoothCoordinate (p := p) trivial
        fun ⟨j, hj, hj'⟩ ↦ hj.ne (e₀.symm.injective hj')) u 0
  have hr : Set.range (c ∘ e₀.symm) = Set.range c := e₀.symm.surjective.range_comp c
  rw [hr] at e₄
  exact ⟨e₃ ≪≫ e₄⟩

/-- **Purity on quotient stacks.** Let the inverse images of two sheaves on a connected cover be
constant sheaves: on the zeros of the functions in `Z`, and on the common zeros of these and of `r`
functions with free values. Then the sections of the first sheaf with support in the zeros of the
latter are the second sheaf, in the degree `2 r`. -/
theorem nonempty_closedPart_iso_shift {L B : Charts.WeilSheaf S F O}
    (e : (inverseImage h.isSmooth O).obj L ≅
      locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z)
    (e' : (inverseImage h.isSmooth O).obj B ≅ locallyConstantSheaf F (adicQuotients ℓ O)
      (scalarAut _ (q ^ Nat.card κ * u)) (Z ∪ Set.range c)) :
    Nonempty ((Charts.closedPart F O U₁ true).obj ((Plus.singleFunctor _ 0).obj L) ≅
      ((Plus.singleFunctor _ 0).obj B)⟦(0 - 2 * Nat.card κ : ℤ)⟧) := by
  have := h.faithful_inverseImage O
  obtain ⟨e₁⟩ := nonempty_closedPart_inverseImage_iso (F := F) h.isSmooth (R := O) (U := U₁)
  obtain ⟨e₂⟩ := nonempty_closedPart_preimage_iso_shift (F := F) (ℓ := ℓ) hc h₁ hq u
  exact nonempty_iso_single_shift (A := Charts.WeilSheaf S F O) (B := Charts.WeilSheaf T F O)
    (inverseImage (F := F) h.isSmooth O) e₁ e e₂ fun N i ↦ h.nonempty_iso _ _ hU i e'

/-- **Purity on quotient stacks** for the constant sheaf on a closed substack. -/
theorem nonempty_closedPart_closedPart_iso (h₂ : φ.IsComplement U₂ Z) :
    Nonempty ((Charts.closedPart F O U₁ true).obj ((Charts.closedPart F O U₂ false).obj
      ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) ∅))) ≅
      ((Charts.closedPart F O U false).obj ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
        (adicQuotients ℓ O) (scalarAut _ (q ^ Nat.card κ * u)) ∅)))⟦(0 - 2 * Nat.card κ : ℤ)⟧) := by
  have key {U : OpenPart S} {Z : Set (SemiInvariant T)} (hU : φ.IsComplement U Z) (u : Oˣ) :
      ∃ B, Nonempty ((inverseImage h.isSmooth O).obj B ≅
        locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z) ∧
        Nonempty ((Charts.closedPart F O U false).obj ((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) ∅)) ≅
            (Plus.singleFunctor _ 0).obj B) :=
    ⟨_, nonempty_inverseImage_closedPartObj_iso h.isSmooth _ _ fun p ↦ hU p.ring p.point,
      nonempty_closedPart_single_iso (isOpenQuotient_toClosedPart
        (Charts.openSubstack_of_hom F U) _)⟩
  obtain ⟨L, ⟨e⟩, ⟨i⟩⟩ := key h₂ u
  obtain ⟨B, ⟨e'⟩, ⟨i'⟩⟩ := key hU (q ^ Nat.card κ * u)
  obtain ⟨e₁⟩ := nonempty_closedPart_iso_shift h hc h₁ hU hq u e e'
  exact ⟨(Charts.closedPart F O U₁ true).mapIso i ≪≫ e₁ ≪≫ (shiftFunctor _ _).mapIso i'.symm⟩

end FurtherNotions.WebsterWilliamson
