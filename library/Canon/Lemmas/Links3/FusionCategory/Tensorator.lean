import Canon.Lemmas.Links3.FusionCategory.Members
import Canon.Published3.FusionCategory.FSymbolsOfBases

/-!
# The functor from coordinates on the product of two objects

For the functor from coordinates to a fusion category with splitting bases, the isomorphism from the
product of the images of two objects to the image of their product consists of the dual basis
vectors. -/

universe w v u uS

namespace Published3.SplittingBases

open CategoryTheory MonoidalCategory Limits FSymbolSystem

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C]
  {S : Type uS} [Fintype S] [DecidableEq S] {N : S → S → S → Prop} [∀ a b c, Decidable (N a b c)]
  {vacuum : S} (B : SplittingBases k C N vacuum)
  (hB : ∀ a, ∃ b, Nonempty (ExactPairing (B.X a) (B.X b)))

open Classical in
/-- The isomorphism carries the product of the summands `X a` and `X b` of two members to the
summand `X c` of the product of the two by the dual basis vector, and to the other summands by
zero. -/
theorem ι_comp_μ_comp_π (Y Z : (B.fSymbolSystem hB).MatrixCat) {a b c : S} (hN : N a b c)
    (i : Members Y a) (j : Members Z b) (l : Members (Y ⊗ Z) c) :
    (biproduct.ι (fun p : Σ a, Members Y a => B.X p.1) ⟨a, i⟩ ⊗ₘ
        biproduct.ι (fun p : Σ a, Members Z a => B.X p.1) ⟨b, j⟩) ≫
      (FSymbol.chosenTransferFunctorμ (B.fSymbolSystem hB).memberChoice
        (fun Y => B.sumDecomp (Members Y)) Y Z).hom ≫
        biproduct.π (fun p : Σ a, Members (Y ⊗ Z) a => B.X p.1) ⟨c, l⟩ =
      if l.1 = (i.1, j.1, c) then B.w a b c else 0 := by
  refine (B.eq_coeff_smul_w _).trans ?_
  have h := FSymbol.rel_chosenTransferFunctorμ (B.fSymbolSystem hB).memberChoice
    (fun Y => B.sumDecomp (Members Y)) Y Z c ⟨⟨(a, b), hN⟩, i, j⟩ l
  have h1 := entry_tensor_memberDecomp (T := B.fSymbolSystem hB) Y Z hN i j l
  refine (congrArg (· • B.w a b c) ((congrArg (B.coeff c) (Category.assoc _ _ _).symm).trans
    (h.symm.trans h1))).trans ?_
  exact (ite_smul _ _ _ _).trans (if_congr Iff.rfl (one_smul k _) (zero_smul k _))

end Published3.SplittingBases
