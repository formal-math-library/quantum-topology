import Canon.Lemmas.KhovanovRozansky.Moves.RenameWiring
import Canon.Lemmas.KhovanovRozansky.PieceIso
import Canon.Lemmas.MatrixFactorization.GluePushout

/-!
# The gluing formula for the complex of a wiring

A wiring is made of a local part, over variables `ν`, and of an outside part, over variables
`lam`; the two parts meet in interface variables `μ` only, and the variables `ι` of the wiring
are exactly those of the two parts (`ι` is the pushout of `ν ← μ → lam`).  Then the complex of
the wiring, over boundary variables among the outside variables, is the gluing
(`MatrixFactorization.glueComplex`) of the complex of the local part over the interface to the
tensor product of the outside part.

## Main results

* `KhovanovRozansky.equiv_wiringPiece_append`: the tensor product of an appended list of codes.
* `KhovanovRozansky.complexEquiv_wiringComplex_glue`: the gluing formula for wirings.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι κ : Type} {n : ℕ}

/-- The tensor product of an appended list of codes is the tensor product of the two tensor
products. -/
theorem equiv_wiringPiece_append (l l' : List (PieceCode ι)) :
    (wiringPiece n (l ++ l')).Equiv ((wiringPiece n l).tensor (wiringPiece n l')) := by
  unfold wiringPiece
  rw [List.map_append]
  exact (complex.Piece.tensorList_append' _ _).equiv

/-- **The gluing formula.**  The complex of a wiring made of a local part `l₁` over variables `ν`
and an outside part `l₀` over variables `lam`, which meet in the interface variables `μ` only, is
the gluing of the complex of the local part over the interface to the tensor product of the
outside part. -/
theorem complexEquiv_wiringComplex_glue {ν μ lam : Type}
    (jν : μ → ν) (iν : ν → ι) (g : lam → ι) (k : μ → lam) (f₀ : κ → lam)
    (hiν : Function.Injective iν) (hg : Function.Injective g) (hk : Function.Injective k)
    (hf₀ : Function.Injective f₀) (hsq : ∀ x, iν (jν x) = g (k x))
    (hcov : ∀ x, x ∈ Set.range iν ∨ x ∈ Set.range g)
    (hint : ∀ x y, iν x = g y → x ∈ Set.range jν)
    (l₁ : List (PieceCode ν)) (l₀ : List (PieceCode lam))
    (w₁ : MvPolynomial μ ℚ) (w : MvPolynomial κ ℚ)
    (hw₁ : (wiringPiece n l₁).1 = MvPolynomial.rename jν w₁)
    (hB : MvPolynomial.rename k w₁ + (wiringPiece n l₀).1 = MvPolynomial.rename f₀ w) :
    ComplexEquiv
      (wiringComplex n (l₁.map (PieceCode.map iν) ++ l₀.map (PieceCode.map g)) (g ∘ f₀) w)
      (glueComplex k f₀ hf₀ (wiringPiece n l₀).2 hB (wiringComplex n l₁ jν w₁)) := by
  have hjν : Function.Injective jν := fun a b hab => hk (hg (by rw [← hsq, ← hsq, hab]))
  have hA : MvPolynomial.rename iν (wiringPiece n l₁).1 +
      MvPolynomial.rename g (wiringPiece n l₀).1 = MvPolynomial.rename (g ∘ f₀) w := by
    rw [hw₁, ← MvPolynomial.rename_rename f₀ g, ← hB, map_add, MvPolynomial.rename_rename,
      MvPolynomial.rename_rename]
    congr 2
    exact congrArg _ (funext hsq)
  have hE := (equiv_wiringPiece_append (n := n) (l₁.map (PieceCode.map iν))
    (l₀.map (PieceCode.map g))).trans
      (complex.Piece.Equiv.tensor (equiv_wiringPiece_map iν l₁) (equiv_wiringPiece_map g l₀))
  have hw : (wiringPiece n (l₁.map (PieceCode.map iν) ++ l₀.map (PieceCode.map g))).1 =
      MvPolynomial.rename (g ∘ f₀) w := hE.elim fun h _ => h.trans hA
  rw [wiringComplex_of _ _ _ (hg.comp hf₀) hw, wiringComplex_of l₁ jν w₁ hjν hw₁]
  exact (complexEquiv_restrict_of_equiv
    (X := (wiringPiece n (l₁.map (PieceCode.map iν) ++ l₀.map (PieceCode.map g))).2)
    (Y := tensorComplex
      (((renameFunctor iν n _).mapHomologicalComplex (ComplexShape.up ℤ)).obj (wiringPiece n l₁).2)
      (((renameFunctor g n _).mapHomologicalComplex (ComplexShape.up ℤ)).obj (wiringPiece n l₀).2))
    hE (hg.comp hf₀) hw hA).trans
    (complexEquiv_glueComplex_of_pushout jν iν g k f₀ hjν hiν hg hf₀ hsq hcov hint
      (wiringPiece n l₁).2 (wiringPiece n l₀).2 hw₁ hB hA)

end KhovanovRozansky
