import Canon.Lemmas.KhovanovRozansky.Moves.BigonExclusion
import Canon.Lemmas.KhovanovRozansky.PieceIso
import Canon.Lemmas.KhovanovRozansky.Moves.PieceBaseChange
import Canon.Lemmas.MatrixFactorization.RestrictTensorRename

/-!
# The normal form of the antiparallel bigon over the four ends

The normal form of the wiring of move IIb is the tensor product `P ⊗ Q ⊗ {p, e}` of two
complexes of Koszul factorizations of rank one and of a Koszul factorization, over the
polynomial ring in the four ends and an inner variable
(`Canon/Lemmas/KhovanovRozansky/Moves/BigonRows.lean`).  The entries `p`, `e` of the third
factor do not involve the inner variable, so the third factor comes from the polynomial ring in
the four ends and can be taken out of the restriction of the variables (the projection formula,
`Canon/Lemmas/MatrixFactorization/RestrictTensorRename.lean`).  The first two factors over the
four ends are equivalent to one shifted Koszul factorization
(`Canon/Lemmas/KhovanovRozansky/Moves/BigonExclusion.lean`).  Hence the normal form over the
four ends is equivalent to a tensor product of two Koszul factorizations of rank one.

## Main definitions and results

* `KhovanovRozansky.complexEquiv_restrict_of_equiv_tensor_baseChange`: the projection formula for
  complexes with their potentials.
* `KhovanovRozansky.bigonEndK`: the Koszul factorization `{p, e}` over the four ends.
* `KhovanovRozansky.bigonData_w_add`: the potentials of the two factors add up to the potential
  of two strands.
* `KhovanovRozansky.complexEquiv_bigonNormalPiece_restrict`: the normal form over the four ends.
-/

open CategoryTheory MatrixFactorization MvPolynomial

namespace KhovanovRozansky

open complex Bigon

/-- **The projection formula for complexes with their potentials.**  Let a complex `S` over the
variables `ι` be equivalent to the tensor product of a complex `X` and of a complex `Y` over the
variables `κ` with its variables renamed along the injection `f : κ → ι`.  If `X`, seen over the
variables `κ`, is equivalent to `Z`, then `S`, seen over the variables `κ`, is equivalent to the
tensor product of `Z` and `Y`. -/
theorem complexEquiv_restrict_of_equiv_tensor_baseChange {ι κ : Type} {n : ℕ} {f : κ → ι}
    (hf : Function.Injective f) {S : Piece ι n} {v : MvPolynomial ι ℚ} {u u' w : MvPolynomial κ ℚ}
    {X : CochainComplex (GradedFactorization ι n v) ℤ}
    {Y : CochainComplex (GradedFactorization κ n u) ℤ}
    {Z : CochainComplex (GradedFactorization κ n u') ℤ}
    (hX : v = rename f u')
    (hZ : ComplexEquiv (((ofEqFunctor hX ⋙ restrictFunctor f hf n u').mapHomologicalComplex
      (ComplexShape.up ℤ)).obj X) Z)
    (h : S.Equiv (Piece.tensor ⟨v, X⟩ (Piece.baseChange (rename f) (hasDegree_rename_X f) ⟨u, Y⟩)))
    (hS : S.1 = rename f w) (hw : u' + u = w) :
    ComplexEquiv
      (((ofEqFunctor hS ⋙ restrictFunctor f hf n w).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj S.2)
      (((ofEqFunctor hw).mapHomologicalComplex (ComplexShape.up ℤ)).obj (tensorComplex Z Y)) := by
  have hA : v + rename f u = rename f w := h.elim fun e _ => e.symm.trans hS
  exact (complexEquiv_restrict_of_equiv (X := S.2) (Y := tensorComplex X
    (((renameFunctor f n u).mapHomologicalComplex (ComplexShape.up ℤ)).obj Y)) h hf hS hA).trans
    ((complexEquiv_restrict_tensorComplex_rename hf X Y hX hw hA).trans
      ((hZ.tensorComplex (ComplexEquiv.refl Y)).ofEq hw))

/-- The Koszul factorization `{p, e}` over the four ends, `e = x₃ - x₀ + (x₂ - x₁)`. -/
noncomputable def bigonEndK (n : ℕ) :
    GradedFactorization (Fin 4) n
      (BigonPoly.p n (X 0) (X 1) (X 2) (X 3) * (X 3 - X 0 + (X 2 - X 1))) :=
  koszul n (BigonPoly.p n (X 0) (X 1) (X 2) (X 3)) (X 3 - X 0 + (X 2 - X 1)) (2 * n)
    (BigonPoly.hasDegree_p n (HasDegree.X 0) (HasDegree.X 1) (HasDegree.X 2) (HasDegree.X 3))
    ((((HasDegree.X 3).sub (HasDegree.X 0)).add ((HasDegree.X 2).sub (HasDegree.X 1))).congr
      (by ring))

/-- The potential of the survivor and of `{p, e}` is the potential of the two strands. -/
theorem bigonData_w_add (k : ℕ) :
    ((Bigon.data k).w
        + BigonPoly.p (k + 1) (X 0) (X 1) (X 2) (X 3) * (X 3 - X 0 + (X 2 - X 1)) :
          MvPolynomial (Fin 4) ℚ)
      = strandPotential (k + 1) 2 := by
  have h := BigonPoly.mul_sg_add_mul_p (k + 1) (X 0 : MvPolynomial (Fin 4) ℚ) (X 1) (X 2) (X 3)
  have hw : (Bigon.data k).w = (X 3 - X 0) * BigonPoly.sg (k + 1) (X 0) (X 2) (X 3) := by
    rw [BigonData.w, Bigon.data_σ]
    rfl
  rw [hw, strandPotential, Fin.sum_univ_two]
  have e0 : (Fin.natAdd 2 (0 : Fin 2) : Fin (2 + 2)) = 2 := rfl
  have e1 : (Fin.natAdd 2 (1 : Fin 2) : Fin (2 + 2)) = 3 := rfl
  have e2 : (Fin.castAdd 2 (0 : Fin 2) : Fin (2 + 2)) = 0 := rfl
  have e3 : (Fin.castAdd 2 (1 : Fin 2) : Fin (2 + 2)) = 1 := rfl
  rw [e0, e1, e2, e3]
  linear_combination h

/-- The potential of `{p, e}` over the five variables is the image of its potential over the
four ends. -/
theorem bigonRowK_potential (n : ℕ) :
    p n * e = rename Fin.castSucc
      (BigonPoly.p n (X 0) (X 1) (X 2) (X 3) * (X 3 - X 0 + (X 2 - X 1)) :
        MvPolynomial (Fin 4) ℚ) := by
  rw [map_mul, Bigon.rename_p]
  simp only [map_add, map_sub, rename_X]
  rfl

/-- The factor `{p, e}` of the normal form is the Koszul factorization `{p, e}` over the four
ends, with its variables renamed into the five variables. -/
theorem equiv_ofFactorization_bigonRowK (n : ℕ) :
    (Piece.ofFactorization (bigonRowK n)).Equiv
      ((Piece.ofFactorization (bigonEndK n)).baseChange (rename Fin.castSucc)
        (hasDegree_rename_X Fin.castSucc)) := by
  have key : ∀ (a b : MvPolynomial (Fin 4) ℚ) (a' b' : MvPolynomial (Fin 5) ℚ)
      (ha : HasDegree a (2 * n)) (hb : HasDegree b (2 * (n + 1) - 2 * n))
      (ha' : HasDegree a' (2 * n)) (hb' : HasDegree b' (2 * (n + 1) - 2 * n))
      (hw : a' * b' = rename Fin.castSucc (a * b)),
      a' = rename Fin.castSucc a → b' = rename Fin.castSucc b →
      (Piece.ofFactorization (koszul n a' b' (2 * n) ha' hb')).Equiv
        ((Piece.ofFactorization (koszul n a b (2 * n) ha hb)).baseChange (rename Fin.castSucc)
          (hasDegree_rename_X Fin.castSucc)) := by
    rintro a b a' b' ha hb ha' hb' hw rfl rfl
    refine Piece.equiv_ofFactorization_baseChange _ _ hw _ _
      (GradedFactorization.isoBaseChange _ _ hw _ _ (Equiv.refl (Fin 2)) (fun _ => rfl)
        (fun _ => rfl) fun (g g' : Fin 2) => ?_)
    refine (basisFun_repr_toLin'_basisFun
      !![0, rename Fin.castSucc b; rename Fin.castSucc a, 0] g g').trans ?_
    refine Eq.trans ?_ (congrArg (rename Fin.castSucc)
      (basisFun_repr_toLin'_basisFun !![0, b; a, 0] g g')).symm
    fin_cases g <;> fin_cases g' <;> simp
  refine key _ _ _ _ _ _ _ _ (bigonRowK_potential n) (Bigon.rename_p n).symm ?_
  simp only [map_add, map_sub, rename_X]
  rfl

/-- **Exclusion of the inner variable of the antiparallel bigon.**  For `n = k + 1`, the normal
form of the wiring of move IIb, regarded over the polynomial ring in the four ends, is
equivalent to the tensor product of the shift of the Koszul factorization
`{(k + 2) (x₀ - x₂), (x₃ - x₀) G'(0)}{1 - n}` (`BigonData.survivor`) and of `{p, e}`, both
placed in cohomological degree `0`. -/
theorem complexEquiv_bigonNormalPiece_restrict (k : ℕ) :
    ComplexEquiv
      (((ofEqFunctor (bigonNormalPiece_fst (k + 1))
          ⋙ restrictFunctor (Fin.castSucc : Fin 4 → Fin 5) (Fin.castSucc_injective 4) (k + 1)
            (strandPotential (k + 1) 2)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (bigonNormalPiece (k + 1)).2)
      (((ofEqFunctor (ι := Fin 4) (bigonData_w_add k)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
        (tensorComplex (singleComplex (Bigon.data k).survivor.shift)
          (singleComplex (bigonEndK (k + 1))))) :=
  -- the factor `{p, e}` is moved out of the product and seen over the four ends
  complexEquiv_restrict_of_equiv_tensor_baseChange (ι := Fin 5) (κ := Fin 4)
    (Y := singleComplex (bigonEndK (k + 1))) (Fin.castSucc_injective 4) (bigonRow_potential k)
    (complexEquiv_restrict_tensorComplex_bigonRow k)
    ((Piece.tensor_assoc (bigonRowP (k + 1)) (bigonRowQ (k + 1))
        (Piece.ofFactorization (bigonRowK (k + 1)))).symm.equiv.trans
      ((Piece.Equiv.refl _).tensor (equiv_ofFactorization_bigonRowK (k + 1))))
    (bigonNormalPiece_fst (k + 1)) (bigonData_w_add k)

end KhovanovRozansky
