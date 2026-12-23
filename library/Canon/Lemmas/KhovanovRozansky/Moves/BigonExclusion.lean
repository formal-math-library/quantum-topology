import Canon.Lemmas.KhovanovRozansky.Moves.BigonSquare
import Canon.Lemmas.KhovanovRozansky.Moves.BigonCancel
import Canon.Lemmas.MatrixFactorization.RankOneRestrict

/-!
# Exclusion of the inner variable of the antiparallel bigon

The first two factors `P`, `Q` of the normal form of the wiring of move IIb
(`Canon/Lemmas/KhovanovRozansky/Moves/BigonRows.lean`), regarded over the polynomial ring in
the four ends, form a square of factorizations that is the finite model of
`Canon/Lemmas/KhovanovRozansky/Moves/BigonModel.lean`
(`Canon/Lemmas/KhovanovRozansky/Moves/BigonSquare.lean`).  The cancellation in the finite model
(`Canon/Lemmas/KhovanovRozansky/Moves/BigonCancel.lean`) leaves one factorization: the tensor
product `P ⊗ Q` over the four ends is equivalent to the shift of a Koszul factorization of rank
one placed in cohomological degree `0`.

## Main results

* `KhovanovRozansky.complexEquiv_restrict_tensorComplex_bigonRow`.
-/

open CategoryTheory MatrixFactorization MvPolynomial

namespace KhovanovRozansky

open complex Bigon

variable (k : ℕ)

/-- **The first two factors of the normal form over the four ends.**  The tensor product of the
two complexes `P` and `Q` of Koszul factorizations of rank one, regarded over the polynomial
ring in the four ends, is equivalent to the shift of the Koszul factorization
`{(k + 2) (x₀ - x₂), (x₃ - x₀) G'(0)}{1 - n}` placed in cohomological degree `0`. -/
theorem complexEquiv_restrict_tensorComplex_bigonRow :
    ComplexEquiv
      (((ofEqFunctor (bigonRow_potential k)
          ⋙ restrictFunctor Fin.castSucc (Fin.castSucc_injective 4) (k + 1)
            (Bigon.data k).w).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (tensorComplex (bigonRowP (k + 1)).2 (bigonRowQ (k + 1)).2))
      (singleComplex (Bigon.data k).survivor.shift) := by
  have hΦ : ∀ {M N : GradedFactorization (Fin 4) (k + 1) (Bigon.data k).w} (f g : M ⟶ N),
      GradedFactorization.Homotopic f g →
        (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
            ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).map f
          = (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w
            ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w).map g :=
    fun f g h => (toHmfAll_map_eq_iff _ _).2 h.shift
  obtain ⟨e⟩ := (Bigon.data k).nonempty_iso_single
    (shiftFunctor (Fin 4) (k + 1) (Bigon.data k).w ⋙ toHmfAll (Fin 4) (k + 1) (Bigon.data k).w)
    hΦ (bigonSquare k) (fun t => rfl) (bigonSquareIso k) (fun _ => 1) (fun _ => one_ne_zero)
    (-1) (by norm_num) (bigonSquare_mat_snd k) (bigonSquare_mat_fst k)
  exact ⟨e ≪≫ (HomotopyCategory.quotient _ _).mapIso
    ((HomologicalComplex.singleMapHomologicalComplex
      (toHmfAll (Fin 4) (k + 1) (Bigon.data k).w) (ComplexShape.up ℤ) 0).app _).symm⟩

end KhovanovRozansky
