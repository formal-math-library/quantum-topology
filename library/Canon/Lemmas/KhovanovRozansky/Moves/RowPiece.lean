import Canon.Lemmas.KhovanovRozansky.ChiParameter
import Canon.Lemmas.KhovanovRozansky.Moves.CrossingNormalForm
import Canon.Lemmas.KhovanovRozansky.Moves.PieceBaseChange
import Canon.Lemmas.MatrixFactorization.KoszulRowComplex

/-!
# The normal form of a crossing as a tensor factor of a wiring

The complex of a crossing is the tensor product of a complex of two Koszul factorizations of
rank one (`MatrixFactorization.koszulRowComplex`) with a Koszul factorization `{a, s}` whose
second entry is linear in every variable of the crossing.  This file states this for the tensor
factors of wirings, up to the equivalence `KhovanovRozansky.complex.Piece.Equiv`, together with
the base change of the two kinds of factors.

* `KhovanovRozansky.koszulRowPiece`: the complex of two Koszul factorizations of rank one with
  its potential.
* `KhovanovRozansky.PieceCode.equiv_piece_crossing`: the normal form of a crossing.
* `KhovanovRozansky.complex.Piece.equiv_baseChange_koszulRowPiece`,
  `KhovanovRozansky.complex.Piece.equiv_baseChange_ofFactorization_koszul`: base change.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι κ : Type} {n : ℕ}

namespace complex.Piece

/-- Complexes with the same terms and homotopic differentials are equivalent. -/
theorem HomotopicD.equiv {P P' : Piece ι n} (h : HomotopicD P P') : P.Equiv P' := by
  obtain ⟨w, X, d', s, c, hd⟩ := h
  refine ⟨rfl, ComplexEquiv.of_hmfIso (eqToIso ?_)⟩
  refine HomologicalComplex.ext rfl fun i j _ => ?_
  have key : (toHmfAll ι n w).map (X.d i j) = (toHmfAll ι n w).map (d' i j) :=
    (toHmfAll_map_eq_iff _ _).2 (hd i j)
  simp only [Functor.mapHomologicalComplex_obj_d]
  exact (congrArg (· ≫ eqToHom _) key).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm)

end complex.Piece

open complex

section Row

variable {α β γ : MvPolynomial ι ℚ} (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2)
  (hγ : HasDegree γ 2)

/-- The complex of the two Koszul factorizations `{α β, γ}` and `{α, β γ}`, with its potential
`α β γ`. -/
noncomputable def koszulRowPiece (positive : Bool) : Piece ι n :=
  ⟨α * (β * γ), koszulRowComplex n hα hβ hγ positive⟩

end Row

/-- The complex of two Koszul factorizations of rank one of a crossing is the complex
`MatrixFactorization.koszulRowComplex` for `α = u₂`, `β = x₁ - x₃`, `γ = x₄ - x₁`. -/
theorem crossingRowComplex_eq (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (positive : Bool) :
    crossingRowComplex n i₁ i₂ i₃ i₄ positive =
      koszulRowComplex n (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄)
        ((HasDegree.X i₁).sub (HasDegree.X i₃)) ((HasDegree.X i₄).sub (HasDegree.X i₁))
        positive := by
  have h₀ : crossingRowChiZero n i₁ i₂ i₃ i₄ =
      koszulRowChiZero n (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄)
        ((HasDegree.X i₁).sub (HasDegree.X i₃)) ((HasDegree.X i₄).sub (HasDegree.X i₁)) :=
    Subtype.ext rfl
  have h₁ : crossingRowChiOne n i₁ i₂ i₃ i₄ =
      koszulRowChiOne n (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄)
        ((HasDegree.X i₁).sub (HasDegree.X i₃)) ((HasDegree.X i₄).sub (HasDegree.X i₁)) :=
    Subtype.ext rfl
  unfold crossingRowComplex koszulRowComplex
  rw [h₀, h₁]
  rfl

section Crossing

open MvPolynomial

variable {i₁ i₂ i₃ i₄ : ι} {a' b' ε : MvPolynomial ι ℚ}

/-- **The normal form of a crossing as a tensor factor.**  The complex of a crossing, positive
or negative, with the variables `x₁`, `x₂` on the outgoing and `x₃`, `x₄` on the incoming
strands, is equivalent to the tensor product of the complex of the two Koszul factorizations
`{α β, γ}`, `{α, β γ}` for `α = u₂`, `β = x₁ - x₃`, `γ = x₄ - x₁` with the Koszul factorization
`{ε a, ε s}` placed in degree `0`, where `a = u₁ + x₁ u₂`, `s = x₁ + x₂ - x₃ - x₄` and `ε` is a
sign. -/
theorem PieceCode.equiv_piece_crossing (positive : Bool) (ha' : HasDegree a' (2 * n))
    (hb' : HasDegree b' (2 * (n + 1) - 2 * n)) (hε : ε = 1 ∨ ε = -1)
    (ha : a' = ε * (wideEdgeU₁ n (X i₁) (X i₂) (X i₃) (X i₄)
      + X i₁ * wideEdgeU₂ n (X i₁) (X i₂) (X i₃) (X i₄)))
    (hb : b' = ε * (X i₁ + X i₂ - X i₃ - X i₄)) :
    ((PieceCode.crossing positive i₁ i₂ i₃ i₄).piece n).Equiv
      ((koszulRowPiece (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄)
          ((HasDegree.X i₁).sub (HasDegree.X i₃)) ((HasDegree.X i₄).sub (HasDegree.X i₁))
          positive).tensor
        (Piece.ofFactorization (koszul n a' b' (2 * n) ha' hb'))) := by
  -- the complex with the normal parameters is isomorphic to the tensor product
  have key : ∀ (X : CochainComplex (GradedFactorization ι n (crossingPotential n i₁ i₂ i₃ i₄)) ℤ),
      (X ≅ ((tensorRightFunctor (crossingRowPotential n i₁ i₂ i₃ i₄)
          (koszul n a' b' (2 * n) ha' hb') ⋙
        ofEqFunctor (crossingRowPotential_add hε ha hb)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (crossingRowComplex n i₁ i₂ i₃ i₄ positive)) →
      Piece.Equiv (⟨_, X⟩ : Piece ι n)
        ((koszulRowPiece (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄)
            ((HasDegree.X i₁).sub (HasDegree.X i₃)) ((HasDegree.X i₄).sub (HasDegree.X i₁))
            positive).tensor
          (Piece.ofFactorization (koszul n a' b' (2 * n) ha' hb'))) := by
    intro X e
    rw [crossingRowComplex_eq] at e
    refine Piece.Equiv.symm (P := (koszulRowPiece (hasDegree_wideEdgeU₂ n i₁ i₂ i₃ i₄)
        ((HasDegree.X i₁).sub (HasDegree.X i₃)) ((HasDegree.X i₄).sub (HasDegree.X i₁))
        positive).tensor (Piece.ofFactorization (koszul n a' b' (2 * n) ha' hb')))
      (Q := ⟨_, X⟩) ⟨crossingRowPotential_add hε ha hb, ComplexEquiv.of_iso ?_⟩
    exact ((ofEqFunctor (crossingRowPotential_add hε ha hb)).mapHomologicalComplex
      (ComplexShape.up ℤ)).mapIso (tensorComplexSingleIso _ _).symm ≪≫ e.symm
  cases positive
  · exact key _ (crossingNormalIsoNeg ha' hb' hε ha hb)
  · exact (Piece.HomotopicD.equiv (homotopicD_crossingComplexWith n 0 1 true i₁ i₂ i₃ i₄)).trans
      (key _ (crossingNormalIsoPos ha' hb' hε ha hb))

end Crossing

section BaseChange

variable (ψ : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ)
  (hψ : ∀ i, HasDegree (ψ (MvPolynomial.X i)) 2)

/-- The base change of the complex of two Koszul factorizations `{α β, γ}`, `{α, β γ}` is the
complex of those of the images of `α`, `β`, `γ`. -/
theorem complex.Piece.equiv_baseChange_koszulRowPiece {α β γ : MvPolynomial ι ℚ}
    (hα : HasDegree α (2 * n - 2)) (hβ : HasDegree β 2) (hγ : HasDegree γ 2)
    {α' β' γ' : MvPolynomial κ ℚ} (hα' : HasDegree α' (2 * n - 2)) (hβ' : HasDegree β' 2)
    (hγ' : HasDegree γ' 2) (eα : α' = ψ α) (eβ : β' = ψ β) (eγ : γ' = ψ γ) (positive : Bool) :
    ((koszulRowPiece hα hβ hγ positive).baseChange ψ hψ).Equiv
      (koszulRowPiece hα' hβ' hγ' positive) := by
  have hw : α' * (β' * γ') = ψ (α * (β * γ)) := by rw [eα, eβ, eγ, map_mul, map_mul]
  obtain ⟨e⟩ := nonempty_iso_baseChange_koszulRowComplex n hα hβ hγ ψ hψ positive hα' hβ' hγ'
    eα eβ eγ hw
  exact Piece.Equiv.symm (P := koszulRowPiece hα' hβ' hγ' positive)
    (Q := (koszulRowPiece hα hβ hγ positive).baseChange ψ hψ) ⟨hw, ComplexEquiv.of_iso e⟩

/-- The base change of a Koszul factorization of rank one placed in degree `0` is the Koszul
factorization of the images of its entries. -/
theorem complex.Piece.equiv_baseChange_ofFactorization_koszul {a b : MvPolynomial ι ℚ} {k : ℤ}
    (ha : HasDegree a k) (hb : HasDegree b (2 * (n + 1) - k)) {a' b' : MvPolynomial κ ℚ}
    (ha' : HasDegree a' k) (hb' : HasDegree b' (2 * (n + 1) - k)) (e₁ : a' = ψ a)
    (e₂ : b' = ψ b) :
    ((Piece.ofFactorization (koszul n a b k ha hb)).baseChange ψ hψ).Equiv
      (Piece.ofFactorization (koszul n a' b' k ha' hb')) := by
  have hw : a' * b' = ψ (a * b) := by rw [e₁, e₂, map_mul]
  refine (Piece.equiv_ofFactorization_baseChange ψ hψ hw (koszul n a b k ha hb)
    (koszul n a' b' k ha' hb') ?_).symm
  refine GradedFactorization.isoBaseChange ψ hψ hw (koszul n a b k ha hb)
    (koszul n a' b' k ha' hb') (_root_.Equiv.refl (Fin 2)) (fun _ => rfl) (fun _ => rfl) ?_
  subst e₁ e₂
  intro (g : Fin 2) (g' : Fin 2)
  refine (basisFun_repr_toLin'_basisFun !![0, ψ b; ψ a, 0] g g').trans ?_
  refine Eq.trans ?_ (congrArg ψ (basisFun_repr_toLin'_basisFun !![0, b; a, 0] g g')).symm
  fin_cases g <;> fin_cases g' <;> simp

end BaseChange

end KhovanovRozansky
