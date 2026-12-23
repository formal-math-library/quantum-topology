import Canon.Lemmas.Homology.DoubleIso
import Canon.Lemmas.KhovanovRozansky.Moves.PieceBaseChange
import Canon.Lemmas.KhovanovRozansky.Potential
import Canon.Lemmas.MatrixFactorization.BaseChangeIso
import Canon.Lemmas.MatrixFactorization.Rename

/-!
# The complexes of crossings, arcs and circles at renamed variables

Renaming the variables of a complex of graded factorizations along a map `f : ι → κ`, injective
or not, is the base change of all its terms along `MvPolynomial.rename f`.  The factorizations
of an arc, of a circle and of the two resolutions of a crossing, and the maps `χ₀`, `χ₁`, are
given by matrices whose entries are polynomial expressions in the variables at the marks; so the
complex of a crossing, an arc or a circle at the variables `f i` is the renamed complex of the
same piece at the variables `i`.

* `KhovanovRozansky.complex.Piece.rename`: a complex with its potential, after the renaming of
  the variables, a case of `KhovanovRozansky.complex.Piece.baseChange`.
* `KhovanovRozansky.resolutionZeroRenameIso`, `KhovanovRozansky.resolutionOneRenameIso`,
  `KhovanovRozansky.arcRenameIso`, `KhovanovRozansky.circleRenameIso`: the factorizations at
  renamed variables.
* `KhovanovRozansky.nonempty_iso_crossingComplexB_rename`: the complex of a crossing at renamed
  variables.
* `KhovanovRozansky.PieceCode.equiv_piece_map`: the complex of a code at renamed variables is
  the renamed complex of the code.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

section matrices

variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (n : ℕ) (x₁ x₂ x₃ x₄ : A)

/-- The matrices of the resolution `Γ⁰` commute with ring homomorphisms. -/
theorem map_resolutionZeroMatrices :
    resolutionZeroMatrices n (φ x₁) (φ x₂) (φ x₃) (φ x₄) =
      ((resolutionZeroMatrices n x₁ x₂ x₃ x₄).1.map φ,
        (resolutionZeroMatrices n x₁ x₂ x₃ x₄).2.map φ) := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [resolutionZeroMatrices, map_arcPoly]

/-- The matrices of the resolution `Γ¹` commute with ring homomorphisms. -/
theorem map_resolutionOneMatrices :
    resolutionOneMatrices n (φ x₁) (φ x₂) (φ x₃) (φ x₄) =
      ((resolutionOneMatrices n x₁ x₂ x₃ x₄).1.map φ,
        (resolutionOneMatrices n x₁ x₂ x₃ x₄).2.map φ) := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [resolutionOneMatrices, map_wideEdgeU₁, map_wideEdgeU₂]

/-- The matrices of the map `χ₀` commute with ring homomorphisms. -/
theorem map_chiZeroMatrices (μ : ℤ) :
    chiZeroMatrices n μ (φ x₁) (φ x₂) (φ x₃) (φ x₄) =
      ((chiZeroMatrices n μ x₁ x₂ x₃ x₄).1.map φ, (chiZeroMatrices n μ x₁ x₂ x₃ x₄).2.map φ) := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [chiZeroMatrices, map_wideEdgeU₂, map_crossingQuot]

/-- The matrices of the map `χ₁` commute with ring homomorphisms. -/
theorem map_chiOneMatrices (l : ℤ) :
    chiOneMatrices n l (φ x₁) (φ x₂) (φ x₃) (φ x₄) =
      ((chiOneMatrices n l x₁ x₂ x₃ x₄).1.map φ, (chiOneMatrices n l x₁ x₂ x₃ x₄).2.map φ) := by
  refine Prod.ext ?_ ?_ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [chiOneMatrices, map_wideEdgeU₂, map_crossingQuot]

end matrices

variable {ι κ : Type} {n : ℕ}

/-- A complex of graded factorizations with its potential, after the renaming of the variables
along `f`: its base change along `MvPolynomial.rename f`. -/
noncomputable abbrev complex.Piece.rename (f : ι → κ) (P : complex.Piece ι n) :
    complex.Piece κ n :=
  P.baseChange (MvPolynomial.rename f) (hasDegree_rename_X f)

/-- The potential of a crossing at renamed variables is the renamed potential. -/
theorem crossingPotential_rename (f : ι → κ) (i₁ i₂ i₃ i₄ : ι) :
    crossingPotential n (f i₁) (f i₂) (f i₃) (f i₄) =
      MvPolynomial.rename f (crossingPotential n i₁ i₂ i₃ i₄) := by
  simp [crossingPotential]

/-- The factorization of the oriented resolution of a crossing at renamed variables, with any
shift of the degrees, is the renamed factorization. -/
noncomputable def resolutionZeroRenameIso (f : ι → κ) (i₁ i₂ i₃ i₄ : ι) (k : ℤ) :
    (ofEqFunctor (crossingPotential_rename f i₁ i₂ i₃ i₄)).obj
        ((resolutionZero n (f i₁) (f i₂) (f i₃) (f i₄)).gradingShift k) ≅
      (renameFunctor f n _).obj ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift k) :=
  GradedFactorization.isoBaseChange (MvPolynomial.rename f) (hasDegree_rename_X f)
    (crossingPotential_rename f i₁ i₂ i₃ i₄) ((resolutionZero n i₁ i₂ i₃ i₄).gradingShift k)
    ((resolutionZero n (f i₁) (f i₂) (f i₃) (f i₄)).gradingShift k) (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun (g g' : Fin 2 ⊕ Fin 2) => by
      have e := map_resolutionZeroMatrices
        ((MvPolynomial.rename f : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ) :
          MvPolynomial ι ℚ →+* MvPolynomial κ ℚ) n (MvPolynomial.X i₁) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄)
      simp only [RingHom.coe_coe, MvPolynomial.rename_X] at e
      refine (basisFun_repr_toLin'_basisFun _ g g').trans
        (Eq.trans ?_ (congrArg (MvPolynomial.rename f) (basisFun_repr_toLin'_basisFun _ g g')).symm)
      rw [e]
      rcases g with g | g <;> rcases g' with g' | g' <;> simp)

/-- The factorization of the resolution of a crossing with a wide edge at renamed variables,
with any shift of the degrees, is the renamed factorization. -/
noncomputable def resolutionOneRenameIso (f : ι → κ) (i₁ i₂ i₃ i₄ : ι) (k : ℤ) :
    (ofEqFunctor (crossingPotential_rename f i₁ i₂ i₃ i₄)).obj
        ((resolutionOne n (f i₁) (f i₂) (f i₃) (f i₄)).gradingShift k) ≅
      (renameFunctor f n _).obj ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift k) :=
  GradedFactorization.isoBaseChange (MvPolynomial.rename f) (hasDegree_rename_X f)
    (crossingPotential_rename f i₁ i₂ i₃ i₄) ((resolutionOne n i₁ i₂ i₃ i₄).gradingShift k)
    ((resolutionOne n (f i₁) (f i₂) (f i₃) (f i₄)).gradingShift k) (Equiv.refl _)
    (fun _ => rfl) (fun _ => rfl) (fun (g g' : Fin 2 ⊕ Fin 2) => by
      have e := map_resolutionOneMatrices
        ((MvPolynomial.rename f : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ) :
          MvPolynomial ι ℚ →+* MvPolynomial κ ℚ) n (MvPolynomial.X i₁) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄)
      simp only [RingHom.coe_coe, MvPolynomial.rename_X] at e
      refine (basisFun_repr_toLin'_basisFun _ g g').trans
        (Eq.trans ?_ (congrArg (MvPolynomial.rename f) (basisFun_repr_toLin'_basisFun _ g g')).symm)
      rw [e]
      rcases g with g | g <;> rcases g' with g' | g' <;> simp)

/-- The map `χ₀` at renamed variables is the renamed map `χ₀`. -/
theorem chiZeroB_rename (f : ι → κ) (μ : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    (ofEqFunctor (crossingPotential_rename f i₁ i₂ i₃ i₄)).map
        (chiZeroB n μ (f i₁) (f i₂) (f i₃) (f i₄)) ≫
        (resolutionOneRenameIso f i₁ i₂ i₃ i₄ (-n)).hom =
      (resolutionZeroRenameIso f i₁ i₂ i₃ i₄ (1 - n)).hom ≫
        (renameFunctor f n _).map (chiZeroB n μ i₁ i₂ i₃ i₄) :=
  GradedFactorization.isoBaseChange_hom_naturality _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun (g g' : Fin 2 ⊕ Fin 2) => by
      have e := map_chiZeroMatrices
        ((MvPolynomial.rename f : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ) :
          MvPolynomial ι ℚ →+* MvPolynomial κ ℚ) n (MvPolynomial.X i₁) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄) μ
      simp only [RingHom.coe_coe, MvPolynomial.rename_X] at e
      refine (basisFun_repr_toLin'_basisFun _ g g').trans
        (Eq.trans ?_ (congrArg (MvPolynomial.rename f) (basisFun_repr_toLin'_basisFun _ g g')).symm)
      rw [e]
      rcases g with g | g <;> rcases g' with g' | g' <;> simp)

/-- The map `χ₁` at renamed variables is the renamed map `χ₁`. -/
theorem chiOneB_rename (f : ι → κ) (l : ℤ) (i₁ i₂ i₃ i₄ : ι) :
    (ofEqFunctor (crossingPotential_rename f i₁ i₂ i₃ i₄)).map
        (chiOneB n l (f i₁) (f i₂) (f i₃) (f i₄)) ≫
        (resolutionZeroRenameIso f i₁ i₂ i₃ i₄ (n - 1)).hom =
      (resolutionOneRenameIso f i₁ i₂ i₃ i₄ n).hom ≫
        (renameFunctor f n _).map (chiOneB n l i₁ i₂ i₃ i₄) :=
  GradedFactorization.isoBaseChange_hom_naturality _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun (g g' : Fin 2 ⊕ Fin 2) => by
      have e := map_chiOneMatrices
        ((MvPolynomial.rename f : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ) :
          MvPolynomial ι ℚ →+* MvPolynomial κ ℚ) n (MvPolynomial.X i₁) (MvPolynomial.X i₂)
        (MvPolynomial.X i₃) (MvPolynomial.X i₄) l
      simp only [RingHom.coe_coe, MvPolynomial.rename_X] at e
      refine (basisFun_repr_toLin'_basisFun _ g g').trans
        (Eq.trans ?_ (congrArg (MvPolynomial.rename f) (basisFun_repr_toLin'_basisFun _ g g')).symm)
      rw [e]
      rcases g with g | g <;> rcases g' with g' | g' <;> simp)

/-- The complex of a crossing at renamed variables is the renamed complex of the crossing. -/
theorem nonempty_iso_crossingComplexB_rename (f : ι → κ) (s : Bool) (i₁ i₂ i₃ i₄ : ι) :
    Nonempty (((ofEqFunctor (crossingPotential_rename f i₁ i₂ i₃ i₄)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj (crossingComplexB n s (f i₁) (f i₂) (f i₃) (f i₄)) ≅
      ((renameFunctor f n _).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (crossingComplexB n s i₁ i₂ i₃ i₄)) := by
  cases s
  · exact ⟨(HomologicalComplex.doubleIsoMap (ofEqFunctor (crossingPotential_rename f i₁ i₂ i₃ i₄))
        (chiOneB n 0 (f i₁) (f i₂) (f i₃) (f i₄)) (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)
        (by decide) _ (Iso.refl _) (Iso.refl _) (by simp)).symm ≪≫
      HomologicalComplex.doubleIsoMap (renameFunctor f n _) (chiOneB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) (by decide) _
        (resolutionOneRenameIso f i₁ i₂ i₃ i₄ n) (resolutionZeroRenameIso f i₁ i₂ i₃ i₄ (n - 1))
        (chiOneB_rename f 0 i₁ i₂ i₃ i₄).symm⟩
  · exact ⟨(HomologicalComplex.doubleIsoMap (ofEqFunctor (crossingPotential_rename f i₁ i₂ i₃ i₄))
        (chiZeroB n 0 (f i₁) (f i₂) (f i₃) (f i₄)) (show (ComplexShape.up ℤ).Rel 0 1 by simp)
        (by decide) _ (Iso.refl _) (Iso.refl _) (by simp)).symm ≪≫
      HomologicalComplex.doubleIsoMap (renameFunctor f n _) (chiZeroB n 0 i₁ i₂ i₃ i₄)
        (show (ComplexShape.up ℤ).Rel 0 1 by simp) (by decide) _
        (resolutionZeroRenameIso f i₁ i₂ i₃ i₄ (1 - n)) (resolutionOneRenameIso f i₁ i₂ i₃ i₄ (-n))
        (chiZeroB_rename f 0 i₁ i₂ i₃ i₄).symm⟩

/-- A factorization placed in cohomological degree `0` whose renaming is known up to
isomorphism: the complexes with their potentials are equivalent. -/
theorem complex.Piece.equiv_ofFactorization_rename (f : ι → κ) {w : MvPolynomial ι ℚ}
    {w' : MvPolynomial κ ℚ} (h : w' = MvPolynomial.rename f w) (M : GradedFactorization ι n w)
    (N : GradedFactorization κ n w') (e : (ofEqFunctor h).obj N ≅ (renameFunctor f n w).obj M) :
    (complex.Piece.ofFactorization N).Equiv ((complex.Piece.ofFactorization M).rename f) :=
  ⟨h, ComplexEquiv.of_iso
    ((HomologicalComplex.singleMapHomologicalComplex (ofEqFunctor h) (ComplexShape.up ℤ) 0).app N ≪≫
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso e ≪≫
      ((HomologicalComplex.singleMapHomologicalComplex (renameFunctor f n w) (ComplexShape.up ℤ)
        0).app M).symm)⟩

/-- The potential of an arc at renamed variables is the renamed potential. -/
theorem arcPotential_rename (f : ι → κ) (i j : ι) :
    (MvPolynomial.X (f i) : MvPolynomial κ ℚ) ^ (n + 1) - MvPolynomial.X (f j) ^ (n + 1) =
      MvPolynomial.rename f (MvPolynomial.X i ^ (n + 1) - MvPolynomial.X j ^ (n + 1)) := by
  simp

/-- The factorization of an arc at renamed variables is the renamed factorization. -/
noncomputable def arcRenameIso (f : ι → κ) (i j : ι) :
    (ofEqFunctor (arcPotential_rename f i j)).obj (arcFactorizationB n (f i) (f j)) ≅
      (renameFunctor f n _).obj (arcFactorizationB n i j) :=
  GradedFactorization.isoBaseChange (MvPolynomial.rename f) (hasDegree_rename_X f)
    (arcPotential_rename f i j) (arcFactorizationB n i j) (arcFactorizationB n (f i) (f j))
    (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun (g g' : Fin 2) => by
      have e := map_arcPoly
        ((MvPolynomial.rename f : MvPolynomial ι ℚ →ₐ[ℚ] MvPolynomial κ ℚ) :
          MvPolynomial ι ℚ →+* MvPolynomial κ ℚ) n (MvPolynomial.X i) (MvPolynomial.X j)
      simp only [RingHom.coe_coe, MvPolynomial.rename_X] at e
      refine (basisFun_repr_toLin'_basisFun _ g g').trans
        (Eq.trans ?_ (congrArg (MvPolynomial.rename f) (basisFun_repr_toLin'_basisFun _ g g')).symm)
      fin_cases g <;> fin_cases g' <;> simp [e])

/-- The factorization of a circle over renamed variables is the renamed factorization. -/
noncomputable def circleRenameIso (f : ι → κ) (n : ℕ) :
    (ofEqFunctor (map_zero (MvPolynomial.rename f)).symm).obj (loopFactor κ n) ≅
      (renameFunctor f n 0).obj (loopFactor ι n) :=
  GradedFactorization.isoBaseChange (MvPolynomial.rename f) (hasDegree_rename_X f)
    (map_zero (MvPolynomial.rename f)).symm (loopFactor ι n) (loopFactor κ n)
    (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun (g g' : Fin n) => by
      show Finsupp.basisSingleOne.repr
          ((0 : (Fin n →₀ MvPolynomial κ ℚ) →ₗ[MvPolynomial κ ℚ] (Fin n →₀ MvPolynomial κ ℚ))
            (Finsupp.basisSingleOne g)) g' =
        MvPolynomial.rename f (Finsupp.basisSingleOne.repr
          ((0 : (Fin n →₀ MvPolynomial ι ℚ) →ₗ[MvPolynomial ι ℚ] (Fin n →₀ MvPolynomial ι ℚ))
            (Finsupp.basisSingleOne g)) g')
      simp)

/-- The complex of a code at renamed variables is the renamed complex of the code. -/
theorem PieceCode.equiv_piece_map (f : ι → κ) (p : PieceCode ι) :
    ((p.map f).piece n).Equiv ((p.piece n).rename f) := by
  cases p with
  | crossing s i₁ i₂ i₃ i₄ =>
    obtain ⟨e⟩ := nonempty_iso_crossingComplexB_rename (n := n) f s i₁ i₂ i₃ i₄
    exact ⟨crossingPotential_rename f i₁ i₂ i₃ i₄, ComplexEquiv.of_iso e⟩
  | arc j i =>
    exact complex.Piece.equiv_ofFactorization_rename f (arcPotential_rename f i j) _ _
      (arcRenameIso f i j)
  | circle =>
    exact complex.Piece.equiv_ofFactorization_rename f _ _ _ (circleRenameIso f n)

end KhovanovRozansky
