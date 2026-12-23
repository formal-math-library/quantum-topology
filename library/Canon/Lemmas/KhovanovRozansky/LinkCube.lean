import Canon.KhovanovRozansky.LinkHomology
import Canon.Lemmas.KhovanovRozansky.Cube
import Canon.Lemmas.KhovanovRozansky.CrossingRoot

/-!
# The cube of resolutions of the complex of a marked diagram

The complex of a crossing is split into the factorizations of its two resolutions
(`KhovanovRozansky.crossingSplitting`), so the tensor product of the pieces of a marked oriented
diagram is split over the cube of its resolutions
(`KhovanovRozansky.complex.exists_splitting_pieces`), and so is the complex of rational vector
spaces of a link diagram (`KhovanovRozansky.linkSplitting`).
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

section crossing

variable {ι : Type}

/-- The splitting of the complex of a crossing into its two terms. -/
noncomputable def crossingSplitting (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    ∀ positive : Bool, Splitting (crossingComplexB n positive i₁ i₂ i₃ i₄) Bool
  | true => Splitting.double (chiZeroB n 0 i₁ i₂ i₃ i₄) (show (ComplexShape.up ℤ).Rel 0 1 by simp)
  | false =>
    Splitting.double (chiOneB n 0 i₁ i₂ i₃ i₄) (show (ComplexShape.up ℤ).Rel (-1) 0 by simp)

/-- The degrees of the two terms of the complex of a crossing: `0` and `1` for a positive
crossing, `-1` and `0` for a negative one. -/
theorem crossingSplitting_deg (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (positive b : Bool) :
    (crossingSplitting n i₁ i₂ i₃ i₄ positive).deg b
      = (if b then 1 else 0) - (if positive then 0 else 1) := by
  cases positive <;> cases b <;> rfl

/-- The matrix of the complex of a crossing has one possibly nonzero entry. -/
theorem crossingSplitting_mat_of_ne (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (positive : Bool) {b b' : Bool}
    (hb : ¬(b = false ∧ b' = true)) : (crossingSplitting n i₁ i₂ i₃ i₄ positive).mat b b' = 0 := by
  cases positive
  · exact Splitting.double_mat_of_ne _ _ hb
  · exact Splitting.double_mat_of_ne _ _ hb

/-- The differential of the complex of a positive crossing is `χ₀`. -/
theorem crossingSplitting_true_mat (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingSplitting n i₁ i₂ i₃ i₄ true).mat false true = chiZeroB n 0 i₁ i₂ i₃ i₄ :=
  Splitting.double_mat_false_true _ _

/-- The differential of the complex of a negative crossing is `χ₁`. -/
theorem crossingSplitting_false_mat (n : ℕ) (i₁ i₂ i₃ i₄ : ι) :
    (crossingSplitting n i₁ i₂ i₃ i₄ false).mat false true = chiOneB n 0 i₁ i₂ i₃ i₄ :=
  Splitting.double_mat_false_true _ _

/-- The differential of the complex of a crossing has the root `x₁ - x₃`. -/
theorem hasRoot_crossingSplitting_mat (n : ℕ) (i₁ i₂ i₃ i₄ : ι) (positive : Bool) :
    GradedFactorization.HasRoot ((crossingSplitting n i₁ i₂ i₃ i₄ positive).obj false)
      ((crossingSplitting n i₁ i₂ i₃ i₄ positive).obj true)
      ((crossingSplitting n i₁ i₂ i₃ i₄ positive).mat false true).1
      (MvPolynomial.X i₁ - MvPolynomial.X i₃) := by
  cases positive
  · rw [crossingSplitting_false_mat]
    exact hasRoot_chiOne n i₁ i₂ i₃ i₄
  · rw [crossingSplitting_true_mat]
    exact hasRoot_chiZero n i₁ i₂ i₃ i₄

end crossing

namespace complex

variable {a b : ℕ}

/-- The complex of a crossing of a marked oriented diagram, with its splitting into two terms. -/
noncomputable def crossingCube (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D)
    (c : D.Crossing) : Σ P : Piece (m.Mark o) n, Splitting P.2 Bool :=
  ⟨crossingPiece n D o m c, crossingSplitting n (crossingMarks D o m c).1
    (crossingMarks D o m c).2.1 (crossingMarks D o m c).2.2.1 (crossingMarks D o m c).2.2.2
    (isPositive D o c)⟩

/-- The factorizations of the arcs and of the closed components without crossings and without
marks of a marked oriented diagram. -/
noncomputable def tailFactors (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D) :
    List (Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) n w) :=
  (m.arcs o).map (fun p => ⟨_, arcFactorizationB n p.2 p.1⟩) ++
    m.marklessLoops.map (fun _ => ⟨0, loopFactor (m.Mark o) n⟩)

/-- The cube of resolutions of a marked oriented diagram: the tensor product of its pieces is
split over the cube `Fin D.numCrossings → Bool`. The summand at a vertex is the tensor product
of one term of the complex of each crossing, of the factorizations of the arcs and of those of
the circles; the matrix of the differential vanishes away from the edges of the cube, and on the
edge in the direction of a crossing it is, up to sign, the differential of the complex of that
crossing tensored with identities. -/
theorem exists_splitting_pieces (n : ℕ) (D : TangleB.PD a b) (o : D.Orientation) (m : Marking D) :
    ∃ S : Splitting (Piece.tensorList (pieces n D o m)).2 (Fin D.numCrossings → Bool),
      (∀ t, S.deg t = ∑ c, (crossingCube n D o m c).2.deg (t c)) ∧
      (∀ t, (⟨_, S.obj t⟩ : Σ w : MvPolynomial (m.Mark o) ℚ, GradedFactorization (m.Mark o) n w)
        = nestedTensor (vertexList (tailFactors n D o m) (crossingCube n D o m) t)) ∧
      (∀ t t', (∀ c, t c = false → t' ≠ Function.update t c true) → S.mat t t' = 0) ∧
      ∀ t c, t c = false →
        IsNestedEdge ((crossingCube n D o m c).2.mat false true).1
          (vertexList (tailFactors n D o m) (crossingCube n D o m) t)
          (vertexList (tailFactors n D o m) (crossingCube n D o m) (Function.update t c true))
          ⟨_, S.obj t⟩ ⟨_, S.obj (Function.update t c true)⟩
          (S.mat t (Function.update t c true)).1 := by
  refine exists_splitting_cube (tailFactors n D o m) D.numCrossings (crossingCube n D o m)
    (fun c b b' hb => crossingSplitting_mat_of_ne n _ _ _ _ _ hb) (pieces n D o m) ?_
  unfold pieces tailFactors
  rw [List.map_append, List.map_map, List.map_map, List.append_assoc]
  rfl

end complex

/-- The splitting of the complex of rational vector spaces of a link diagram that a splitting of
the tensor product of its pieces induces: the summands are the cohomology spaces, in the parity
`ε` and the degree `j`, of the summands regarded as factorizations over `ℚ`. -/
noncomputable def linkSplitting (n : ℕ) (D : Diagram.PD) (o : D.Orientation) (ε : ZMod 2) (j : ℤ)
    {T : Type} [Fintype T]
    (S : Splitting (complex.Piece.tensorList (complex.pieces n (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)))).2 T) :
    Splitting (linkComplex n D o ε j) T :=
  ((S.map (ofEqFunctor (complex.tensorList_pieces_fst n (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
      (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)) ⋙
    restrictFunctor ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
      ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective (linkOrientation D o)) n
      (boundaryPotential n fun _ => false))).map
    (toHmfAll (Fin 0 ⊕ Fin 0) n (boundaryPotential n fun _ => false))).map (cohomologyFunctor ε j)

/-- The matrix of the differential of the complex of a link diagram consists of the maps that
the matrix entries of the tensor product of its pieces induce on cohomology. -/
theorem linkSplitting_mat (n : ℕ) (D : Diagram.PD) (o : D.Orientation) (ε : ZMod 2) (j : ℤ)
    {T : Type} [Fintype T]
    (S : Splitting (complex.Piece.tensorList (complex.pieces n (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)))).2 T) (t t' : T) :
    (linkSplitting n D o ε j S).mat t t'
      = ModuleCat.ofHom (GradedFactorization.cohomologyMap (GradedFactorization.restrictMap
          ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark (linkOrientation D o))
          ((Marking.minimal (TangleB.PD.ofLinkCode D)).boundaryMark_injective
            (linkOrientation D o))
          ((ofEqFunctor (complex.tensorList_pieces_fst n (TangleB.PD.ofLinkCode D)
            (linkOrientation D o) (Marking.minimal (TangleB.PD.ofLinkCode D)) (fun _ => false)
            (fun p => p.elim (fun i => i.elim0) fun i => i.elim0))).map (S.mat t t'))) ε j) := by
  refine (Splitting.map_mat _ _ _ _).trans ?_
  rw [Splitting.map_mat, Splitting.map_mat]
  rfl

end KhovanovRozansky
