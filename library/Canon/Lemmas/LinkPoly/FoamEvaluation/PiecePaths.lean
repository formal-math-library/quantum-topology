/-
Matrices between webs on pieces with one path between two colourings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.LatticeCriterion
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceFamilies
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceSteps

/-!
# Single paths between colourings on pieces

A matrix between webs on pieces is the matrix of a relation of colourings when its entries are
not zero exactly at related colourings, and their squares are products of powers of differences
times the quotient of the numbers of the two ends.  Steps are such matrices, and so are products
in which related colourings have one colouring in between.  When a diagonal one is integral of
degree zero, its squares are one.

* `GlFoam.DrawnDiagram.IsPathMatrix`: the notion.
* `GlFoam.DrawnDiagram.IsPieceStep.isPathMatrix`: steps.
* `GlFoam.DrawnDiagram.IsPathMatrix.mul`: products with single paths.
* `GlFoam.DrawnDiagram.IsPathMatrix.colourBlock_sq`: signs on the diagonal.
* `GlFoam.DrawnDiagram.IsPathMatrix.eq_zero_of_converse`: vanishing from negative degree.
-/

namespace GlFoam

open FoamBetween

namespace DrawnDiagram

variable {N : ℕ} {D : DrawnDiagram} {r r' r'' : D.State} {g g' g'' : D.Piece → ℕ}
  {hg : D.IsThinning r g} {hg' : D.IsThinning r' g'} {hg'' : D.IsThinning r'' g''}
  {R R' : (D.Piece → Finset (Fin N)) → (D.Piece → Finset (Fin N)) → Prop}

/-- The entries are not zero exactly at related colourings, with squares as for one step. -/
structure IsPathMatrix (hg : D.IsThinning r g) (hg' : D.IsThinning r' g')
    (R : (D.Piece → Finset (Fin N)) → (D.Piece → Finset (Fin N)) → Prop)
    (M : Matrix (Fin (D.pieceWeb hg).numEdges → Finset (Fin N))
      (Fin (D.pieceWeb hg').numEdges → Finset (Fin N))
      (FractionRing (MvPolynomial (Fin N) ℤ))) : Prop where
  /-- An entry that is not zero joins related colourings. -/
  related : ∀ γ γ', M γ γ' ≠ 0 → (D.pieceWeb hg).IsColouring γ ∧
    (D.pieceWeb hg').IsColouring γ' ∧ R (D.webColour g γ) (D.webColour g' γ')
  /-- Related colourings have an entry that is not zero. -/
  ne_zero : ∀ γ γ', (D.pieceWeb hg).IsColouring γ → (D.pieceWeb hg').IsColouring γ' →
    R (D.webColour g γ) (D.webColour g' γ') → M γ γ' ≠ 0
  /-- The squares of the entries. -/
  sq : ∀ γ γ', M γ γ' ≠ 0 → ∃ u, IsDiagonalPower u ∧
    M γ γ' ^ 2 * webSquare γ = u * webSquare γ'

/-- The matrix of a step is one of the changes by a pigment. -/
theorem IsPieceStep.isPathMatrix {W : SlabFoam (D.pieceWeb hg) (D.pieceWeb hg')}
    (hW : IsPieceStep N W) :
    IsPathMatrix hg hg' (fun κ κ' => ∃ a, D.IsPigmentChange a g g' κ κ')
      (SlabFoam.colourMatrix N W) where
  related _ _ h := hW.exists_of_ne_zero h
  ne_zero γ γ' hγ hγ' h :=
    (hW.colourMatrix_ne_zero_iff (hg.isFillable γ hγ) (hg'.isFillable γ' hγ')).2 ⟨hγ, hγ', h⟩
  sq γ γ' h := hW.exists_sq (hg.isFillable γ (hW.exists_of_ne_zero h).1)
    (hg'.isFillable γ' (hW.exists_of_ne_zero h).2.1) h

namespace IsPathMatrix

variable {M : Matrix (Fin (D.pieceWeb hg).numEdges → Finset (Fin N))
      (Fin (D.pieceWeb hg').numEdges → Finset (Fin N)) (FractionRing (MvPolynomial (Fin N) ℤ))}
  {M' : Matrix (Fin (D.pieceWeb hg').numEdges → Finset (Fin N))
      (Fin (D.pieceWeb hg'').numEdges → Finset (Fin N)) (FractionRing (MvPolynomial (Fin N) ℤ))}

/-- Relations that agree on colourings have the same matrices. -/
theorem congr (h : IsPathMatrix hg hg' R M)
    (e : ∀ κ κ', D.IsPieceColouring g κ → D.IsPieceColouring g' κ' → (R κ κ' ↔ R' κ κ')) :
    IsPathMatrix hg hg' R' M where
  related γ γ' hne := by
    obtain ⟨hγ, hγ', hR⟩ := h.related γ γ' hne
    exact ⟨hγ, hγ', (e _ _ ((isPieceColouring_webColour_iff hg).2 hγ)
      ((isPieceColouring_webColour_iff hg').2 hγ')).1 hR⟩
  ne_zero γ γ' hγ hγ' hR := h.ne_zero γ γ' hγ hγ' ((e _ _ ((isPieceColouring_webColour_iff hg).2 hγ)
      ((isPieceColouring_webColour_iff hg').2 hγ')).2 hR)
  sq := h.sq

open Classical in
/-- **Single paths.**  When related colourings have one colouring in between, the product is the
matrix of the composed relation. -/
theorem mul (h : IsPathMatrix hg hg' R M)
    {R₂ R₃ : (D.Piece → Finset (Fin N)) → (D.Piece → Finset (Fin N)) → Prop}
    (h' : IsPathMatrix hg' hg'' R₂ M')
    (hcomp : ∀ κ κ'', D.IsPieceColouring g κ → D.IsPieceColouring g'' κ'' →
      (R₃ κ κ'' ↔ ∃ κ', D.IsPieceColouring g' κ' ∧ R κ κ' ∧ R₂ κ' κ''))
    (huniq : ∀ κ κ₁ κ₂ κ'', D.IsPieceColouring g κ → D.IsPieceColouring g' κ₁ →
      D.IsPieceColouring g' κ₂ → D.IsPieceColouring g'' κ'' →
      R κ κ₁ → R₂ κ₁ κ'' → R κ κ₂ → R₂ κ₂ κ'' → κ₁ = κ₂) :
    IsPathMatrix hg hg'' R₃ (M * M') := by
  have path : ∀ γ γ'', (M * M') γ γ'' ≠ 0 → ∃ γ', M γ γ' ≠ 0 ∧ M' γ' γ'' ≠ 0 := fun γ γ'' hne => by
    rw [Matrix.mul_apply] at hne
    obtain ⟨γ', -, h0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨γ', mul_ne_zero_iff.1 h0⟩
  have single : ∀ γ γ' γ'', M γ γ' ≠ 0 → M' γ' γ'' ≠ 0 →
      (M * M') γ γ'' = M γ γ' * M' γ' γ'' := fun γ γ' γ'' h1 h2 => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_single γ' (fun δ _ hδ => ?_) fun hn => absurd (Finset.mem_univ _) hn
    by_contra hne
    obtain ⟨e1, e2⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨cγ, cγ', rR⟩ := h.related γ γ' h1
    obtain ⟨-, cγ'', rR'⟩ := h'.related γ' γ'' h2
    obtain ⟨-, cδ, sR⟩ := h.related γ δ e1
    exact hδ (webColour_injective (huniq _ _ _ _ ((isPieceColouring_webColour_iff hg).2 cγ)
      ((isPieceColouring_webColour_iff hg').2 cδ) ((isPieceColouring_webColour_iff hg').2 cγ')
      ((isPieceColouring_webColour_iff hg'').2 cγ'') sR (h'.related δ γ'' e2).2.2 rR rR'))
  refine ⟨fun γ γ'' hne => ?_, fun γ γ'' hγ hγ'' hR => ?_, fun γ γ'' hne => ?_⟩
  · obtain ⟨γ', h1, h2⟩ := path γ γ'' hne
    obtain ⟨cγ, cγ', rR⟩ := h.related γ γ' h1
    obtain ⟨-, cγ'', rR'⟩ := h'.related γ' γ'' h2
    exact ⟨cγ, cγ'', (hcomp _ _ ((isPieceColouring_webColour_iff hg).2 cγ)
      ((isPieceColouring_webColour_iff hg'').2 cγ'')).2
        ⟨_, (isPieceColouring_webColour_iff hg').2 cγ', rR, rR'⟩⟩
  · obtain ⟨κ', hκ', r1, r2⟩ := (hcomp _ _ ((isPieceColouring_webColour_iff hg).2 hγ)
      ((isPieceColouring_webColour_iff hg'').2 hγ'')).1 hR
    obtain ⟨γ', hγ', rfl⟩ := hκ'.exists_colouring hg'
    have h1 := h.ne_zero γ γ' hγ hγ' r1
    have h2 := h'.ne_zero γ' γ'' hγ' hγ'' r2
    rw [single γ γ' γ'' h1 h2]
    exact mul_ne_zero h1 h2
  · obtain ⟨γ', h1, h2⟩ := path γ γ'' hne
    obtain ⟨u, hu, e1⟩ := h.sq γ γ' h1
    obtain ⟨v, hv, e2⟩ := h'.sq γ' γ'' h2
    refine ⟨u * v, hu.mul hv, ?_⟩
    rw [single γ γ' γ'' h1 h2]
    linear_combination M' γ' γ'' ^ 2 * e1 + u * e2

open Classical in
/-- A vector killed by the matrix vanishes at a colouring if it does at the others with the same
partner. -/
theorem apply_eq_zero (h : IsPathMatrix hg hg' R M)
    {x : (Fin (D.pieceWeb hg).numEdges → Finset (Fin N)) → FractionRing (MvPolynomial (Fin N) ℤ)}
    (hx : Matrix.vecMul x M = 0) {γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N)}
    {γ' : Fin (D.pieceWeb hg').numEdges → Finset (Fin N)} (hγ : (D.pieceWeb hg).IsColouring γ)
    (hγ' : (D.pieceWeb hg').IsColouring γ') (hR : R (D.webColour g γ) (D.webColour g' γ'))
    (hoff : ∀ δ, (D.pieceWeb hg).IsColouring δ → R (D.webColour g δ) (D.webColour g' γ') →
      δ ≠ γ → x δ = 0) : x γ = 0 := by
  have hsum : ∑ δ, x δ * M δ γ' = 0 := congrFun hx γ'
  rw [Finset.sum_eq_single γ (fun δ _ hδ => ?_) (fun hn => absurd (Finset.mem_univ _) hn)] at hsum
  · exact (mul_eq_zero.1 hsum).resolve_right (h.ne_zero γ γ' hγ hγ' hR)
  · by_contra hne
    obtain ⟨hxδ, hM⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨k, -, r⟩ := h.related δ γ' hM
    exact hxδ (hoff δ k r hδ)

open Classical in
/-- **Vanishing.**  If a matrix with related ends, followed by a matrix of the converse relation,
is diagonal, and so integral of negative degree, then it is zero. -/
theorem eq_zero_of_converse
    {Z : Matrix (Fin (D.pieceWeb hg').numEdges → Finset (Fin N))
      (Fin (D.pieceWeb hg).numEdges → Finset (Fin N)) (FractionRing (MvPolynomial (Fin N) ℤ))}
    (hZ : IsPathMatrix hg' hg R' Z)
    (hM : ∀ γ γ', M γ γ' ≠ 0 → (D.pieceWeb hg).IsColouring γ ∧
      (D.pieceWeb hg').IsColouring γ' ∧ R (D.webColour g γ) (D.webColour g' γ'))
    (hdiag : ∀ κ κ' κ'', D.IsPieceColouring g κ → D.IsPieceColouring g κ'' → R κ κ' →
      R' κ' κ'' → κ = κ'')
    (huniq : ∀ κ κ₁ κ₂, D.IsPieceColouring g' κ₁ → D.IsPieceColouring g' κ₂ → R κ κ₁ → R κ κ₂ →
      κ₁ = κ₂)
    (hconv : ∀ κ κ', R κ κ' → R' κ' κ) (hs : HasIntegralSplitting N (D.pieceWeb hg)) {d : ℤ}
    (hd : d < 0) (hdeg : PairsInDegree (colourBlock (M * Z)) d) : M = 0 := by
  have e : colourBlock (M * Z) = Matrix.diagonal fun γ => (M * Z) γ.1 γ.1 := by
    ext γ γ''
    by_cases he : γ = γ''
    · subst he
      simp [colourBlock]
    · rw [Matrix.diagonal_apply_ne _ he]
      by_contra hne
      replace hne : (M * Z) γ.1 γ''.1 ≠ 0 := hne
      rw [Matrix.mul_apply] at hne
      obtain ⟨γ', -, h'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨k, -, r⟩ := hM _ _ (mul_ne_zero_iff.1 h').1
      obtain ⟨-, k'', r'⟩ := hZ.related _ _ (mul_ne_zero_iff.1 h').2
      exact he (Subtype.ext (webColour_injective (hdiag _ _ _
        ((isPieceColouring_webColour_iff hg).2 k) ((isPieceColouring_webColour_iff hg).2 k'') r r')))
  rw [e] at hdeg
  refine Matrix.ext fun γ γ' => by_contra fun hne => ?_
  obtain ⟨k, k', r⟩ := hM γ γ' hne
  have hz : (M * Z) γ γ = 0 := congrFun
    (hdeg.diagonal_eq_zero hs hd) ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, k⟩⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single γ' (fun δ _ hδ => ?_)
    (fun hn => absurd (Finset.mem_univ _) hn)] at hz
  · exact mul_ne_zero hne (hZ.ne_zero γ' γ k' k (hconv _ _ r)) hz
  · by_contra hne'
    obtain ⟨-, kδ, rδ⟩ := hM γ δ (mul_ne_zero_iff.1 hne').1
    exact hδ (webColour_injective (huniq _ _ _ ((isPieceColouring_webColour_iff hg').2 kδ)
      ((isPieceColouring_webColour_iff hg').2 k') rδ r))

open Classical in
/-- **Signs.**  A matrix of equality that pairs integrally in degree zero squares to one on the
colourings. -/
theorem colourBlock_sq {M : Matrix (Fin (D.pieceWeb hg).numEdges → Finset (Fin N))
      (Fin (D.pieceWeb hg).numEdges → Finset (Fin N)) (FractionRing (MvPolynomial (Fin N) ℤ))}
    (h : IsPathMatrix hg hg (fun κ κ' => κ = κ') M)
    (hs : HasIntegralSplitting N (D.pieceWeb hg)) (hdeg : PairsInDegree (colourBlock M) 0) :
    colourBlock M * colourBlock M = 1 := by
  have hdiag : colourBlock M = Matrix.diagonal fun γ => M γ.1 γ.1 := by
    ext γ γ'
    by_cases e : γ = γ'
    · subst e
      simp [colourBlock]
    · rw [Matrix.diagonal_apply_ne _ e]
      by_contra hne
      exact e (Subtype.ext (webColour_injective (h.related _ _ hne).2.2))
  rw [hdiag] at hdeg ⊢
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun γ => ?_)
  have hγ : (D.pieceWeb hg).IsColouring γ.1 := (Finset.mem_filter.1 γ.2).2
  have hne : M γ.1 γ.1 ≠ 0 := h.ne_zero _ _ hγ hγ rfl
  obtain ⟨z, hz⟩ := hdeg.exists_int_diagonal hs γ
  obtain ⟨u, hu, e⟩ := h.sq _ _ hne
  replace hz : M γ.1 γ.1 = z := hz
  rw [hz] at e hne
  rw [mul_right_cancel₀ ((webSquare_ne_zero_iff _).2 (hg.isFillable _ hγ)) e.symm] at hu
  have := int_sq_eq_one (by simpa using hne) hu
  rw [hz, ← Int.cast_mul, ← pow_two, this, Int.cast_one]

end IsPathMatrix

end DrawnDiagram

end GlFoam
