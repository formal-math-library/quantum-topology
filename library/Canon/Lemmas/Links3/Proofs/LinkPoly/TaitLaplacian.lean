import Canon.Lemmas.Links3.Proofs.Goeritz.CheckerSignature
import Canon.Lemmas.LinkPoly.JonesRootedDet
import Canon.Lemmas.LinkPoly.TaitLaplacian

/-!
# The signed Laplacian of the checkerboard graph of a diagram

`LinkPoly.taitLaplacian`, `LinkPoly.rootedLaplacian` and `Diagram.PD.taitMatrix` have the labels of
the circles of the checkerboard state as indices, among others that label no circle.  The official
matrices `Published3.LinkDiagram.unreducedGoeritzMatrix` and `Published3.LinkDiagram.goeritzMatrix`
have the white regions as indices.  One circle of the state runs along the boundary of each white
region `s` with corners, with the label `circleOf r s`.  Along this injection the matrices agree,
and outside it those of the proofs have the entries of the zero matrix or of the identity.

The official matrices have in addition a row of zeros for each component without crossings, which
the matrices of the proofs leave out.

The regions of colour `true` of `JonesCounting.checker` are the white ones.

## Main results

* `Published3.Links.TaitLaplacian.taitMatrix_agrees`
* `Published3.Links.TaitLaplacian.taitLaplacian_agrees`
* `Published3.Links.TaitLaplacian.rootedLaplacian_agrees`
* `Published3.Links.TaitLaplacian.unreducedGoeritzMatrix_eq_zero`: the rows of zeros.
-/

open Diagram JonesCounting LinkPoly Published3.LinkDiagram
open Published3.LinkDiagram.RegionLaplacian Published3.Links.CheckerSignature

namespace Published3.Links.TaitLaplacian

variable {D : PD} {χ : D.Dart → Bool} {I : Type*} {r : D.Dart → I}

/-! ### White regions with corners -/

/-- The white regions with corners: those other than the discs in the components without
crossings. -/
abbrev CornerRegion (D : PD) (χ : D.Dart → Bool) : Type :=
  {s : WhiteRegion D χ // ∃ d, χ d = false ∧ regionAt D d = s.1}

/-- The other white regions with corners, as white regions. -/
def other (s₀ : CornerRegion D χ) (s : {s // s ≠ s₀}) : {s // s ≠ s₀.1} :=
  ⟨s.1.1, fun h ↦ s.2 (Subtype.ext h)⟩

/-- **The rows of zeros**: a white region without corners meets no crossing. -/
theorem unreducedGoeritzMatrix_eq_zero (hχ : D.IsCheckerboardColouring χ) {s : WhiteRegion D χ}
    (hs : ¬ ∃ d, χ d = false ∧ regionAt D d = s.1) (s' : WhiteRegion D χ) :
    unreducedGoeritzMatrix D ⟨χ, hχ⟩ s s' = 0 := by
  rw [apply_eq_sum hχ]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [ends, if_neg fun h ↦ hs ⟨_, (eq_false_iff hχ c _).2 (.inl rfl), h⟩,
    if_neg fun h ↦ hs ⟨_, (eq_false_iff hχ c _).2 (.inr rfl), h⟩, sub_self, zero_mul, mul_zero]

/-- Without the rows of zeros the Goeritz matrix has its determinant if there are no components
without crossings, and otherwise the Goeritz matrix has the determinant `0`. -/
theorem det_goeritzMatrix (hχ : D.IsCheckerboardColouring χ) (s₀ : CornerRegion D χ) :
    (goeritzMatrix D ⟨χ, hχ⟩ s₀.1).det = if D.loops = 0 then
      ((goeritzMatrix D ⟨χ, hχ⟩ s₀.1).submatrix (other s₀) (other s₀)).det else 0 := by
  split_ifs with h
  · refine (Matrix.det_submatrix_equiv_self (Equiv.ofBijective (other s₀) ⟨fun s s' hs ↦ ?_,
      fun s ↦ ?_⟩) (goeritzMatrix D ⟨χ, hχ⟩ s₀.1)).symm
    · have h : (other s₀ s).1 = (other s₀ s').1 := congrArg _ hs
      exact Subtype.ext (Subtype.ext h)
    · have hs := s.1.2.resolve_right fun ⟨j, _⟩ ↦ (Fin.cast h j).elim0
      exact ⟨⟨⟨s.1, hs⟩, fun h ↦ s.2 (congrArg Subtype.val h)⟩, rfl⟩
  · let s : WhiteRegion D χ := ⟨loopSide D ⟨0, Nat.pos_of_ne_zero h⟩ false, .inr ⟨_, rfl⟩⟩
    have hs : ¬ ∃ d, χ d = false ∧ regionAt D d = s.1 :=
      fun ⟨_, _, h⟩ ↦ regionAt_ne_loopSide _ _ _ h
    exact Matrix.det_eq_zero_of_row_eq_zero (⟨s, fun h ↦ hs (h ▸ s₀.2)⟩ : {s // s ≠ s₀.1})
      fun s' ↦ unreducedGoeritzMatrix_eq_zero hχ hs s'.1

/-! ### The circles of the checkerboard state -/

/-- The white region on the boundary of the arc of a dart, which has a corner. -/
def cornerAt (hχ : D.IsCheckerboardColouring χ) (d : D.Dart) : CornerRegion D χ :=
  ⟨whiteAt hχ d, whiteEnd χ d, whiteEnd_white hχ d, rfl⟩

/-- The label of the circle along the boundary of a white region. -/
noncomputable def circleOf (r : D.Dart → I) (s : CornerRegion D χ) : I := r s.2.choose

/-- Every white region with a corner lies inside a circle. -/
theorem cornerAt_surjective (hχ : D.IsCheckerboardColouring χ) :
    Function.Surjective (cornerAt hχ) := by
  rintro ⟨s, d, hd, h⟩
  exact ⟨d, Subtype.ext (Subtype.ext ((congrArg (regionAt D) (if_pos hd)).trans h))⟩

/-- The darts of a circle have the label of the white region inside it. -/
theorem circleOf_cornerAt (hχ : D.IsCheckerboardColouring χ)
    (hr : D.IsCircleLabel (D.checkerState fun d ↦ !χ d) r) (d : D.Dart) :
    circleOf r (cornerAt hχ d) = r d := by
  obtain ⟨hw, hs⟩ := (cornerAt hχ d).2.choose_spec
  exact (hr _ _).2 ((isCircleLabel_whiteAt hχ _ _).1
    (Subtype.ext ((congrArg (regionAt D) (if_pos hw)).trans hs)))

/-- A dart has the label of a white region exactly if it lies on the circle along its boundary. -/
theorem eq_circleOf_iff (hχ : D.IsCheckerboardColouring χ)
    (hr : D.IsCircleLabel (D.checkerState fun d ↦ !χ d) r) (d : D.Dart) (s : CornerRegion D χ) :
    r d = circleOf r s ↔ (whiteAt hχ d).1 = s.1.1 := by
  obtain ⟨e, rfl⟩ := cornerAt_surjective hχ s
  rw [circleOf_cornerAt hχ hr, hr, ← isCircleLabel_whiteAt hχ, Subtype.ext_iff]
  rfl

/-- Different white regions have different labels. -/
theorem circleOf_injective (hχ : D.IsCheckerboardColouring χ)
    (hr : D.IsCircleLabel (D.checkerState fun d ↦ !χ d) r) :
    Function.Injective (circleOf r : CornerRegion D χ → I) := by
  intro s s' h
  obtain ⟨e, rfl⟩ := cornerAt_surjective hχ s
  rw [circleOf_cornerAt hχ hr, eq_circleOf_iff hχ hr] at h
  exact Subtype.ext (Subtype.ext h)

/-- The Laplacian of the graph of the checkerboard state is that of the white regions. -/
theorem laplacian_circleOf [DecidableEq I] (hχ : D.IsCheckerboardColouring χ)
    (hr : D.IsCircleLabel (D.checkerState fun d ↦ !χ d) r) (s s' : CornerRegion D χ) :
    MatrixTree.laplacian (fun c : D.Crossing ↦ r (c, 0)) (fun c ↦ r (c, 2))
        (fun c ↦ if D.checkerState (fun d ↦ !χ d) c = true then (-1 : ℤ) else 1)
        (circleOf r s) (circleOf r s') =
      unreducedGoeritzMatrix D ⟨χ, hχ⟩ s.1 s'.1 := by
  have hinc (c : D.Crossing) (s : CornerRegion D χ) :
      MatrixTree.inc (fun c : D.Crossing ↦ r (c, 0)) (fun c ↦ r (c, 2)) (circleOf r s) c =
        ends χ c s.1.1 := by
    have h2 : χ (c, 2) = χ (c, 0) := D.checkerboard_opp hχ.1 hχ.2 (c, 0)
    simp only [MatrixTree.inc, eq_circleOf_iff hχ hr, whiteAt_eq, ends, whiteDart, h2]
    by_cases h0 : χ (c, 0) = true
    · simp only [if_pos h0]
      rfl
    · simp only [if_neg h0]
      rfl
  have hw (c : D.Crossing) :
      (if D.checkerState (fun d ↦ !χ d) c = true then (-1 : ℤ) else 1) =
        incidenceNumber D ⟨χ, hχ⟩ c := by
    have h := stateWeight_checkerState hχ c
    unfold Goeritz.stateWeight at h
    exact_mod_cast h
  rw [apply_eq_sum hχ, MatrixTree.laplacian, Matrix.of_apply]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [hinc, hinc, hw, Int.cast_id]

/-- A matrix that is the identity outside the range of an injection has the determinant of its
restriction. -/
theorem det_eq_det_submatrix {A : Type*} [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    {f : A → I} (hf : Function.Injective f) {M : Matrix I I ℤ}
    (h : ∀ i j, M i j ≠ (1 : Matrix I I ℤ) i j → i ∈ Set.range f ∧ j ∈ Set.range f) :
    M.det = (M.submatrix f f).det := by
  classical
  have h1 : M.toSquareBlockProp (fun i ↦ i ∉ Set.range f) = 1 := by
    ext i j
    have hij : M i j = (1 : Matrix I I ℤ) i j := by_contra fun hij ↦ i.2 (h _ _ hij).1
    simpa [Matrix.toSquareBlockProp, Matrix.one_apply, Subtype.ext_iff] using hij
  rw [Matrix.twoBlockTriangular_det M (· ∈ Set.range f) fun i hi j hj ↦ ?_, h1, Matrix.det_one,
    mul_one]
  · convert (Matrix.det_submatrix_equiv_self (Equiv.ofInjective f hf) (M.toSquareBlockProp _)).symm
    rfl
  · have hij : M i j = (1 : Matrix I I ℤ) i j := by_contra fun hij ↦ hi (h _ _ hij).1
    rw [hij, Matrix.one_apply_ne]
    rintro rfl
    exact hi hj

/-- **The Goeritz matrix on the labels of the circles.**  With the label of a white region `s₀` as
the root, the matrix of the checkerboard graph has the entries of the Goeritz matrix without `s₀`
at the labels of the other white regions, and those of the identity matrix elsewhere. -/
theorem taitMatrix_agrees [DecidableEq I] (hχ : D.IsCheckerboardColouring χ)
    (hr : D.IsCircleLabel (D.checkerState fun d ↦ !χ d) r) (s₀ : CornerRegion D χ) :
    (D.taitMatrix (D.checkerState fun d ↦ !χ d) r (circleOf r s₀)).submatrix
        (fun s : {s // s ≠ s₀} ↦ circleOf r s.1) (fun s ↦ circleOf r s.1) =
      (goeritzMatrix D ⟨χ, hχ⟩ s₀.1).submatrix (other s₀) (other s₀) ∧
    ∀ i j, D.taitMatrix (D.checkerState fun d ↦ !χ d) r (circleOf r s₀) i j ≠
        (1 : Matrix I I ℤ) i j →
      i ∈ Set.range (fun s : {s // s ≠ s₀} ↦ circleOf r s.1) ∧
        j ∈ Set.range (fun s : {s // s ≠ s₀} ↦ circleOf r s.1) := by
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · ext s s'
    refine Eq.trans ?_ (laplacian_circleOf hχ hr s.1 s'.1)
    rw [Matrix.submatrix_apply, PD.taitMatrix, Matrix.of_apply, if_neg]
    rintro (h | h | h | h)
    · exact s.2 (circleOf_injective hχ hr h)
    · exact s'.2 (circleOf_injective hχ hr h)
    · exact h _ rfl
    · exact h _ rfl
  · have key (i : I) (h0 : i ≠ circleOf r s₀) (h : ¬ ∀ d, r d ≠ i) :
        i ∈ Set.range (fun s : {s // s ≠ s₀} ↦ circleOf r s.1) := by
      obtain ⟨d, rfl⟩ := not_forall_not.1 h
      rw [← circleOf_cornerAt hχ hr d] at h0 ⊢
      exact ⟨⟨cornerAt hχ d, fun h ↦ h0 (congrArg _ h)⟩, rfl⟩
    have h : ¬ (i = circleOf r s₀ ∨ j = circleOf r s₀ ∨ (∀ d, r d ≠ i) ∨ ∀ d, r d ≠ j) := fun h ↦
      hij (by rw [PD.taitMatrix, Matrix.of_apply, if_pos h, Matrix.one_apply])
    simp only [not_or] at h
    exact ⟨key i h.1 h.2.2.1, key j h.2.1 h.2.2.2⟩

/-- The colouring of the proofs with the colours exchanged. -/
noncomputable def colouring (D : PD) : {χ : D.Dart → Bool // D.IsCheckerboardColouring χ} :=
  ⟨fun d ↦ !checker D d, Goeritz.not_checkerboard (checker_rot_edge D) (checker_edge D)⟩

/-- Exchanging the colours again gives the colouring of the proofs back. -/
theorem not_colouring (D : PD) : (fun d ↦ !(colouring D).1 d) = checker D :=
  funext fun _ ↦ Bool.not_not _

/-- The labels of the proofs are those of its state. -/
theorem isCircleLabel_circleLabel_colouring (D : PD) :
    D.IsCircleLabel (D.checkerState fun d ↦ !(colouring D).1 d) (circleLabel D) :=
  not_colouring D ▸ isCircleLabel_circleLabel D

/-- The index of a white region in the matrices of the proofs. -/
noncomputable def index (D : PD) : CornerRegion D (colouring D) → Fin (4 * D.numCrossings) :=
  circleOf (circleLabel D)

/-- Different white regions have different indices. -/
theorem index_injective (D : PD) : Function.Injective (index D) :=
  circleOf_injective (colouring D).2 (isCircleLabel_circleLabel_colouring D)

/-- **The signed Laplacian of the checkerboard graph** has the entries of the official matrix of the
white regions at the indices of these regions, and is zero elsewhere. -/
theorem taitLaplacian_agrees (D : PD) :
    (taitLaplacian D).submatrix (index D) (index D) =
      (unreducedGoeritzMatrix D (colouring D)).submatrix
        Subtype.val Subtype.val ∧
    ∀ i j, taitLaplacian D i j ≠ 0 → i ∈ Set.range (index D) ∧ j ∈ Set.range (index D) := by
  have hχ := (colouring D).2
  have hr := isCircleLabel_circleLabel_colouring D
  have h (i j) : taitLaplacian D i j = MatrixTree.laplacian (fun c : D.Crossing ↦
      circleLabel D (c, 0)) (fun c ↦ circleLabel D (c, 2))
      (fun c ↦ if D.checkerState (fun d ↦ !(colouring D).1 d) c = true then (-1 : ℤ) else 1)
        i j := by
    rw [not_colouring]
    exact lapEntry_taitEdges D i j
  refine ⟨?_, fun i j hij ↦ ?_⟩
  · ext s s'
    exact (h _ _).trans (laplacian_circleOf hχ hr s s')
  · have key (i) (hi : i ∉ Set.range (index D)) (c : D.Crossing) : MatrixTree.inc
        (fun c : D.Crossing ↦ circleLabel D (c, 0)) (fun c ↦ circleLabel D (c, 2)) i c = 0 := by
      have hd (d : D.Dart) : circleLabel D d ≠ i := fun hd ↦
        hi ⟨cornerAt hχ d, (circleOf_cornerAt hχ hr d).trans hd⟩
      rw [MatrixTree.inc, if_neg (hd _), if_neg (hd _), sub_zero]
    refine ⟨by_contra fun hi ↦ hij ?_, by_contra fun hj ↦ hij ?_⟩ <;>
      rw [h, MatrixTree.laplacian, Matrix.of_apply]
    · exact Finset.sum_eq_zero fun c _ ↦ by rw [key i hi, zero_mul, Int.cast_zero, mul_zero]
    · exact Finset.sum_eq_zero fun c _ ↦ by rw [key j hj, mul_zero, Int.cast_zero, mul_zero]

/-- **The rooted signed Laplacian**, with the index of a white region `s₀` as the root, has the
entries of the Goeritz matrix without `s₀` at the indices of the other white regions, and those of
the identity matrix elsewhere.  So the determinants agree if every component has a crossing; if not,
then that of the Goeritz matrix is `0`. -/
theorem rootedLaplacian_agrees (D : PD) (s₀ : CornerRegion D (colouring D)) :
    (rootedLaplacian D (index D s₀)).submatrix
        (fun s : {s // s ≠ s₀} ↦ index D s.1) (fun s ↦ index D s.1) =
      (goeritzMatrix D (colouring D) s₀.1).submatrix (other s₀) (other s₀) ∧
    (∀ i j, rootedLaplacian D (index D s₀) i j ≠ (1 : Matrix _ _ ℤ) i j →
      i ∈ Set.range (fun s : {s // s ≠ s₀} ↦ index D s.1) ∧
        j ∈ Set.range (fun s : {s // s ≠ s₀} ↦ index D s.1)) ∧
    (goeritzMatrix D (colouring D) s₀.1).det =
      if D.loops = 0 then (rootedLaplacian D (index D s₀)).det else 0 := by
  have h := taitMatrix_agrees (colouring D).2
    (isCircleLabel_circleLabel_colouring D) s₀
  have h0 : rootedLaplacian D (index D s₀) = D.taitMatrix (D.checkerState
      fun d ↦ !(colouring D).1 d) (circleLabel D) (circleOf (circleLabel D) s₀) := by
    rw [not_colouring]
    exact rootedLaplacian_eq_taitMatrix D (index D s₀)
  rw [← h0] at h
  refine ⟨h.1, h.2, ?_⟩
  rw [det_goeritzMatrix (colouring D).2, ← h.1]
  refine congrArg (if D.loops = 0 then · else 0) (det_eq_det_submatrix
    ((index_injective D).comp (Subtype.val_injective (p := fun s ↦ s ≠ s₀))) h.2).symm

end Published3.Links.TaitLaplacian
