/-
The front of a line of the dual graph after a move of the tetrahedra.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Picture
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Push
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Velocity

/-!
# The front of a line after a move

The lines of the dual graph are framed by the normals of the discs dual to the longest edges of
their triangles.  A determinant tells on which side of the disc a framing lies, and it does so also
in the coordinates after a move of the tetrahedra that fixes the directions of the levels.

## Main results

* `FurtherNotions.DualGraph.apply_cellVelocity`: the coordinates of a vector before and after a move.
* `FurtherNotions.DualGraph.isInFront_moved`: the front of a line after a move.
-/

open Filter FurtherTheory.Orbifold RibbonGraphB FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.DualGraph

/-- The directions of a level are spanned by two steps along its face. -/
theorem exists_eq_faceStep_add (i : Fin 4) {g : ℝ × ℝ × ℝ} (hg : rate g i = 0) :
    ∃ x y : ℝ, g = x • faceStep i + y • sheetRow i := by
  refine ⟨(rate g (i.succAbove 2) - rate g (i.succAbove 0)) / 2, -rate g (i.succAbove 1) / 2, ?_⟩
  fin_cases i <;> ext <;> simp [rate_apply, faceStep, sheetRow, Fin.succAbove] at hg ⊢ <;> linarith

/-- The steps along a face stay in their level. -/
theorem rate_faceStep_sheetRow (i : Fin 4) :
    rate (faceStep i) = Pi.single (i.succAbove 2) 1 - Pi.single (i.succAbove 0) 1 ∧
      rate (sheetRow i) = Pi.single (i.succAbove 0) 1 + Pi.single (i.succAbove 2) 1 -
        2 • Pi.single (i.succAbove 1) 1 := by
  fin_cases i <;> constructor <;> ext j <;> fin_cases j <;>
    simp [rate_apply, faceStep, sheetRow, Fin.succAbove, Fin.ext_iff] <;> norm_num

/-- **The front of a line.**  The side of the disc on which a framing lies is seen by a determinant,
also after a change of coordinates that fixes the directions of the levels. -/
theorem isInFront_of_det3 {i : Fin 4} {d f : ℝ × ℝ × ℝ} (hd : rate d i < 0)
    (hf : (-1 : ℝ) ^ (i : ℕ) * det3 d (sheetRow i) f < 0) {k : ℝ} (hk : k ≠ 0) {v : ℝ × ℝ × ℝ}
    (hv : rate v i = 0) {δ n : ℝ × ℝ × ℝ} (hδ : δ + rate δ i • v = k • d)
    (hn : n + rate n i • v = f) : IsInFront i (rate δ) (rate n) := by
  set z := rate f i / rate d i
  obtain ⟨x, y, hxy⟩ := exists_eq_faceStep_add i (g := f - z • d) (by
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hd.ne,
      sub_self])
  have hf' : f = x • faceStep i + y • sheetRow i + z • d := by rw [← hxy, sub_add_cancel]
  have hx : 0 < x := by
    have h1 := det3_sheets i d 0
    have h2 : det3 d (sheetRow i) f = x * det3 d (sheetRow i) (faceStep i + (0 : ℝ) • d) := by
      rw [hf']
      simp [det3]
      ring
    rw [h2, mul_left_comm, h1] at hf
    by_contra h
    exact hf.not_ge (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h) (by linarith))
  obtain ⟨h1, h2⟩ := rate_faceStep_sheetRow i
  have h3 : n + rate n i • v = x • faceStep i + y • sheetRow i + (z / k) • (δ + rate δ i • v) := by
    rw [hn, hf', hδ, smul_smul, div_mul_cancel₀ _ hk]
  have h4 : rate n i = z / k * rate δ i := by
    have h := congrArg (fun a => rate a i) h3
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, hv, h1, h2, smul_eq_mul] at h
    simpa [Fin.succAbove_ne] using h
  have h5 : n = x • faceStep i + y • sheetRow i + (z / k) • δ := by
    rw [h4, smul_add, smul_smul, ← add_assoc] at h3
    exact add_right_cancel h3
  refine ⟨x, hx, y, z / k, ?_⟩
  rw [← h1, ← h2, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← h5]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]
  [IsManifold (𝓡∂ (2 + 1)) ∞ M] {T : TriangulationB M}

/-- **The coordinates of a vector before and after a move** differ by the differential of the
move. -/
theorem apply_cellVelocity {T' : TriangulationB M} (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1)
    (hT' : T'.IsOfClass (𝓡∂ (2 + 1)) 1) {s : T.Simplex 3} {s' : T'.Simplex 3}
    {H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : ∀ z ∈ closedCell, cellPoint T' s' z = cellPoint T s (H z))
    {z : ℝ × ℝ × ℝ} (hz : z ∈ openCell) (hHz : H z ∈ openCell)
    {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} (hd : HasFDerivAt H L z)
    (a : EuclideanSpace ℝ (Fin (2 + 1))) :
    L (cellVelocity T' s' ⟨cellPoint T s (H z), a⟩) =
      cellVelocity T s ⟨cellPoint T s (H z), a⟩ := by
  have hn : ∀ {z}, z ∈ openCell → closedCell ∈ 𝓝 z := fun hz =>
    mem_of_superset (isOpen_openCell.mem_nhds hz) openCell_subset
  have h1 := (hasMFDerivWithinAt_cellPoint hT' s' (openCell_subset hz)).hasMFDerivAt (hn hz)
  have h2 := (((hasMFDerivWithinAt_cellPoint hT s (openCell_subset hHz)).hasMFDerivAt
    (hn hHz)).comp z hd.hasMFDerivAt).congr_of_eventuallyEq (eventually_of_mem (hn hz) hH)
  have h3 : ∀ b, cellFrame T' s' z b = cellFrame T s (H z) (L b) := fun b =>
    DFunLike.congr_fun (hasMFDerivAt_unique h1 h2) b
  obtain ⟨b, rfl⟩ := (bijective_cellFrame hT' s' (openCell_subset hz)).2 a
  rw [← hH z (openCell_subset hz), cellVelocity_cellFrame hT' s' (openCell_subset hz),
    hH z (openCell_subset hz), h3, cellVelocity_cellFrame hT s (openCell_subset hHz)]

/-- **The front of a line after a move.**  A framing that lies on the positive side of the sheets of
a line is in front of the line in the coordinates after the move. -/
theorem isInFront_moved (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) {φ : T.complex.stdRealization ≃ₜ M}
    (hφ : (TriangulationB.ofHomeomorph T.complex φ).IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3)
    {H : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hH : ∀ z ∈ closedCell,
      cellPoint (TriangulationB.ofHomeomorph T.complex φ) s z = cellPoint T s (H z))
    {i : Fin 4} {z w : ℝ × ℝ × ℝ} (hz : z ∈ openCell) (hHz : H z ∈ openCell) (hw : rate w i = 0)
    (hd : HasFDerivAt H (ContinuousLinearMap.id ℝ _ + (levelRate i).smulRight w) z) {y : M}
    (hy : cellPoint T s (H z) = y) {v n : EuclideanSpace ℝ (Fin (2 + 1))} {c : ℝ} (hc : c ≠ 0)
    (hv : rate (cellVelocity T s ⟨y, v⟩) i < 0)
    (hn : (-1 : ℝ) ^ (i : ℕ) * det3 (cellVelocity T s ⟨y, v⟩) (sheetRow i)
      (cellVelocity T s ⟨y, n⟩) < 0) :
    IsInFront i
      (rate (cellVelocity (TriangulationB.ofHomeomorph T.complex φ) s ⟨y, c • v⟩))
      (rate (cellVelocity (TriangulationB.ofHomeomorph T.complex φ) s ⟨y, n⟩)) := by
  subst hy
  exact isInFront_of_det3 hv hn hc hw
    ((apply_cellVelocity hT hφ hH hz hHz hd _).trans (cellVelocity_smul s _ c v))
    (apply_cellVelocity hT hφ hH hz hHz hd n)

end FurtherNotions.DualGraph

end
