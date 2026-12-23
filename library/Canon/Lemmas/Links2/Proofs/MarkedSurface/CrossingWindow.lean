import Canon.Lemmas.Links2.Proofs.MarkedSurface.Resolution
import Canon.Lemmas.MarkedSurface.SphereCharts
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FamilyWindows
import Canon.Published2.MarkedSurface.CrossingWindow

/-!
# Crossing windows

In the proofs a crossing window of a curve diagram is a smooth oriented embedding of the plane in
the surface which shows the crossing of the two axes in the open square `(-1, 1)²`.  Officially it
is a topological chart which shows this crossing in the closed square `[-1, 1]²`.  A smooth oriented
embedding is a crossing window of the proofs if and only if it is one officially after every scaling
by a factor less than one, and the two kinds of windows have the same centres, the crossings of the
diagram.

## Main results

* `Published2.Links.MarkedSurface.isCrossingWindow_iff`: the windows of the proofs.
* `Published2.Links.MarkedSurface.exists_isCrossingWindow_iff`: the centres of the windows.
-/

noncomputable section

open Set Canon.MarkedSurface

namespace Published2.Links.MarkedSurface

variable {S : Canon.MarkedSurface} {D : CurveDiagram S} {φ : EuclideanSpace ℝ (Fin 2) → S.carrier}

/-- The chart of a smooth embedding `φ` of the plane, scaled by `r`: the point with the coordinate
`x + iy` is `φ (r x, r y)`. -/
def windowChart (hφ : IsPlanarWindow S φ) {r : ℝ} (hr : r ≠ 0) :
    OpenPartialHomeomorph S.carrier ℂ :=
  (hφ.isOpenEmbedding.toOpenPartialHomeomorph φ).symm.transHomeomorph
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.trans (Homeomorph.smulOfNeZero r hr)).symm

/-- Every number is a coordinate. -/
theorem mem_target_windowChart (hφ : IsPlanarWindow S φ) {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    z ∈ (windowChart hφ hr).target := by
  simp [windowChart]

/-- The point with a given coordinate. -/
theorem windowChart_symm (hφ : IsPlanarWindow S φ) {r : ℝ} (hr : r ≠ 0) (z : ℂ) :
    (windowChart hφ hr).symm z = φ !₂[r * z.re, r * z.im] := by
  refine congrArg φ ?_
  ext i
  fin_cases i <;> simp

/-- **Crossing windows.**  A smooth oriented embedding of the plane is a crossing window of a
diagram in the sense of the proofs if and only if, scaled by any positive factor less than one, it
is an official crossing window of the points of the diagram. -/
theorem isCrossingWindow_iff (hφ : IsPlanarWindow S φ) : D.IsCrossingWindow φ ↔
    ∀ (r : ℝ) (hr : 0 < r), r < 1 → Published2.MarkedSurface.IsCrossingWindow
      (S.marked : Set S.carrier) D.image (windowChart hφ hr.ne') := by
  constructor
  · intro h r hr hr1 z hx hy
    refine ⟨mem_target_windowChart hφ _ z, ?_, ?_⟩ <;> rw [windowChart_symm]
    · exact (hφ.2.2 _).2.1
    · have hz : !₂[r * z.re, r * z.im] ∈ modelSquare := fun i => by
        fin_cases i <;> simp [abs_mul, abs_of_pos hr] <;> nlinarith
      rw [h.mem_image_iff hz]
      simp [crossingShape, hr.ne']
  · intro h
    have key : ∀ z ∈ modelSquare, (φ z ∈ D.image ↔ z ∈ crossingShape) := by
      intro z hz
      obtain ⟨r, hr, hr1⟩ := exists_between (max_lt (max_lt (hz 0) (hz 1)) one_pos)
      have hr0 : 0 < r := (le_max_right _ _).trans_lt hr
      have h0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hr.le
      have h1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hr.le
      have := (h r hr0 hr1 ⟨z 0 / r, z 1 / r⟩ (by
        rwa [abs_div, abs_of_pos hr0, div_le_one hr0]) (by
        rwa [abs_div, abs_of_pos hr0, div_le_one hr0])).2.2
      have e : !₂[r * (z 0 / r), r * (z 1 / r)] = z := by
        ext i
        fin_cases i <;> simp [mul_div_cancel₀ _ hr0.ne']
      rw [windowChart_symm, e] at this
      rw [this]
      simp [crossingShape, hr0.ne']
    refine ⟨hφ, Set.ext fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨hx, z, hz, rfl⟩
      exact ⟨z, ⟨(key z hz).1 hx, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨(key z hz').2 hz, z, hz', rfl⟩

/-- The point over the origin of an official crossing window is a crossing. -/
theorem isCrossing_of_isCrossingWindow {X : Type*} [TopologicalSpace X] {M K : Set X}
    {e : OpenPartialHomeomorph X ℂ} (h : Published2.MarkedSurface.IsCrossingWindow M K e) :
    MarkedSurface.IsCrossing M K (e.symm 0) := by
  obtain ⟨h0, hM, hK⟩ := h 0 (by simp) (by simp)
  have hV : IsOpen {z : ℂ | |z.re| < 1 ∧ |z.im| < 1} :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  obtain ⟨e', h1, h2, h3⟩ := MarkedSurface.exists_chart_of_forall e (e.map_target h0) hV
    (by rw [e.right_inv h0]; simp) (Homeomorph.refl ℂ) (K := K) (A := MarkedSurface.cross)
    fun x hx hxV => by
      have := (h (e x) hxV.1.le hxV.2.le).2.2
      rwa [e.left_inv hx] at this
  exact ⟨hK.2 (.inl rfl), hM, e', h1, h2.trans (e.right_inv h0), h3⟩

/-- **The centres of the crossing windows** of a diagram in the sense of the proofs are those of its
official crossing windows. -/
theorem exists_isCrossingWindow_iff (D : CurveDiagram S) (p : S.carrier) :
    (∃ φ, D.IsCrossingWindow φ ∧ φ 0 = p) ↔
      ∃ e, Published2.MarkedSurface.IsCrossingWindow (S.marked : Set S.carrier) D.image e ∧
        e.symm 0 = p := by
  constructor
  · rintro ⟨φ, h, rfl⟩
    refine ⟨_, (isCrossingWindow_iff h.1).1 h (1 / 2) (by norm_num) (by norm_num), ?_⟩
    rw [windowChart_symm]
    congr 1
    ext i
    fin_cases i <;> simp
  · rintro ⟨e, h, rfl⟩
    obtain ⟨φ, h, h0, -⟩ := CurveDiagram.exists_isCrossingWindow
      (isCrossing_image_iff.1 (isCrossing_of_isCrossingWindow h)) Filter.univ_mem
    exact ⟨φ, h, h0⟩

end Published2.Links.MarkedSurface
