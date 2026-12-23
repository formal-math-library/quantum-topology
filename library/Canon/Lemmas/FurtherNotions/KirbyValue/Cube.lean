/-
The coordinates of the cube in which pictures are drawn.
-/
import Canon.Lemmas.FurtherNotions.KirbyValue.Drawn

/-!
# The coordinates of the cube

The map `toCube h` carries space onto a column over the open square, and the slab of height `h` into
the open cube.  Its inverse is smooth.

## Main definitions

* `FurtherNotions.RelativeHandlebody.fromCube h`: the inverse map.
-/

open Set Function RibbonGraphB
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The column over the open square. -/
def column : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.1 ∈ Ioo (0 : ℝ) 1}

/-- The column over the open square is open. -/
theorem isOpen_column : IsOpen column :=
  (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_Ioo.preimage (continuous_fst.comp continuous_snd))

/-- The inverse of the map `toUnitInterval`. -/
def ofUnitInterval (x : ℝ) : ℝ :=
  Real.tan ((x - 1 / 2) * Real.pi)

/-- A number is recovered from its place in the open unit interval. -/
theorem ofUnitInterval_toUnitInterval (x : ℝ) : ofUnitInterval (toUnitInterval x) = x := by
  rw [ofUnitInterval, toUnitInterval, add_sub_cancel_right, div_mul_cancel₀ _ Real.pi_ne_zero,
    Real.tan_arctan]

/-- A point of the open unit interval is the place of its number. -/
theorem toUnitInterval_ofUnitInterval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    toUnitInterval (ofUnitInterval x) = x := by
  obtain ⟨y, rfl⟩ := range_toUnitInterval.ge hx
  rw [ofUnitInterval_toUnitInterval]

/-- The number depends smoothly on its place in the open unit interval. -/
theorem contDiffAt_ofUnitInterval {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ ofUnitInterval x := by
  have h : Real.cos ((x - 1 / 2) * Real.pi) ≠ 0 := by
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;> nlinarith [hx.1, hx.2, Real.pi_pos]
  exact (Real.contDiffAt_tan.2 h).comp x (f := fun x => (x - 1 / 2) * Real.pi) (by fun_prop)

/-- The inverse of the map `toCube h`. -/
def fromCube (h : ℝ) (q : ℝ × ℝ × ℝ) : Space :=
  !₂[ofUnitInterval q.2.1, -ofUnitInterval q.1, q.2.2 * (h + 2) - 1]

variable {h : ℝ}

/-- The coordinates of the cube depend smoothly on the point of space. -/
theorem contDiff_toCube (h : ℝ) : ContDiff ℝ ∞ (toCube h) := by
  have hp : ∀ i, ContDiff ℝ ∞ fun p : Space => p i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  exact (contDiff_toUnitInterval.comp (hp 1).neg).prodMk
    ((contDiff_toUnitInterval.comp (hp 0)).prodMk (((hp 2).add contDiff_const).div_const _))

/-- All points of space are drawn in the column over the open square. -/
theorem toCube_mem_column (h : ℝ) (p : Space) : toCube h p ∈ column :=
  ⟨range_toUnitInterval.le (mem_range_self _), range_toUnitInterval.le (mem_range_self _)⟩

/-- A point of space is recovered from its coordinates in the cube. -/
theorem fromCube_toCube (hh : 0 < h) (p : Space) : fromCube h (toCube h p) = p := by
  have e : (p 2 + 1) / (h + 2) * (h + 2) - 1 = p 2 := by
    rw [div_mul_cancel₀ _ (by linarith), add_sub_cancel_right]
  ext i
  fin_cases i <;> simp [fromCube, toCube, ofUnitInterval_toUnitInterval, e]

/-- A point of the column over the open square is the image of its point of space. -/
theorem toCube_fromCube (hh : 0 < h) {q : ℝ × ℝ × ℝ} (hq : q ∈ column) :
    toCube h (fromCube h q) = q := by
  have e : (q.2.2 * (h + 2) - 1 + 1) / (h + 2) = q.2.2 := by
    rw [sub_add_cancel, mul_div_cancel_right₀ _ (by linarith)]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [fromCube, toCube, toUnitInterval_ofUnitInterval hq.1]
  · simp [fromCube, toCube, toUnitInterval_ofUnitInterval hq.2]
  · simpa [fromCube, toCube] using e

/-- The point of space depends smoothly on its coordinates in the cube. -/
theorem contDiffOn_fromCube (h : ℝ) : ContDiffOn ℝ ∞ (fromCube h) column := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  rw [contDiffAt_euclidean]
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => ofUnitInterval q.2.1) q :=
    (contDiffAt_ofUnitInterval hq.2).comp q (f := fun q : ℝ × ℝ × ℝ => q.2.1) (by fun_prop)
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => -ofUnitInterval q.1) q :=
    ((contDiffAt_ofUnitInterval hq.1).comp q contDiffAt_fst).neg
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact (contDiff_snd.snd.mul contDiff_const).sub contDiff_const |>.contDiffAt

/-- A point of space lies in the open slab enlarged by `1` when it is drawn in the open cube. -/
theorem toCube_mem_openCube_iff (hh : 0 < h) {p : Space} :
    toCube h p ∈ openCube ↔ -1 < p 2 ∧ p 2 < h + 1 := by
  have h1 := toCube_mem_column h p
  refine ⟨fun hp => ?_, fun hp => ⟨⟨h1.1, h1.2⟩, ?_⟩⟩
  · have := hp.2
    simp only [toCube, mem_Ioo] at this
    rw [lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  · simp only [toCube, mem_Ioo]
    rw [lt_div_iff₀ (by linarith), div_lt_iff₀ (by linarith)]
    exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

/-- The differentials of the map to the cube and of its inverse are inverse to each other. -/
theorem fderiv_fromCube_comp_fderiv_toCube (hh : 0 < h) (p : Space) :
    (fderiv ℝ (fromCube h) (toCube h p)).comp (fderiv ℝ (toCube h) p) =
      ContinuousLinearMap.id ℝ Space := by
  have hd := ((contDiffOn_fromCube h).contDiffAt
    (isOpen_column.mem_nhds (toCube_mem_column h p))).differentiableAt (by simp)
  rw [← fderiv_comp p hd ((contDiff_toCube h).differentiable (by simp) p),
    show fromCube h ∘ toCube h = id from funext (fromCube_toCube hh), fderiv_id]

end FurtherNotions.RelativeHandlebody

end
