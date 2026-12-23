import Canon.Lemmas.FockGoncharov.DiscGraph

/-!
# The diameter of the closed unit disc

The real diameter of the closed unit disc, from `-1` to `1`, as a graph in two ways: as one edge
between the vertices `-1` and `1`, and as the star with the two segments from the centre to `1`
and to `-1`, which has the centre as a third vertex.  The disc retracts onto the diameter by the
real part.

## Main definitions

* `FockGoncharov.Disc.reRetract`: the retraction of the disc onto its real diameter.
* `FockGoncharov.Disc.diameterEdge`: the diameter as a path from `-1` to `1`.
* `FockGoncharov.Disc.diameterVertices`: the two points `-1` and `1`.
* `FockGoncharov.Disc.pmDir`: the two points `1` and `-1`, the directions of a star.
-/

open scoped unitInterval

noncomputable section

namespace FockGoncharov

namespace Disc

/-- The retraction of the closed unit disc onto its real diameter: a point goes to its real
part. -/
def reRetract : C(Disc, Disc) :=
  ⟨fun z => mk (((z : ℂ).re : ℝ) : ℂ) (by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (norm_le_one z)), by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩

/-- The retraction of the closed unit disc onto its real diameter sends a point to its real part. -/
@[simp]
theorem coe_reRetract (z : Disc) : (reRetract z : ℂ) = (((z : ℂ).re : ℝ) : ℂ) :=
  rfl

/-- The real part of a point of the closed unit disc is at most `1` in absolute value. -/
theorem abs_re_le_one (z : Disc) : |(z : ℂ).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_le_one z)

/-! ### The diameter as one edge -/

/-- The real diameter of the closed unit disc as a path from `-1` to `1`: the time `t` goes to
`2 t - 1`. -/
def diameterEdge : C(I, Disc) :=
  ⟨fun t => mk (((2 * (t : ℝ) - 1 : ℝ) : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [t.2.1, t.2.2]), by
    refine Continuous.subtype_mk ?_ _
    fun_prop⟩

/-- The real diameter of the closed unit disc, as a path, is at the real number `2 t - 1` at the
time `t`. -/
@[simp]
theorem coe_diameterEdge (t : I) : (diameterEdge t : ℂ) = ((2 * (t : ℝ) - 1 : ℝ) : ℂ) :=
  rfl

/-- The point `1` of the closed unit disc. -/
def one : Disc :=
  mk 1 (by simp)

/-- The point `-1` of the closed unit disc. -/
def negOne : Disc :=
  mk (-1) (by simp)

/-- The point `one` of the closed unit disc is the complex number `1`. -/
@[simp]
theorem coe_one : (one : ℂ) = 1 :=
  rfl

/-- The point `negOne` of the closed unit disc is the complex number `-1`. -/
@[simp]
theorem coe_negOne : (negOne : ℂ) = -1 :=
  rfl

/-- The points `1` and `-1` of the closed unit disc are different. -/
theorem one_ne_negOne : one ≠ negOne := fun h => by
  have h1 : (1 : ℂ) = -1 := congrArg Subtype.val h
  norm_num at h1

/-- The real diameter of the closed unit disc, as a path, starts at `-1`. -/
theorem diameterEdge_zero : diameterEdge 0 = negOne :=
  Subtype.ext (by simp)

/-- The real diameter of the closed unit disc, as a path, ends at `1`. -/
theorem diameterEdge_one : diameterEdge 1 = one :=
  Subtype.ext (by simp; norm_num)

/-- The diameter passes once through each of its points. -/
theorem diameterEdge_injective : Function.Injective diameterEdge := by
  intro s t h
  have h1 : ((2 * (s : ℝ) - 1 : ℝ) : ℂ) = ((2 * (t : ℝ) - 1 : ℝ) : ℂ) := by
    rw [← coe_diameterEdge, ← coe_diameterEdge, h]
  have h2 : 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 := Complex.ofReal_injective h1
  exact Subtype.ext (by linarith)

open Classical in
/-- The two ends `-1` and `1` of the real diameter of the closed unit disc. -/
def diameterVertices : Finset Disc :=
  {negOne, one}

/-- A point of the closed unit disc is one of the two ends of the real diameter exactly when it is
`-1` or `1`. -/
theorem mem_diameterVertices {x : Disc} : x ∈ diameterVertices ↔ x = negOne ∨ x = one := by
  classical
  simp [diameterVertices]

/-- Both ends of the diameter are among its two vertices. -/
theorem diameterEdge_end_mem (p : Unit × Bool) :
    diameterEdge (cond p.2 1 0) ∈ diameterVertices := by
  rw [mem_diameterVertices]
  obtain ⟨_, b⟩ := p
  cases b
  · exact Or.inl diameterEdge_zero
  · exact Or.inr diameterEdge_one

/-- One end of the diameter lies at `-1`. -/
theorem ncard_diameterEdge_end_negOne :
    {p : Unit × Bool | diameterEdge (cond p.2 1 0) = negOne}.ncard = 1 := by
  have h : {p : Unit × Bool | diameterEdge (cond p.2 1 0) = negOne} = {((), false)} := by
    ext ⟨_, b⟩
    cases b
    · simp [diameterEdge_zero]
    · simpa [diameterEdge_one] using one_ne_negOne
  rw [h, Set.ncard_singleton]

/-- One end of the diameter lies at `1`. -/
theorem ncard_diameterEdge_end_one :
    {p : Unit × Bool | diameterEdge (cond p.2 1 0) = one}.ncard = 1 := by
  have h : {p : Unit × Bool | diameterEdge (cond p.2 1 0) = one} = {((), true)} := by
    ext ⟨_, b⟩
    cases b
    · simpa [diameterEdge_zero] using one_ne_negOne.symm
    · simp [diameterEdge_one]
  rw [h, Set.ncard_singleton]

/-- The real part of a point of the closed unit disc lies on the diameter. -/
theorem reRetract_mem_diameter (z : Disc) :
    reRetract z ∈ (↑diameterVertices ∪ ⋃ _ : Unit, Set.range diameterEdge : Set Disc) := by
  have h := abs_le.1 (abs_re_le_one z)
  refine Or.inr (Set.mem_iUnion.2
    ⟨(), ⟨(((z : ℂ).re + 1) / 2), by constructor <;> linarith⟩, Subtype.ext ?_⟩)
  rw [coe_diameterEdge, coe_reRetract]
  congr 1
  ring

/-- The retraction by the real part fixes the points of the diameter. -/
theorem reRetract_eq_self_of_mem_diameter {z : Disc}
    (hz : z ∈ (↑diameterVertices ∪ ⋃ _ : Unit, Set.range diameterEdge : Set Disc)) :
    reRetract z = z := by
  have key : ∀ t : I, reRetract (diameterEdge t) = diameterEdge t := fun t =>
    Subtype.ext (by simp)
  rcases hz with h | h
  · rcases mem_diameterVertices.1 h with rfl | rfl
    · rw [← diameterEdge_zero]
      exact key 0
    · rw [← diameterEdge_one]
      exact key 1
  · obtain ⟨_, t, rfl⟩ := Set.mem_iUnion.1 h
    exact key t

/-! ### The diameter as a star with two segments -/

/-- The two points `1` and `-1` of the unit circle. -/
def pmDir : Fin 2 → ℂ :=
  ![1, -1]

/-- Each of the two points `1` and `-1` of `pmDir` has norm `1`. -/
theorem norm_pmDir (i : Fin 2) : ‖pmDir i‖ = 1 := by
  fin_cases i <;> simp [pmDir]

/-- The family `pmDir` of the two points `1` and `-1` of the unit circle is injective. -/
theorem pmDir_injective : Function.Injective pmDir := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [pmDir] at h ⊢ <;> norm_num at h

/-- The real part of a point of the closed unit disc lies on the star with the two segments
from the centre to `1` and to `-1`. -/
theorem reRetract_mem_star (z : Disc) :
    reRetract z ∈ (↑(starVertices pmDir norm_pmDir) ∪
      ⋃ i, Set.range (starEdge pmDir norm_pmDir i) : Set Disc) := by
  rw [mem_star_iff]
  refine Or.inr ?_
  have h := abs_le.1 (abs_re_le_one z)
  rcases le_total 0 (z : ℂ).re with hx | hx
  · refine ⟨0, ⟨(z : ℂ).re, hx, h.2⟩, Subtype.ext ?_⟩
    rw [coe_starEdge, coe_reRetract]
    simp [pmDir]
  · refine ⟨1, ⟨-(z : ℂ).re, neg_nonneg.2 hx, by linarith⟩, Subtype.ext ?_⟩
    rw [coe_starEdge, coe_reRetract]
    simp [pmDir]

/-- The retraction by the real part fixes the points of the star with the two segments from the
centre to `1` and to `-1`. -/
theorem reRetract_eq_self_of_mem_star {z : Disc}
    (hz : z ∈ (↑(starVertices pmDir norm_pmDir) ∪
      ⋃ i, Set.range (starEdge pmDir norm_pmDir i) : Set Disc)) : reRetract z = z := by
  rw [mem_star_iff] at hz
  have key : ∀ (i : Fin 2) (t : I), reRetract (starEdge pmDir norm_pmDir i t) =
      starEdge pmDir norm_pmDir i t := by
    intro i t
    refine Subtype.ext ?_
    rw [coe_reRetract, coe_starEdge]
    fin_cases i <;> simp [pmDir]
  rcases hz with rfl | ⟨i, t, rfl⟩
  · rw [← starEdge_zero pmDir norm_pmDir 0]
    exact key 0 0
  · exact key i t

end Disc

end FockGoncharov

end
