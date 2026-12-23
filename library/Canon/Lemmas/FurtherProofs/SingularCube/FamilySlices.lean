/-
The slices of the families of cobordisms of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyStructure

/-!
# The slices of the families of cobordisms of a cube

In a slice where no piece is in progress the families of cobordisms of a cube of resolutions are
those of the vertex that the slice shows.

## Main results

* `sliceComplement_moved`: the complement in a static slice.
* `movedGram_eq`: the metric in a static slice.
-/

open Set SingularInstanton
open scoped Quaternion

noncomputable section

namespace FurtherProofs.SingularCube

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u s : Fin P.numCrossings → Fin 2} {x : ℍ[ℝ]} {t : ℝ} {τ : Fin P.numCrossings → ℝ}

/-- In the ball of a crossing two vertices with the same value there agree. -/
theorem notMem_crossingBalls_of_eq {i : Fin P.numCrossings} (hx : x ∈ pieceBall X i)
    (hi : v i = s i) : x ∉ crossingBalls X.chart {j | v j ≠ s j} := fun h => by
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  exact disjoint_left.1 (disjoint_crossingBall X hij) hx (mem_iUnion₂.2 ⟨j, rfl, hxj⟩)

/-- Off the balls where `v` and `u` differ the vertex of a slice agrees with `v`. -/
theorem notMem_crossingBalls_sliceVertex (hx : ∀ i ∈ differing v u, x ∉ pieceBall X i) :
    x ∉ crossingBalls X.chart {j | v j ≠ sliceVertex v u τ t j} := fun h => by
  obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
  refine hx j (Finset.mem_filter.2 ⟨Finset.mem_univ j, fun e => hj ?_⟩)
    (mem_iUnion₂.2 ⟨j, rfl, hxj⟩)
  simp only [sliceVertex, e, ite_self]

/-- **A static slice** of the surface with moved pieces: at each point of the sphere it is the slice
of the surface itself at a time before or after the pieces, and the vertex of the slice agrees there
with the vertex of that end. -/
theorem exists_time_of_isStatic (h : IsStatic (differing v u) τ t) (x : ℍ[ℝ]) :
    (movedTime (pieceBall X) (differing v u) τ t x ≤ 0 ∧
        x ∉ crossingBalls X.chart {j | v j ≠ sliceVertex v u τ t j}) ∨
      (1 ≤ movedTime (pieceBall X) (differing v u) τ t x ∧
        x ∉ crossingBalls X.chart {j | u j ≠ sliceVertex v u τ t j}) ∨
      ∀ i ∈ differing v u, x ∉ pieceBall X i := by
  by_cases hb : ∃ i ∈ differing v u, x ∈ pieceBall X i
  · obtain ⟨i, hi, hx⟩ := hb
    rw [movedTime_of_mem (pairwiseDisjoint_pieceBall X _) hi hx]
    rcases h i hi with ht | ht
    · exact .inl ⟨sub_nonpos.2 ht, notMem_crossingBalls_of_eq X hx (by simp [sliceVertex, ht])⟩
    · refine .inr (.inl ⟨by linarith, notMem_crossingBalls_of_eq X hx ?_⟩)
      simp [sliceVertex, not_le.2 ((lt_add_one _).trans_le ht)]
  · push Not at hb
    exact .inr (.inr hb)

/-- The complement in a static slice is that of the vertex of the slice. -/
theorem sliceComplement_moved (h : u < v) (ht : IsStatic (differing v u) τ t) :
    sliceComplement (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
      (X.cobordism v u h.le).sheet t = (X.ball (sliceVertex v u τ t)).arcLink.complement := by
  ext x
  have e (s : ℝ) (hs : s = movedTime (pieceBall X) (differing v u) τ t x) :
      x ∈ sliceComplement (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ)
        (X.cobordism v u h.le).sheet t ↔ x ∈ (X.cobordism v u h.le).complement s := by
    subst hs
    exact and_congr_right fun _ => and_congr_right fun _ => not_congr (mem_sheet_iff X h.le _ _)
  rw [e _ rfl]
  rcases exists_time_of_isStatic X ht x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · rw [(X.cobordism v u h.le).complement_of_nonpos h1, mem_complement_iff X h2]
  · rw [(X.cobordism v u h.le).complement_of_one_le h1, mem_complement_iff X h2]
  · rw [← mem_complement_iff X (notMem_crossingBalls_sliceVertex X h1)]
    exact (mem_sliceComplement_iff X h _ x).1 (.inr h1)

/-- The metric in a static slice is the product with the metric of the vertex of the slice. -/
theorem movedGram_eq (h : u < v) (ht : IsStatic (differing v u) τ t)
    (hx : x ∈ (X.ball (sliceVertex v u τ t)).arcLink.complement) :
    movedGram (pieceBall X) (differing v u) (X.cobordism v u h.le).metric τ t x =
      productGram ((X.aux (sliceVertex v u τ t)).metric x) := by
  change (X.cobordism v u h.le).metric (movedTime (pieceBall X) (differing v u) τ t x) x = _
  rcases exists_time_of_isStatic X ht x with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1
  · have h3 := (mem_complement_iff X h2).2 hx
    rw [(X.cobordism v u h.le).metric_of_nonpos h1 h3, metric_eq X h3 hx h2]
  · have h3 := (mem_complement_iff X h2).2 hx
    rw [(X.cobordism v u h.le).metric_of_one_le h1 h3, metric_eq X h3 hx h2]
  · have h2 := notMem_crossingBalls_sliceVertex X (τ := τ) (t := t) h1
    have h3 := (mem_complement_iff X h2).2 hx
    rw [X.metric_product v u h.le _ x (((mem_sliceComplement_iff X h _ x).1 (.inr h1)).2 h3)
      ((notMem_crossingBalls_iff X).2 h1), metric_eq X h3 hx h2]

end FurtherProofs.SingularCube
