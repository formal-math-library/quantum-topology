/-
The disc with three special points as one ideal triangle.
-/
import Canon.Lemmas.FockGoncharov.ConstantSystem
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.DiscTriangle
import Canon.Lemmas.TopManifold.Boundary

/-!
# The disc with three special points

The closed unit disc with three marked points on its boundary circle is triangulated by one
ideal triangle with three boundary sides.

## Main definitions

* `FockGoncharov.TriangleDisc.Space`, `marks`, `triangulation`, `markIndex`.
-/

open Filter Topology Set

noncomputable section

namespace FockGoncharov.TriangleDisc

open Surface Surface.DiscTriangle

/-- The closed unit disc. -/
abbrev Space : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1

/-- The map of the closed triangle onto the disc. -/
def toDisc (x : stdSimplex ℝ (Fin 3)) : Space :=
  ⟨!₂[discX x.1, discY x.1], by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_one.2 ?_
    simpa using sq_add_sq_le x.2⟩

theorem continuous_toDisc : Continuous toDisc := by
  have hc : ∀ i : Fin 3, Continuous fun x : stdSimplex ℝ (Fin 3) => (x : Fin 3 → ℝ) i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  have hzx : Continuous fun x : stdSimplex ℝ (Fin 3) => zx x.1 :=
    (hc 0).sub (continuous_const.mul ((hc 1).add (hc 2)))
  have hzy : Continuous fun x : stdSimplex ℝ (Fin 3) => zy x.1 :=
    continuous_const.mul ((hc 1).sub (hc 2))
  have hd : Continuous fun x : stdSimplex ℝ (Fin 3) => den x.1 :=
    ((hzx.pow 2).add (hzy.pow 2)).add (((hc 0).mul (hc 1)).mul (hc 2))
  have hs : ∀ x : stdSimplex ℝ (Fin 3), Real.sqrt (den x.1) ≠ 0 := fun x =>
    (Real.sqrt_pos.2 (den_pos x.2)).ne'
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact hzx.div (Real.continuous_sqrt.comp hd) hs
  · exact hzy.div (Real.continuous_sqrt.comp hd) hs

theorem toDisc_injective : Function.Injective toDisc := fun x y h => by
  have h0 : discX x.1 = discX y.1 := by simpa [toDisc] using congrArg (fun p : Space => p.1 0) h
  have h1 : discY x.1 = discY y.1 := by simpa [toDisc] using congrArg (fun p : Space => p.1 1) h
  exact Subtype.ext (eq_of_disc_eq x.2 y.2 h0 h1)

theorem toDisc_surjective : Function.Surjective toDisc := fun w => by
  have hw : w.1 0 ^ 2 + w.1 1 ^ 2 ≤ 1 := by
    have h := mem_closedBall_zero_iff.1 w.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_one] at h
    simpa using h
  obtain ⟨x, hx, h0, h1⟩ := exists_disc_eq hw
  refine ⟨⟨x, hx⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
  fin_cases i <;> simp [toDisc, h0, h1]

/-- The image of a vertex. -/
def mark (i : Fin 3) : Space :=
  toDisc ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩

theorem mark_injective : Function.Injective mark := fun i j h => by
  have := congrFun (congrArg Subtype.val (toDisc_injective h)) i
  by_contra hne
  simp [hne] at this

/-- The three marked points. -/
def marks : Finset Space :=
  Finset.univ.map ⟨mark, mark_injective⟩

theorem mark_mem (i : Fin 3) : mark i ∈ marks :=
  Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩

/-- The index of a marked point. -/
def markIndex (p : marks) : Fin 3 :=
  (Finset.mem_map.1 p.2).choose

theorem markIndex_mark (i : Fin 3) : markIndex ⟨mark i, mark_mem i⟩ = i :=
  mark_injective (Finset.mem_map.1 (mark_mem i)).choose_spec.2

theorem toDisc_mem_marks_iff (x : stdSimplex ℝ (Fin 3)) :
    toDisc x ∈ (marks : Set Space) ↔ ∃ i, (x : Fin 3 → ℝ) i = 1 := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_map.1 (Finset.mem_coe.1 h)
    exact ⟨i, by simp [← toDisc_injective hi]⟩
  · rintro ⟨i, hi⟩
    have hx : x = ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩ := Subtype.ext (funext fun j => by
      rcases eq_or_ne j i with rfl | hj
      · exact hi.trans (Pi.single_eq_same (M := fun _ => ℝ) j 1).symm
      · refine (le_antisymm ?_ (x.2.1 j)).trans (Pi.single_eq_of_ne (M := fun _ => ℝ) hj 1).symm
        have hs := Finset.add_sum_erase Finset.univ x.1 (Finset.mem_univ i)
        rw [x.2.2, show x.1 i = 1 from hi] at hs
        have : x.1 j ≤ ∑ k ∈ Finset.univ.erase i, x.1 k :=
          Finset.single_le_sum (fun k _ => x.2.1 k)
            (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
        linarith)
    rw [hx]
    exact Finset.mem_coe.2 (mark_mem i)

theorem marks_subset_boundary (p : marks) : (p : Space) ∈ TopManifold.boundary 2 Space := by
  obtain ⟨i, -, hi⟩ := Finset.mem_map.1 p.2
  rw [← hi, TopManifold.boundary_closedBall]
  show ‖(mark i : EuclideanSpace ℝ (Fin 2))‖ = 1
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one]
  have h0 : (Pi.single i 1 : Fin 3 → ℝ) 0 * (Pi.single i 1 : Fin 3 → ℝ) 1 *
      (Pi.single i 1 : Fin 3 → ℝ) 2 = 0 := by
    fin_cases i <;> simp
  simpa [mark, toDisc] using (sq_add_sq_eq_one_iff (single_mem_stdSimplex ℝ i)).2 h0

/-- The side `k` of the triangle is the edge `k`. -/
def side : Unit → Fin 3 → Fin 3 := fun _ k => k

/-- The disc less the three points, triangulated by one triangle. -/
def triangulation : IdealTriangulation ↥((marks : Set Space)ᶜ) Unit (Fin 3) :=
  IdealTriangulation.ofClosed (marks : Set Space) side (fun e => ⟨(), e, rfl⟩)
    (fun _ _ _ h _ => Or.inl (Prod.ext rfl h))
    (fun _ => toDisc) (fun _ => continuous_toDisc)
    (fun y _ => ⟨(), toDisc_surjective y⟩)
    (fun _ => toDisc_mem_marks_iff)
    (fun p q => by
      constructor
      · intro h
        refine Or.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))
        simpa [toSimplex] using congrArg Subtype.val (toDisc_injective h)
      · rintro (rfl | ⟨k, l, hne, hs, -⟩)
        · rfl
        · exact absurd (Prod.ext rfl hs : (p.1, k) = (q.1, l)) hne)

/-- The corner `i` of the triangle goes to the marked point `i`. -/
theorem tendsto_corner (i : Fin 3) :
    Tendsto (fun z => (triangulation.faceMap () z : Space))
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ))) (𝓝 (mark i)) := by
  have ht : Tendsto (fun z : idealTriangle => toSimplex z)
      (comap Subtype.val (𝓝 (Pi.single i 1 : Fin 3 → ℝ)))
      (𝓝 ⟨Pi.single i 1, single_mem_stdSimplex ℝ i⟩) := by
    rw [IsInducing.subtypeVal.nhds_eq_comap, tendsto_comap_iff]
    exact tendsto_comap
  exact (continuous_toDisc.tendsto _).comp ht

end FockGoncharov.TriangleDisc
