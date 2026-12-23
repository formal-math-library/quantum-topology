/-
An admissible and an inadmissible diagram on the torus that are isotopic off two basepoints.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOne
import Canon.Lemmas.Links2.LinkFloer.Beside
import Canon.Published2.LinkFloer.Moves

/-!
# Isotopic diagrams of a knot, one of them admissible

Two parallel longitudes of the torus are not admissible.  Before one of them is straightened it
meets the other one in two points, and the diagram is admissible.

## Main definitions and results

* `Published2.LinkFloer.Moves.bigon`, `parallel`: the two diagrams with two basepoints.
* `Published2.LinkFloer.Moves.isIsotopic_bigon`: the isotopy.
-/

open Set FloerAnalysis HeegaardFloer GenusOneDiagrams TorusCircles TorusCross
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.LinkFloer.Moves

/-- The segment from `(π / 2, 0)` to `(2, 0)` on the torus. -/
def segment : Set AngleTorus := (fun x : ℝ => AngleTorus.mk (Circle.exp x) 1) '' Icc (π / 2) 2

/-- The basepoint `(2, 0)`. -/
def nextPoint : AngleTorus := AngleTorus.mk (Circle.exp 2) 1

/-- The segment is connected. -/
theorem isPreconnected_segment : IsPreconnected segment :=
  isPreconnected_Icc.image _ (AngleTorus.continuous_mk Circle.exp.continuous
    continuous_const).continuousOn

/-- The segment contains both basepoints. -/
theorem mem_segment : secondPoint ∈ segment ∧ nextPoint ∈ segment :=
  have h : π / 2 ≤ 2 := by linarith [Real.pi_le_four]
  ⟨mem_image_of_mem _ (left_mem_Icc.2 h), mem_image_of_mem _ (right_mem_Icc.2 h)⟩

/-- The two basepoints are different. -/
theorem secondPoint_ne_nextPoint : secondPoint ≠ nextPoint := fun h =>
  secondPoint_ne (x := 2) (by linarith [Real.pi_lt_four])
    (abs_lt.2 ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
    (congrArg Prod.fst h)

/-- A point whose first angle is between `-π` and `1` is not on the segment. -/
theorem notMem_segment {s : ℝ} (h : -π ≤ s) (h' : s ≤ 1) (u : Circle) :
    AngleTorus.mk (Circle.exp s) u ∉ segment := by
  have h3 := Real.pi_gt_three
  rintro ⟨x, hx, he⟩
  exact exp_ne_exp (x := x) (y := s) (by linarith [hx.1])
    (abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩) (congrArg Prod.fst he)

/-- The imaginary part of a point of the circle is between `-1` and `1`. -/
theorem abs_im_circle_le (u : Circle) : -1 ≤ (u : ℂ).im ∧ (u : ℂ).im ≤ 1 :=
  abs_le.1 ((Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe u))

/-- The segment misses the circle `x = 0`. -/
theorem segment_subset_lower : segment ⊆ (⋃ i, range (longitudeCurve 1 i))ᶜ := by
  rintro p hp h
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h
  refine notMem_segment (s := 0) (by linarith [Real.pi_pos]) zero_le_one u ?_
  rwa [Circle.exp_zero]

/-- The segment misses the circle `x = π`. -/
theorem segment_subset_parallel : segment ⊆ (⋃ i, range (longitudeCurve (Circle.exp π) i))ᶜ := by
  rintro p hp h
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h
  refine notMem_segment (s := -π) le_rfl (by linarith [Real.pi_pos]) u ?_
  rwa [Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩]

/-- The segment misses the circle `x = sin y`. -/
theorem segment_subset_bigon : segment ⊆ (⋃ i, range (TorusBigon.upperCurve i))ᶜ := by
  rintro p hp h
  obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h
  exact notMem_segment (by linarith [Real.pi_gt_three, (abs_im_circle_le u).1])
    (abs_im_circle_le u).2 u hp

/-- The circles `x = 0` and `x = sin y` on the torus with the basepoints `(π / 2, 0)` and
`(2, 0)`. -/
@[reducible] def bigon : LinkDiagram :=
  LinkDiagram.beside bigonDiagram (fun _ => nextPoint) (fun _ => segment)
    (fun _ => isPreconnected_segment) (fun _ => mem_segment.1) (fun _ => mem_segment.2)
    (fun _ => segment_subset_lower) (fun _ => segment_subset_bigon)
    fun _ => secondPoint_ne_nextPoint

/-- The circles `x = 0` and `x = π` with the same basepoints. -/
@[reducible] def parallel : LinkDiagram :=
  LinkDiagram.beside parallelDiagram (fun _ => nextPoint) (fun _ => segment)
    (fun _ => isPreconnected_segment) (fun _ => mem_segment.1) (fun _ => mem_segment.2)
    (fun _ => segment_subset_lower) (fun _ => segment_subset_parallel)
    fun _ => secondPoint_ne_nextPoint

/-- The circle `x = sin y` straightens and slides down to `x = -π`, away from both basepoints. -/
theorem isIsotopic_bigon : LinkDiagram.IsIsotopic bigon parallel := by
  have hπ := Real.pi_gt_three
  have hU : range parallel.w ∪ range parallel.z ⊆ segment := by
    rintro _ (⟨m, rfl⟩ | ⟨m, rfl⟩)
    exacts [mem_segment.1, mem_segment.2]
  refine ⟨Diffeomorph.refl 𝓘(ℂ) AngleTorus ∞, ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, ?_, ?_⟩
  · refine ⟨fun i p => longitudeCurve 1 i p.2,
      fun i => (isSmoothEmbedding_longitudeCurve _ i).contMDiff.comp contMDiff_snd, rfl, rfl,
      fun t _ => ⟨fun i => ⟨isSmoothEmbedding_longitudeCurve _ i, disjoint_left.2 ?_⟩,
        fun i j h => absurd (Subsingleton.elim i j) h⟩⟩
    exact fun p hp hp' => segment_subset_lower (hU hp') (mem_iUnion.2 ⟨i, hp⟩)
  · set g : ℝ × ℂ → ℝ := fun p => -π * p.1 + (1 - p.1) * p.2.im with hg
    have hgd : ContDiff ℝ ∞ g :=
      (contDiff_const.mul contDiff_fst).add
        ((contDiff_const.sub contDiff_fst).mul (Complex.imCLM.contDiff.comp contDiff_snd))
    refine ⟨fun i p => graph (fun q => g (p.1, q)) i p.2,
      fun i => contMDiff_graph_family hgd i, ?_, ?_,
      fun t ht => ⟨fun i => ⟨isSmoothEmbedding_graph (g := fun q => g (t, q))
        (hgd.comp (contDiff_const.prodMk contDiff_id)) i, disjoint_left.2 ?_⟩,
        fun i j h => absurd (Subsingleton.elim i j) h⟩⟩
    · simp only [hg, mul_zero, zero_add, sub_zero, one_mul]
      rfl
    · have he : Circle.exp (-π) = Circle.exp π := Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
      simp only [hg, mul_one, sub_self, zero_mul, add_zero, graph, he]
      rfl
    · rintro _ ⟨u, rfl⟩ hm
      obtain ⟨h1, h2⟩ := abs_im_circle_le u
      refine notMem_segment (s := g (t, (u : ℂ))) ?_ ?_ u (hU hm) <;> rw [hg] <;>
        nlinarith [ht.1, ht.2]

end Published2.LinkFloer.Moves
