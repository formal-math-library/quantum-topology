/-
A triple-diagram of three round circles on the sphere.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerAnalysis.Diagram.SphereDiagrams
import Canon.Lemmas.Links2.AttachingCircles.Criteria
import Canon.Lemmas.Links2.Heegaard.Velocity

/-!
# A triple-diagram of three round circles

On the Riemann sphere the circles of radius `5`, `5` and `3` about `0`, `6` and `3`, with the
basepoints `3` inside and `100` outside of them, are a Heegaard triple-diagram of genus zero. The
first two cross at `3 + 4 i` and `3 - 4 i`.

* `Published2.MultiDiagram.RoundCircles.triple`: the diagram.
* `Published2.MultiDiagram.RoundCircles.isPointedSet`: one round circle between the basepoints.
* `Published2.MultiDiagram.RoundCircles.transverse`: two round circles that do not touch.
-/

open Canon.Models.RiemannSphereOnePoint
open Set FloerAnalysis FloerAnalysis.PlaneCircles FloerAnalysis.SphereDiagrams
open scoped Manifold ContDiff

noncomputable section

namespace Published2.MultiDiagram.RoundCircles

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The centres. -/
def centre : Fin 3 → ℝ := ![0, 6, 3]

/-- The radii. -/
def radius : Fin 3 → ℝ := ![5, 5, 3]

/-- The radii are positive. -/
theorem radius_pos (i : Fin 3) : 0 < radius i := by
  fin_cases i <;> norm_num [radius]

/-- The basepoints `3` and `100`. -/
def basepoint (m : Fin 2) : OnePoint ℂ := ((![3, 100] m : ℂ) : OnePoint ℂ)

/-- The distance of two points of the real line. -/
theorem norm_ofReal_sub (a b : ℝ) : ‖(a : ℂ) - b‖ = |a - b| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- The circle of radius `r` about the real point `c` has `3` on its inner and `100` on its outer
side. -/
def IsBetween (c r : ℝ) : Prop := |3 - c| < r ∧ r < |100 - c|

/-- The two sides of such a circle, by the basepoints. -/
theorem separates {c r : ℝ} (h : IsBetween c r) : Separates c r 3 100 := by
  refine Or.inl ⟨?_, ?_⟩
  · simpa using (norm_ofReal_sub 3 c).trans_lt h.1
  · simpa using h.2.trans_eq (norm_ofReal_sub 100 c).symm

/-- One round circle between the basepoints is a set of attaching circles. -/
theorem isPointedSet {c r : ℝ} (h : IsBetween c r) :
    AttachingCircles.IsPointedSet basepoint (fun _ : Fin 1 => planeCircle c r) := by
  have hr : 0 < r := (abs_nonneg _).trans_lt h.1
  refine AttachingCircles.isPointedSet_iff.2 ⟨⟨0, Surface.isOfType_onePoint_complex, rfl⟩,
    ⟨fun _ => isSmoothEmbedding_planeCircle c hr.ne',
      fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => disjoint_right.2 ?_⟩,
    existsUnique_component_one hr (separates h)⟩
  rintro _ ⟨m, rfl⟩ hm
  rw [basepoint, coe_mem_range_planeCircle hr] at hm
  rcases separates h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> fin_cases m <;> simp at hm <;> linarith

/-- Two round circles are transverse if they do not touch. -/
theorem transverse {c c' r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h1 : |c' - c| ≠ |r - r'|)
    (h2 : |c' - c| ≠ r + r') :
    Manifold.Transverse (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ) (planeCircle c r) (planeCircle c' r') :=
  (Heegaard.transverse_iff_velocity (contMDiff_planeCircle _ _) (contMDiff_planeCircle _ _)).2
    (velocity_independent hr hr' (by rwa [norm_ofReal_sub]) (by rwa [norm_ofReal_sub]))

/-- The circle of radius `2` about `3` touches the first circle. -/
theorem not_transverse : ¬ Manifold.Transverse (𝓡 1) (𝓡 1) 𝓘(ℝ, ℂ)
    (planeCircle (centre 0) (radius 0)) (planeCircle (3 : ℝ) 2) := fun h => by
  refine (Heegaard.transverse_iff_velocity (contMDiff_planeCircle _ _)
    (contMDiff_planeCircle _ _)).1 h 1 1 ?_ ?_
  · norm_num [planeCircle_apply, centre, radius]
  · norm_num [velocity_planeCircle, radius]

/-- The three circles lie between the basepoints. -/
theorem isBetween (i : Fin 3) : IsBetween (centre i) (radius i) := by
  fin_cases i <;> norm_num [IsBetween, centre, radius, abs_lt, lt_abs]

/-- The equation of a round circle about a real point. -/
theorem coe_mem_range {c r : ℝ} (hr : 0 < r) {z : ℂ} :
    (z : OnePoint ℂ) ∈ range (planeCircle c r) ↔ (z.re - c) ^ 2 + z.im ^ 2 = r ^ 2 := by
  rw [coe_mem_range_planeCircle hr, ← sq_eq_sq₀ (norm_nonneg _) hr.le, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp [sq]

/-- No point lies on all three circles. -/
theorem not_forall_mem (x : OnePoint ℂ) : ¬ ∀ i, x ∈ range (planeCircle (centre i) (radius i)) := by
  intro h
  induction x using OnePoint.rec with
  | infty => exact infty_notMem_range_planeCircle _ _ (h 0)
  | coe z =>
    have h0 := (coe_mem_range (radius_pos 0)).1 (h 0)
    have h1 := (coe_mem_range (radius_pos 1)).1 (h 1)
    have h2 := (coe_mem_range (radius_pos 2)).1 (h 2)
    simp [centre, radius] at h0 h1 h2
    nlinarith

/-- The triple-diagram of the three circles. -/
abbrev triple : FloerAnalysis.MultiDiagram 3 where
  two_le := Nat.le_succ 2
  genus := 0
  k := 2
  d := 1
  d_add_one := rfl
  d_pos := Nat.one_pos
  Surface := OnePoint ℂ
  isOfType := Surface.isOfType_onePoint_complex
  curve i _ := planeCircle (centre i) (radius i)
  w := basepoint
  curve_isSmoothEmbedding i _ := isSmoothEmbedding_planeCircle _ (radius_pos i).ne'
  curve_disjoint _ i j hij := absurd (Subsingleton.elim i j) hij
  transverse i j hij _ _ := by
    refine velocity_independent (radius_pos i) (radius_pos j) ?_ ?_ <;> rw [norm_ofReal_sub] <;>
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | norm_num [centre, radius]
  no_triple_point i j l hij hjl hil _ _ _ := by
    refine eq_empty_of_forall_notMem fun x hx => not_forall_mem x fun k => ?_
    rcases (by omega : k = i ∨ k = j ∨ k = l) with rfl | rfl | rfl
    exacts [hx.1.1, hx.1.2, hx.2]
  w_injective i j h := by
    have h' := OnePoint.coe_injective h
    fin_cases i <;> fin_cases j <;> simp_all
  w_notMem m i := by
    rw [iUnion_one]
    exact fun h => disjoint_left.1 ((isPointedSet (isBetween i)).isCircleSystem.2.2 0) h ⟨m, rfl⟩
  component i := (isPointedSet (isBetween i)).existsUnique_mem

end Published2.MultiDiagram.RoundCircles
