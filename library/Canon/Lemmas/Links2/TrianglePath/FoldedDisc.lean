/-
A triangle in the plane for each of a path of complex structures.
-/
import Canon.FloerAnalysis.Triangle

/-!
# Triangles for the stretched complex structures of the plane

For a real number `c ≠ 0` the plane has the complex structure `J` with `J 1 = c i`.  The map
`z ↦ (z² + 1) / 2` of the disc, with its imaginary part multiplied by `c`, is holomorphic for this
structure and for no other one of them, and it has the same three vertices for every `c`.

## Main statements

* `Published2.TrianglePath.foldedDisc_mem_triangleModuli_iff`
* `Published2.TrianglePath.subsingleton_triangleClass`
-/

noncomputable section

open scoped Manifold ContDiff Topology

open Complex Metric Set FloerAnalysis HeegaardFloer

namespace Published2.TrianglePath

/-- The complex structure of the plane that carries `1` to `c i`. -/
def stretched (c : ℝ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (c * I) - imCLM.smulRight (c : ℂ)⁻¹

/-- Its value. -/
theorem stretched_apply (c : ℝ) (v : ℂ) : stretched c v = v.re * (c * I) - v.im * (c : ℂ)⁻¹ := by
  simp [stretched]

/-- For `c ≠ 0` it is a complex structure. -/
theorem stretched_stretched {c : ℝ} (hc : c ≠ 0) (v : ℂ) : stretched c (stretched c v) = -v := by
  rw [stretched_apply, stretched_apply, ← ofReal_inv]
  apply Complex.ext <;> simp <;> field_simp

/-- For `c = 1` it is multiplication by `i`. -/
theorem stretched_one (v : ℂ) : stretched 1 v = I * v := by
  rw [stretched_apply]
  apply Complex.ext <;> simp

/-- The map of the plane that multiplies the imaginary part by `c`. -/
def stretchMap (c : ℝ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight 1 + imCLM.smulRight (c * I)

/-- Its value. -/
theorem stretchMap_apply (c : ℝ) (v : ℂ) : stretchMap c v = v.re + v.im * (c * I) := by
  simp [stretchMap]

/-- The map `z ↦ (z² + 1) / 2` of the disc, with its imaginary part multiplied by `c`. -/
def foldedDisc (c : ℝ) : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => stretchMap c (((z : ℂ) ^ 2 + 1) / 2), by fun_prop⟩

/-- The map `foldedDisc c` is a triangle in the plane with the vertices `0`, `1`, `0`. -/
theorem isWhitneyTriangle_foldedDisc (c : ℝ) :
    IsWhitneyTriangle (univ : Set ℂ) univ univ 0 1 0 (foldedDisc c) := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun _ _ _ => mem_univ _,
    fun _ _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩ <;>
  · show stretchMap c (((z : ℂ) ^ 2 + 1) / 2) = _
    rw [hz, stretchMap_apply]
    simp

/-- In the whole plane all triangles with the same vertices are in one class. -/
theorem subsingleton_triangleClass (x y v : ℂ) :
    Subsingleton (TriangleClass (univ : Set ℂ) univ univ x y v) := by
  refine ⟨fun φ ψ => ?_⟩
  induction φ using Quot.ind with | mk f => ?_
  induction ψ using Quot.ind with | mk g => ?_
  refine Quot.sound ⟨⟨⟨⟨fun p => (1 - (p.1 : ℝ)) • f.1 p.2 + (p.1 : ℝ) • g.1 p.2, by fun_prop⟩,
    fun z => by simp, fun z => by simp⟩, fun t => ?_⟩⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun _ _ _ => mem_univ _,
    fun _ _ _ _ => mem_univ _, fun _ _ _ _ => mem_univ _⟩
  · show (1 - (t : ℝ)) • f.1 z + (t : ℝ) • g.1 z = x
    rw [f.2.1 z hz, g.2.1 z hz, ← add_smul, sub_add_cancel, one_smul]
  · show (1 - (t : ℝ)) • f.1 z + (t : ℝ) • g.1 z = y
    rw [f.2.2.1 z hz, g.2.2.1 z hz, ← add_smul, sub_add_cancel, one_smul]
  · show (1 - (t : ℝ)) • f.1 z + (t : ℝ) • g.1 z = v
    rw [f.2.2.2.1 z hz, g.2.2.2.1 z hz, ← add_smul, sub_add_cancel, one_smul]

/-- The extension of `foldedDisc c` inside the disc. -/
theorem diskExtension_foldedDisc (c : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskExtension (foldedDisc c) z = stretchMap c ((z ^ 2 + 1) / 2) :=
  dif_pos (ball_subset_closedBall hz)

/-- The derivative of `foldedDisc c` inside the disc. -/
theorem mfderiv_foldedDisc (c : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension (foldedDisc c)) z v = stretchMap c (z * v) := by
  have hev : diskExtension (foldedDisc c) =ᶠ[𝓝 z] fun w => stretchMap c ((w ^ 2 + 1) / 2) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) fun w hw => diskExtension_foldedDisc c hw
  have h0 : HasDerivAt (fun w : ℂ => (w ^ 2 + 1) / 2) z z := by
    have := (((hasDerivAt_id z).pow 2).add_const 1).div_const 2
    refine this.congr_deriv ?_
    simp
  have h1 : HasFDerivAt (fun w : ℂ => stretchMap c ((w ^ 2 + 1) / 2)) _ z :=
    (stretchMap c).hasFDerivAt.comp z (h0.hasFDerivAt.restrictScalars ℝ)
  rw [mfderiv_eq_fderiv, hev.fderiv_eq, h1.fderiv]
  show stretchMap c (v • z) = _
  rw [smul_eq_mul, mul_comm]

/-- The triangle `foldedDisc c` is holomorphic for the complex structure of `c` alone. -/
theorem foldedDisc_mem_triangleModuli_iff {c c' : ℝ} (hc' : c' ≠ 0)
    (ψ : TriangleClass (univ : Set ℂ) univ univ 0 1 0) :
    foldedDisc c ∈ triangleModuli 𝓘(ℝ, ℂ) (fun _ _ => stretched c') ψ ↔ c = c' := by
  have hJ : ∀ z ∈ ball (0 : ℂ) 1,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension (foldedDisc c)) z I =
        stretched c' (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (diskExtension (foldedDisc c)) z (1 : ℂ)) ↔
      stretchMap c (z * I) = stretched c' (stretchMap c z)) := fun z hz => by
    rw [mfderiv_foldedDisc c hz, mfderiv_foldedDisc c hz, mul_one]
    exact Iff.rfl
  constructor
  · rintro ⟨-, -, -, h⟩
    have hz : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      norm_num
    have h0 := (hJ _ hz).1 (h _ hz)
    rw [stretched_apply, stretchMap_apply, stretchMap_apply] at h0
    have := congrArg Complex.im h0
    simpa using this
  · rintro rfl
    refine ⟨isWhitneyTriangle_foldedDisc c,
      @Subsingleton.elim _ (subsingleton_triangleClass 0 1 0) _ _, ?_, fun z hz => (hJ z hz).2 ?_⟩
    · refine contMDiffOn_iff_contDiffOn.2 (ContDiffOn.congr ?_ fun z hz =>
        diskExtension_foldedDisc c hz)
      exact ((stretchMap c).contDiff.comp (by fun_prop)).contDiffOn
    · rw [stretched_apply, stretchMap_apply, stretchMap_apply, ← ofReal_inv]
      apply Complex.ext <;> simp
      field_simp

end Published2.TrianglePath
