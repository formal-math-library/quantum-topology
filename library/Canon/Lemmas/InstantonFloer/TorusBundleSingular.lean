/-
The flat `SO(3)`-bundle over the flat three-torus as singular bundle data for the empty link:
one coordinate two-torus is a non-integral surface for it, another is not.
-/
import Canon.Lemmas.InstantonFloer.EmptyLinkData
import Canon.Lemmas.InstantonFloer.TorusBundleObject
import Mathlib.Analysis.Fourier.AddCircle

/-!
# The flat bundle over the three-torus as singular bundle data

For the empty link, singular bundle data on a space `Y` is an `SO(3)`-bundle over `Y`.  The flat
bundle over the flat three-torus with holonomy the Klein four-group gives such data, and the two
coordinate two-tori `{q | q 2 = 0}` and `{q | q 0 = 0}`, which both miss the empty link, are told
apart by the first clause of the non-integral condition: the bundle has no section over the
first and has a section over the second.

* `InstantonFloer.TorusBundle.sliceSection`: a section of the bundle over the two-torus
  `{q | q 0 = 0}`, `(0, y, z) ↦ Θ(0, y) R(πy)` with `R(θ)` the rotation by `θ` about the second
  axis.
* `InstantonFloer.TorusBundle.singularData`: the bundle as singular bundle data on the flat
  three-torus with the empty link.
* `InstantonFloer.TorusBundle.isNonIntegralSurface_singularData`,
  `InstantonFloer.TorusBundle.not_isNonIntegralSurface_singularData`,
  `InstantonFloer.TorusBundle.nonIntegralCondition_singularData`.
-/

open Set MulOpposite
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer.TorusBundle

/-- The rotation of three-space by the angle `θ` about the second coordinate axis. -/
def tilt (θ : ℝ) : SO3 :=
  ⟨!![Real.cos θ, 0, Real.sin θ; 0, 1, 0; -Real.sin θ, 0, Real.cos θ],
    Matrix.mem_specialUnitaryGroup_iff.2
    ⟨Matrix.mem_unitaryGroup_iff.2 (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
        nlinarith [Real.cos_sq_add_sin_sq θ]),
      by
        simp [Matrix.det_fin_three]
        nlinarith [Real.cos_sq_add_sin_sq θ]⟩⟩

/-- The matrix of the rotation by the angle `θ` about the second coordinate axis. -/
theorem coe_tilt (θ : ℝ) : (tilt θ : Matrix (Fin 3) (Fin 3) ℝ) =
    !![Real.cos θ, 0, Real.sin θ; 0, 1, 0; -Real.sin θ, 0, Real.cos θ] :=
  rfl

/-- `e^{iπy} cos(πy) = (1 + e^{2πiy}) / 2`. -/
theorem exp_mul_cos (y : ℝ) :
    Complex.exp (Real.pi * y * Complex.I) * (Real.cos (Real.pi * y) : ℂ) =
      (1 + Complex.exp (2 * Real.pi * Complex.I * y)) / 2 := by
  have h0 := Complex.exp_ne_zero (Real.pi * y * Complex.I)
  have h2 : Complex.exp (2 * Real.pi * Complex.I * y) =
      Complex.exp (Real.pi * y * Complex.I) * Complex.exp (Real.pi * y * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Complex.ofReal_cos, Complex.cos, h2]
  push_cast
  rw [show -(Real.pi * y : ℂ) * Complex.I = -(Real.pi * y * Complex.I) by ring, Complex.exp_neg]
  field_simp
  ring

/-- `e^{iπy} sin(πy) = (e^{2πiy} - 1) / (2i)`. -/
theorem exp_mul_sin (y : ℝ) :
    Complex.exp (Real.pi * y * Complex.I) * (Real.sin (Real.pi * y) : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I * y) - 1) / (2 * Complex.I) := by
  have h0 := Complex.exp_ne_zero (Real.pi * y * Complex.I)
  have h2 : Complex.exp (2 * Real.pi * Complex.I * y) =
      Complex.exp (Real.pi * y * Complex.I) * Complex.exp (Real.pi * y * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [Complex.ofReal_sin, Complex.sin, h2]
  push_cast
  rw [show -(Real.pi * y : ℂ) * Complex.I = -(Real.pi * y * Complex.I) by ring, Complex.exp_neg]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The matrix `Θ(0, y) R(πy)` as a function of the class `t` of `y` in the circle, where
`R(θ)` is the rotation by `θ` about the second axis: with `e = e^{2πiy}` its entries are
`(1 + e) / 2`, `± (e - 1) / (2i)`, `1` and `0`. -/
def sliceMatrix (t : AddCircle (1 : ℝ)) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 + fourier 1 t) / 2, 0, (fourier 1 t - 1) / (2 * Complex.I);
    0, 1, 0;
    -((fourier 1 t - 1) / (2 * Complex.I)), 0, (1 + fourier 1 t) / 2]

/-- The matrix `Θ(0, y) R(πy)` depends continuously on the class of `y` in the circle. -/
theorem continuous_sliceMatrix : Continuous sliceMatrix := by
  have hf : Continuous fun t : AddCircle (1 : ℝ) => fourier 1 t := (fourier 1).continuous
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp only [sliceMatrix] <;> simp <;> fun_prop

/-- At the class of the real number `y` the matrix is `Θ(0, y) R(πy)`. -/
theorem sliceMatrix_coe (y : ℝ) :
    sliceMatrix (y : AddCircle (1 : ℝ)) = phase 0 y * complexify (tilt (Real.pi * y)) := by
  have hf : fourier 1 (y : AddCircle (1 : ℝ)) = Complex.exp (2 * Real.pi * Complex.I * y) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  have hc : (1 + Complex.exp (2 * Real.pi * Complex.I * y)) / 2 =
      Complex.exp (Real.pi * y * Complex.I) * Complex.cos (Real.pi * y) := by
    rw [← exp_mul_cos y, Complex.ofReal_cos]
    push_cast
    rfl
  have hs : (Complex.exp (2 * Real.pi * Complex.I * y) - 1) / (2 * Complex.I) =
      Complex.exp (Real.pi * y * Complex.I) * Complex.sin (Real.pi * y) := by
    rw [← exp_mul_sin y, Complex.ofReal_sin]
    push_cast
    rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sliceMatrix, phase, complexify, coe_tilt, Matrix.mul_apply, hf,
      Matrix.diagonal_apply] <;>
    first | exact hc | exact hs

/-- A section of the flat bundle over the coordinate two-torus `{q | q 0 = 0}`: over the point
`(0, y, z)` the matrix `Θ(0, y) R(πy)`, where `R(θ)` is the rotation by `θ` about the second
axis.  The holonomy `diag(-1, 1, -1) = R(π)` along the second circle is undone by the
rotation. -/
def sliceSection (q : {q : FlatTorus 3 | q 0 = 0}) : Total :=
  ⟨((q : FlatTorus 3), sliceMatrix ((q : FlatTorus 3) 1)), by
    obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective ((q : FlatTorus 3) 1)
    exact ⟨0, y, tilt (Real.pi * y), q.2.symm, hy, by
      change sliceMatrix ((q : FlatTorus 3) 1) = _
      rw [← hy]
      exact sliceMatrix_coe y⟩⟩

/-- The section over the two-torus `{q | q 0 = 0}` is continuous. -/
theorem continuous_sliceSection : Continuous sliceSection :=
  (continuous_subtype_val.prodMk (continuous_sliceMatrix.comp
    ((continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 1).comp
      continuous_subtype_val))).subtype_mk _

/-- The section over the two-torus `{q | q 0 = 0}` sends each point to a point over it. -/
theorem proj_sliceSection (q : {q : FlatTorus 3 | q 0 = 0}) :
    proj (sliceSection q) = (q : FlatTorus 3) :=
  rfl

/-- The flat `SO(3)`-bundle over the flat three-torus as singular bundle data for the empty
link: the empty double cover, the bundle over the torus, and the empty reduction. -/
def singularData : SingularBundleData (FlatTorus 3) ∅ :=
  SingularBundleData.ofBundle bundle

/-- The point of the torus under a point `(u, p)` of the bundle of the singular bundle data is
the point under `p`. -/
theorem proj_proj_singularData (p : Unit × Total) :
    (singularData.bundle.proj p).proj = proj p.2 :=
  SingularBundleData.proj_proj_ofBundle bundle p

/-- **A non-integral surface.**  The coordinate two-torus `{q | q 2 = 0}` misses the empty link
and the bundle has no section over it: it is a non-integral surface for the singular bundle
data, by the first clause of the definition. -/
theorem isNonIntegralSurface_singularData :
    IsNonIntegralSurface singularData {q : FlatTorus 3 | q 2 = 0} := by
  refine ⟨∅, TorusSlice.isTransverseSurface 2 0 (r := 1 / 2) (by norm_num) le_rfl ∅ ∅
    fun y s _ _ => by simp, Or.inl ⟨rfl, ?_⟩⟩
  have := connectedSpace_slice
  have hsub : ∀ c d : ConnectedComponents {q : FlatTorus 3 | q 2 = 0}, c = d := by
    intro c d
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    exact ConnectedComponents.coe_eq_coe'.2 (by
      rw [PreconnectedSpace.connectedComponent_eq_univ y]
      exact mem_univ x)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty {q : FlatTorus 3 | q 2 = 0})
  have hset : {c : ConnectedComponents {q : FlatTorus 3 | q 2 = 0} |
      ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → singularData.bundle.E,
        Continuous σ ∧ ∀ x, (singularData.bundle.proj (σ x)).proj = (x.1 : FlatTorus 3)} =
      {ConnectedComponents.mk x₀} := by
    refine eq_singleton_iff_unique_mem.2 ⟨?_, fun c _ => hsub _ _⟩
    rintro ⟨σ, hσ, hσp⟩
    refine not_exists_section_slice ⟨fun x => (show Unit × Total from σ ⟨x, hsub _ _⟩).2,
      continuous_snd.comp (hσ.comp (continuous_id.subtype_mk _)), fun x => ?_⟩
    exact (proj_proj_singularData _).symm.trans (hσp ⟨x, hsub _ _⟩)
  rw [hset, ncard_singleton]
  exact odd_one

/-- **A surface that is not non-integral.**  The coordinate two-torus `{q | q 0 = 0}` misses the
empty link as well, and the bundle has a section over it: it is not a non-integral surface for
the singular bundle data. -/
theorem not_isNonIntegralSurface_singularData :
    ¬ IsNonIntegralSurface singularData {q : FlatTorus 3 | q 0 = 0} := by
  rintro ⟨F, ⟨-, -, -, c, -, -, hcK⟩, h⟩
  have hF : F = ∅ := Finset.eq_empty_of_forall_notMem fun f hf => by
    have : (f, (0 : ℝ)) ∈ c ⁻¹' (∅ : Set (FlatTorus 3)) := hcK ▸ ⟨hf, trivial⟩
    exact this
  rcases h with ⟨-, hodd⟩ | hodd
  · have hS : {c : ConnectedComponents {q : FlatTorus 3 | q 0 = 0} |
        ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → singularData.bundle.E,
          Continuous σ ∧ ∀ x, (singularData.bundle.proj (σ x)).proj = (x.1 : FlatTorus 3)} = ∅ :=
      eq_empty_of_forall_notMem fun c hc => hc ⟨fun x => (((), sliceSection x.1) : Unit × Total),
        continuous_const.prodMk (continuous_sliceSection.comp continuous_subtype_val),
        fun x => proj_proj_singularData _⟩
    rw [hS, ncard_empty] at hodd
    exact Nat.not_odd_zero hodd
  · simp [hF] at hodd

/-- **The non-integral condition holds** for the flat bundle over the flat three-torus, as
singular bundle data for the empty link. -/
theorem nonIntegralCondition_singularData : NonIntegralCondition singularData :=
  ⟨_, isNonIntegralSurface_singularData⟩

end InstantonFloer.TorusBundle
