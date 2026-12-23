import Canon.Lemmas.Khovanov.SpringerFibre.Lines
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The lines of `ℂ²` form the two-sphere

The Bloch vector `(2 Re v₀ v̄₁, 2 Im v₀ v̄₁, |v₀|² - |v₁|²)` of the projection on the line of a
unit vector `v` is a homeomorphism from the lines of `ℂ²` onto the unit sphere of `ℝ³`.
-/

noncomputable section

open Metric
open scoped InnerProductSpace

namespace Khovanov.SpringerFibre

/-- The matrix entry `(i, j)` of the projection on a line. -/
def Line.entry (l : Line) (i j : Fin 2) : ℂ := l.proj (EuclideanSpace.single j 1) i

/-- The entries of the projection on a line depend continuously on the line. -/
theorem Line.continuous_entry (i j : Fin 2) : Continuous fun l : Line => l.entry i j := by
  unfold Line.entry
  exact (PiLp.continuous_apply 2 _ i).comp (Line.continuous_proj.clm_apply continuous_const)

/-- The projection on the line of a unit vector `v` has the entries `v i * conj (v j)`. -/
theorem Line.entry_ofUnit (v : sphere (0 : Plane) 1) (i j : Fin 2) :
    (Line.ofUnit v).entry i j = (v : Plane) i * (starRingEnd ℂ) ((v : Plane) j) := by
  show ((Submodule.span ℂ {(v : Plane)}).starProjection (EuclideanSpace.single j 1)) i = _
  rw [Submodule.starProjection_unit_singleton ℂ (mem_sphere_zero_iff_norm.1 v.2)]
  simp [EuclideanSpace.inner_single_right, mul_comm]

/-- The squared absolute values of the coordinates of a unit vector add up to `1`. -/
theorem sq_add_sq_of_unit (v : sphere (0 : Plane) 1) :
    Complex.normSq ((v : Plane) 0) + Complex.normSq ((v : Plane) 1) = 1 := by
  have h := EuclideanSpace.norm_sq_eq (v : Plane)
  rw [mem_sphere_zero_iff_norm.1 v.2, Fin.sum_univ_two, one_pow] at h
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, ← h]

/-- The projection on a line is determined by its entries. -/
theorem Line.ext_entry {l l' : Line} (h : ∀ i j, l.entry i j = l'.entry i j) : l = l' := by
  refine Line.proj_injective (ContinuousLinearMap.coe_injective ?_)
  refine (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis.ext fun j => ?_
  ext i
  simpa [Line.entry] using h i j

/-- The Bloch vector of a line. -/
def bloch (l : Line) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![2 * (l.entry 0 1).re, 2 * (l.entry 0 1).im, (l.entry 0 0).re - (l.entry 1 1).re]

/-- The Bloch vector of the line of a unit vector in coordinates. -/
theorem bloch_ofUnit (v : sphere (0 : Plane) 1) :
    bloch (Line.ofUnit v) = WithLp.toLp 2
      ![2 * (((v : Plane) 0).re * ((v : Plane) 1).re + ((v : Plane) 0).im * ((v : Plane) 1).im),
        2 * (((v : Plane) 0).im * ((v : Plane) 1).re - ((v : Plane) 0).re * ((v : Plane) 1).im),
        Complex.normSq ((v : Plane) 0) - Complex.normSq ((v : Plane) 1)] := by
  simp only [bloch, Line.entry_ofUnit, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  congr 1
  ext i
  fin_cases i <;> simp; ring

/-- The Bloch vector is a unit vector. -/
theorem norm_bloch (l : Line) : ‖bloch l‖ = 1 := by
  obtain ⟨v, rfl⟩ := Line.surjective_ofUnit l
  have h := sq_add_sq_of_unit v
  rw [bloch_ofUnit, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  simp only [Complex.normSq_apply] at h ⊢
  nlinarith [h]

/-- A line is determined by its Bloch vector. -/
theorem bloch_injective : Function.Injective bloch := by
  intro l l' e
  obtain ⟨v, rfl⟩ := Line.surjective_ofUnit l
  obtain ⟨w, rfl⟩ := Line.surjective_ofUnit l'
  have hv := sq_add_sq_of_unit v
  have hw := sq_add_sq_of_unit w
  rw [bloch_ofUnit, bloch_ofUnit] at e
  have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
  have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
  have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Complex.normSq_apply] at e0 e1 e2 hv hw
  refine Line.ext_entry fun i j => ?_
  rw [Line.entry_ofUnit, Line.entry_ofUnit]
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Fin.zero_eta,
      Fin.mk_one, Fin.isValue] <;>
    linarith

/-- Every point of the two-sphere is the Bloch vector of a line. -/
theorem bloch_surjective (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ l, bloch l = p := by
  obtain ⟨p, hp⟩ := p
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hp
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hp
  -- the unit vector above `p`: normalise `(1 + z, x - iy)`, or the second basis vector at the pole
  suffices h : ∃ a b : ℂ, Complex.normSq a + Complex.normSq b = 1 ∧
      2 * (a.re * b.re + a.im * b.im) = p 0 ∧ 2 * (a.im * b.re - a.re * b.im) = p 1 ∧
      Complex.normSq a - Complex.normSq b = p 2 by
    obtain ⟨a, b, hab, h0, h1, h2⟩ := h
    let v : sphere (0 : Plane) 1 := ⟨WithLp.toLp 2 ![a, b], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
      simp [← Complex.normSq_eq_norm_sq, hab]⟩
    refine ⟨Line.ofUnit v, ?_⟩
    rw [bloch_ofUnit]
    ext i
    fin_cases i <;> simp [v, h0, h1, h2]
  by_cases hz : p 2 = -1
  · refine ⟨0, 1, by simp, ?_, ?_, by simp [hz]⟩ <;> simp <;> nlinarith
  · have hz' : 0 < 2 * (1 + p 2) := by
      rcases lt_trichotomy (p 2) (-1) with h | h | h
      · nlinarith
      · exact absurd h hz
      · linarith
    obtain ⟨s, hs, hs2⟩ : ∃ s : ℝ, s ≠ 0 ∧ s * s = 2 * (1 + p 2) :=
      ⟨Real.sqrt (2 * (1 + p 2)), (Real.sqrt_pos.2 hz').ne', Real.mul_self_sqrt hz'.le⟩
    refine ⟨⟨(1 + p 2) / s, 0⟩, ⟨p 0 / s, -(p 1) / s⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Complex.normSq_apply] <;> field_simp <;> first
        | linear_combination (-p 0) * hs2 | linear_combination (-p 1) * hs2 | nlinarith

/-- The sphere of lines is the two-sphere. -/
def lineHomeomorphSphere : Line ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun l => ⟨bloch l, mem_sphere_zero_iff_norm.2 (norm_bloch l)⟩)
      ⟨fun _ _ e => bloch_injective (congrArg Subtype.val e),
        fun p => (bloch_surjective p).imp fun _ h => Subtype.ext h⟩)
    (by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      have h00 := Complex.continuous_re.comp (Line.continuous_entry 0 0)
      have h11 := Complex.continuous_re.comp (Line.continuous_entry 1 1)
      have hre := Complex.continuous_re.comp (Line.continuous_entry 0 1)
      have him := Complex.continuous_im.comp (Line.continuous_entry 0 1)
      fin_cases i
      · simpa [Function.comp_def] using continuous_const.fun_mul hre
      · simpa [Function.comp_def] using continuous_const.fun_mul him
      · simpa [Function.comp_def] using h00.fun_sub h11)

end Khovanov.SpringerFibre
