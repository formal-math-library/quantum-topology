/-
The tensor of a variation of the complex structure as an integral over the surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.VariationPairing
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.FormInner

/-!
# The tensor of a variation as an integral

The covectors of the moduli space are given by twisted holomorphic forms.  The tensor of the
variation of the complex structure in a direction of Teichmüller space is the integral of the
product of two such forms with a function on the half-plane that depends on the direction alone.

## Main definition

* `FurtherTheory.Faithful.coordVelocity`: the function.

## Main result

* `FurtherTheory.Faithful.variationPairing_eq`: the tensor.
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge MeasureTheory Set Filter
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {ρ : IrreducibleRep g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {v v' : EuclideanSpace ℝ (Fin (moduliDim g n))} {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ}

variable (C) in
/-- The velocity of the Beltrami coefficients in a direction of the coordinate space of Teichmüller
space. -/
def coordVelocity (y : EuclideanSpace ℝ (Fin N)) (i : Fin N) (χ : ℂ → ℝ) : ℂ → ℂ :=
  beltramiVelocity (fun t => C.lift (y + t • EuclideanSpace.single i 1)) χ

variable {y : EuclideanSpace ℝ (Fin N)} {i : Fin N}

/-- The velocity is smooth. -/
theorem contDiffOn_coordVelocity (hg : 2 ≤ g) (hχ : IsCutoff (markingHom (C.lift y)) χ) :
    ContDiffOn ℝ ∞ (coordVelocity C y i χ) upperHalfPlaneSet :=
  contDiffOn_beltramiVelocity hg (C.isSmoothMarkingCurve_line y _) (by simpa using hχ)

/-- **The tensor of the variation of the complex structure** at the covectors of two twisted
holomorphic forms. -/
theorem variationPairing_eq (hχ : IsCutoff (markingHom (C.lift y)) χ)
    (hf : IsAdjointDifferential (C.lift y) ρ f) (hf' : IsAdjointDifferential (C.lift y) ρ f')
    {lam mu : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    (hlam : letI := Q.charted; ∀ v e, IsTangentForm (C.lift y) ρ v e → lam v = formInner χ f e)
    (hmu : letI := Q.charted; ∀ v e, IsTangentForm (C.lift y) ρ v e → mu v = formInner χ f' e) :
    variationPairing Q C y i ρ.toModuli lam mu = π / ampleMultiple n d *
      ∫ z, χ z • (coordVelocity C y i χ z * conj (f' z * f z).trace) := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hh := C.isTeichmullerPoint_lift y
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) ρ
  have hA : (ampleMultiple n d : ℝ) ≠ 0 :=
    (pos_of_mul_pos_right (ampleMultiple_pos Q) zero_le_two).ne'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = π / (2 * ampleMultiple n d) := ⟨_, rfl⟩
  set a : ℂ := -r * I
  set X := formVector Q ρ.toModuli (reCLM.comp mu)
  have hX : IsTangentForm (C.lift y) ρ X fun z => a • f' z := by
    obtain ⟨F, hF, hFv, -, -⟩ := IsTangentForm.exists_holomorphic hL hg hh
      (Q.complexStructureData _ hh _).2
    have ha := IsAdjointDifferential.const_smul hf' a
    obtain ⟨X', hX'⟩ := IsTangentForm.exists_of_isAdjointDifferential hg hh hL ha
    have h1 : ∀ w, curvatureMap Q ρ.toModuli X' w = (mu w).re := fun w => by
      have h2 : curvatureMap Q ρ.toModuli X' w = 2 * π * Q.form ρ.toModuli X' w := rfl
      rw [h2, form_eq_formInner hh hχ ha (hF w) hX' (hFv w), ← conj_formInner, formInner_smul,
        map_mul, conj_formInner, ← hmu w _ (hFv w)]
      have h3 : (conj a * mu w).im = r * (mu w).re := by simp [a]
      rw [h3, hr]
      field_simp
    rwa [show X = X' from sub_eq_zero.1 (eq_zero_of_curvatureMap Q ρ.toModuli _ fun w => by
      rw [map_sub, _root_.sub_apply, curvatureMap_formVector, h1]
      exact sub_self _)]
  have h1 := lam.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hasDerivAt_coordVariation (differentiable_complexStructure_lift Q C) y i ρ.toModuli X)
  set γ : ℝ → SurfaceGroupExtension g →* SL(2, ℝ) := fun t =>
    C.lift (y + t • EuclideanSpace.single i 1)
  have hγ : IsSmoothMarkingCurve γ := C.isSmoothMarkingCurve_line y _
  have hγ0 : C.lift y = γ 0 := by simp [γ]
  rw [hγ0] at hf hf' hX hlam hχ
  have h2 := IsTangentForm.hasDerivAt_rotation hg hγ hχ
    (fun t => (Q.complexStructureData (γ t) (hγ.1 t) _).2) hf hlam
    (IsAdjointDifferential.const_smul hf' a) hX
  have h3 : formInner χ f (fun z => beltramiVelocity γ χ z • star (a • f' z)) =
      conj a * ∫ z, χ z • (coordVelocity C y i χ z * conj (f' z * f z).trace) := by
    rw [formInner_eq_integral, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h4 : conj (f' z * f z).trace = (star (f z) * star (f' z)).trace := by
      rw [← star_mul]
      exact (Matrix.trace_conjTranspose _).symm
    simp only [map_smul, inner_smul_right, star_smul, inner_toVec, h4, Complex.real_smul]
    change _ * (beltramiVelocity γ χ z * (conj a * _)) =
      conj a * (_ * (beltramiVelocity γ χ z * _))
    ring
  have h5 : ∀ T : ℂ, -(2 * I * (conj a * T)) = π / ampleMultiple n d * T := fun T => by
    rw [show conj a = r * I by simp [a], hr]
    push_cast
    linear_combination (-(π / ampleMultiple n d) * T : ℂ) * I_mul_I
  exact (congrArg Neg.neg ((h1.unique h2).trans (congrArg (2 * I * ·) h3))).trans (h5 _)

end FurtherTheory.Faithful

end
