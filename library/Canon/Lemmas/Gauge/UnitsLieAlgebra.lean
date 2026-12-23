import Canon.Lemmas.Gauge.LieGaugeTransform
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Geometry.Manifold.VectorField.LieBracket

/-!
# The Lie algebra of the group of units of a normed algebra

The group of units `Rˣ` of a complete normed algebra `R` is a Lie group whose Lie algebra, the
tangent space at the identity, is `R` itself.

* `Units.extChartAt_symm_val`, `Units.mfderivWithin_extChartAt_symm`: the chart of `Rˣ` is the
  inclusion in `R`, and its inverse has the identity as derivative.
* `Units.lie_eq_mul_sub_mul`: the Lie bracket of the Lie algebra of `Rˣ` is the commutator
  `v * w - w * v`.
* `Units.lie_real_eq_zero`: the Lie algebra of `ℝˣ` is abelian.
* `Units.extDeriv_inverse_mul`: the exterior derivative of the one-form `y ↦ (u ↦ y⁻¹ * u)` on `R`
  at a unit `x` is `(v, w) ↦ -x⁻¹ v x⁻¹ w + x⁻¹ w x⁻¹ v`.
* `Units.maurerCartan`: the left-invariant Maurer–Cartan form `θ_a(v) = a⁻¹ v` of `Rˣ`.
* `Units.extDeriv_const_apply`: a constant one-form on a normed space is closed.
* `Units.extDeriv_fst_smul_snd`: on the plane, `d(x dy) = dx ∧ dy`.
* `LieGroup.planeForm`: the one-form `x dy` on the plane with values in the Lie algebra of `ℝˣ`;
  `LieGroup.quaternionConstForm`: the constant one-form `i dx + j dy` on the plane with values in
  the Lie algebra of the non-zero quaternions, with `⁅i, j⁆ = 2 k` there.
-/

open scoped Manifold ContDiff
open VectorField

namespace Units

section Bracket

variable {𝕜 : Type*} [RCLike 𝕜] {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R] [CompleteSpace R]

/-- The chart of `Rˣ` is the inclusion in `R`; its inverse takes a unit, seen in `R`, back to
itself. -/
theorem extChartAt_symm_val (x u : Rˣ) : (extChartAt 𝓘(𝕜, R) x).symm (u : R) = u := by
  rw [extChartAt_coe_symm, Function.comp_apply, modelWithCornersSelf_coe_symm, id]
  exact (chartAt R x).left_inv (by rw [Units.chartAt_source]; trivial)

/-- The inverse of the chart of `Rˣ` has the identity as derivative at every unit. -/
theorem mfderivWithin_extChartAt_symm (x u : Rˣ) :
    mfderivWithin 𝓘(𝕜, R) 𝓘(𝕜, R) (extChartAt 𝓘(𝕜, R) x).symm (Set.range 𝓘(𝕜, R)) (u : R) =
      ContinuousLinearMap.id 𝕜 R :=
  mfderivWithin_range_extChartAt_symm (I := 𝓘(𝕜, R)) (x := u)

/-- The Lie bracket of the Lie algebra of `Rˣ`, which is `R`, is the commutator:
`⁅v, w⁆ = v * w - w * v`. -/
theorem lie_eq_mul_sub_mul (v w : GroupLieAlgebra 𝓘(𝕜, R) Rˣ) :
    @id R (⁅v, w⁆ : GroupLieAlgebra 𝓘(𝕜, R) Rˣ) = @id R v * @id R w - @id R w * @id R v := by
  let V' : R → R := fun y ↦ @id R (mpullbackWithin 𝓘(𝕜, R) 𝓘(𝕜, R)
    (extChartAt 𝓘(𝕜, R) (1 : Rˣ)).symm (mulInvariantVectorField v) (Set.range 𝓘(𝕜, R)) y)
  let W' : R → R := fun y ↦ @id R (mpullbackWithin 𝓘(𝕜, R) 𝓘(𝕜, R)
    (extChartAt 𝓘(𝕜, R) (1 : Rˣ)).symm (mulInvariantVectorField w) (Set.range 𝓘(𝕜, R)) y)
  have key : ∀ z : GroupLieAlgebra 𝓘(𝕜, R) Rˣ,
      (fun y ↦ @id R (mpullbackWithin 𝓘(𝕜, R) 𝓘(𝕜, R)
        (extChartAt 𝓘(𝕜, R) (1 : Rˣ)).symm (mulInvariantVectorField z) (Set.range 𝓘(𝕜, R)) y))
        =ᶠ[nhds (1 : R)] ((ContinuousLinearMap.mul 𝕜 R).flip (@id R z) : R → R) := by
    intro z
    filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds ⟨1, Units.val_one⟩]
      with y hy
    obtain ⟨u, rfl⟩ := hy
    simp only [id, mpullbackWithin, mfderivWithin_extChartAt_symm]
    calc _ = @id R (mulInvariantVectorField z ((extChartAt 𝓘(𝕜, R) (1 : Rˣ)).symm (u : R))) := by
          erw [ContinuousLinearMap.inverse_id]; rfl
      _ = (((extChartAt 𝓘(𝕜, R) (1 : Rˣ)).symm (u : R) : Rˣ) : R) * @id R z :=
          mulInvariantVectorField_apply (𝕜 := 𝕜) (@id R z) _
      _ = _ := by rw [extChartAt_symm_val]; rfl
  have hV : V' =ᶠ[nhds (1 : R)] ((ContinuousLinearMap.mul 𝕜 R).flip (@id R v) : R → R) := key v
  have hW : W' =ᶠ[nhds (1 : R)] ((ContinuousLinearMap.mul 𝕜 R).flip (@id R w) : R → R) := key w
  rw [GroupLieAlgebra.bracket_def, ← mlieBracketWithin_univ, mlieBracketWithin_apply,
    mfderiv_extChartAt_self]
  erw [ContinuousLinearMap.inverse_id]
  change lieBracketWithin 𝕜 V' W'
      ((extChartAt 𝓘(𝕜, R) (1 : Rˣ)).symm ⁻¹' Set.univ ∩ Set.range 𝓘(𝕜, R))
      (extChartAt 𝓘(𝕜, R) (1 : Rˣ) 1) = _
  have hs : (extChartAt 𝓘(𝕜, R) (1 : Rˣ)).symm ⁻¹' Set.univ ∩ Set.range 𝓘(𝕜, R) = Set.univ := by
    simp
  have h1 : extChartAt 𝓘(𝕜, R) (1 : Rˣ) 1 = (1 : R) := Units.val_one
  rw [hs, lieBracketWithin_univ, h1, hV.lieBracket_vectorField_eq hW, lieBracket_eq]
  simp only [ContinuousLinearMap.fderiv, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', one_mul]

end Bracket

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- The Lie algebra of `ℝˣ` is abelian. -/
theorem lie_real_eq_zero (a b : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) : ⁅a, b⁆ = 0 := by
  have h : @id ℝ (⁅a, b⁆ : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) = 0 := by
    rw [lie_eq_mul_sub_mul, mul_comm, sub_self]
  exact h

/-- The exterior derivative of the one-form `y ↦ (u ↦ y⁻¹ * u)` on `R`, at a unit `x`:
`(v, w) ↦ -x⁻¹ v x⁻¹ w + x⁻¹ w x⁻¹ v`. -/
theorem extDeriv_inverse_mul (x : Rˣ) (v w : R) :
    extDeriv (fun y : R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ R R (0 : Fin 1)
      (ContinuousLinearMap.mul ℝ R (Ring.inverse y))) (x : R) ![v, w] =
      -(((x⁻¹ : Rˣ) : R) * v * ((x⁻¹ : Rˣ) : R) * w) +
        ((x⁻¹ : Rˣ) : R) * w * ((x⁻¹ : Rˣ) : R) * v := by
  set L : R →L[ℝ] (R [⋀^Fin 1]→L[ℝ] R) :=
    ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).toContinuousLinearEquiv :
      (R →L[ℝ] R) ≃L[ℝ] (R [⋀^Fin 1]→L[ℝ] R)).toContinuousLinearMap ∘L
      ContinuousLinearMap.mul ℝ R
  have hL : (fun y : R ↦ ContinuousAlternatingMap.ofSubsingleton ℝ R R (0 : Fin 1)
      (ContinuousLinearMap.mul ℝ R (Ring.inverse y))) = fun y ↦ L (Ring.inverse y) := rfl
  have hD : HasFDerivAt (fun y : R ↦ L (Ring.inverse y))
      (L ∘L (-ContinuousLinearMap.mulLeftRight ℝ R ((x⁻¹ : Rˣ) : R) ((x⁻¹ : Rˣ) : R))) (x : R) :=
    L.hasFDerivAt.comp (x : R) (hasFDerivAt_ringInverse x)
  rw [hL, extDeriv, hD.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [Fin.sum_univ_two, L, Fin.removeNth, ContinuousLinearMap.mulLeftRight_apply]
  noncomm_ring

/-- The left-invariant Maurer–Cartan form of `Rˣ`: at `a`, the derivative at `a` of the left
translation `h ↦ a⁻¹ * h`, which takes the tangent space at `a` to the Lie algebra. -/
noncomputable def maurerCartan (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    ∀ a : Rˣ, TangentSpace 𝓘(ℝ, R) a →L[ℝ] GroupLieAlgebra 𝓘(ℝ, R) Rˣ :=
  fun a ↦ mfderiv 𝓘(ℝ, R) 𝓘(ℝ, R) (fun h : Rˣ ↦ a⁻¹ * h) a

/-- The Maurer–Cartan form of `Rˣ` is `θ_a(v) = a⁻¹ v`. -/
theorem maurerCartan_apply (a : Rˣ) (v : R) :
    @id R (maurerCartan R a v) = ((a⁻¹ : Rˣ) : R) * v := by
  have h := mfderiv_mul_mul_apply (𝕜 := ℝ) a⁻¹ 1 a v
  have e : (fun k : Rˣ ↦ a⁻¹ * k * 1) = fun k : Rˣ ↦ a⁻¹ * k := by
    funext k
    rw [mul_one]
  rw [e] at h
  have h1 : ((a⁻¹ : Rˣ) : R) * v * ((1 : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) * v := by
    rw [Units.val_one, mul_one]
  exact h.trans h1

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A constant one-form on a normed space is closed. -/
theorem extDeriv_const_apply (L : E →L[ℝ] F) (p v w : E) :
    extDeriv (fun _ : E ↦ ContinuousAlternatingMap.ofSubsingleton ℝ E F (0 : Fin 1) L) p
      ![v, w] = 0 := by
  rw [extDeriv, fderiv_fun_const, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp

/-- On the plane, the exterior derivative of `x dy` is `dx ∧ dy`:
`d(x dy)(v, w) = v₁ w₂ - w₁ v₂`. -/
theorem extDeriv_fst_smul_snd (p v w : ℝ × ℝ) :
    extDeriv (fun y : ℝ × ℝ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p ![v, w] = v.1 * w.2 - w.1 * v.2 := by
  set C := ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hω : (fun y : ℝ × ℝ ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × ℝ) ℝ (0 : Fin 1)
      (y.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)) = fun y ↦ y.1 • C := by
    funext y
    ext u
    simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousAlternatingMap.smul_apply, C]
    rfl
  have hD : HasFDerivAt (fun y : ℝ × ℝ ↦ y.1 • C)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight C) p :=
    (hasFDerivAt_fst).smul_const C
  rw [hω, extDeriv, hD.fderiv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [Fin.sum_univ_two, C, Fin.removeNth]
  ring

end Units

namespace LieGroup

open scoped Quaternion

/-- The one-form `x dy` on the plane, with values in the Lie algebra `ℝ` of `ℝˣ`. -/
noncomputable def planeForm :
    ∀ p : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ :=
  fun p ↦ p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- The value of `x dy` at `p` on `v` is `p₁ v₂`. -/
theorem planeForm_apply (p v : ℝ × ℝ) : planeForm p v = p.1 * v.2 := rfl

/-- The constant one-form `i dx + j dy` on the plane, with values in the Lie algebra `ℍ` of the
group of non-zero quaternions. -/
noncomputable def quaternionConstForm :
    ∀ p : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) p →L[ℝ] GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ :=
  fun _ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 1 0 0) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Quaternion.ofFour 0 0 1 0)

/-- The value of `i dx + j dy` on `(a, b)` is `a i + b j`. -/
theorem quaternionConstForm_apply (p v : ℝ × ℝ) :
    @id ℍ[ℝ] (quaternionConstForm p v) = Quaternion.ofFour 0 v.1 v.2 0 := by
  show v.1 • Quaternion.ofFour 0 1 0 0 + v.2 • Quaternion.ofFour 0 0 1 0 = _
  ext <;> simp

/-- In the Lie algebra of the non-zero quaternions, the bracket of the values of `i dx + j dy`
on the two coordinate vectors is `⁅i, j⁆ = 2 k`. -/
theorem lie_quaternionConstForm (p : ℝ × ℝ) :
    @id ℍ[ℝ] (⁅quaternionConstForm p (1, 0), quaternionConstForm p (0, 1)⁆ :
      GroupLieAlgebra 𝓘(ℝ, ℍ[ℝ]) (ℍ[ℝ])ˣ) = Quaternion.ofFour 0 0 0 2 := by
  rw [Units.lie_eq_mul_sub_mul, quaternionConstForm_apply, quaternionConstForm_apply]
  ext <;> simp
  norm_num

end LieGroup
