/-
The plane without two points as a closed curve of a Hermitian vector space.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Strips
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases

/-!
# The plane without two points in a Hermitian vector space

The plane without `-2` and `2` is a closed complex curve of `ℂ³`, by the coordinate and its
reciprocals at the two points.

## Main definitions and results

* `FurtherNotions.KahlerFloer.Lens.embedding`: the embedding.
* `FurtherNotions.KahlerFloer.Lens.isKahlerEmbedding_embedding`: it is closed and holomorphic.
-/

open Complex Set Metric EmbeddedKahler FarFloer.Sutured
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KahlerFloer.Lens

/-- The Hermitian vector space. -/
abbrev Space : Type := EuclideanSpace ℂ (Fin 3)

/-- The embedding as a function of the coordinate. -/
def curve (ζ : ℂ) : Space := !₂[4 * √3 * ζ, 7 / (ζ + 2), 7 / (ζ - 2)]

/-- Its derivative. -/
def velocity (ζ : ℂ) : Space := !₂[4 * √3, -7 / (ζ + 2) ^ 2, -7 / (ζ - 2) ^ 2]

/-- The plane as a curve of the vector space. -/
def embedding (ζ : plane) : Space := curve (ζ.1 0)

theorem hasDerivAt_curve {ζ : ℂ} (h₁ : ζ ≠ 2) (h₂ : ζ ≠ -2) : HasDerivAt curve (velocity ζ) ζ := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  have h0 := (hasDerivAt_id ζ).const_mul (4 * √3 : ℂ)
  have h1 := (hasDerivAt_const ζ (7 : ℂ)).div ((hasDerivAt_id ζ).add_const 2)
    (fun h => h₂ (eq_neg_of_add_eq_zero_left h))
  have h2 := (hasDerivAt_const ζ (7 : ℂ)).div ((hasDerivAt_id ζ).sub_const 2) (sub_ne_zero.2 h₁)
  intro i
  fin_cases i
  · exact h0.hasFDerivAt.hasFDerivWithinAt.congr_fderiv (by ext; simp [velocity])
  · exact h1.hasFDerivAt.hasFDerivWithinAt.congr_fderiv (by ext; simp [velocity])
  · exact h2.hasFDerivAt.hasFDerivWithinAt.congr_fderiv (by ext; simp [velocity])

theorem contDiffAt_curve {ζ : ℂ} (h₁ : ζ ≠ 2) (h₂ : ζ ≠ -2) : ContDiffAt ℝ ∞ curve ζ := by
  refine ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ) (contDiffAt_euclidean.2 fun i => ?_)
  fin_cases i
  · exact contDiffAt_const.mul contDiffAt_id
  · exact contDiffAt_const.div (contDiffAt_id.add contDiffAt_const)
      (fun h => h₂ (eq_neg_of_add_eq_zero_left h))
  · exact contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) (sub_ne_zero.2 h₁)

/-- The embedding is smooth. -/
theorem contMDiff_embedding : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Space) ∞ embedding := fun ζ =>
  ContMDiffAt.comp (g := fun v : Fin 1 → ℂ => curve (v 0)) ζ (((contDiffAt_curve ζ.2.1 ζ.2.2).comp
    (ζ : Fin 1 → ℂ) (contDiff_apply ℝ ℂ 0).contDiffAt).contMDiffAt) (contMDiff_subtype_val ζ)

/-- The derivative of the embedding. -/
theorem differentialAt_embedding (ζ : plane) (v : Fin 1 → ℂ) :
    differentialAt embedding ζ v = v 0 • velocity (ζ.1 0) := by
  have h := HasFDerivAt.comp (g := curve) (f := fun v : Fin 1 → ℂ => v 0) ζ.1
    ((hasDerivAt_curve ζ.2.1 ζ.2.2).hasFDerivAt.restrictScalars ℝ)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
  exact DFunLike.congr_fun ((mfderiv_comp_opens_val plane (fun v : Fin 1 → ℂ => curve (v 0))
    ζ).trans (mfderiv_eq_fderiv.trans h.fderiv)) v

/-- The coordinate as a function on the vector space. -/
def coordinate : Space →L[ℂ] ℂ := (4 * √3 : ℂ)⁻¹ • EuclideanSpace.proj (0 : Fin 3)

theorem four_sqrt_ne_zero : (4 * √3 : ℂ) ≠ 0 := by simp

theorem coordinate_curve (ζ : ℂ) : coordinate (curve ζ) = ζ :=
  inv_mul_cancel_left₀ four_sqrt_ne_zero ζ

theorem coordinate_velocity (ζ : ℂ) : coordinate (velocity ζ) = 1 :=
  inv_mul_cancel₀ four_sqrt_ne_zero

theorem velocity_ne_zero (ζ : ℂ) : velocity ζ ≠ 0 := fun h =>
  four_sqrt_ne_zero (congrArg (fun y : Space => y 0) h)

/-- The equations of the curve. -/
theorem range_embedding : range embedding =
    {y | (coordinate y + 2) * y 1 = 7 ∧ (coordinate y - 2) * y 2 = 7} := by
  ext y
  constructor
  · rintro ⟨ζ, rfl⟩
    simp only [embedding, mem_ofPred_eq, coordinate_curve]
    exact ⟨mul_div_cancel₀ _ fun h => ζ.2.2 (eq_neg_of_add_eq_zero_left h),
      mul_div_cancel₀ _ (sub_ne_zero.2 ζ.2.1)⟩
  · rintro ⟨h₁, h₂⟩
    have h3 : coordinate y + 2 ≠ 0 := fun h => by simp [h] at h₁
    have h4 : coordinate y - 2 ≠ 0 := fun h => by simp [h] at h₂
    refine ⟨⟨fun _ => coordinate y, sub_ne_zero.1 h4, fun h => h3
      (eq_neg_iff_add_eq_zero.1 h)⟩, ?_⟩
    ext i
    fin_cases i
    · exact mul_inv_cancel_left₀ four_sqrt_ne_zero _
    · exact (eq_div_of_mul_eq h3 ((mul_comm _ _).trans h₁)).symm
    · exact (eq_div_of_mul_eq h4 ((mul_comm _ _).trans h₂)).symm

/-- **The plane without two points is a closed complex curve.** -/
theorem isKahlerEmbedding_embedding : IsKahlerEmbedding (d := 1) embedding := by
  refine ⟨⟨Manifold.isImmersion_of_injective_mfderiv (by simp) contMDiff_embedding
      fun ζ v w h => ?_,
    Topology.IsEmbedding.of_comp contMDiff_embedding.continuous coordinate.continuous ?_⟩, ?_,
    fun ζ v => ?_⟩
  · have h1 := (differentialAt_embedding ζ v).symm.trans (h.trans (differentialAt_embedding ζ w))
    refine funext fun k => ?_
    rw [Subsingleton.elim k 0]
    exact smul_left_injective ℂ (velocity_ne_zero _) h1
  · rw [show coordinate ∘ embedding = Homeomorph.funUnique (Fin 1) ℂ ∘ Subtype.val from
      funext fun ζ => coordinate_curve (ζ.1 0)]
    exact (Homeomorph.funUnique (Fin 1) ℂ).isEmbedding.comp .subtypeVal
  · rw [range_embedding]
    exact (isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)
  · rw [differentialAt_embedding, differentialAt_embedding, smul_smul]
    rfl

/-! ### The volume form -/

/-- The form `dζ / ((ζ + 2) (ζ - 2))`, up to a factor, as a polynomial form. -/
def volume (y : Space) : Space [⋀^Fin 1]→ₗ[ℂ] ℂ :=
  (y 1 * y 2) • AlternatingMap.ofSubsingleton ℂ Space ℂ (0 : Fin 1)
    (EuclideanSpace.proj (0 : Fin 3)).toLinearMap

theorem volume_apply (y : Space) (v : Fin 1 → Space) : volume y v = y 1 * y 2 * v 0 0 := rfl

/-- The tangent vectors of the curve are the complex multiples of the velocity. -/
theorem mem_tangent_range_iff {ζ : plane} {w : Space} :
    w ∈ tangent (range embedding) (embedding ζ) ↔ ∃ c : ℂ, c • velocity (ζ.1 0) = w := by
  rw [SeidelSmith.mem_tangent_range_iff isKahlerEmbedding_embedding]
  simp only [differentialAt_embedding]
  exact ⟨fun ⟨v, h⟩ => ⟨v 0, h⟩, fun ⟨c, h⟩ => ⟨fun _ => c, h⟩⟩

/-- **The form is a volume form.** -/
theorem isVolumeFormOn_volume : IsVolumeFormOn (range embedding) volume := by
  refine ⟨Continuous.continuousOn ?_, ?_⟩
  · simp only [volume_apply]
    fun_prop
  · rintro _ ⟨ζ, rfl⟩
    refine ⟨fun _ => velocity (ζ.1 0), fun _ => mem_tangent_range_iff.2 ⟨1, one_smul _ _⟩, ?_⟩
    rw [volume_apply]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num)
      fun h => ζ.2.2 (eq_neg_of_add_eq_zero_left h))
      (div_ne_zero (by norm_num) (sub_ne_zero.2 ζ.2.1))) four_sqrt_ne_zero

end FurtherNotions.KahlerFloer.Lens
