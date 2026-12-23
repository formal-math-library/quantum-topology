/-
The plane without a point as a closed curve of a Hermitian vector space.
-/
import Canon.Lemmas.FloerApplications.Sutured.OpenSubsetReps
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.FurtherNotions.KahlerFloer.Cylinder.Discs
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases

/-!
# The cylinder in a Hermitian vector space

The plane without `0` is a cylinder.  It is the closed complex curve `x y = 1` of `ℂ²`.

## Main definitions and results

* `FurtherNotions.KahlerFloer.Cylinder.embedding`: the embedding.
* `FurtherNotions.KahlerFloer.Cylinder.isKahlerEmbedding_embedding`: it is closed and holomorphic.
-/

open Complex Set EmbeddedKahler FarFloer.Sutured
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KahlerFloer.Cylinder

/-- The Hermitian vector space. -/
abbrev Space : Type := EuclideanSpace ℂ (Fin 2)

/-- The embedding as a function of the coordinate. -/
def curve (ζ : ℂ) : Space := !₂[ζ, ζ⁻¹]

/-- Its derivative. -/
def velocity (ζ : ℂ) : Space := !₂[1, -(ζ ^ 2)⁻¹]

/-- The cylinder as a curve of the vector space. -/
def embedding (ζ : plane) : Space := curve (ζ.1 0)

theorem hasDerivAt_curve {ζ : ℂ} (h : ζ ≠ 0) : HasDerivAt curve (velocity ζ) ζ := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  fin_cases i
  · exact (hasDerivAt_id ζ).hasFDerivAt.hasFDerivWithinAt.congr_fderiv (by ext; simp [velocity])
  · exact (hasDerivAt_inv h).hasFDerivAt.hasFDerivWithinAt.congr_fderiv (by ext; simp [velocity])

theorem contDiffAt_curve {ζ : ℂ} (h : ζ ≠ 0) : ContDiffAt ℝ ∞ curve ζ := by
  refine ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ) (contDiffAt_euclidean.2 fun i => ?_)
  fin_cases i
  · exact contDiffAt_id
  · exact contDiffAt_inv ℂ h

/-- The embedding is smooth. -/
theorem contMDiff_embedding : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Space) ∞ embedding := fun ζ =>
  ContMDiffAt.comp (g := fun v : Fin 1 → ℂ => curve (v 0)) ζ (((contDiffAt_curve ζ.2).comp
    (ζ : Fin 1 → ℂ) (contDiff_apply ℝ ℂ 0).contDiffAt).contMDiffAt) (contMDiff_subtype_val ζ)

/-- The derivative of the embedding. -/
theorem differentialAt_embedding (ζ : plane) (v : Fin 1 → ℂ) :
    differentialAt embedding ζ v = v 0 • velocity (ζ.1 0) := by
  have h := HasFDerivAt.comp (g := curve) (f := fun v : Fin 1 → ℂ => v 0) ζ.1
    ((hasDerivAt_curve ζ.2).hasFDerivAt.restrictScalars ℝ)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
  exact DFunLike.congr_fun ((mfderiv_comp_opens_val plane (fun v : Fin 1 → ℂ => curve (v 0))
    ζ).trans (mfderiv_eq_fderiv.trans h.fderiv)) v

theorem velocity_ne_zero (ζ : ℂ) : velocity ζ ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun y : Space => y 0) h)

/-- The equation of the curve. -/
theorem range_embedding : range embedding = {y | y 0 * y 1 = 1} := by
  ext y
  constructor
  · rintro ⟨ζ, rfl⟩
    exact mul_inv_cancel₀ ζ.2
  · intro h
    have h0 : y 0 ≠ 0 := left_ne_zero_of_mul (h.trans_ne one_ne_zero)
    refine ⟨⟨fun _ => y 0, h0⟩, ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact (eq_inv_of_mul_eq_one_right h).symm

/-- **The cylinder is a closed complex curve.** -/
theorem isKahlerEmbedding_embedding : IsKahlerEmbedding (d := 1) embedding := by
  refine ⟨⟨Manifold.isImmersion_of_injective_mfderiv (by simp) contMDiff_embedding
      fun ζ v w h => ?_,
    Topology.IsEmbedding.of_comp contMDiff_embedding.continuous
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).continuous ?_⟩, ?_, fun ζ v => ?_⟩
  · have h1 := (differentialAt_embedding ζ v).symm.trans (h.trans (differentialAt_embedding ζ w))
    refine funext fun k => ?_
    rw [Subsingleton.elim k 0]
    exact smul_left_injective ℂ (velocity_ne_zero _) h1
  · exact (Homeomorph.funUnique (Fin 1) ℂ).isEmbedding.comp .subtypeVal
  · rw [range_embedding]
    exact isClosed_eq (by fun_prop) continuous_const
  · rw [differentialAt_embedding, differentialAt_embedding, smul_smul]
    rfl

/-! ### The volume form -/

/-- The form `dζ / ζ`, as a polynomial form. -/
def volume (y : Space) : Space [⋀^Fin 1]→ₗ[ℂ] ℂ :=
  y 1 • AlternatingMap.ofSubsingleton ℂ Space ℂ (0 : Fin 1)
    (EuclideanSpace.proj (0 : Fin 2)).toLinearMap

theorem volume_apply (y : Space) (v : Fin 1 → Space) : volume y v = y 1 * v 0 0 := rfl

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
    exact ⟨fun _ => velocity (ζ.1 0), fun _ => mem_tangent_range_iff.2 ⟨1, one_smul _ _⟩,
      mul_ne_zero (inv_ne_zero ζ.2) one_ne_zero⟩

end FurtherNotions.KahlerFloer.Cylinder
