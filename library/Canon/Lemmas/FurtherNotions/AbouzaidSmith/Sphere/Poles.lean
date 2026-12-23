import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Angles
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Degree
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Volume
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Comparison
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.GradedPath
import Canon.Lemmas.SymplecticKhovanov.SymmetricPoints
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.Bent
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreManifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.KahlerPhases
import Canon.Lemmas.FurtherProofs.SeidelSmith.TransverseIsotopy

/-!
# The common points of the two spheres

The sphere of Hermitian matrices and the bent sphere meet in the two poles, transversely.  When the
grading is continued along the motion, the poles have the degrees zero and two.

## Main definitions and results

* `FurtherNotions.AbouzaidSmith.Sphere.pole`: the poles.
* `FurtherNotions.AbouzaidSmith.Sphere.mem_both_iff`: they are the common points.
* `FurtherNotions.AbouzaidSmith.Sphere.hasMaslovDegree_pole`: their degrees.
-/

open Set Function Module EmbeddedKahler SymplecticKhovanov KhovanovStudies.SymplecticKhovanov
open FurtherTheory.SymplecticKhovanov
open scoped ComplexConjugate ContDiff

noncomputable section

namespace FurtherNotions.AbouzaidSmith.Sphere

/-- The diagonal matrix with the first entry `σ`; for `σ = 1` and `σ = -1` it is a pole. -/
def pole (σ : ℝ) : Slice 1 := entries.symm (0, 0, σ)

theorem entries_pole (σ : ℝ) : entries (pole σ) = (0, 0, (σ : ℂ)) := entries.apply_symm_apply _

variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)

/-- The poles are the common points of the two spheres. -/
theorem mem_both_iff {Q : Slice 1} : Q ∈ roundSphere ∩ bentSphere ↔ Q = pole 1 ∨ Q = pole (-1) := by
  rw [mem_inter_iff, mem_roundSphere_iff, mem_bentSphere_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3, -⟩, -, h4, -⟩
    have h5 : ((entries Q).2.2.re : ℂ) = (entries Q).2.2 := Complex.ext rfl h3.symm
    rw [← h5, Complex.norm_real, Real.norm_eq_abs] at h4
    have h6 : (entries Q).2.2 ^ 2 = 1 := by
      rw [← h5, ← Complex.ofReal_pow, ← sq_abs, h4]
      simp
    have h7 : (entries Q).1 * (entries Q).2.1 = 0 := by linear_combination h1 - h6
    have h8 : (entries Q).1 = 0 ∧ (entries Q).2.1 = 0 := by
      have h9 := congrArg norm h7
      rw [norm_mul, ← h2, norm_zero, mul_self_eq_zero, norm_eq_zero] at h9
      exact ⟨h9, by rwa [h9, norm_zero, eq_comm, norm_eq_zero] at h2⟩
    rw [← entries.injective.eq_iff, ← entries.injective.eq_iff, entries_pole, entries_pole]
    simp only [Prod.ext_iff, h8, true_and]
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans h6) with h | h
    · exact .inl (by simpa using h)
    · exact .inr (by simpa using h)
  · rintro (rfl | rfl) <;> simp [entries_pole]

include hσ

theorem pole_mem_roundSphere : pole σ ∈ roundSphere := by
  rcases hσ with rfl | rfl
  exacts [(mem_both_iff.2 (.inl rfl)).1, (mem_both_iff.2 (.inr rfl)).1]

/-- The poles rest. -/
theorem motion_pole (r : ℝ) : motion r (pole σ) = pole σ := by
  refine entries.injective ?_
  rw [entries_motion, entries_pole]
  simp only [mul_zero, Complex.ofReal_re, Prod.mk.injEq, true_and, arcPoint]
  rw [div_eq_iff (one_add_ne_zero r σ)]
  rcases hσ with rfl | rfl <;> push_cast <;> ring

/-- The tangent vectors of the sphere at a pole. -/
theorem mem_tangent_pole_iff {v : Slice 1} : v ∈ tangent roundSphere (pole σ) ↔
    (entries v).2.1 = conj (entries v).1 ∧ (entries v).2.2 = 0 := by
  rw [mem_tangent_sphere_iff (pole_mem_roundSphere hσ), entries_pole, and_assoc]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ => Complex.ext ?_ h1, fun h => by simp [h]⟩
  rcases hσ with rfl | rfl <;> simpa using h2

/-- The motion turns the tangent vectors at a pole. -/
theorem fderiv_motion_pole {v : Slice 1} (hv : v ∈ tangent roundSphere (pole σ)) (r : ℝ) :
    fderiv ℝ (motion r) (pole σ) v = stretch r σ • v := by
  obtain ⟨-, h⟩ := (mem_tangent_pole_iff hσ).1 hv
  refine entries.injective ?_
  rw [entries_fderiv_motion, entries_pole, map_smul]
  simp [h, Prod.ext_iff]

/-- The motion turns them by an angle. -/
theorem stretch_eq_exp (r : ℝ) : stretch r σ = Circle.exp (-(σ * Real.arctan r)) := by
  have h0 : (√(1 + r ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  have h1 : (Circle.exp (-(σ * Real.arctan r)) : ℂ) = (1 - r * σ * Complex.I) / √(1 + r ^ 2) := by
    rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg]
    rcases hσ with rfl | rfl
    · rw [one_mul, Real.cos_arctan, Real.sin_arctan]
      push_cast
      ring
    · rw [neg_one_mul, Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
      push_cast
      ring
  rw [h1, stretch, div_eq_div_iff (one_add_ne_zero r σ) h0, ← sq, sqrt_sq, one_add_mul_conj]
  rcases hσ with rfl | rfl <;> push_cast <;> ring

section Degree

variable {θ : Slice 1 → ℝ → ℝ} (hM : IsGradedPath (fibreVolume 1)
  (fun _ => fibre 1 fun k => (symmetricPoints 1 k : ℂ)) roundSphere motion θ)
include hM

/-- The tangent vectors of the moved spheres at the poles. -/
theorem tangent_motion_pole {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {e : Fin (2 * 1) → Slice 1}
    (he : Submodule.span ℝ (range e) = tangent roundSphere (pole σ)) :
    tangent (motion r '' roundSphere) (pole σ) =
      Submodule.span ℝ (range fun j => (Circle.exp (Real.pi * (-(σ * Real.arctan r) / Real.pi)) : ℂ) •
        e j) := by
  have h := (isSubmanifold_image hM.isCompact hM.isSubmanifold
    (contDiff_motion.comp (contDiff_prodMk_right r)) (hM.injOn r hr) (hM.injective_fderiv r hr)).2 _
      (pole_mem_roundSphere hσ)
  rw [motion_pole hσ] at h
  refine h.trans ?_
  rw [← he, Submodule.map_span, ← range_comp, mul_div_cancel₀ _ Real.pi_ne_zero, ← stretch_eq_exp hσ]
  congr 2
  funext j
  exact fderiv_motion_pole hσ (he ▸ Submodule.subset_span (mem_range_self j)) r

/-- The grading at the poles. -/
theorem grading_pole {e : Fin (2 * 1) → Slice 1} (he : Orthonormal ℂ e)
    (hs : Submodule.span ℝ (range e) = tangent roundSphere (pole σ)) :
    θ (pole σ) 1 = θ (pole σ) 0 - σ / 2 := by
  have hp := pole_mem_roundSphere hσ
  have h0 := hM.hasSquaredPhase _ hp 0 (left_mem_Icc.2 zero_le_one)
  rw [hM.zero _ hp, image_congr hM.zero, image_id', ← hs] at h0
  have h1 : ∀ r : Icc (0 : ℝ) 1, ∃ m : ℤ,
      θ (pole σ) r - θ (pole σ) 0 + 2 * (σ * Real.arctan r / Real.pi) = m := fun r => by
    have h2 := hM.hasSquaredPhase _ hp r r.2
    rw [motion_pole hσ, tangent_motion_pole hσ hM r.2 hs] at h2
    obtain ⟨m, hm⟩ := phase_rotated he.linearIndependent h0 h2
    refine ⟨m, hm ▸ ?_⟩
    simp
    ring
  choose m hm using h1
  have h2 : Continuous m := by
    rw [Int.isClosedEmbedding_coe_real.isEmbedding.isInducing.continuous_iff]
    refine Continuous.congr ?_ hm
    have h3 : Continuous fun r : Icc (0 : ℝ) 1 => θ (pole σ) r :=
      hM.continuousOn.comp_continuous (f := fun r : Icc (0 : ℝ) 1 => (pole σ, (r : ℝ))) (by fun_prop)
        fun r => ⟨hp, r.2⟩
    exact (h3.sub continuous_const).add (continuous_const.mul ((continuous_const.mul
      (Real.continuous_arctan.comp continuous_subtype_val)).div_const _))
  have h3 := hm ⟨1, right_mem_Icc.2 zero_le_one⟩
  rw [PreconnectedSpace.constant inferInstance h2 (y := ⟨0, left_mem_Icc.2 zero_le_one⟩),
    ← hm] at h3
  simp only [Real.arctan_one, Real.arctan_zero, mul_zero, zero_div, add_zero, sub_self] at h3
  have h4 : σ * (Real.pi / 4) / Real.pi = σ / 4 := by
    field_simp
  rw [h4] at h3
  linarith

/-- **The degrees of the poles.** -/
theorem hasMaslovDegree_pole {k : ℤ} (hk : (k : ℝ) = 1 - σ) :
    HasMaslovDegree (fibre 1 fun k => (symmetricPoints 1 k : ℂ)) (pole σ)
      (tangent roundSphere (pole σ)) (θ (pole σ) 0) (tangent bentSphere (pole σ)) (θ (pole σ) 1) k := by
  have hp := pole_mem_roundSphere hσ
  have hY := isRegularFibre_fibre (n := 1) le_rfl (μ := fun k => (symmetricPoints 1 k : ℂ))
    (Complex.ofReal_injective.comp (strictMono_symmetricPoints 1).injective)
  have hpY := hM.start.mapsTo 0 (left_mem_Icc.2 zero_le_one) hp
  obtain ⟨e, he, hs, hs'⟩ := exists_orthonormal_basis_of_isotropic
    (hY.finrank_ker (SeidelSmith.finrank_slice_eq_add 1) hpY) (Λ := tangent roundSphere (pole σ))
    (fun v hv => (hY.mem_tangent_iff hpY).1 (Submodule.span_mono (tangentConeAt_mono
      fun _ hQ => hM.start.mapsTo 0 (left_mem_Icc.2 zero_le_one) hQ) hv))
    (SeidelSmith.finrank_tangent_of_isSubmanifold hM.isSubmanifold hp)
    fun v hv w hw => hM.symplecticForm_eq_zero hp hv hw
  have h1 := tangent_motion_pole hσ hM (right_mem_Icc.2 zero_le_one) hs'
  refine ⟨2 * 1, e, fun _ => 1 / 2 + σ / 4, he, ?_, ?_, hs'.symm, h1.trans ?_, ?_⟩
  · rw [hs]
    exact Submodule.ext fun v => (hY.mem_tangent_iff hpY).symm
  · rcases hσ with rfl | rfl <;> norm_num
  · rcases hσ with rfl | rfl
    · have h2 : (Circle.exp (Real.pi * (1 / 2 + 1 / 4)) : ℂ) =
          -Circle.exp (Real.pi * (-(1 * Real.arctan 1) / Real.pi)) := by
        have h3 : Real.pi * (1 / 2 + 1 / 4) = Real.pi * (-(1 * Real.arctan 1) / Real.pi) + Real.pi := by
          rw [Real.arctan_one]
          field_simp
          ring
        rw [h3, Circle.exp_add]
        simp
      simp only [h2, neg_smul]
      exact (Submodule.span_neg _).symm.trans (congrArg (Submodule.span ℝ) neg_range)
    · have h2 : Real.pi * (-(-1 * Real.arctan 1) / Real.pi) = Real.pi * (1 / 2 + -1 / 4) := by
        rw [Real.arctan_one]
        field_simp
        ring
      rw [h2]
  · rw [hk, grading_pole hσ hM he hs']
    simp
    ring

end Degree

end FurtherNotions.AbouzaidSmith.Sphere
