/-
Thin thickenings of the standard surface of genus `g` inside a given neighbourhood.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.QuantumRep.ThickenedStandard
import Canon.Lemmas.Surface.StandardSurface

/-!
# Thickenings of the standard surface inside a neighbourhood

For every open subset `U` of `ℝ³` that contains the standard surface of genus `g`, a thin
gradient push `(x, t) ↦ x + δ arctan t • ∇ G x` of the thickened surface is injective, has
bijective differentials and takes all its values in `U`.  At height `0` it is the inclusion of
the surface.

## Main statements

* `Manifold.exists_pos_forall_injOn_gradientPush`: every small enough gradient push of a compact
  regular level set is a two-sided collar.
* `QuantumRep.standardThickening_apply_zero`: the thickening is the inclusion at height `0`.
* `QuantumRep.exists_standardThickening_range_subset`: thickenings with range in a given open
  neighbourhood of the surface.
-/

open Set Function Module Metric
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {G : E → ℝ}

/-- **Every small gradient push is a two-sided collar.**  Let `G` be of class `C²`, and `S` a
compact set on which `G` vanishes and its derivative does not.  For some `δ₀ > 0` and every
`0 < δ ≤ δ₀` the gradient push `(x, t) ↦ x + δ arctan t • ∇ G x` is injective on `S × ℝ`, and at
every point of `S × ℝ` its derivative is injective on the vectors `(w, τ)` with `w` orthogonal
to the gradient. -/
theorem exists_pos_forall_injOn_gradientPush {S : Set E} (hG : ContDiff ℝ 2 G)
    (hS : IsCompact S) (h0 : ∀ x ∈ S, G x = 0) (hne : ∀ x ∈ S, fderiv ℝ G x ≠ 0) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → InjOn (gradientPush G δ) (S ×ˢ (univ : Set ℝ)) ∧
      ∀ x ∈ S, ∀ (t : ℝ) (w : E) (τ : ℝ), inner ℝ (∇ G x) w = 0 →
        fderiv ℝ (gradientPush G δ) (x, t) (w, τ) = 0 → w = 0 ∧ τ = 0 := by
  obtain ⟨ε, hε, hinj, hder⟩ := exists_pos_forall_add_smul_gradient hG hS h0 hne
  refine ⟨ε / 2, half_pos hε, fun δ hδ hδε => ?_⟩
  have hsmall : ∀ t : ℝ, |δ * Real.arctan t| ≤ ε := by
    intro t
    have h1 : |Real.arctan t| ≤ 2 := by
      rw [abs_le]
      have := Real.arctan_lt_pi_div_two t
      have := Real.neg_pi_div_two_lt_arctan t
      have := Real.pi_le_four
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hδ]
    nlinarith
  refine ⟨?_, ?_⟩
  · rintro ⟨x, t⟩ ⟨hx, -⟩ ⟨y, u⟩ ⟨hy, -⟩ h
    obtain ⟨hxy, htu⟩ := hinj x hx y hy _ _ (hsmall t) (hsmall u) h
    have h2 : Real.arctan t = Real.arctan u := mul_left_cancel₀ hδ.ne' htu
    rw [hxy, Real.arctan_injective h2]
  · intro x hx t w τ hw h
    rw [fderiv_gradientPush_apply hG] at h
    exact hder x hx _ _ w τ (hsmall t) (div_pos hδ (by positivity)).ne' hw h

end FurtherProofs.RationalSurgery.Manifold

namespace FurtherProofs.RationalSurgery.QuantumRep

/-- At height `0` the gradient push on the thickened standard surface is the inclusion of the
surface. -/
@[simp]
theorem standardThickening_apply_zero (g : ℕ) (δ : ℝ) (p : Surface.standard g) :
    standardThickening g δ (p, 0) = p := by
  simp [standardThickening, Manifold.gradientPush]

/-- The distance from a point of the surface to its image under the gradient push. -/
theorem dist_standardThickening_le (g : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (q : Surface.standard g × ℝ) :
    dist (standardThickening g δ q) (q.1 : EuclideanSpace ℝ (Fin 3)) ≤
      2 * δ * ‖∇ (Surface.StandardModel.defect g) (q.1 : EuclideanSpace ℝ (Fin 3))‖ := by
  have h1 : |Real.arctan q.2| ≤ 2 := by
    rw [abs_le]
    have := Real.arctan_lt_pi_div_two q.2
    have := Real.neg_pi_div_two_lt_arctan q.2
    have := Real.pi_le_four
    constructor <;> linarith
  rw [standardThickening, Manifold.gradientPush, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg hδ]
  have h2 := norm_nonneg (∇ (Surface.StandardModel.defect g) (q.1 : EuclideanSpace ℝ (Fin 3)))
  have h3 : δ * |Real.arctan q.2| ≤ 2 * δ := by nlinarith
  exact mul_le_mul_of_nonneg_right h3 h2

/-- **Thickenings inside a neighbourhood.**  For every open subset `U` of `ℝ³` that contains the
standard surface of genus `g` there is `δ > 0` such that the gradient push on the thickened
surface is injective, has bijective differentials and takes all its values in `U`. -/
theorem exists_standardThickening_range_subset (g : ℕ) {U : Set (EuclideanSpace ℝ (Fin 3))}
    (hU : IsOpen U) (hSU : Surface.standard g ⊆ U) :
    ∃ δ > 0, Injective (standardThickening g δ) ∧
      (∀ q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (standardThickening g δ) q)) ∧
      range (standardThickening g δ) ⊆ U := by
  have hreg := Surface.isRegularLevelSet_standard g
  have hcomp := Surface.isCompact_standard g
  obtain ⟨δ₀, hδ₀, hall⟩ := Manifold.exists_pos_forall_injOn_gradientPush
    ((Surface.contDiff_defect g).of_le (by decide)) hcomp
    (fun x hx => (hreg.mem_iff x).1 hx) hreg.fderiv_ne_zero
  obtain ⟨r, hr, hrU⟩ := hcomp.exists_thickening_subset_open hU hSU
  -- a bound for the gradient on the surface
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin 3) =>
      ‖∇ (Surface.StandardModel.defect g) x‖ :=
    (Manifold.contDiff_gradient (Surface.contDiff_defect g) (m := ∞) le_rfl).continuous.norm
  obtain ⟨C, hC⟩ := hcomp.bddAbove_image hcont.continuousOn
  have hCb : ∀ x ∈ Surface.standard g, ‖∇ (Surface.StandardModel.defect g) x‖ ≤ max C 0 :=
    fun x hx => (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  set δ := min δ₀ (r / (4 * (max C 0 + 1))) with hδdef
  have hden : 0 < 4 * (max C 0 + 1) := by positivity
  have hδ : 0 < δ := lt_min hδ₀ (div_pos hr hden)
  have hδr : 2 * δ * (max C 0 + 1) ≤ r / 2 := by
    have h1 : δ ≤ r / (4 * (max C 0 + 1)) := min_le_right _ _
    have h2 : δ * (4 * (max C 0 + 1)) ≤ r := (le_div_iff₀ hden).1 h1
    linarith
  obtain ⟨hinj, hder⟩ := hall δ hδ (min_le_left _ _)
  refine ⟨δ, hδ, ?_, fun q => ?_, ?_⟩
  · intro a b hab
    have h : (((a.1 : EuclideanSpace ℝ (Fin 3)), a.2) : EuclideanSpace ℝ (Fin 3) × ℝ) =
        ((b.1 : EuclideanSpace ℝ (Fin 3)), b.2) :=
      hinj ⟨a.1.2, mem_univ _⟩ ⟨b.1.2, mem_univ _⟩ hab
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  · have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) =
        finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
        finrank_euclideanSpace_fin]
    let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (standardThickening g δ) q
    set dι : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (Subtype.val : Surface.standard g → EuclideanSpace ℝ (Fin 3)) q.1 with hdι
    have hDinj : Injective D := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨v, τ⟩ hv
      have h1 : fderiv ℝ (Manifold.gradientPush (Surface.StandardModel.defect g) δ)
          ((q.1 : EuclideanSpace ℝ (Fin 3)), q.2) (dι v, τ) = 0 :=
        (mfderiv_standardThickening_apply g δ q v τ).symm.trans hv
      have h2 : inner ℝ (∇ (Surface.StandardModel.defect g) (q.1 : EuclideanSpace ℝ (Fin 3)))
          (dι v) = 0 :=
        (Manifold.inner_gradient_left _ _ _).trans
          (Surface.fderiv_defect_mfderiv_standard_val g q.1 v)
      obtain ⟨h3, h4⟩ := hder _ q.1.2 q.2 _ τ h2 h1
      have h5 : v = 0 :=
        Surface.injective_mfderiv_standard_val g q.1 (h3.trans (map_zero dι).symm)
      rw [h5, h4]
      rfl
    exact ⟨hDinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) hdim).1 hDinj⟩
  · rintro _ ⟨q, rfl⟩
    apply hrU
    rw [mem_thickening_iff]
    refine ⟨q.1, q.1.2, ?_⟩
    have h1 := dist_standardThickening_le g hδ.le q
    have h2 := hCb _ q.1.2
    have h3 : 2 * δ * ‖∇ (Surface.StandardModel.defect g) (q.1 : EuclideanSpace ℝ (Fin 3))‖ ≤
        2 * δ * (max C 0 + 1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith

end FurtherProofs.RationalSurgery.QuantumRep
