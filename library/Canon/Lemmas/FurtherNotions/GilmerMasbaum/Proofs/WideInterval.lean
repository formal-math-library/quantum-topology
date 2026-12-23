/-
Any two banded points of a connected surface lie on one arc.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.Position.RimArcs
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.WideInterval

/-!
# Any two banded points lie on a wide interval

A connected surface is a standard one, and a diffeomorphism onto it takes the banded points, in any
order, to arcs of the outer rim.  Two neighbouring arcs lie on the quarters of a longer one.

## Main results

* `FurtherNotions.GilmerMasbaum.exists_isWideInterval`
-/

open scoped Manifold ContDiff Real
open BordismB Function Manifold Set WRT Canon.HandlebodyProfile Canon.RegularFunction
open FurtherTheorems.GraphLikeBasis (IsWideInterval)

noncomputable section

namespace FurtherNotions.GilmerMasbaum

/-- The arcs of the rim have non-zero velocity, before and after the interval too. -/
theorem mfderiv_rimArc_ne_zero (g : ℕ) {n : ℕ} (i : Fin n) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (rimArc g n i) t ≠ 0 := by
  intro h
  have hsm := contMDiff_rimArc g i
  have e := mfderiv_comp t (g := (incl : Surface g → EuclideanSpace ℝ (Fin 3)))
    (contMDiff_incl.mdifferentiableAt (n := ∞) (by simp)) (hsm.mdifferentiableAt (by simp))
  rw [h, ContinuousLinearMap.comp_zero, mfderiv_eq_fderiv] at e
  have hP : HasFDerivAt (incl ∘ rimArc g n i) (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) t := by
    have := ((contMDiff_incl.comp hsm).contDiff.differentiable (by simp) t).hasFDerivAt
    rwa [e] at this
  have hc : ∀ k : Fin 3, HasDerivAt (fun s => incl (rimArc g n i s) k) 0 t := fun k =>
    ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp t
      hP).hasDerivAt.congr_deriv (by simp)
  have h0 := (hc 0).unique (((hasDerivAt_rimAngle n i t).cos).const_mul (3 * (g : ℝ) + 2))
  have h1 := (hc 1).unique (((hasDerivAt_rimAngle n i t).sin).const_mul (3 * (g : ℝ) + 2))
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 i.pos
  have hw : 0 < (3 * (g : ℝ) + 2) * (π / (2 * n) / 4) := by positivity
  have hs : (3 * (g : ℝ) + 2) * (π / (2 * n) / 4) * Real.sin (rimAngle n i t) = 0 := by
    linear_combination h0
  have hk : (3 * (g : ℝ) + 2) * (π / (2 * n) / 4) * Real.cos (rimAngle n i t) = 0 := by
    linear_combination -h1
  have := Real.sin_sq_add_cos_sq (rimAngle n i t)
  rw [(mul_eq_zero.1 hs).resolve_left hw.ne', (mul_eq_zero.1 hk).resolve_left hw.ne'] at this
  norm_num at this

/-- Points of the rim on the right half of the circle have different angles. -/
theorem rimAngle_eq_of_rimArc_eq {g m n : ℕ} {i : Fin m} {j : Fin n} {t s : ℝ}
    (ht : rimAngle m i t ∈ Icc (-(π / 2)) (π / 2)) (hs : rimAngle n j s ∈ Icc (-(π / 2)) (π / 2))
    (h : rimArc g m i t = rimArc g n j s) : rimAngle m i t = rimAngle n j s := by
  have h1 := congrArg (fun x : Surface g => incl x 1) h
  simp only [rimArc, incl] at h1
  exact Real.injOn_sin ht hs (mul_left_cancel₀ (by positivity : 3 * (g : ℝ) + 2 ≠ 0) h1)

variable {S : ExtendedSurface}

/-- **Any two banded points of a connected surface lie on a wide interval.** -/
theorem exists_isWideInterval [ConnectedSpace S.surface.carrier] (P : BandedPoints S)
    {i₁ i₂ : Fin P.count} (h : i₁ ≠ i₂) : ∃ γ, IsWideInterval P i₁ i₂ γ := by
  have h1 : 1 < P.count := by
    have h1 := i₁.2
    have h2 := i₂.2
    have h3 : (i₁ : ℕ) ≠ i₂ := fun e => h (Fin.ext e)
    omega
  obtain ⟨σ, hσ₁, hσ₂⟩ : ∃ σ : Equiv.Perm (Fin P.count), (σ i₁ : ℕ) = 0 ∧ (σ i₂ : ℕ) = 1 := by
    let a : Fin P.count := ⟨0, by omega⟩
    let b : Fin P.count := ⟨1, h1⟩
    have hx : a ≠ Equiv.swap i₁ a i₂ := fun e => h ((Equiv.swap i₁ a).injective
      ((Equiv.swap_apply_left _ _).trans e))
    refine ⟨(Equiv.swap i₁ a).trans (Equiv.swap (Equiv.swap i₁ a i₂) b), ?_, ?_⟩
    · rw [Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hx (by simp [a, b])]
    · rw [Equiv.trans_apply, Equiv.swap_apply_left]
  have : ConnectedSpace S.surface.toOther.carrier :=
    inferInstanceAs (ConnectedSpace S.surface.carrier)
  obtain ⟨g, e, he⟩ :=
    Canon.StandardSurface.exists_diffeomorph_standardSurface S.surface.toOther
  obtain ⟨e', -, he'⟩ := Canon.StandardSurface.exists_diffeomorph_rimArcs_of_diffeomorph
    S.surface.toOther (γ := fun j => P.interval (σ.symm j)) (fun j => P.contMDiffOn_interval _)
    (fun j => P.mfderivWithin_interval_ne_zero _)
    (fun i j t ht s hs q => (P.interval_injective _ _ t ht s hs q).imp_left fun q =>
      σ.symm.injective q) e he
  let d : S.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g := e'
  have hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t = d.symm (rimArc g P.count (σ i) t) :=
    fun i t ht => by
      have h2 := he' (σ i) t ht
      rw [σ.symm_apply_apply] at h2
      exact (d.symm_apply_apply _).symm.trans (congrArg d.symm h2)
  have hn : (1 : ℝ) < P.count := by exact_mod_cast h1
  have hw : 0 < π / (2 * P.count) := by positivity
  let τ : ℝ → ℝ := fun s => 4 * ((1 + s) / P.count - 1 / 2)
  have hτ : ∀ s, rimAngle 1 0 (τ s) = -(π / 2) + π / (2 * P.count) * (1 + s) := fun s => by
    simp only [rimAngle, τ]
    field_simp
    norm_num
    ring
  have hτ' : ContDiff ℝ ∞ τ := by fun_prop
  have hτd : ∀ s, HasDerivAt τ (4 / P.count) s := fun s =>
    (((((hasDerivAt_id s).const_add 1).div_const _).sub_const _).const_mul 4).congr_deriv (by ring)
  have hmem : ∀ s ∈ Icc (-1 : ℝ) 1, rimAngle 1 0 (τ s) ∈ Icc (-(π / 2)) (π / 2) := fun s hs => by
    have h2 : π / (2 * P.count) * (1 + s) ≤ π / (2 * P.count) * P.count := by
      refine mul_le_mul_of_nonneg_left ?_ hw.le
      have : (2 : ℝ) ≤ P.count := by exact_mod_cast h1
      linarith [hs.2]
    have h3 : π / (2 * P.count) * P.count = π / 2 := by field_simp
    rw [hτ]
    constructor <;> nlinarith [hs.1, hs.2, Real.pi_pos]
  have heq : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s, rimAngle P.count i t = rimAngle 1 0 (τ s) →
      rimArc g P.count i t = rimArc g 1 0 (τ s) := fun i t ht s q =>
    Subtype.ext (by simp only [rimArc, q])
  refine ⟨fun s => d.symm (rimArc g 1 0 (τ s)), ?_, fun s q => ?_, fun s hs s' hs' q => ?_,
    fun t ht => ?_, fun t ht => ?_, fun i hi₁ hi₂ t ht => ?_⟩
  · exact d.symm.contMDiff.comp ((contMDiff_rimArc g 0).comp hτ'.contMDiff)
  · have h2 := (((d.symm.mdifferentiable (by simp) _).hasMFDerivAt.comp s
      (((contMDiff_rimArc g 0).mdifferentiable (by simp) _).hasMFDerivAt.comp s
        (hτd s).hasFDerivAt.hasMFDerivAt)).mfderiv).symm.trans q
    have h3 := (d.symm.mfderivToContinuousLinearEquiv (by simp) _).injective
      ((DFunLike.congr_fun h2 (1 : ℝ)).trans (map_zero _).symm)
    set T := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (rimArc g 1 0) (τ s)
    have h4 : (4 / P.count : ℝ) • T (1 : ℝ) = 0 := (T.map_smul (4 / P.count : ℝ) (1 : ℝ)).symm.trans
      ((congrArg T (mul_comm (4 / P.count : ℝ) 1)).trans h3)
    exact mfderiv_rimArc_ne_zero g 0 (τ s) (ContinuousLinearMap.ext_ring
      ((smul_eq_zero.1 h4).resolve_left (by positivity)))
  · have h2 := rimAngle_eq_of_rimArc_eq (hmem s hs) (hmem s' hs') (d.symm.injective q)
    rw [hτ, hτ] at h2
    exact add_left_cancel (mul_left_cancel₀ hw.ne' (add_left_cancel h2))
  · rw [hd _ t ht, heq _ t ht]
    rw [hτ, rimAngle, hσ₁]
    push_cast
    ring
  · rw [hd _ t ht, heq _ t ht]
    rw [hτ, rimAngle, hσ₂]
    push_cast
    ring
  · rintro ⟨s, hs, q⟩
    rw [hd i t ht] at q
    have h2 := rimAngle_eq_of_rimArc_eq (hmem s hs) (Ioo_subset_Icc_self
      ((Ioo_subset_Ioo_right (by positivity)) (rimAngle_mem (σ i) ht))) (d.symm.injective q)
    rw [hτ, rimAngle] at h2
    have h3 := mul_left_cancel₀ hw.ne' (add_left_cancel h2)
    have h4 : 2 ≤ (σ i : ℕ) := by
      have h5 : (σ i : ℕ) ≠ 0 := fun q => hi₁ (σ.injective (Fin.ext (q.trans hσ₁.symm)))
      have h6 : (σ i : ℕ) ≠ 1 := fun q => hi₂ (σ.injective (Fin.ext (q.trans hσ₂.symm)))
      omega
    have h5 : (2 : ℝ) ≤ (σ i : ℕ) := by exact_mod_cast h4
    linarith [hs.2, ht.1]

end FurtherNotions.GilmerMasbaum
