/-
Radial coordinates of a tube in the cone over the 3-sphere.
-/
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Knot.TubeCoordinates

/-!
# Radial coordinates of a tube

`radialTube T i (w, z) = (2 - ‖w‖) • T i (arg w, z)` fills the cone over the `i`-th solid torus:
it is the torus itself for `‖w‖ = 1` and lies in the open ball for `1 < ‖w‖`.  For `0 < ‖w‖ < 2`
it is an injective smooth map with bijective differential.

## Main definitions and results

* `Lasagna.radialTube T i`: the map.
* `Lasagna.radialTube_eq_iff`, `Lasagna.contDiffAt_radialTube`,
  `Lasagna.bijective_fderiv_radialTube`: its properties.
-/

open Set Metric Function Filter
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  (T : Knot.Tube L) (i : Fin m)

/-- The point of the cone over the `i`-th solid torus with the radial coordinates `q`. -/
def radialTube (q : ℂ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (2 - ‖q.1‖) • (T i (Complex.arg q.1, q.2) : EuclideanSpace ℝ (Fin 4))

/-- Its domain: `0 < ‖w‖ < 2`. -/
def radialDomain : Set (ℂ × ℂ) := {q | q.1 ≠ 0 ∧ ‖q.1‖ < 2}

theorem isOpen_radialDomain : IsOpen radialDomain :=
  (isOpen_ne.preimage continuous_fst).inter (isOpen_lt continuous_fst.norm continuous_const)

theorem norm_radialTube {q : ℂ × ℂ} (hq : ‖q.1‖ ≤ 2) : ‖radialTube T i q‖ = 2 - ‖q.1‖ := by
  rw [radialTube, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 hq)]

theorem radialTube_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) (z : ℂ) :
    radialTube T i (w, z) = T i (Complex.arg w, z) := by
  norm_num [radialTube, hw]

/-- The radial coordinates are unique. -/
theorem radialTube_eq_iff {j : Fin m} {q q' : ℂ × ℂ} (hq : q ∈ radialDomain)
    (hq' : q' ∈ radialDomain) : radialTube T i q = radialTube T j q' ↔ i = j ∧ q = q' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have hn := congrArg norm h
  rw [norm_radialTube T i hq.2.le, norm_radialTube T j hq'.2.le] at hn
  have hn' : ‖q.1‖ = ‖q'.1‖ := by linarith
  rw [radialTube, radialTube, ← hn'] at h
  have hsmul := smul_right_injective (EuclideanSpace ℝ (Fin 4))
    (sub_ne_zero.2 hq.2.ne' : (2 - ‖q.1‖) ≠ 0) h
  obtain ⟨hij, hz, n, hk⟩ := T.injective (Subtype.ext hsmul)
  refine ⟨hij, Prod.ext ?_ hz⟩
  rw [← Complex.norm_mul_exp_arg_mul_I q.1, ← Complex.norm_mul_exp_arg_mul_I q'.1, ← hn']
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  rw [sub_eq_iff_eq_add'] at hk
  rw [hk]
  push_cast
  ring

variable {T i}

/-- Near a point of the domain the map is given by a branch of the argument. -/
theorem exists_radialTube_eventuallyEq {q : ℂ × ℂ} (hq : q ∈ radialDomain) :
    ∃ A : ℂ → ℝ, ContDiffAt ℝ ∞ A q.1 ∧ (∀ v, fderiv ℝ A q.1 v = (v / q.1).im) ∧
      radialTube T i =ᶠ[𝓝 q]
        fun y => (2 - ‖y.1‖) • (T i (A y.1, y.2) : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨V, A, hV, hqV, -, hA, harg, hd⟩ := Complex.exists_contDiffOn_arg_branch hq.1
  refine ⟨A, hA.contDiffAt (hV.mem_nhds hqV), hd q.1 hqV, ?_⟩
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hV.mem_nhds hqV)] with y hy
  obtain ⟨n, hn⟩ := harg y.1 hy
  have hper : T i (A y.1, y.2) = T i (Complex.arg y.1, y.2) :=
    T.apply_eq_iff.2 ⟨rfl, rfl, n, by linarith⟩
  rw [radialTube, hper]

/-- The map is smooth on its domain. -/
theorem contDiffAt_radialTube {q : ℂ × ℂ} (hq : q ∈ radialDomain) :
    ContDiffAt ℝ ∞ (radialTube T i) q := by
  obtain ⟨A, hA, -, he⟩ := exists_radialTube_eventuallyEq (T := T) (i := i) hq
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  exact (contDiffAt_const.sub ((contDiffAt_norm ℝ hq.1).comp q contDiffAt_fst)).smul
    ((T.contDiff_coe i).contDiffAt.comp (f := fun y : ℂ × ℂ => (A y.1, y.2)) q
      ((hA.comp q contDiffAt_fst).prodMk contDiffAt_snd))

/-- The differential is bijective on the domain. -/
theorem bijective_fderiv_radialTube {q : ℂ × ℂ} (hq : q ∈ radialDomain) :
    Bijective (fderiv ℝ (radialTube T i) q) := by
  obtain ⟨A, hA, hd, he⟩ := exists_radialTube_eventuallyEq (T := T) (i := i) hq
  rw [he.fderiv_eq]
  set F := fun p : ℝ × ℂ => (T i p : EuclideanSpace ℝ (Fin 4)) with hF
  set y := (A q.1, q.2)
  have hn : HasFDerivAt (fun w : ℂ × ℂ => ‖w.1‖)
      ((‖q.1‖⁻¹ • innerSL ℝ q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) q := by
    have h := ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).norm_sq).sqrt
      (by simpa using pow_ne_zero 2 (norm_ne_zero_iff.2 hq.1))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun y => ?_)
    simp [field]
  have hy : HasFDerivAt (fun w : ℂ × ℂ => (A w.1, w.2))
      (((fderiv ℝ A q.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) q :=
    ((hA.differentiableAt (by simp)).hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hTd : HasFDerivAt F (fderiv ℝ F y) y :=
    ((T.contDiff_coe i).differentiable (by simp) y).hasFDerivAt
  have h := (hn.const_sub 2).smul (hTd.comp q hy)
  rw [show (fun w : ℂ × ℂ => (2 - ‖w.1‖) • (T i (A w.1, w.2) : EuclideanSpace ℝ (Fin 4))) =
    ((fun w : ℂ × ℂ => 2 - ‖w.1‖) • (F ∘ fun w : ℂ × ℂ => (A w.1, w.2))) from rfl, h.fderiv]
  suffices hinj : _ from ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])).1 hinj⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  -- radial and tangential parts
  have hR : (2 - ‖q.1‖) ≠ 0 := sub_ne_zero.2 hq.2.ne'
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, neg_apply,
    ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
    smul_eq_mul, hd] at hv
  set ℓ := ‖q.1‖⁻¹ * ⟪q.1, v.1⟫_ℝ with hℓ
  have hℓ0 : ℓ = 0 := by
    have h1 := congrArg (fun x => ⟪F y, x⟫_ℝ) hv
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, hF] at h1
    rw [T.inner_coe_fderiv_coe i, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere] at h1
    linarith
  have hℓ' : ‖q.1‖⁻¹ * ⟪q.1, v.1⟫_ℝ = 0 := hℓ0
  rw [hℓ0, neg_zero, zero_smul, add_zero, smul_eq_zero] at hv
  have hv' := (map_eq_zero_iff _ (T.fderiv_coe_injective i y)).1 (hv.resolve_left hR)
  obtain ⟨him, hv2⟩ := Prod.ext_iff.1 hv'
  refine Prod.ext ?_ hv2
  have hre : (v.1 / q.1).re = 0 := by
    have h2 : ⟪q.1, v.1⟫_ℝ = 0 := (mul_eq_zero.1 hℓ').resolve_left
      (inv_ne_zero (norm_ne_zero_iff.2 hq.1))
    rw [Complex.inner] at h2
    rw [Complex.div_re]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at h2
    field_simp [Complex.normSq_eq_zero.not.2 hq.1]
    linarith
  have h0 : v.1 / q.1 = 0 := Complex.ext hre him
  simpa [div_eq_zero_iff, hq.1] using h0

end Lasagna

end
