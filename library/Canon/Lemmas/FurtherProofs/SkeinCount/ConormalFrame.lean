/-
The frame of a shifted conormal.
-/
import Canon.Lemmas.Supplements.KnotLagrangian.TorusDeformation
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalBounds

/-!
# The frame of a shifted conormal

## Main results

* `SkeinCount.IsShiftedConormal.exists_isKnotFrame`: a shifted conormal comes from a frame along
  its knot.
* `SkeinCount.isShiftedConormal_displacedTorus`: frames give shifted conormals.
-/

open ConifoldTransition Real
open scoped ContDiff

noncomputable section

namespace SkeinCount

variable {γ T N N' : ℝ → EuclideanSpace ℝ (Fin 4)}
  {j : ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- **A shifted conormal** comes from a positive frame along its knot. -/
theorem IsShiftedConormal.exists_isKnotFrame (h : IsShiftedConormal γ j) :
    ∃ (T N N' : ℝ → EuclideanSpace ℝ (Fin 4)) (c : ℝ), 0 < c ∧ IsKnotFrame γ T N N' ∧
      (∀ t, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![γ t, T t, N t, N' t]) ∧
      j = displacedTorus γ T N N' c := by
  obtain ⟨hγ, hγp, hi, hj, hp, c, hc, h⟩ := h
  choose T N N' ho hd hT hj' using h
  have hs (v : ℂ) : ContDiff ℝ ∞ fun t => j (t, v) := hj.comp (contDiff_id.prodMk contDiff_const)
  have hT' : T = fun t => c⁻¹ • (j (t, 0)).2 := funext fun t => by simp [hj', hc.ne']
  have hN : N = fun t => (j (t, 1)).2 - (j (t, 0)).2 := funext fun t => by simp [hj']
  have hN' : N' = fun t => (j (t, Complex.I)).2 - (j (t, 0)).2 := funext fun t => by simp [hj']
  refine ⟨T, N, N', c, hc, ?_, hd, funext fun x => hj' x.1 x.2⟩
  exact
    { contDiff_curve := hγ
      contDiff_tangent := hT' ▸ (hs 0).snd.const_smul c⁻¹
      contDiff_normal₁ := hN ▸ (hs 1).snd.sub (hs 0).snd
      contDiff_normal₂ := hN' ▸ (hs Complex.I).snd.sub (hs 0).snd
      periodic_curve := hγp
      periodic_tangent := fun t => by simp only [hT', hp]
      periodic_normal₁ := fun t => by simp only [hN, hp]
      periodic_normal₂ := fun t => by simp only [hN', hp]
      orthonormal := ho
      deriv_eq := fun t => by
        obtain ⟨r, hr, h⟩ := hT t
        have h1 : ‖T t‖ = 1 := (ho t).1 1
        rw [h, norm_smul, h1, mul_one, norm_of_nonneg hr.le]
      deriv_ne_zero := fun t => by
        obtain ⟨r, hr, h⟩ := hT t
        rw [h]
        exact smul_ne_zero hr.ne' ((ho t).ne_zero 1)
      injective := hi }

/-- A positive frame along a knot gives its shifted conormals. -/
theorem isShiftedConormal_displacedTorus (hF : IsKnotFrame γ T N N')
    (hd : ∀ t, 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det ![γ t, T t, N t, N' t])
    {c : ℝ} (hc : 0 < c) : IsShiftedConormal γ (displacedTorus γ T N N' c) :=
  ⟨hF.contDiff_curve, hF.periodic_curve, hF.injective, hF.contDiff_displacedTorus c,
    hF.displacedTorus_periodic c, c, hc, fun t => ⟨T t, N t, N' t, hF.orthonormal t, hd t,
      ⟨_, norm_pos_iff.2 (hF.deriv_ne_zero t), hF.deriv_eq t⟩, fun _ => rfl⟩⟩

/-- The framings that the coordinates of a shifted conormal belong to. -/
theorem exists_displacedTorus_framing_iff (hF : IsKnotFrame γ T N N') (c t : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} :
    (∃ r b : ℝ, 0 < r ∧ x = r • ((displacedTorus γ T N N' c (t, 1)).2 -
      (displacedTorus γ T N N' c (t, 0)).2) + b • deriv γ t) ↔
        ∃ r b : ℝ, 0 < r ∧ x = r • N t + b • T t := by
  have h0 := norm_ne_zero_iff.2 (hF.deriv_ne_zero t)
  have h1 := hF.deriv_eq t
  constructor
  · rintro ⟨r, b, hr, rfl⟩
    refine ⟨r, b * ‖deriv γ t‖, hr, ?_⟩
    rw [mul_smul, ← h1]
    simp [displacedTorus]
  · rintro ⟨r, b, hr, rfl⟩
    refine ⟨r, b * ‖deriv γ t‖⁻¹, hr, ?_⟩
    rw [mul_smul, (eq_inv_smul_iff₀ h0).2 h1.symm]
    simp [displacedTorus]

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} {δ : ℝ} {C : ℕ → ℝ}
  {F : ℝ → ℝ × ℂ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}

/-- The solid tori of a deformation are asymptotic to the cone over the unit conormal. -/
theorem _root_.Supplements.IsTorusDeformation.isAsymptoticToCone
    (h : Supplements.IsTorusDeformation η γ δ C F) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    IsAsymptoticToCone (unitConormal γ) (F u) := by
  obtain ⟨T, N, N', c, hc, hF, -, h0⟩ := h.isShiftedConormal.exists_isKnotFrame
  obtain ⟨hper, himm, hinj⟩ := hF.unitConormalTorus_facts
  obtain ⟨h1, h2, -, -, -⟩ := h.isProperSolidTorus u hu
  refine ⟨F u, fun r => ⟨r, subset_rfl, subset_rfl⟩, 1, one_pos,
    fun x _ => h.mem_cotangentSphere u hu x, fun t v _ => h2 t v, h1.contDiffOn, min δ 1,
    unitConormalTorus γ N N', lt_min h.rate_pos one_pos, hF.contDiff_unitConormalTorus, hper, himm,
    hinj, hF.unitConormalTorus_mem, hF.liouvilleOneForm_unitConormalTorus,
    hF.range_unitConormalTorus, fun k => ?_⟩
  obtain ⟨D, hD0, hD⟩ := (derivBoundOn_deviation hF c k).exists_le fun _ _ => (exp_pos _).le
  have hp : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) :=
    contDiff_fst.prodMk ((Complex.ofRealCLM.contDiff.comp contDiff_snd.snd).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul contDiff_const)).cexp
  have hd := (h1.comp hp).sub ((h.isProperSolidTorus 0 (by simp)).1.comp hp)
  have hA : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
      (F u (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
        F 0 (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))) :=
    hd.fst.prodMk (contDiff_snd.snd.neg.exp.smul hd.snd)
  have hB : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ =>
      exp (-x.2.2) • ((0 : EuclideanSpace ℝ (Fin 4)), c • T x.1) :=
    contDiff_snd.snd.neg.exp.smul
      (contDiff_const.prodMk ((hF.contDiff_tangent.comp contDiff_fst).const_smul c))
  have he : (fun x : ℝ × ℝ × ℝ => liouvilleFlow (-x.2.2)
      (F u (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I))) -
        unitConormalTorus γ N N' (x.1, x.2.1)) =
      (fun x => liouvilleFlow (-x.2.2) (F u (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)) -
        F 0 (x.1, Complex.exp (x.2.2 + x.2.1 * Complex.I)))) +
      fun x => exp (-x.2.2) • ((0 : EuclideanSpace ℝ (Fin 4)), c • T x.1) := funext fun x => by
    have hl (s a b) : liouvilleFlow s (a - b) = liouvilleFlow s a - liouvilleFlow s b := by
      simp [liouvilleFlow, smul_sub]
    rw [Pi.add_apply, ← IsKnotFrame.displacedTorus_deviation (γ := γ) (e₁ := N) (e₂ := N') c x.1
      x.2.1 x.2.2, ← h0, hl, sub_add_sub_cancel]
  refine ⟨|C k| + D, fun θ φ s hs => ?_⟩
  have hs : 0 < s := one_lt_exp_iff.1 hs
  rw [he, iteratedFDeriv_add_apply (hA.of_le (mod_cast le_top)).contDiffAt
    (hB.of_le (mod_cast le_top)).contDiffAt, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((h.norm_le k u hu θ φ s hs.le).trans ?_)
    ((hD k le_rfl _ trivial).trans ?_))
  · exact mul_le_mul (le_abs_self _) (exp_le_exp.2 (by nlinarith [min_le_left δ 1])) (exp_pos _).le
      (abs_nonneg _)
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [min_le_right δ 1])) hD0

end SkeinCount
