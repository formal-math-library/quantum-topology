/-
General position of the heights of points in the plane.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.GeneralPosition
import Canon.Lemmas.FoamCategories.SpaceFoam.Reading

/-!
# General position of heights

The points of the plane are moved up and down by polynomials of degree three in their real parts.
For almost all polynomials the extrema of curves become nondegenerate, the curves are not horizontal
at their crossings, and extrema and crossings have different heights.

## Main definitions

* `FoamCat.SpaceFoam.cubic`: the polynomials.
* `FoamCat.SpaceFoam.IsSystem`: the equations of extrema and crossings.

## Main results

* `FoamCat.SpaceFoam.ae_surjective_of_isSystem`: nondegenerate extrema.
* `FoamCat.SpaceFoam.ae_shearDx_ne_zero`: curves are not horizontal at their crossings.
* `FoamCat.SpaceFoam.ae_eq_of_shearHeight_eq`: different heights.
-/

open Set Filter MeasureTheory
open scoped ContDiff

noncomputable section

namespace FoamCat.SpaceFoam

/-- The value at `x` of the polynomial with the coefficients `c`. -/
def cubic (c : Fin 4 → ℝ) (x : ℝ) : ℝ := c 0 + c 1 * x + c 2 * x ^ 2 + c 3 * x ^ 3

/-- The derivative at `x` of the polynomial with the coefficients `c`. -/
def cubicDeriv (c : Fin 4 → ℝ) (x : ℝ) : ℝ := c 1 + 2 * c 2 * x + 3 * c 3 * x ^ 2

theorem hasDerivAt_cubic (c : Fin 4 → ℝ) (x : ℝ) : HasDerivAt (cubic c) (cubicDeriv c x) x := by
  refine (((((hasDerivAt_id x).const_mul (c 1)).const_add (c 0)).add
    ((hasDerivAt_pow 2 x).const_mul (c 2))).add
      ((hasDerivAt_pow 3 x).const_mul (c 3))).congr_deriv ?_
  simp only [cubicDeriv]
  push_cast
  ring

/-- There is a polynomial with given values and derivatives at two points. -/
theorem exists_cubic {x y : ℝ} (h : x ≠ y) (a a' b b' : ℝ) :
    ∃ c, cubic c x = a ∧ cubicDeriv c x = a' ∧ cubic c y = b ∧ cubicDeriv c y = b' := by
  have hd : y - x ≠ 0 := sub_ne_zero.2 h.symm
  let e := (b - a - a' * (y - x)) / (y - x) ^ 2
  let f := (b' - a' - 2 * e * (y - x)) / (y - x) ^ 2
  have he : e * (y - x) ^ 2 = b - a - a' * (y - x) := div_mul_cancel₀ _ (pow_ne_zero 2 hd)
  have hf : f * (y - x) ^ 2 = b' - a' - 2 * e * (y - x) := div_mul_cancel₀ _ (pow_ne_zero 2 hd)
  refine ⟨![a - a' * x + e * x ^ 2 - f * x ^ 2 * y, a' - 2 * e * x + f * (x ^ 2 + 2 * x * y),
    e - f * (2 * x + y), f], ?_, ?_, ?_, ?_⟩ <;>
    simp only [cubic, cubicDeriv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · ring
  · ring
  · linear_combination he
  · linear_combination hf

/-- The polynomial with a given derivative at a point. -/
theorem exists_cubicDeriv (x a : ℝ) : ∃ c, cubicDeriv c x = a :=
  (exists_cubic (ne_of_lt (lt_add_one x)) 0 a 0 0).imp fun _ h => h.2.1

/-- A derivative in a direction in which the values change linearly. -/
theorem fderiv_apply_of_line {X L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {F : X → L} {z δ : X} {v : L}
    (hF : DifferentiableAt ℝ F z) (h : ∀ ε : ℝ, F (z + ε • δ) = F z + ε • v) :
    fderiv ℝ F z δ = v := by
  rw [← hF.lineDeriv_eq_fderiv, lineDeriv, funext h]
  simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (F z)).deriv

/-! ### Equations of extrema and crossings -/

variable {f g : ℂ → ℝ}

/-- The derivative from left to right of a function `f` that is moved by polynomials. -/
def shearDx (f : ℂ → ℝ) (q : (Fin 4 → ℝ) × ℂ) : ℝ := dx f q.2 + cubicDeriv q.1 q.2.re * dt f q.2

theorem contDiff_cubic : ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × ℂ => cubic q.1 q.2.re := by
  have h : ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × ℂ => q.2.re :=
    Complex.reCLM.contDiff.comp contDiff_snd
  have h' : ∀ i, ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × ℂ => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  exact (((h' 0).add ((h' 1).mul h)).add ((h' 2).mul (h.pow 2))).add ((h' 3).mul (h.pow 3))

theorem contDiff_cubicDeriv : ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × ℂ => cubicDeriv q.1 q.2.re := by
  have h : ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × ℂ => q.2.re :=
    Complex.reCLM.contDiff.comp contDiff_snd
  have h' : ∀ i, ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × ℂ => q.1 i := fun i =>
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  exact ((h' 1).add ((contDiff_const.mul (h' 2)).mul h)).add
    ((contDiff_const.mul (h' 3)).mul (h.pow 2))

theorem contDiff_shearDx (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (shearDx f) :=
  ((contDiff_dx hf).comp contDiff_snd).add
    (contDiff_cubicDeriv.mul ((contDiff_dt hf).comp contDiff_snd))

theorem fderiv_shearDx (hf : ContDiff ℝ ∞ f) (q δ : (Fin 4 → ℝ) × ℂ) :
    fderiv ℝ (shearDx f) q δ =
      cubicDeriv δ.1 q.2.re * dt f q.2 + fderiv ℝ (shearDx f) q (0, δ.2) := by
  have h : δ = (δ.1, 0) + (0, δ.2) := by simp
  conv_lhs => rw [h, map_add]
  rw [fderiv_apply_of_line ((contDiff_shearDx hf).differentiable (by simp) q) fun ε => ?_]
  simp only [shearDx, cubicDeriv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Two equations for a point of the plane and a polynomial. At a solution their values change in
any prescribed way when the point moves and the derivative of the polynomial there changes. -/
def IsSystem (S : (Fin 4 → ℝ) × ℂ → ℝ × ℝ) : Prop :=
  ContDiff ℝ ∞ S ∧ ∀ q, S q = 0 → ∀ v, ∃ w a, ∀ δ, cubicDeriv δ q.2.re = a → fderiv ℝ S q (δ, w) = v

theorem hasFDerivAt_comp_snd (hf : ContDiff ℝ ∞ f) (q : (Fin 4 → ℝ) × ℂ) :
    HasFDerivAt (fun q : (Fin 4 → ℝ) × ℂ => f q.2)
      ((fderiv ℝ f q.2).comp (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) ℂ)) q :=
  (hf.differentiable (by simp) q.2).hasFDerivAt.comp q hasFDerivAt_snd

theorem isSystem_extremum (hf : ContDiff ℝ ∞ f) (h : ∀ z, f z = 0 → fderiv ℝ f z ≠ 0) :
    IsSystem fun q => (f q.2, shearDx f q) := by
  refine ⟨(hf.comp contDiff_snd).prodMk (contDiff_shearDx hf), fun q hq v => ?_⟩
  obtain ⟨h0, h1⟩ := Prod.ext_iff.1 hq
  have h2 : dt f q.2 ≠ 0 := fun h2 =>
    h q.2 h0 (fderiv_eq_zero_iff.2 ⟨by simpa [shearDx, h2] using h1, h2⟩)
  refine ⟨⟨0, v.1 / dt f q.2⟩,
    (v.2 - fderiv ℝ (shearDx f) q (0, ⟨0, v.1 / dt f q.2⟩)) / dt f q.2, fun δ hδ => ?_⟩
  rw [((hasFDerivAt_comp_snd hf q).prodMk
    ((contDiff_shearDx hf).differentiable (by simp) q).hasFDerivAt).fderiv]
  refine Prod.ext ?_ ?_
  · change fderiv ℝ f q.2 ⟨0, v.1 / dt f q.2⟩ = v.1
    rw [apply_eq_re_im, zero_mul, zero_add]
    exact div_mul_cancel₀ _ h2
  · change fderiv ℝ (shearDx f) q (δ, ⟨0, v.1 / dt f q.2⟩) = v.2
    rw [fderiv_shearDx hf, hδ, div_mul_cancel₀ _ h2, sub_add_cancel]

theorem exists_apply_eq {f g : ℂ →L[ℝ] ℝ} (h : f 1 * g Complex.I ≠ f Complex.I * g 1) (a b : ℝ) :
    ∃ w, f w = a ∧ g w = b := by
  have hd : f 1 * g Complex.I - f Complex.I * g 1 ≠ 0 := sub_ne_zero.2 h
  refine ⟨⟨(a * g Complex.I - b * f Complex.I) / (f 1 * g Complex.I - f Complex.I * g 1),
    (b * f 1 - a * g 1) / (f 1 * g Complex.I - f Complex.I * g 1)⟩, ?_, ?_⟩ <;>
    rw [apply_eq_re_im, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd] <;> ring

theorem isSystem_crossing (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ z, f z = 0 → g z = 0 → dx f z * dt g z ≠ dt f z * dx g z) :
    IsSystem fun q => (f q.2, g q.2) := by
  refine ⟨(hf.comp contDiff_snd).prodMk (hg.comp contDiff_snd), fun q hq v => ?_⟩
  obtain ⟨h0, h1⟩ := Prod.ext_iff.1 hq
  obtain ⟨w, hw, hw'⟩ := exists_apply_eq (h q.2 h0 h1) v.1 v.2
  refine ⟨w, 0, fun δ _ => ?_⟩
  rw [((hasFDerivAt_comp_snd hf q).prodMk (hasFDerivAt_comp_snd hg q)).fderiv]
  exact Prod.ext hw hw'

/-! ### Almost all polynomials -/

variable {S S' : (Fin 4 → ℝ) × ℂ → ℝ × ℝ}

/-- The solutions of a system are nondegenerate for almost all polynomials. -/
theorem ae_surjective_of_isSystem (hS : IsSystem S) : ∀ᵐ c : Fin 4 → ℝ, ∀ z, S (c, z) = 0 →
    Function.Surjective (fderiv ℝ (fun z => S (c, z)) z) := by
  have h := KnotContact.ae_surjective_fderiv (μ := volume) isOpen_univ hS.1.contDiffOn
    fun q _ hq v => by
      obtain ⟨w, a, h⟩ := hS.2 q hq v
      obtain ⟨δ, hδ⟩ := exists_cubicDeriv q.2.re a
      exact ⟨(δ, w), h δ hδ⟩
  exact h.mono fun c hc z hz => hc z (mem_univ _) hz

/-- Curves are not horizontal at their crossings for almost all polynomials. -/
theorem ae_shearDx_ne_zero (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : ∀ z, f z = 0 → g z = 0 → dx f z * dt g z ≠ dt f z * dx g z) :
    ∀ᵐ c : Fin 4 → ℝ, ∀ z, f z = 0 → g z = 0 → shearDx f (c, z) ≠ 0 := by
  have hF : ContDiff ℝ ∞ fun q : (Fin 4 → ℝ) × ℂ => ((f q.2, g q.2), shearDx f q) :=
    ((hf.comp contDiff_snd).prodMk (hg.comp contDiff_snd)).prodMk (contDiff_shearDx hf)
  have h1 := KnotContact.ae_ne_zero (μ := volume) isOpen_univ hF.contDiffOn (fun q _ hq v => by
    obtain ⟨hq', h2⟩ := Prod.ext_iff.1 hq
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 hq'
    have h3 : dt f q.2 ≠ 0 := fun h3 => h q.2 h0 h1 (by
      have h4 : dx f q.2 = 0 := by simpa [shearDx, h3] using h2
      rw [h3, h4, zero_mul, zero_mul])
    obtain ⟨w, hw, hw'⟩ := exists_apply_eq (h q.2 h0 h1) v.1.1 v.1.2
    obtain ⟨δ, hδ⟩ := exists_cubicDeriv q.2.re
      ((v.2 - fderiv ℝ (shearDx f) q (0, w)) / dt f q.2)
    refine ⟨(δ, w), ?_⟩
    rw [(((hasFDerivAt_comp_snd hf q).prodMk (hasFDerivAt_comp_snd hg q)).prodMk
      ((contDiff_shearDx hf).differentiable (by simp) q).hasFDerivAt).fderiv]
    refine Prod.ext (Prod.ext hw hw') ?_
    change fderiv ℝ (shearDx f) q (δ, w) = v.2
    rw [fderiv_shearDx hf, hδ, div_mul_cancel₀ _ h3, sub_add_cancel]) (by simp)
  exact h1.mono fun c hc z h0 h0' h2 => hc z (mem_univ _)
    (Prod.ext (Prod.ext h0 h0') h2)

/-- The height of the point that is moved to the point `q.2`. -/
def shearHeight (q : (Fin 4 → ℝ) × ℂ) : ℝ := q.2.im - cubic q.1 q.2.re

theorem contDiff_shearHeight : ContDiff ℝ ∞ shearHeight :=
  (Complex.imCLM.contDiff.comp contDiff_snd).sub contDiff_cubic

theorem fderiv_shearHeight (q δ : (Fin 4 → ℝ) × ℂ) :
    fderiv ℝ shearHeight q δ = fderiv ℝ shearHeight q (0, δ.2) - cubic δ.1 q.2.re := by
  have h : δ = (0, δ.2) + (δ.1, 0) := by simp
  conv_lhs => rw [h, map_add]
  rw [sub_eq_add_neg, fderiv_apply_of_line (δ := (δ.1, 0)) (v := -cubic δ.1 q.2.re)
    (contDiff_shearHeight.differentiable (by simp) q) fun ε => ?_]
  simp only [shearHeight, cubic, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The solutions of two systems have different heights for almost all polynomials. -/
theorem ae_eq_of_shearHeight_eq (hS : IsSystem S) (hS' : IsSystem S') :
    ∀ᵐ c : Fin 4 → ℝ, ∀ z z', S (c, z) = 0 → S' (c, z') = 0 →
      shearHeight (c, z) = shearHeight (c, z') → z = z' := by
  let p : (Fin 4 → ℝ) × ℂ × ℂ →L[ℝ] (Fin 4 → ℝ) × ℂ :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))
  let p' : (Fin 4 → ℝ) × ℂ × ℂ →L[ℝ] (Fin 4 → ℝ) × ℂ :=
    (ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))
  have hF : ContDiff ℝ ∞ fun q => ((S (p q), S' (p' q)), shearHeight (p q) - shearHeight (p' q)) :=
    ((hS.1.comp p.contDiff).prodMk (hS'.1.comp p'.contDiff)).prodMk
      ((contDiff_shearHeight.comp p.contDiff).sub (contDiff_shearHeight.comp p'.contDiff))
  have hU : IsOpen {q : (Fin 4 → ℝ) × ℂ × ℂ | q.2.1.re ≠ q.2.2.re} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h1 := KnotContact.ae_ne_zero (μ := volume) hU hF.contDiffOn (fun q hqU hq v => by
    obtain ⟨hq', -⟩ := Prod.ext_iff.1 hq
    obtain ⟨h0, h1⟩ := Prod.ext_iff.1 hq'
    obtain ⟨w, a, hw⟩ := hS.2 _ h0 v.1.1
    obtain ⟨w', a', hw'⟩ := hS'.2 _ h1 v.1.2
    obtain ⟨δ, hδ1, hδ2, hδ3, hδ4⟩ := exists_cubic hqU
      (fderiv ℝ shearHeight (p q) (0, w) - fderiv ℝ shearHeight (p' q) (0, w') - v.2) a 0 a'
    refine ⟨(δ, w, w'), ?_⟩
    have hd := ((((hS.1.differentiable (by simp) _).hasFDerivAt.comp q p.hasFDerivAt).prodMk
      ((hS'.1.differentiable (by simp) _).hasFDerivAt.comp q p'.hasFDerivAt)).prodMk
      (((contDiff_shearHeight.differentiable (by simp) _).hasFDerivAt.comp q p.hasFDerivAt).sub
      ((contDiff_shearHeight.differentiable (by simp) _).hasFDerivAt.comp q p'.hasFDerivAt)))
    refine (DFunLike.congr_fun hd.fderiv _).trans (Prod.ext (Prod.ext (hw δ hδ2) (hw' δ hδ4)) ?_)
    change fderiv ℝ shearHeight (p q) (δ, w) - fderiv ℝ shearHeight (p' q) (δ, w') = v.2
    rw [fderiv_shearHeight (p q) (δ, w), fderiv_shearHeight (p' q) (δ, w')]
    change _ - cubic δ q.2.1.re - (_ - cubic δ q.2.2.re) = v.2
    rw [hδ1, hδ3]
    ring) (by simp [Complex.finrank_real_complex])
  refine h1.mono fun c hc z z' h0 h0' hh => ?_
  by_contra hne
  refine hc (z, z') (fun hre => hne (Complex.ext hre ?_))
    (Prod.ext (Prod.ext h0 h0') (sub_eq_zero.2 hh))
  have hh' : z.im - cubic c z.re = z'.im - cubic c z'.re := hh
  rw [show z.re = z'.re from hre] at hh'
  exact sub_left_injective hh'

end FoamCat.SpaceFoam
