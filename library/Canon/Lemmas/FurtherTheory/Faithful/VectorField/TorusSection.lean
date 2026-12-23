/-
Holomorphic families over a complex torus of equivariant one-forms on the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeParameter
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Integral
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Generic
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HarmonicSum

/-!
# Families of one-forms over a complex torus

A unitary character of a cocompact group of transformations of the half-plane, multiplied with the
periods of the phases of a linear family of holomorphic functions, is a family of characters over a
complex vector space, periodic for a lattice.  The one-forms that are equivariant for these
characters, up to exact ones, are a holomorphic vector bundle over the torus.  Its holomorphic
sections, given by holomorphic one-forms, are those whose derivatives `∂̄` in the parameter are
exact; the primitives can be chosen smooth, and are unique.

## Main definitions

* `FurtherTheory.Faithful.IsTorusFamily`: the characters;
* `FurtherTheory.Faithful.IsTorusSection`: the holomorphic sections;
* `FurtherTheory.Faithful.IsTorusPrimitive`: the primitives of the derivatives.

## Main results

* `FurtherTheory.Faithful.IsTorusSection.exists_isTorusPrimitive`;
* `FurtherTheory.Faithful.IsTorusPrimitive.torusDeriv_eq`: the derivatives commute.
-/

open Complex Set Filter Topology Function
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {G : Type*} [Group G] {ι : G →* SL(2, ℝ)}

/-- The half-plane is connected. -/
theorem isPreconnected_upperHalfPlaneSet : IsPreconnected upperHalfPlaneSet :=
  (convex_halfSpace_im_gt 0).isPreconnected

/-- An equivariant function for a non-trivial unitary character that is annihilated by `∂` is
zero. -/
theorem eq_zero_of_dz_eq_zero (h : IsProperCocompact ι) {r : G → ℂ} (hr : ∀ γ, ‖r γ‖ = 1)
    (hr1 : ∃ γ, r γ ≠ 1) {x : ℂ → ℂ} (hx : DifferentiableOn ℝ x upperHalfPlaneSet)
    (hxr : ∀ γ, ∀ z ∈ upperHalfPlaneSet, x (moebius (ι γ) z) = r γ * x z)
    (h0 : ∀ z ∈ upperHalfPlaneSet, dz x z = 0) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : x z = 0 := by
  have hH := isOpen_upperHalfPlaneSet
  set B : ℂ → ℂ := fun w => conj (x w) with hB
  have hBd : DifferentiableOn ℂ B upperHalfPlaneSet := fun w hw => by
    have h1 := hx.differentiableAt (hH.mem_nhds hw)
    refine (differentiableAt_of_wirtingerBar_eq_zero (conjCLE.differentiableAt.comp w h1)
      ?_).differentiableWithinAt
    exact ((wirtinger_conj h1).2.trans (by rw [← dz_eq_wirtinger, h0 w hw, map_zero]))
  obtain ⟨K, hK, hKU, hKc⟩ := h.2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hx.continuousOn.mono hKU)
  have hn : ∀ γ, ∀ w ∈ upperHalfPlaneSet, ‖x (moebius (ι γ) w)‖ = ‖x w‖ := fun γ w hw => by
    rw [hxr γ w hw, norm_mul, hr, one_mul]
  have hder : ∀ w ∈ upperHalfPlaneSet, deriv B w = 0 := fun w hw => by
    refine deriv_eq_zero_of_sum_sq_le (Ξ := Unit) (B := fun _ => B) (C := fun _ _ => 0)
      (M := M ^ 2) hH isPreconnected_upperHalfPlaneSet (fun _ => hBd)
      (fun _ => differentiableOn_const 0) hK hKU (fun y hy => ?_) (fun y hy F => ?_) () hw
    · obtain ⟨γ, hγ⟩ := hKc y hy
      exact ⟨_, hγ, Equiv.refl _, fun _ => by simp [hB, hn γ y hy]⟩
    · have h1 : ‖x y‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM y hy) 2
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
        fun _ _ _ => by positivity).trans ?_
      simpa [hB] using h1
  obtain ⟨γ, hγ⟩ := hr1
  have h1 : B (moebius (ι γ) z) = B z := hH.is_const_of_deriv_eq_zero
    isPreconnected_upperHalfPlaneSet hBd hder (moebius_mem (ι γ) hz) hz
  have h2 : r γ * x z = x z := by
    rw [← hxr γ z hz]
    exact (starRingEnd ℂ).injective h1
  exact (mul_eq_zero.1 (by rw [sub_mul, h2, one_mul, sub_self] : (r γ - 1) * x z = 0)).resolve_left
    (sub_ne_zero.2 hγ)

/-- A unitary character as a representation. -/
def characterRep (r : G →* ℂ) (hr : ∀ γ, ‖r γ‖ = 1) : G →* (ℂ ≃ₗᵢ[ℂ] ℂ) where
  toFun γ :=
    { LinearEquiv.smulOfNeZero ℂ ℂ (r γ) (norm_ne_zero_iff.1 (by rw [hr]; exact one_ne_zero)) with
      norm_map' := fun z => by
        change ‖r γ • z‖ = ‖z‖
        rw [norm_smul, hr, one_mul] }
  map_one' := LinearIsometryEquiv.ext fun z => by
    change r 1 • z = z
    rw [map_one, one_smul]
  map_mul' γ δ := LinearIsometryEquiv.ext fun z => by
    change r (γ * δ) • z = r γ • r δ • z
    rw [map_mul, mul_smul]

theorem characterRep_apply (r : G →* ℂ) (hr : ∀ γ, ‖r γ‖ = 1) (γ : G) (z : ℂ) :
    characterRep r hr γ z = r γ * z := rfl

section Family

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The derivative `∂̄` along `v` of a family of functions, corrected by that of the phase of
`Ω`. -/
def torusDeriv (Ω : V → ℂ → ℂ) (v : V) (f : V → ℂ → ℂ) (a : V) (z : ℂ) : ℂ :=
  cderiv (v, I • v) (fun b => f b z) a + 2 * conj (Ω v z) * f a z

/-- The unitary characters `R a` of a group of transformations of the half-plane form the family
over the complex torus `V / Λ` with the holomorphic functions `Ω a`: the character `R a` is that of
`0` times the periods of the phase of `Ω a`. -/
structure IsTorusFamily (ι : G →* SL(2, ℝ)) (Λ : Submodule ℤ V) (Ω : V → ℂ → ℂ)
    (R : V → G →* ℂ) : Prop where
  norm_eq : ∀ a γ, ‖R a γ‖ = 1
  ne_one : ∀ a, ∃ γ, R a γ ≠ 1
  apply_add : ∀ l ∈ Λ, ∀ a γ, R (a + l) γ = R a γ
  differentiableOn : ∀ v, DifferentiableOn ℂ (Ω v) upperHalfPlaneSet
  map_add : ∀ v w, ∀ z ∈ upperHalfPlaneSet, Ω (v + w) z = Ω v z + Ω w z
  map_smul : ∀ (c : ℂ) v, ∀ z ∈ upperHalfPlaneSet, Ω (c • v) z = c * Ω v z
  apply_moebius : ∀ a γ, ∀ z ∈ upperHalfPlaneSet,
    R a γ * phaseAt (Ω a) z = R 0 γ * phaseAt (Ω a) (moebius (ι γ) z)

/-- A holomorphic section over the torus `V / Λ`, with the constants `ψ` for the periods, of the
bundle of one-forms with the characters `R a` up to exact ones. -/
structure IsTorusSection (ι : G →* SL(2, ℝ)) (Λ : Submodule ℤ V) (Ω : V → ℂ → ℂ)
    (R : V → G →* ℂ) (ψ : V → ℂ) (f : V → ℂ → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ upperHalfPlaneSet)
  differentiableOn : ∀ a, DifferentiableOn ℂ (f a) upperHalfPlaneSet
  apply_moebius : ∀ a γ, ∀ z ∈ upperHalfPlaneSet,
    deriv (moebius (ι γ)) z * f a (moebius (ι γ) z) = R a γ * f a z
  apply_add : ∀ l ∈ Λ, ∀ a, ∀ z ∈ upperHalfPlaneSet, f (a + l) z = ψ l * f a z
  exact : ∀ a v, ∃ e : ℂ → ℂ, ContDiffOn ℝ ∞ e upperHalfPlaneSet ∧
    (∀ γ, ∀ z ∈ upperHalfPlaneSet, e (moebius (ι γ) z) = R a γ * e z) ∧
    ∀ z ∈ upperHalfPlaneSet, torusDeriv Ω v f a z = dz e z

/-- The functions `g` are primitives of the derivative `∂̄` of a section in the direction `v`. -/
structure IsTorusPrimitive (ι : G →* SL(2, ℝ)) (Λ : Submodule ℤ V) (Ω : V → ℂ → ℂ)
    (R : V → G →* ℂ) (ψ : V → ℂ) (f : V → ℂ → ℂ) (v : V) (g : V → ℂ → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ upperHalfPlaneSet)
  apply_moebius : ∀ a γ, ∀ z ∈ upperHalfPlaneSet, g a (moebius (ι γ) z) = R a γ * g a z
  apply_add : ∀ l ∈ Λ, ∀ a, ∀ z ∈ upperHalfPlaneSet, g (a + l) z = ψ l * g a z
  dz_eq : ∀ a, ∀ z ∈ upperHalfPlaneSet, dz (g a) z = torusDeriv Ω v f a z

variable {Λ : Submodule ℤ V} {Ω : V → ℂ → ℂ} {R : V → G →* ℂ} {ψ : V → ℂ} {f g g' : V → ℂ → ℂ}

namespace IsTorusFamily

/-- The value at a point as a linear map. -/
theorem exists_linearMap (T : IsTorusFamily ι Λ Ω R) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ∃ L : V →ₗ[ℂ] ℂ, ∀ a, L a = Ω a z :=
  ⟨{ toFun := fun a => Ω a z
     map_add' := fun v w => T.map_add v w z hz
     map_smul' := fun c v => T.map_smul c v z hz }, fun _ => rfl⟩

variable [FiniteDimensional ℂ V]

/-- The functions of a torus family depend smoothly on the parameter and the point. -/
theorem contDiffOn (T : IsTorusFamily ι Λ Ω R) :
    ContDiffOn ℝ ∞ (uncurry Ω) (univ ×ˢ upperHalfPlaneSet) := by
  set b := Module.finBasis ℂ V
  have h1 : ∀ a, ∀ z ∈ upperHalfPlaneSet, Ω a z = ∑ i, b.coord i a * Ω (b i) z := fun a z hz => by
    obtain ⟨L, hL⟩ := T.exists_linearMap hz
    have h2 := congrArg L (b.sum_repr a)
    rw [map_sum] at h2
    rw [← hL, ← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [_root_.map_smul, smul_eq_mul, hL]; rfl
  refine ContDiffOn.congr (f := fun p : V × ℂ => ∑ i, b.coord i p.1 * Ω (b i) p.2) ?_
    fun p hp => h1 p.1 p.2 hp.2
  refine ContDiffOn.sum fun i _ => ContDiffOn.mul ?_ ?_
  · exact (((b.coord i).toContinuousLinearMap.restrictScalars ℝ).contDiff.comp
      contDiff_fst).contDiffOn
  · refine ContDiffOn.comp (t := upperHalfPlaneSet) ?_ contDiff_snd.contDiffOn fun p hp => hp.2
    exact (((T.differentiableOn (b i)).analyticOnNhd isOpen_upperHalfPlaneSet).contDiffOn
      isOpen_upperHalfPlaneSet.uniqueDiffOn).restrict_scalars ℝ

/-- The phase has derivative `∂̄` zero, corrected by itself. -/
theorem cderiv_phaseAt (T : IsTorusFamily ι Λ Ω R) (v a : V) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℝ (fun b => phaseAt (Ω b) z) a ∧
      cderiv (v, I • v) (fun b => phaseAt (Ω b) z) a =
        -(2 * conj (Ω v z) * phaseAt (Ω a) z) := by
  obtain ⟨L, hL⟩ := T.exists_linearMap hz
  have h1 := (L.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt (x := a)
  have h2 := (h1.sub (conjCLE.toContinuousLinearMap.hasFDerivAt.comp a h1)).cexp
  have h3 : (fun b => phaseAt (Ω b) z) = fun b => cexp (L b - conj (L b)) := funext fun b => by
    rw [phaseAt, hL]
  have h4 : HasFDerivAt (fun b => phaseAt (Ω b) z) _ a := h3 ▸ h2
  refine ⟨h4.differentiableAt, ?_⟩
  rw [cderiv, h4.fderiv, phaseAt, ← hL a, ← hL v]
  simp only [_root_.smul_apply, _root_.sub_apply, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap', comp_apply,
    ContinuousLinearEquiv.coe_coe, conjCLE_apply, smul_eq_mul, _root_.map_smul, map_mul, conj_I]
  linear_combination (cexp (L a - conj (L a)) * (L v + conj (L v))) * I_sq

/-- The characters of a torus family depend smoothly on the parameter. -/
theorem contDiff (T : IsTorusFamily ι Λ Ω R) (γ : G) : ContDiff ℝ ∞ fun a => R a γ := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have h1 : (fun a => R a γ) = fun a =>
      R 0 γ * phaseAt (Ω a) (moebius (ι γ) I) * (phaseAt (Ω a) I)⁻¹ := funext fun a => by
    rw [← T.apply_moebius a γ I hI, mul_inv_cancel_right₀ (phaseAt_ne_zero _ _)]
  have h2 : ∀ z ∈ upperHalfPlaneSet, ContDiff ℝ ∞ fun a => phaseAt (Ω a) z := fun z hz => by
    have h3 : ContDiff ℝ ∞ fun a => Ω a z := contDiffOn_univ.1 (T.contDiffOn.comp
      (f := fun a => (a, z)) (by fun_prop) fun a _ => ⟨trivial, hz⟩)
    exact (h3.sub (conjCLE.contDiff.comp h3)).cexp
  rw [h1]
  exact (contDiff_const.mul (h2 _ (moebius_mem (ι γ) hI))).mul
    ((h2 I hI).inv fun a => phaseAt_ne_zero _ _)

/-- The characters as operators depend smoothly on the parameter. -/
theorem contDiffAt_characterRep (T : IsTorusFamily ι Λ Ω R) (a : V) (γ : G) :
    ContDiffAt ℝ ∞ (fun p => (characterRep (R p) (T.norm_eq p) γ : ℂ →L[ℂ] ℂ)) a := by
  have h1 : (fun p => (characterRep (R p) (T.norm_eq p) γ : ℂ →L[ℂ] ℂ)) =
      fun p => R p γ • (1 : ℂ →L[ℂ] ℂ) := by
    ext
    simp [characterRep_apply]
  rw [h1]
  exact (T.contDiff γ).contDiffAt.fun_smul contDiffAt_const

/-- The corrected derivative of a product with the phase. -/
theorem torusDeriv_phaseAt_mul (T : IsTorusFamily ι Λ Ω R) (v : V) {x : V → ℂ} {a : V} {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) (hx : DifferentiableAt ℝ x a) :
    torusDeriv Ω v (fun b w => phaseAt (Ω b) w * x b) a z =
      phaseAt (Ω a) z * cderiv (v, I • v) x a := by
  obtain ⟨h1, h2⟩ := T.cderiv_phaseAt v a hz
  have h3 := (h1.hasFDerivAt.mul hx.hasFDerivAt).fderiv
  have h4 : cderiv (v, I • v) (fun b => phaseAt (Ω b) z * x b) a =
      phaseAt (Ω a) z * cderiv (v, I • v) x a +
        cderiv (v, I • v) (fun b => phaseAt (Ω b) z) a * x a := by
    refine (congrArg₂ (fun s t => s + I • t) (DFunLike.congr_fun h3 v)
      (DFunLike.congr_fun h3 (I • v))).trans ?_
    simp only [cderiv, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [torusDeriv, h4, h2]
  ring

/-- **The corrected derivative of an equivariant family** is equivariant. -/
theorem torusDeriv_moebius (T : IsTorusFamily ι Λ Ω R) (v : V)
    (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ upperHalfPlaneSet))
    (hgR : ∀ a γ, ∀ z ∈ upperHalfPlaneSet, g a (moebius (ι γ) z) = R a γ * g a z) (a : V) (γ : G)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    torusDeriv Ω v g a (moebius (ι γ) z) = R a γ * torusDeriv Ω v g a z := by
  set x : V → ℂ := fun b => (phaseAt (Ω b) z)⁻¹ * g b z with hx
  have hxd : DifferentiableAt ℝ x a := by
    refine ((T.cderiv_phaseAt v a hz).1.inv (phaseAt_ne_zero _ _)).mul ?_
    exact (hg.comp (f := fun b : V => (b, z)) (s := univ) (by fun_prop) fun b _ =>
      ⟨trivial, hz⟩).contDiffAt univ_mem |>.differentiableAt (by simp)
  have h1 : torusDeriv Ω v g a z = phaseAt (Ω a) z * cderiv (v, I • v) x a := by
    rw [← T.torusDeriv_phaseAt_mul v hz hxd]
    simp only [torusDeriv, hx, mul_inv_cancel_left₀ (phaseAt_ne_zero _ _)]
  have h2 : ∀ b, g b (moebius (ι γ) z) = phaseAt (Ω b) (moebius (ι γ) z) * (R 0 γ * x b) :=
    fun b => by
      have h3 := T.apply_moebius b γ z hz
      rw [hgR b γ z hz, hx, ← mul_assoc, mul_comm (phaseAt _ _) (R 0 γ), ← h3]
      field_simp [phaseAt_ne_zero]
  have h3 : torusDeriv Ω v g a (moebius (ι γ) z) =
      phaseAt (Ω a) (moebius (ι γ) z) * cderiv (v, I • v) (fun b => R 0 γ * x b) a := by
    rw [← T.torusDeriv_phaseAt_mul v (moebius_mem _ hz) (hxd.const_mul _)]
    simp only [torusDeriv, h2]
  rw [h3, h1, show (fun b => R 0 γ * x b) = fun b => R 0 γ • x b from rfl, cderiv_const_smul _ hxd,
    smul_eq_mul, ← mul_assoc, ← mul_assoc, T.apply_moebius a γ z hz, mul_comm (R 0 γ)]

end IsTorusFamily

/-- The derivative `∂` of the restriction to a fibre as a derivative along a complexified vector. -/
theorem dz_eq_cderiv_prod {F : V × ℂ → ℂ} {a : V} {z : ℂ} (hF : DifferentiableAt ℝ F (a, z)) :
    dz (fun w => F (a, w)) z = cderiv ((0, 2⁻¹), (0, -(I / 2))) F (a, z) := by
  have h := cderiv_comp_of_hasFDerivAt (g := fun w => (a, w)) hF (hasFDerivAt_prodMk_right a z)
    ((2⁻¹ : ℂ), -(I / 2))
  refine Eq.trans ?_ h
  simp only [cderiv, fderiv_apply_eq_dz, _root_.map_neg, map_div₀, conj_I, map_inv₀, map_ofNat,
    smul_eq_mul]
  linear_combination (1 / 2 * dz (fun w => F (a, w)) z - 1 / 2 *
    dzbar (fun w => F (a, w)) z) * I_sq

section Smooth

variable (hg : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ upperHalfPlaneSet))

include hg

theorem contDiffAt_of_univ_prod {a : V} {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (uncurry g) (a, z) :=
  hg.contDiffAt ((isOpen_univ.prod isOpen_upperHalfPlaneSet).mem_nhds ⟨mem_univ a, hz⟩)

theorem contDiff_of_univ_prod {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : ContDiff ℝ ∞ fun b => g b z :=
  contDiff_iff_contDiffAt.2 fun a =>
    (contDiffAt_of_univ_prod hg hz).comp (f := fun b => (b, z)) a (by fun_prop)

/-- The derivative `∂` in the plane commutes with derivatives in a parameter. -/
theorem dz_cderiv_comm (ξ : V × V) (a : V) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    dz (fun w => cderiv ξ (fun b => g b w) a) z = cderiv ξ (fun b => dz (g b) z) a := by
  have hd : ∀ b, ∀ w ∈ upperHalfPlaneSet, DifferentiableAt ℝ (uncurry g) (b, w) := fun b w hw =>
    (contDiffAt_of_univ_prod hg hw).differentiableAt (by simp)
  have hs : ∀ ζ, DifferentiableAt ℝ (cderiv ζ (uncurry g)) (a, z) := fun ζ =>
    (contDiffAt_cderiv (contDiffAt_of_univ_prod hg hz)).differentiableAt (by simp)
  have h1 : (fun w => cderiv ξ (fun b => g b w) a) =ᶠ[𝓝 z]
      fun w => cderiv (paramVector ξ) (uncurry g) (a, w) :=
    eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun w hw =>
      (cderiv_paramVector (hd a w hw)).symm
  have h2 : (fun b => cderiv ((0, 2⁻¹), (0, -(I / 2))) (uncurry g) (b, z)) = fun b => dz (g b) z :=
    funext fun b => (dz_eq_cderiv_prod (hd b z hz)).symm
  rw [(dz_congr h1).1, dz_eq_cderiv_prod (hs _), cderiv_comm (contDiffAt_of_univ_prod hg hz),
    cderiv_paramVector (hs _), h2]

/-- The derivative of a smooth family in the parameter is a smooth family. -/
theorem contDiffOn_cderiv_param (ξ : V × V) :
    ContDiffOn ℝ ∞ (uncurry fun a z => cderiv ξ (fun b => g b z) a)
      (univ ×ˢ upperHalfPlaneSet) := by
  refine ContDiffOn.congr (f := cderiv (paramVector ξ) (uncurry g)) (fun p hp =>
    (contDiffAt_cderiv (contDiffAt_of_univ_prod hg hp.2)).contDiffWithinAt) fun p hp => ?_
  exact (cderiv_paramVector ((contDiffAt_of_univ_prod hg hp.2).differentiableAt (by simp))).symm

/-- The corrected derivatives commute. -/
theorem torusDeriv_comm (Ω : V → ℂ → ℂ) (v w a : V) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    torusDeriv Ω v (torusDeriv Ω w g) a z = torusDeriv Ω w (torusDeriv Ω v g) a z := by
  have h1 : ContDiffAt ℝ ∞ (fun b => g b z) a := (contDiff_of_univ_prod hg hz).contDiffAt
  have h2 : DifferentiableAt ℝ (fun b => g b z) a := h1.differentiableAt (by simp)
  have h3 : ∀ v w, torusDeriv Ω v (torusDeriv Ω w g) a z =
      cderiv (v, I • v) (cderiv (w, I • w) fun b => g b z) a +
        2 * conj (Ω w z) * cderiv (v, I • v) (fun b => g b z) a + 2 * conj (Ω v z) *
          (cderiv (w, I • w) (fun b => g b z) a + 2 * conj (Ω w z) * g a z) := fun v w => by
    refine congrArg (· + _) ?_
    rw [← smul_eq_mul, ← cderiv_const_smul _ h2]
    exact cderiv_add ((contDiffAt_cderiv h1).differentiableAt (by simp)) (h2.const_mul _)
  rw [h3, h3, cderiv_comm h1]
  ring

/-- The derivative `∂` of a corrected derivative. -/
theorem IsTorusFamily.dz_torusDeriv (T : IsTorusFamily ι Λ Ω R) (v a : V) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) :
    dz (torusDeriv Ω v g a) z = torusDeriv Ω v (fun b => dz (g b)) a z := by
  have hd : ∀ {F : V → ℂ → ℂ}, ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ upperHalfPlaneSet) →
      DifferentiableAt ℝ (F a) z := fun hF =>
    ((contDiffAt_of_univ_prod hF hz).differentiableAt (by simp)).comp z
      (hasFDerivAt_prodMk_right a z).differentiableAt
  have h1 := hd (contDiffOn_cderiv_param hg (v, I • v))
  have h2 := (T.differentiableOn v).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have h3 : DifferentiableAt ℝ (fun w => conj (Ω v w)) z :=
    conjCLE.differentiableAt.comp z (h2.restrictScalars ℝ)
  have h4 : wirtinger (fun w => 2 * conj (Ω v w)) z = 0 := by
    rw [(wirtinger_const_mul 2 h3).1, (wirtinger_conj (h2.restrictScalars ℝ)).1,
      (wirtinger_of_differentiableAt h2).2, map_zero, mul_zero]
  have h5 := dz_cderiv_comm hg (v, I • v) a hz
  simp only [dz_eq_wirtinger] at h5 ⊢
  have h6 := (wirtinger_mul (h3.const_mul 2) (hd hg)).1
  rw [h4, zero_mul, zero_add] at h6
  exact (wirtinger_add h1 ((h3.const_mul 2).mul (hd hg))).1.trans (congrArg₂ _ h5 h6)

variable [FiniteDimensional ℂ V]

/-- The corrected derivative of a smooth family is a smooth family. -/
theorem IsTorusFamily.contDiffOn_torusDeriv (T : IsTorusFamily ι Λ Ω R) (v : V) :
    ContDiffOn ℝ ∞ (uncurry (torusDeriv Ω v g)) (univ ×ˢ upperHalfPlaneSet) := by
  refine (contDiffOn_cderiv_param hg _).add (ContDiffOn.mul ?_ hg)
  refine contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn ?_)
  exact T.contDiffOn.comp (f := fun p : V × ℂ => (v, p.2)) (by fun_prop) fun p hp =>
    ⟨trivial, hp.2⟩

end Smooth

/-- **The primitives of the derivatives in two directions** have the same derivatives in the other
directions. -/
theorem IsTorusPrimitive.torusDeriv_eq [FiniteDimensional ℂ V] (h : IsProperCocompact ι)
    (T : IsTorusFamily ι Λ Ω R)
    (hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ upperHalfPlaneSet)) {v w : V}
    (hg : IsTorusPrimitive ι Λ Ω R ψ f v g) (hg' : IsTorusPrimitive ι Λ Ω R ψ f w g') (a : V)
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : torusDeriv Ω v g' a z = torusDeriv Ω w g a z := by
  have hd : ∀ {F : V → ℂ → ℂ}, ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ upperHalfPlaneSet) →
      DifferentiableOn ℝ (F a) upperHalfPlaneSet := fun hF z hz =>
    (((contDiffAt_of_univ_prod hF hz).differentiableAt (by simp)).comp z
      (hasFDerivAt_prodMk_right a z).differentiableAt).differentiableWithinAt
  refine sub_eq_zero.1 (eq_zero_of_dz_eq_zero
    (x := fun z => torusDeriv Ω v g' a z - torusDeriv Ω w g a z) h (T.norm_eq a) (T.ne_one a)
    ((hd (T.contDiffOn_torusDeriv hg'.contDiffOn v)).sub
      (hd (T.contDiffOn_torusDeriv hg.contDiffOn w))) (fun γ z hz => ?_) (fun z hz => ?_) hz)
  · rw [T.torusDeriv_moebius v hg'.contDiffOn hg'.apply_moebius a γ hz,
      T.torusDeriv_moebius w hg.contDiffOn hg.apply_moebius a γ hz, mul_sub]
  · have h1 : ∀ {F : V → ℂ → ℂ}, ContDiffOn ℝ ∞ (uncurry F) (univ ×ˢ upperHalfPlaneSet) →
        DifferentiableAt ℝ (F a) z := fun hF =>
      (hd hF).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
    have h2 := h1 (T.contDiffOn_torusDeriv hg'.contDiffOn v)
    have h3 := h1 (T.contDiffOn_torusDeriv hg.contDiffOn w)
    have h4 : ∀ v, torusDeriv Ω v (fun b => dz (g' b)) a z =
        torusDeriv Ω v (torusDeriv Ω w f) a z := fun v => by
      simp only [torusDeriv, hg'.dz_eq _ z hz]
    have h5 : ∀ w, torusDeriv Ω w (fun b => dz (g b)) a z =
        torusDeriv Ω w (torusDeriv Ω v f) a z := fun w => by
      simp only [torusDeriv, hg.dz_eq _ z hz]
    rw [show (fun z => torusDeriv Ω v g' a z - torusDeriv Ω w g a z) =
      torusDeriv Ω v g' a + (-1 : ℂ) • torusDeriv Ω w g a by ext; simp [sub_eq_add_neg],
      (dz_add h2 (h3.const_smul _)).1]
    have h6 : dz ((-1 : ℂ) • torusDeriv Ω w g a) z = (-1 : ℂ) • dz (torusDeriv Ω w g a) z :=
      (dz_const_smul _ h3).1
    rw [h6, T.dz_torusDeriv hg'.contDiffOn v a hz, T.dz_torusDeriv hg.contDiffOn w a hz, h4, h5,
      torusDeriv_comm hf Ω v w a hz]
    simp

end Family

/-- The derivative `∂̄` of a section has smooth primitives. -/
theorem IsTorusSection.exists_isTorusPrimitive {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {Λ : Submodule ℤ V} {Ω : V → ℂ → ℂ} {R : V → G →* ℂ} {ψ : V → ℂ}
    {f : V → ℂ → ℂ} (h : IsProperCocompact ι) (T : IsTorusFamily ι Λ Ω R)
    (hf : IsTorusSection ι Λ Ω R ψ f) (v : V) : ∃ g, IsTorusPrimitive ι Λ Ω R ψ f v g := by
  have hH := isOpen_upperHalfPlaneSet
  choose g hg hgR hgz using fun a => hf.exact a v
  have hbs := T.contDiffOn_torusDeriv hf.contDiffOn v
  let r : V → G →* (ℂ ≃ₗᵢ[ℂ] ℂ) := fun a => characterRep (R a) (T.norm_eq a)
  have hgm : ∀ a, g a ∈ equivariantMaps ι (r a) := fun a =>
    ⟨fun γ z hz => by rw [hgR a γ z hz, Pi.zero_apply, zero_add]; rfl, hg a⟩
  have hrs := T.contDiffAt_characterRep
  have hgs : ContDiffOn ℝ ∞ (uncurry g) (univ ×ˢ upperHalfPlaneSet) := by
    rintro ⟨a, z⟩ ⟨-, hz⟩
    obtain ⟨U, -, w, A, hA⟩ := exists_isFormTrivialisation (ι := fun _ : V => ι) (R := r)
      isOpen_univ (mem_univ a) h (fun _ _ _ _ _ => contDiffAt_const) fun q _ γ => hrs q γ
    refine (hA.contDiffAt (b := torusDeriv Ω v f) h (fun x hx => ?_)
      (hbs.mono (prod_mono_left (subset_univ U))) (fun q _ γ z hz => ?_) (fun q _ => hgm q)
      (fun q _ => ?_) hz).contDiffWithinAt
    · obtain ⟨γ, hγ⟩ := T.ne_one a
      have h1 : (R a γ - 1) * x = 0 := by
        rw [sub_mul, one_mul, sub_eq_zero]
        exact hx γ
      exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hγ)
    · have h1 := ((hgm q).1.dz_moebius ((hgm q).2.of_le (by simp)) γ hz).1
      rwa [← hgz q z hz, ← hgz q _ (moebius_mem _ hz)] at h1
    · exact (differentiableOn_const 0).congr fun z hz => by rw [← hgz q z hz, sub_self]
  refine ⟨g, hgs, hgR, fun l hl a z hz => ?_, fun a z hz => (hgz a z hz).symm⟩
  have hd : ∀ a, DifferentiableOn ℝ (g a) upperHalfPlaneSet := fun a =>
    (hg a).differentiableOn (by simp)
  have hbl : ∀ z ∈ upperHalfPlaneSet,
      torusDeriv Ω v f (a + l) z = ψ l * torusDeriv Ω v f a z := fun z hz => by
    have h1 : cderiv (v, I • v) (fun b => f b z) (a + l) =
        ψ l * cderiv (v, I • v) (fun b => f b z) a := by
      have h2 := (contDiff_of_univ_prod hf.contDiffOn hz).differentiable (by simp) a
      have h3 : (fun b => f (b + l) z) = fun b => ψ l • f b z := funext fun b =>
        hf.apply_add l hl b z hz
      rw [← smul_eq_mul, ← cderiv_const_smul _ h2, ← h3]
      simp only [cderiv, fderiv_comp_add_right (f := fun b => f b z) l]
    rw [torusDeriv, h1, hf.apply_add l hl a z hz, torusDeriv]
    ring
  refine sub_eq_zero.1 (eq_zero_of_dz_eq_zero (r := R a) (x := fun z => g (a + l) z - ψ l * g a z) h
    (T.norm_eq a) (T.ne_one a) ((hd _).sub ((hd a).const_mul _)) (fun γ z hz => ?_)
    (fun z hz => ?_) hz)
  · rw [hgR _ γ z hz, hgR _ γ z hz, T.apply_add l hl]
    ring
  · have h1 := (hd (a + l)).differentiableAt (hH.mem_nhds hz)
    have h2 := (hd a).differentiableAt (hH.mem_nhds hz)
    have h3 : (fun z => g (a + l) z - ψ l * g a z) = g (a + l) + (-ψ l) • g a := by
      ext
      simp [sub_eq_add_neg]
    have h4 : dz ((-ψ l) • g a) z = (-ψ l) • dz (g a) z := (dz_const_smul _ h2).1
    rw [h3, (dz_add h1 (h2.const_smul _)).1, h4, ← hgz _ z hz, ← hgz _ z hz]
    refine (congrArg (· + _) (hbl z hz)).trans ?_
    rw [neg_smul, smul_eq_mul, add_neg_cancel]

end FurtherTheory.Faithful
