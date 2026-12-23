/-
Totally real boundary conditions at the ends of chords are Lagrangian.
-/
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.KnotContact.FramedCapping
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.FurtherProofs.KnotContact.Data
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Totally real boundary conditions are Lagrangian

A smooth family of totally real frames of `ℂ³` is orthonormal for a smooth family of hermitian
forms.  Their imaginary parts are compatible with `i` and vanish on the real spans of the frames.
Such forms are convex, so far out, where the frames are those of the cone over the unit conormal
lift at the ends of a chord, the family may be joined to `d(p dq)`.

## Main results

* `FurtherNotions.ConormalCaps.liouvillePairing_apply_apply`: a cylindrical structure is compatible with
  `d(p dq)`.
* `FurtherNotions.ConormalCaps.liouvillePairing_coneFrame`: the cone is Lagrangian.
* `FurtherNotions.ConormalCaps.exists_forms`: the forms.
* `FurtherNotions.ConormalCaps.isLagrangianFrame`: a totally real subspace is Lagrangian.
* `FurtherNotions.ConormalCaps.framedCapping`: a capping operator from a totally real boundary
  condition.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace FurtherNotions.ConormalCaps

open KnotContact ConormalCone

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {x : Phase}

/-- A cylindrical structure is compatible with `d(p dq)`. -/
theorem liouvillePairing_apply_apply (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (v w : Phase) :
    liouvillePairing (J x v) (J x w) = liouvillePairing v w := by
  have hr : 0 < ‖x.2‖ := norm_pos_iff.2 hx
  have hqq : ⟪x.2, x.2⟫ = ‖x.2‖ ^ 2 := real_inner_self_eq_norm_sq x.2
  have hJ0 : J x (0, x.2) = (‖x.2‖⁻¹ • x.2, 0) := hJ.apply_radial x hx
  have hJ1 : J x (x.2, 0) = -(‖x.2‖ • ((0, x.2) : Phase)) := by
    have h1 : ((x.2, 0) : Phase) = ‖x.2‖ • J x (0, x.2) := by
      rw [hJ0, Prod.smul_mk, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_zero]
    rw [h1, map_smul, hJ.apply_apply x hx, smul_neg]
  -- each vector is the sum of one in the contact plane and of multiples of two others
  have key (v : Phase) : ∃ u ∈ contactSpace x, ∃ a b : ℝ,
      v = u + b • ((x.2, 0) : Phase) + a • ((0, x.2) : Phase) := by
    refine ⟨(v.1 - (⟪x.2, v.1⟫ / ‖x.2‖ ^ 2) • x.2, v.2 - (⟪x.2, v.2⟫ / ‖x.2‖ ^ 2) • x.2),
      ⟨?_, ?_⟩, ⟪x.2, v.2⟫ / ‖x.2‖ ^ 2, ⟪x.2, v.1⟫ / ‖x.2‖ ^ 2, ?_⟩
    · rw [inner_sub_right, real_inner_smul_right, hqq, div_mul_cancel₀ _ (by positivity), sub_self]
    · rw [inner_sub_right, real_inner_smul_right, hqq, div_mul_cancel₀ _ (by positivity), sub_self]
    · ext <;> simp
  obtain ⟨u, hu, a, b, rfl⟩ := key v
  obtain ⟨u', hu', a', b', rfl⟩ := key w
  have h1 := hJ.pairing_map x hx u hu u' hu'
  obtain ⟨h2, h3⟩ := hJ.mapsTo_contact x hx u hu
  obtain ⟨h2', h3'⟩ := hJ.mapsTo_contact x hx u' hu'
  obtain ⟨h4, h5⟩ := hu
  obtain ⟨h4', h5'⟩ := hu'
  simp only [liouvillePairing] at h1
  simp only [map_add, map_smul, hJ0, hJ1, liouvillePairing, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Prod.fst_neg, Prod.snd_neg, smul_zero, neg_zero, add_zero,
    inner_add_left, inner_add_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
    real_inner_smul_right, hqq, h2, h2', h4, h4', real_inner_comm x.2, h3, h3', h5, h5']
  field_simp
  linear_combination ‖x.2‖ * h1

/-- **The cone over the unit conormal lift is Lagrangian**: `d(p dq)` vanishes on its frame. -/
theorem liouvillePairing_coneFrame (hx : x ∈ conormalCone K) (v w : Fin 3 → ℝ) :
    liouvillePairing (coneFrame K x v) (coneFrame K x w) = 0 := by
  obtain ⟨-, s, hs, h⟩ := id hx
  have hd := (deriv_parameter K s).1
  rw [hs] at hd
  have hc (a : ℝ) : ⟪cross (a • deriv (K 0) s) x.2, deriv (K 0) s⟫ = 0 := by
    rw [real_inner_comm]
    simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  simp only [liouvillePairing, coneFrame_eq hx, hd, Fin.sum_univ_three, add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_zero, add_zero, inner_add_left, real_inner_smul_left, real_inner_smul_right, hc, h]
  ring

/-- The complex frame of a cylindrical structure is complex linear. -/
theorem complexFrame_smul_I (hJ : IsCylindrical J) (hx : x.2 ≠ 0) (v : Vec) :
    complexFrame J x (Complex.I • v) = J x (complexFrame J x v) := by
  have h1 : horizontalRe (Complex.I • v) = -horizontalIm v := by
    refine Prod.ext ?_ ?_ <;> ext i <;> simp [horizontalRe, horizontalIm]
  have h2 : horizontalIm (Complex.I • v) = horizontalRe v := by
    refine Prod.ext ?_ ?_ <;> ext i <;> simp [horizontalRe, horizontalIm]
  simp only [complexFrame, add_apply, ContinuousLinearMap.comp_apply, h1, h2, map_add,
    hJ.apply_apply x hx]
  rw [add_comm]

/-- The complex frame of a cylindrical structure is invertible. -/
theorem bijective_complexFrame (hJ : IsCylindrical J) (hx : x.2 ≠ 0) :
    Function.Bijective (complexFrame J x) := by
  have h : Function.Injective (complexFrame J x) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : J x (horizontalIm v) = -horizontalRe v := (neg_eq_of_add_eq_zero_right hv).symm
    have h2 : horizontalIm v = 0 := by
      by_contra hne
      have h3 := hJ.liouvillePairing_pos hx hne
      rw [h1] at h3
      simp [liouvillePairing, horizontalRe, horizontalIm] at h3
    have h4 : horizontalRe v = 0 := by
      rw [h2, map_zero] at h1
      exact neg_eq_zero.1 h1.symm
    ext i
    exact Complex.ext (by simpa [horizontalRe] using congrArg (fun y : Phase => y.1 i) h4)
      (by simpa [horizontalIm] using congrArg (fun y : Phase => y.1 i) h2)
  refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (complexFrame J x).toLinearMap) ?_).1 h⟩
  rw [Module.finrank_pi_fintype, Module.finrank_prod, finrank_euclideanSpace_fin]
  simp [Complex.finrank_real_complex]

/-- The form `dp ∧ dq` as a bilinear map. -/
def pairingMap : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (.snd ℝ Space Space) (.fst ℝ Space Space) -
    (innerSL ℝ).bilinearComp (.fst ℝ Space Space) (.snd ℝ Space Space)

theorem pairingMap_apply (v w : Phase) : pairingMap v w = liouvillePairing v w := by
  simp [pairingMap, liouvillePairing, real_inner_comm]

/-- The standard symplectic form of `ℂ³`. -/
def standardForm : Vec →L[ℝ] Vec →L[ℝ] ℝ :=
  ∑ i, ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (Complex.reCLM.comp (.proj i))
      (Complex.imCLM.comp (.proj i)) -
    (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (Complex.imCLM.comp (.proj i))
      (Complex.reCLM.comp (.proj i)))

theorem standardForm_apply (v w : Vec) :
    standardForm v w = ∑ i, ((v i).re * (w i).im - (v i).im * (w i).re) := by
  simp [standardForm]

/-- The complex linear extension of a map on `ℝ³`. -/
def extension (A : (Fin 3 → ℝ) →L[ℝ] Vec) : Vec →L[ℝ] Vec :=
  ∑ i, ((ContinuousLinearMap.proj i : Vec →L[ℂ] ℂ).smulRight (A (Pi.single i 1))).restrictScalars ℝ

section

variable {A : (Fin 3 → ℝ) →L[ℝ] Vec}

theorem extension_apply (v : Vec) : extension A v = ∑ i, v i • A (Pi.single i 1) := by
  simp [extension]

theorem extension_ofReal (e : Fin 3 → ℝ) : extension A (fun i => (e i : ℂ)) = A e := by
  conv_rhs => rw [pi_eq_sum_univ' e, map_sum]
  rw [extension_apply]
  exact Finset.sum_congr rfl fun i _ => (map_smul A (e i) _).symm

theorem isInvertible_extension (hA : LinearIndependent ℂ fun i => A (Pi.single i 1)) :
    (extension A).IsInvertible := by
  have h : Function.Injective (extension A) := (injective_iff_map_eq_zero _).2 fun v hv =>
    funext (Fintype.linearIndependent_iff.1 hA v ((extension_apply v).symm.trans hv))
  exact ⟨(LinearEquiv.ofInjectiveEndo (extension A).toLinearMap h).toContinuousLinearEquiv, rfl⟩

/-- The symplectic form of the hermitian form for which the frame `A` is orthonormal. -/
def hermitianForm (A : (Fin 3 → ℝ) →L[ℝ] Vec) : Vec →L[ℝ] Vec →L[ℝ] ℝ :=
  standardForm.bilinearComp (extension A).inverse (extension A).inverse

theorem hermitianForm_extension (hA : LinearIndependent ℂ fun i => A (Pi.single i 1)) (v w : Vec) :
    hermitianForm A (extension A v) (extension A w) = standardForm v w := by
  have h := isInvertible_extension hA
  simp [hermitianForm, h.inverse_apply_self]

end

/-- A symplectic form is compatible with `i`. -/
structure IsCompatible (Ω : Vec →L[ℝ] Vec →L[ℝ] ℝ) : Prop where
  swap : ∀ v w, Ω w v = -Ω v w
  smul_I : ∀ v w, Ω (Complex.I • v) (Complex.I • w) = Ω v w
  pos : ∀ v ≠ 0, 0 < Ω v (Complex.I • v)

theorem isCompatible_standardForm : IsCompatible standardForm where
  swap v w := by
    rw [standardForm_apply, standardForm_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  smul_I v w := by
    rw [standardForm_apply, standardForm_apply]
    exact Finset.sum_congr rfl fun i _ => by simp; ring
  pos v hv := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have h (i : Fin 3) : (v i).re * ((Complex.I • v) i).im - (v i).im * ((Complex.I • v) i).re =
        Complex.normSq (v i) := by
      simp [Complex.normSq_apply]
    simp only [standardForm_apply, h]
    exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.2 hi⟩

theorem isCompatible_hermitianForm {A : (Fin 3 → ℝ) →L[ℝ] Vec}
    (hA : LinearIndependent ℂ fun i => A (Pi.single i 1)) : IsCompatible (hermitianForm A) := by
  have hI (v : Vec) : Complex.I • extension A v = extension A (Complex.I • v) := by
    simp [extension_apply, Finset.smul_sum, smul_smul]
  have hs := (isInvertible_extension hA).bijective.surjective
  refine ⟨fun v w => ?_, fun v w => ?_, fun v hv => ?_⟩ <;> obtain ⟨v, rfl⟩ := hs v
  · obtain ⟨w, rfl⟩ := hs w
    rw [hermitianForm_extension hA, hermitianForm_extension hA, isCompatible_standardForm.swap]
  · obtain ⟨w, rfl⟩ := hs w
    rw [hI, hI, hermitianForm_extension hA, hermitianForm_extension hA,
      isCompatible_standardForm.smul_I]
  · rw [hI, hermitianForm_extension hA]
    exact isCompatible_standardForm.pos v fun h => hv (by rw [h, map_zero])

/-- The form `d(p dq)` in the complex frame of a cylindrical structure. -/
def chordForm (J : Phase → Phase →L[ℝ] Phase) (x : Phase) : Vec →L[ℝ] Vec →L[ℝ] ℝ :=
  pairingMap.bilinearComp (complexFrame J x) (complexFrame J x)

theorem chordForm_apply (v w : Vec) :
    chordForm J x v w = liouvillePairing (complexFrame J x v) (complexFrame J x w) := by
  simp [chordForm, pairingMap_apply]

theorem isCompatible_chordForm (hJ : IsCylindrical J) (hx : x.2 ≠ 0) :
    IsCompatible (chordForm J x) where
  swap v w := by
    simp only [chordForm_apply, liouvillePairing]
    ring
  smul_I v w := by
    rw [chordForm_apply, complexFrame_smul_I hJ hx, complexFrame_smul_I hJ hx,
      liouvillePairing_apply_apply hJ hx, chordForm_apply]
  pos v hv := by
    rw [chordForm_apply, complexFrame_smul_I hJ hx]
    exact hJ.liouvillePairing_pos hx fun h => hv
      ((bijective_complexFrame hJ hx).injective (h.trans (map_zero _).symm))

/-- The boundary condition at a point of the cone is isotropic. -/
theorem chordForm_coneCondition (hJ : IsCylindrical J) (hx : x ∈ conormalCone K)
    (v w : Fin 3 → ℝ) : chordForm J x (coneCondition K J x v) (coneCondition K J x w) = 0 := by
  have h : (complexFrame J x).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (complexFrame J x).toLinearMap
      (bijective_complexFrame hJ hx.1)).toContinuousLinearEquiv, rfl⟩
  rw [chordForm_apply, coneCondition, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h.self_apply_inverse, h.self_apply_inverse,
    liouvillePairing_coneFrame hx]

theorem contDiff_hermitianForm {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} (hF : ContDiff ℝ ∞ F)
    (h : ∀ s, LinearIndependent ℂ fun i => F s (Pi.single i 1)) :
    ContDiff ℝ ∞ fun s => hermitianForm (F s) := by
  have h1 : ContDiff ℝ ∞ fun s => extension (F s) := contDiff_clm_apply_iff.2 fun v => by
    simp only [extension_apply]
    exact ContDiff.sum fun i _ => (hF.clm_apply contDiff_const).const_smul (v i)
  have h2 (v : Vec) : ContDiff ℝ ∞ fun s => (extension (F s)).inverse v :=
    contDiff_iff_contDiffAt.2 fun s =>
      (ContDiffAt.comp (g := ContinuousLinearMap.inverse) s
        (isInvertible_extension (h s)).contDiffAt_map_inverse h1.contDiffAt).clm_apply
          contDiffAt_const
  exact contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w =>
    (standardForm.contDiff.comp (h2 v)).clm_apply (h2 w)

/-- A convex combination of compatible forms is compatible. -/
theorem IsCompatible.combine {Ω₀ Ω₁ Ω₂ : Vec →L[ℝ] Vec →L[ℝ] ℝ} (h₀ : IsCompatible Ω₀)
    (h₁ : IsCompatible Ω₁) (h₂ : IsCompatible Ω₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) : IsCompatible ((1 - a - b) • Ω₀ + a • Ω₁ + b • Ω₂) where
  swap v w := by
    simp only [add_apply, smul_apply, smul_eq_mul, h₀.swap v w, h₁.swap v w,
      h₂.swap v w]
    ring
  smul_I v w := by
    simp only [add_apply, smul_apply, h₀.smul_I v w, h₁.smul_I v w,
      h₂.smul_I v w]
  pos v hv := by
    have e₀ := h₀.pos v hv
    have e₁ := h₁.pos v hv
    have e₂ := h₂.pos v hv
    simp only [add_apply, smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with rfl | ha
    · rcases hb.eq_or_lt with rfl | hb
      · simpa using e₀
      · have := mul_pos hb e₂
        have := mul_nonneg (by linarith : 0 ≤ 1 - 0 - b) e₀.le
        linarith
    · have := mul_pos ha e₁
      have := mul_nonneg (by linarith : 0 ≤ 1 - a - b) e₀.le
      have := mul_nonneg hb e₂.le
      linarith

/-- **A totally real boundary condition is Lagrangian** for forms that far out are `d(p dq)` at the
ends of the chord. -/
theorem exists_forms {c : ReebChord K} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    (hJ : IsCylindrical J) (hF : ContDiff ℝ ∞ F)
    (h : ∀ s, LinearIndependent ℂ fun i => F s (Pi.single i 1)) (hs : IsStatic J c F B) :
    ∃ Ω : ℝ → Vec →L[ℝ] Vec →L[ℝ] ℝ, ContDiff ℝ ∞ Ω ∧ (∀ s, IsCompatible (Ω s)) ∧
      (∃ R : ℝ, (∀ s ≥ R, Ω s = chordForm J c.start) ∧ ∀ s ≤ -R, Ω s = chordForm J c.finish) ∧
      ∀ s, Function.Injective (F s) ∧ ∀ v w, Ω s (F s v) (F s w) = 0 := by
  obtain ⟨R, h1, h2, -⟩ := hs
  let a (s : ℝ) : ℝ := Real.smoothTransition (s - |R|)
  let b (s : ℝ) : ℝ := Real.smoothTransition (-s - |R|)
  have ha (s : ℝ) : a s = 0 ∨ F s = coneCondition K J c.start := (le_or_gt s |R|).imp
    (fun hs => Real.smoothTransition.zero_of_nonpos (by linarith)) fun hs =>
      h1 s ((le_abs_self R).trans hs.le)
  have hb (s : ℝ) : b s = 0 ∨ F s = coneCondition K J c.finish := (le_or_gt (-|R|) s).imp
    (fun hs => Real.smoothTransition.zero_of_nonpos (by linarith)) fun hs =>
      h2 s (by linarith [le_abs_self R])
  have hab (s : ℝ) : a s + b s ≤ 1 := by
    rcases le_or_gt s 0 with hs | hs
    · rw [show a s = 0 from Real.smoothTransition.zero_of_nonpos (by linarith [abs_nonneg R]),
        zero_add]
      exact Real.smoothTransition.le_one _
    · rw [show b s = 0 from Real.smoothTransition.zero_of_nonpos (by linarith [abs_nonneg R]),
        add_zero]
      exact Real.smoothTransition.le_one _
  have hac : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)
  have hbc : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)
  refine ⟨fun s => (1 - a s - b s) • hermitianForm (F s) + a s • chordForm J c.start +
    b s • chordForm J c.finish, ?_, fun s => ?_, ⟨|R| + 1, fun s hs => ?_, fun s hs => ?_⟩,
    fun s => ⟨fun v w hvw => ?_, fun v w => ?_⟩⟩
  · refine contDiff_clm_apply_iff.2 fun v => contDiff_clm_apply_iff.2 fun w => ?_
    have h3 : ContDiff ℝ ∞ fun s => hermitianForm (F s) v w :=
      ((contDiff_hermitianForm hF h).clm_apply contDiff_const).clm_apply contDiff_const
    exact ((((contDiff_const.sub hac).sub hbc).mul h3).add (hac.mul contDiff_const)).add
      (hbc.mul contDiff_const)
  · exact (isCompatible_hermitianForm (h s)).combine
      (isCompatible_chordForm hJ (start_mem c).1) (isCompatible_chordForm hJ (finish_mem c).1)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _) (hab s)
  · dsimp only
    rw [show a s = 1 from Real.smoothTransition.one_of_one_le (by linarith),
      show b s = 0 from Real.smoothTransition.zero_of_nonpos (by linarith [abs_nonneg R])]
    ext v w
    simp
  · dsimp only
    rw [show b s = 1 from Real.smoothTransition.one_of_one_le (by linarith),
      show a s = 0 from Real.smoothTransition.zero_of_nonpos (by linarith [abs_nonneg R])]
    ext v w
    simp
  · have e := (isInvertible_extension (h s)).bijective.injective
      ((extension_ofReal v).trans (hvw.trans (extension_ofReal w).symm))
    exact funext fun i => Complex.ofReal_injective (congrFun e i)
  · have e₀ : hermitianForm (F s) (F s v) (F s w) = 0 := by
      rw [← extension_ofReal v, ← extension_ofReal w, hermitianForm_extension (h s),
        standardForm_apply]
      simp
    have e₁ : a s * chordForm J c.start (F s v) (F s w) = 0 := mul_eq_zero.2 <| (ha s).imp_right
      fun h => by rw [h, chordForm_coneCondition hJ (start_mem c)]
    have e₂ : b s * chordForm J c.finish (F s v) (F s w) = 0 := mul_eq_zero.2 <| (hb s).imp_right
      fun h => by rw [h, chordForm_coneCondition hJ (finish_mem c)]
    simp [e₀, e₁, e₂]

/-- A totally real subspace is Lagrangian for the form for which its frame is orthonormal. -/
theorem isLagrangianFrame {A : (Fin 3 → ℝ) →L[ℝ] Vec}
    (hA : LinearIndependent ℂ fun i => A (Pi.single i 1)) : IsLagrangianFrame A := by
  have h := isCompatible_hermitianForm hA
  refine ⟨hermitianForm A, fun v w => ⟨h.swap v w, h.smul_I v w⟩, h.pos, fun v w e => ?_,
    fun v w => ?_⟩
  · rw [← extension_ofReal v, ← extension_ofReal w] at e
    have := (isInvertible_extension hA).bijective.injective e
    exact funext fun i => Complex.ofReal_injective (congrFun this i)
  · rw [← extension_ofReal v, ← extension_ofReal w, hermitianForm_extension hA,
      standardForm_apply]
    simp

/-- A capping operator with a totally real boundary condition. -/
def framedCapping {c : ReebChord K} (frame : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec)
    (potential : ℂ → Vec →L[ℝ] Vec) (forms : Fin (c.degree + 2) → (ℂ → Vec) → ℝ)
    (contDiff_frame : ContDiff ℝ ∞ frame)
    (totallyReal : ∀ s, LinearIndependent ℂ fun i => frame s (Pi.single i 1))
    (contDiffOn_potential : ContDiffOn ℝ ∞ potential upperHalf) (cylindrical : IsCylindrical J)
    (static : IsStatic J c frame potential)
    (isFraming : SingularInstanton.Border.IsFraming
      (⟨0, c.degree + 2, Fin.elim0, fun ξ i => forms i ξ, 0⟩ :
        SingularInstanton.Border (ℂ → Vec) (ℂ → Vec))
      (dbarOperator (Fin.elim0 : Fin 0 → ℝ) potential)
      (discSections (Fin.elim0 : Fin 0 → ℝ) frame (radialVector J c))
      (discTargets (Fin.elim0 : Fin 0 → ℝ)) (discForms (Fin.elim0 : Fin 0 → ℝ))) :
    FramedCapping J c :=
  ⟨frame, potential, forms, contDiff_frame, fun s => isLagrangianFrame (totallyReal s),
    contDiffOn_potential, cylindrical, static, isFraming⟩

end FurtherNotions.ConormalCaps

end
