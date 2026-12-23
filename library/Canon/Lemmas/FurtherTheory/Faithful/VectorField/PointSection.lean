/-
Holomorphic sections over a complex torus that represent the values of one-forms at a point.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSumFamily
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointForm
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusSection

/-!
# Sections that represent the values at a point

Over a complex torus of characters every point of the half-plane has a holomorphic section of the
bundle of one-forms: for each parameter the form represents the values of the holomorphic forms at
the point, up to the phase.  Its factors for the periods are the phases at the point.

## Main results

* `FurtherTheory.Faithful.IsTorusFamily.exists_pointSection`
-/

open Complex MeasureTheory Set Filter Topology Function
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {G : Type*} [Group G] {ι : G →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {Λ : Submodule ℤ V} {Ω : V → ℂ → ℂ} {R : V → G →* ℂ} {y z : ℂ}

/-- A function with support near the point `y` that depends holomorphically on the parameter, up to
the phase. -/
def torusSource (Ω : V → ℂ → ℂ) (y : ℂ) (a : V) (w : ℂ) : ℂ :=
  pointBump y w * cexp (Ω a y - conj (Ω a w))

omit [NormedAddCommGroup V] [NormedSpace ℂ V] in
theorem support_torusSource_subset (Ω : V → ℂ → ℂ) (y : ℂ) (a : V) :
    support (torusSource Ω y a) ⊆ support (pointBump y) := fun w hw h0 => hw (by
  rw [torusSource, h0, zero_mul])

namespace IsTorusFamily

variable (T : IsTorusFamily ι Λ Ω R)

/-- The sum of the translates of the function. -/
def pointSum (y : ℂ) (a : V) : ℂ → ℂ :=
  formSum ι (characterRep (R a) (T.norm_eq a)) (torusSource Ω y a)

variable [FiniteDimensional ℂ V]

include T in
theorem contDiffAt_torusSource (hy : y ∈ upperHalfPlaneSet) (a : V) (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (uncurry (torusSource Ω y)) (a, z) := by
  have h1 : ∀ w ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞ (uncurry Ω) (a, w) := fun w hw =>
    contDiffAt_of_univ_prod T.contDiffOn hw
  exact ((contDiff_pointBump hy).contDiffAt.comp (a, z) contDiffAt_snd).mul
    (((h1 y hy).comp (a, z) (f := fun p : V × ℂ => (p.1, y)) (by fun_prop)).sub
      (conjCLE.contDiff.contDiffAt.comp (a, z) (h1 z hz))).cexp

section

variable (h : IsProperCocompact ι) (hy : y ∈ upperHalfPlaneSet)

include h hy

/-- The sums are smooth in the parameter and the point together. -/
theorem contDiffOn_pointSum :
    ContDiffOn ℝ ∞ (uncurry (T.pointSum y)) (univ ×ˢ upperHalfPlaneSet) := by
  obtain ⟨L, hL, hLU, hsupp⟩ := exists_isCompact_pointBump hy
  exact fun p hp => (contDiffAt_formSum h hL hLU (fun γ => T.contDiffAt_characterRep p.1 γ)
    (fun w hw => T.contDiffAt_torusSource hy p.1 hw)
    (fun a => (support_torusSource_subset Ω y a).trans hsupp) hp.2).contDiffWithinAt

omit [FiniteDimensional ℂ V] in
theorem isEquivariantForm_pointSum (a : V) :
    IsEquivariantForm ι (characterRep (R a) (T.norm_eq a)) (T.pointSum y a) := by
  obtain ⟨L, hL, hLU, hsupp⟩ := exists_isCompact_pointBump hy
  exact isEquivariantForm_formSum h hL hLU ((support_torusSource_subset Ω y a).trans hsupp)

/-- The sums are holomorphic in the parameter, up to the phase. -/
theorem torusDeriv_pointSum (v a : V) (hz : z ∈ upperHalfPlaneSet) :
    torusDeriv Ω v (T.pointSum y) a z = 0 := by
  obtain ⟨L, hL, hLU, hsupp⟩ := exists_isCompact_pointBump hy
  set F : V → ℂ → ℂ := fun a w => pointBump y w * cexp (Ω a y - Ω a w) with hF
  have hFL : ∀ a, support (F a) ⊆ L := fun a w hw => hsupp fun h0 => hw (by
    simp only [hF, h0, zero_mul])
  set X : V → ℂ := fun a => formSum ι (characterRep (R 0) (T.norm_eq 0)) (F a) z with hX
  have hd : ∀ w ∈ upperHalfPlaneSet, Differentiable ℂ fun a => Ω a w := fun w hw => by
    obtain ⟨M, hM⟩ := T.exists_linearMap hw
    exact (funext hM : ⇑M = fun a => Ω a w) ▸ M.toContinuousLinearMap.differentiable
  have hXd : DifferentiableAt ℂ X a := differentiableAt_formSum h hL hLU (fun w hw =>
    ((hd y hy a).sub (hd w hw a)).cexp.const_mul _) hFL hz
  have h1 : ∀ a, T.pointSum y a z = phaseAt (Ω a) z * X a := fun a => by
    have h2 := map_formSum (R := characterRep (R 0) (T.norm_eq 0))
      (R' := characterRep (R a) (T.norm_eq a))
      (A := fun w => LinearMap.mulLeft ℂ (phaseAt (Ω a) w)) h hL hLU (fun γ w hw v => by
        rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, characterRep_apply,
          characterRep_apply, ← mul_assoc, ← mul_assoc, T.apply_moebius a γ w hw,
          mul_comm (R 0 γ)]) (hFL a) hz
    simp only [LinearMap.mulLeft_apply] at h2
    rw [hX]
    simp only
    rw [h2, pointSum]
    congr 1
    funext w
    rw [hF, torusSource, mul_left_comm, phaseAt, ← Complex.exp_add]
    congr 2
    ring
  have h2 := T.torusDeriv_phaseAt_mul v hz (hXd.restrictScalars ℝ)
  have h3 : cderiv (v, I • v) X a = 0 := by
    rw [cderiv, hXd.fderiv_restrictScalars ℝ]
    simp [← mul_assoc]
  rw [h3, mul_zero] at h2
  refine Eq.trans ?_ h2
  simp only [torusDeriv, h1]

/-- The sums represent the values at the point, up to the phase. -/
theorem integral_inner_pointSum (hχ : IsCutoff ι χ) (a : V) {ψ : ℂ → ℂ}
    (hψ : ψ ∈ holomorphicForms ι (characterRep (R a) (T.norm_eq a))) :
    ∫ z, inner ℂ (ψ z) (χ z • T.pointSum y a z) = inner ℂ (ψ y) (phaseAt (Ω a) y) := by
  obtain ⟨L, hL, hLU, hsupp⟩ := exists_isCompact_pointBump hy
  have hs := (support_torusSource_subset Ω y a).trans hsupp
  have hc : Continuous (torusSource Ω y a) := ContinuousOn.continuous_of_tsupport_subset
    (fun z hz => ((T.contDiffAt_torusSource hy a hz).comp z (f := fun z => (a, z))
      (by fun_prop)).continuousAt.continuousWithinAt) isOpen_upperHalfPlaneSet
    ((closure_minimal hs hL.isClosed).trans hLU)
  refine (hχ.integral_inner_formSum h hL hLU hψ.1 hψ.2.continuousOn
    (hc.integrable_of_hasCompactSupport (.intro hL fun w hw => by_contra fun h0 => hw (hs h0)))
      hs).trans ?_
  have e := integral_inner_pointBump hy hψ.2 (c := fun z => cexp (conj (Ω a y) - Ω a z))
    ((differentiableOn_const _).sub (T.differentiableOn a)).cexp 1
  simpa only [torusSource, phaseAt, ← exp_conj, map_sub, conj_conj, smul_eq_mul, mul_one] using e

end

end IsTorusFamily

/-- A multiple of a form that represents values at a point. -/
theorem IsPointForm.smul {Γ W : Type*} [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ι : Γ →* SL(2, ℝ)} {R : Γ →* (W ≃ₗᵢ[ℂ] W)} {Y : W} {φ : ℂ → W} (hφ : IsPointForm χ ι R y Y φ)
    (c : ℂ) : IsPointForm χ ι R y (c • Y) (c • φ) where
  mem := Submodule.smul_mem _ c hφ.mem
  integral_inner ψ hψ := by
    rw [inner_smul_right, ← hφ.integral_inner ψ hψ, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [Pi.smul_apply, smul_comm (χ z) c, inner_smul_right]

/-- **The section of a point.** -/
theorem IsTorusFamily.exists_pointSection {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {Λ : Submodule ℤ V} {Ω : V → ℂ → ℂ} {R : V → G →* ℂ}
    (T : IsTorusFamily ι Λ Ω R) (h : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hy : y ∈ upperHalfPlaneSet) :
    ∃ σ : V → ℂ → ℂ, IsTorusSection ι Λ Ω R (fun l => phaseAt (Ω l) y) σ ∧
      ∀ a, IsPointForm χ ι (characterRep (R a) (T.norm_eq a)) y (phaseAt (Ω a) y) (σ a) := by
  have hb := T.contDiffOn_pointSum h hy
  have hbe := T.isEquivariantForm_pointSum h hy
  obtain ⟨x, hx, hxa⟩ := exists_hodgeFamily (ι := fun _ : V => ι)
    (R := fun a => characterRep (R a) (T.norm_eq a)) isOpen_univ (fun _ _ => h)
    (fun _ _ _ _ _ => contDiffAt_const) (fun a _ γ => T.contDiffAt_characterRep a γ)
    (fun a _ v hv => by
      obtain ⟨γ, hγ⟩ := T.ne_one a
      have h1 : (R a γ - 1) * v = 0 := by
        rw [sub_mul, one_mul, sub_eq_zero]
        exact hv γ
      exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hγ)) hb fun a _ => hbe a
  set σ : V → ℂ → ℂ := fun a z => T.pointSum y a z - dz (x a) z with hσ
  have hpf : ∀ a, IsPointForm χ ι (characterRep (R a) (T.norm_eq a)) y (phaseAt (Ω a) y) (σ a) :=
    fun a => hχ.isPointForm h (fun ψ hψ => T.integral_inner_pointSum h hy hχ a hψ)
      (hxa a trivial).2 (hxa a trivial).1 (hbe a) fun z _ => (add_sub_cancel _ _).symm
  have hdx : ContDiffOn ℝ ∞ (uncurry fun a => dz (x a)) (univ ×ˢ upperHalfPlaneSet) :=
    ContDiffOn.congr (f := cderiv ((0, 2⁻¹), (0, -(I / 2))) (uncurry x)) (fun _ hp =>
      (contDiffAt_cderiv (contDiffAt_of_univ_prod hx hp.2)).contDiffWithinAt) fun _ hp =>
        dz_eq_cderiv_prod ((contDiffAt_of_univ_prod hx hp.2).differentiableAt (by simp))
  refine ⟨σ, ⟨hb.sub hdx, fun a => (hpf a).mem.2, fun a γ z hz => (hpf a).mem.1 γ z hz,
    fun l hl a z hz => ?_, fun a v => ?_⟩, hpf⟩
  · have h1 := hpf (a + l)
    have h2 : characterRep (R (a + l)) (T.norm_eq (a + l)) = characterRep (R a) (T.norm_eq a) :=
      MonoidHom.ext fun γ => LinearIsometryEquiv.ext fun z => by
        rw [characterRep_apply, characterRep_apply, T.apply_add l hl]
    have h3 : phaseAt (Ω (a + l)) y = phaseAt (Ω l) y • phaseAt (Ω a) y := by
      rw [phaseAt, phaseAt, phaseAt, smul_eq_mul, ← Complex.exp_add, T.map_add _ _ _ hy,
        _root_.map_add]
      congr 1
      ring
    rw [h2, h3] at h1
    exact h1.eqOn hχ ((hpf a).smul _) hz
  · have h1 := T.contDiffOn_torusDeriv hx v
    refine ⟨fun z => -torusDeriv Ω v x a z, ?_, fun γ z hz => ?_, fun z hz => ?_⟩
    · exact (h1.comp (f := fun z => (a, z)) (by fun_prop) fun z hz => ⟨mem_univ a, hz⟩).neg
    · have h2 := T.torusDeriv_moebius v hx (fun a γ z hz => by
        have h2 := (hxa a trivial).1.1 γ z hz
        rwa [Pi.zero_apply, zero_add] at h2) a γ hz
      simp only [h2, mul_neg]
    · have h2 := T.dz_torusDeriv hx v a hz
      have h3 : dz (fun z => -torusDeriv Ω v x a z) z = -dz (torusDeriv Ω v x a) z := by
        simp only [dz, fderiv_fun_neg]
        simp
        ring
      rw [h3, h2]
      have h4 : torusDeriv Ω v σ a z = torusDeriv Ω v (T.pointSum y) a z -
          torusDeriv Ω v (fun b => dz (x b)) a z := by
        have h5 := (contDiff_of_univ_prod hb hz).differentiable (by simp) a
        have h6 := (contDiff_of_univ_prod hdx hz).differentiable (by simp) a
        simp only [torusDeriv, hσ]
        rw [cderiv_sub h5 h6]
        ring
      rw [h4, T.torusDeriv_pointSum h hy v a hz, zero_sub]

end FurtherTheory.Faithful
