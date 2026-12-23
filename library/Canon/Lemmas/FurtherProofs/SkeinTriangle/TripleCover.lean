/-
The branched double cover of the three changes of a crossing.
-/
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CoverLevels

/-!
# The branched double cover of the three changes

The plane, less a torus and one level, is the branched double cover of the surface of the three
changes of a crossing.  Near the two ends and outside the ball the place depends only on the
coordinates of the solid tori.

## Main results

* `FurtherProofs.SkeinTriangle.IsInnerMap.exists_isTripleCover`: the branched double cover.
-/

open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot.Circuit
open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.SkeinTriangle

variable {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {τ : Fin 3 → ℝ}
  {c : PartialDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ℝ Circle ∞} {m : ProjectivePlane → ProjectivePlane}
  {p p' : ProjectivePlane}

/-! ### Complex conjugation -/

private theorem conjugate_monomial (e : Equiv.Perm (Fin 3)) (r : Fin 3 → ℝ) (p : ProjectivePlane) :
    conjugate (monomial e r p) = monomial e r (conjugate p) := by
  obtain ⟨⟨v, hv⟩, rfl⟩ := Kirby.ProjectivePlane.surjective_mk p
  refine (conjugate_mk _).trans
    (congrArg Kirby.ProjectivePlane.mk (Subtype.ext (funext fun j => ?_)))
  exact (map_mul (starRingEnd ℂ) _ _).trans (congrArg (· * _) (Complex.conj_ofReal _))

private theorem norm_tube_conjugate (p : ProjectivePlane) :
    ‖(tube 0 (conjugate p)).2‖ = ‖(tube 0 p).2‖ := by
  rw [tube_conjugate, Complex.norm_conj]

namespace IsInnerMap

variable (hm : IsInnerMap τ c m) (hp : p ∈ cutPlane)
include hm hp

theorem map_conjugate : m (conjugate p) = conjugate (m p) := by
  have hp' := conjugate_mem_cutPlane hp
  obtain ⟨r, hr⟩ := hm.exists_eq_monomial hp
  obtain ⟨r', hr'⟩ := hm.exists_eq_monomial hp'
  rw [hr, hr', conjugate_monomial]
  refine monomial_eq_of_share_eq fun j => ?_
  rw [← hr', ← conjugate_monomial, ← hr, share_conjugate]
  exact hm.share_eq j hp' hp (angle_conjugate p) (norm_tube_conjugate p)

/-- **The map commutes with complex conjugation.** -/
theorem coverMap_conjugate : coverMap h τ c m (conjugate p) =
    ((coverMap h τ c m p).1, conjugate (coverMap h τ c m p).2) := by
  have h1 := hm.map_conjugate hp
  have h2 : coverWeight m (conjugate p) = coverWeight m p := funext fun j => by
    rw [coverWeight, coverWeight, h1, share_conjugate, norm_tube_conjugate]
  have h3 (a : Fin 3 → ℝ) (q : ProjectivePlane) :
      stretchPlace a (conjugate q) = stretchPlace a q := by
    funext l
    simp only [stretchPlace, pairing_conjugate, Complex.conj_re]
  have h4 : coverFactor h τ c m (conjugate p) = coverFactor h τ c m p := by
    simp only [coverFactor, coverSize, coneMap_one_fst, h1, h2, h3, share_conjugate,
      angle_conjugate]
  simp only [coverMap, stretch, h1, h2, h4, share_conjugate, conjugate_monomial]

/-! ### The place at rest -/

variable (hh : IsSaddleRadius h)
include hh

omit hh in
/-- The padded vectors with coordinates of equal length. -/
theorem stretch_zero (h0 : 0 < padding ‖(tube 0 p).2‖) :
    coneMap (stretch (coverWeight m p) (m p) 0) =
      (0, √3 • stretchPlace (coverWeight m p) (m p) 0) ∧
        ∀ j, share j (stretch (coverWeight m p) (m p) 0).2 = 1 / 3 := by
  have h1 := hm.share_ne_zero hp (norm_pos_iff.1 (one_pos.trans (one_lt_of_padding_pos h0)))
  have h2 := coneMap_stretch (l := 0) (fun j => (zero_add (coverWeight m p j)).symm ▸
    div_pos h0 ((share_nonneg _ _).lt_of_ne' (h1 j))) (hm.coverWeight_mul_share hp)
  rw [Complex.ofReal_zero, zero_mul] at h2
  refine ⟨h2, fun j => ?_⟩
  have h3 := congrArg Prod.fst h2
  rw [coneMap_fst, stretch_fst (hm.coverWeight_mul_share hp), zero_add, mul_eq_zero,
    or_iff_right (Complex.ofReal_ne_zero.2 (by positivity))] at h3
  rw [share_eq_re_coneMap, h3]
  norm_num

variable (hp' : p' ∈ cutPlane) (ht : tube 0 p = tube 0 p')
include hp' ht

/-- The places outside the ball do not move. -/
theorem tripleProj_eq_of_le (h' : 7 / 8 ≤ ‖(tripleProj c (coverMap h τ c m) p').2‖ ^ 2) :
    (tripleProj c (coverMap h τ c m) p).2 = (tripleProj c (coverMap h τ c m) p').2 := by
  have h1 : coverFactor h τ c m p' = 0 := by
    have h1 := hm.coverFactor_mul_coverSize hp' hh
    rw [← hm.tripleProj_coverMap hp' hh] at h1
    exact (mul_eq_zero.1 (h1.trans (hh.eq_zero _ h'))).resolve_right (hm.coverSize_spec hp').1.ne'
  have h2 := hm.padding_pos_of_coverFactor_eq_zero hp' hh h1
  have h3 : padding ‖(tube 0 p).2‖ = padding ‖(tube 0 p').2‖ := by rw [ht]
  have h4 : stretchPlace (coverWeight m p) (m p) 0 = stretchPlace (coverWeight m p') (m p') 0 := by
    obtain ⟨r, hr⟩ := exists_eq_monomial_of_tube_eq hp.1 hp'.1 ht
      (norm_pos_iff.1 (one_pos.trans (one_lt_of_padding_pos (h2.trans_eq h3.symm))))
    obtain ⟨r₁, hr₁⟩ := hm.exists_eq_monomial hp
    obtain ⟨r₂, hr₂⟩ := hm.exists_eq_monomial hp'
    obtain ⟨h4, h5⟩ := hm.stretch_zero hp (h2.trans_eq h3.symm)
    obtain ⟨h6, h7⟩ := hm.stretch_zero hp' h2
    obtain ⟨s₁, hs₁⟩ :
        ∃ s₁, (stretch (coverWeight m p) (m p) 0).2 = monomial (Equiv.swap 1 2) s₁ p :=
      ⟨_, (congrArg (monomial (Equiv.refl _) _) hr₁).trans monomial_monomial⟩
    obtain ⟨s₂, hs₂⟩ :
        ∃ s₂, (stretch (coverWeight m p') (m p') 0).2 = monomial (Equiv.swap 1 2) s₂ p :=
      ⟨_, (congrArg (monomial (Equiv.refl _) _) (hr₂.trans ((congrArg (monomial _ r₂) hr).trans
        monomial_monomial))).trans monomial_monomial⟩
    have h8 : stretch (coverWeight m p) (m p) 0 = stretch (coverWeight m p') (m p') 0 := by
      refine Prod.ext ?_ (hs₁.trans (Eq.trans ?_ hs₂.symm))
      · rw [stretch_fst (hm.coverWeight_mul_share hp), stretch_fst (hm.coverWeight_mul_share hp'),
          h3]
      · exact monomial_eq_of_share_eq fun j => by rw [← hs₁, ← hs₂, h5, h7]
    exact smul_right_injective _ (by positivity)
      (congrArg Prod.snd (h4.symm.trans ((congrArg coneMap h8).trans h6)))
  have h5 : coverFactor h τ c m p = 0 := by
    refine hm.coverFactor_eq hp hh ?_
    rw [hm.tripleProj_coverMap hp' hh, h1] at h'
    rw [zero_mul, h4]
    exact (hh.eq_zero _ h').symm
  rw [hm.tripleProj_coverMap hp hh, hm.tripleProj_coverMap hp' hh, h5, h1, h4]

variable (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0)
include h₁ h₀

/-- Before and after the changes the place depends only on the coordinates of the solid tori. -/
theorem tripleProj_eq_of_notMem (hr : c.symm (angle p) ∉ Ioo (τ 2) (τ 0 + 1))
    (hr' : c.symm (angle p') ∉ Ioo (τ 2) (τ 0 + 1)) :
    (tripleProj c (coverMap h τ c m) p).2 = (tripleProj c (coverMap h τ c m) p').2 := by
  have h1 := hm.eq_of_rest hp hp' ht hr hr'
  have h2 : coverWeight m p = coverWeight m p' := funext fun j => by
    rw [coverWeight, coverWeight, h1, ht]
  have h3 : coverFactor h τ c m p = coverFactor h τ c m p' := by
    simp only [coverFactor, coverSize, tripleAxis_of_notMem h₁ h₀ hr,
      tripleAxis_of_notMem h₁ h₀ hr', tripleRadius_of_notMem hh h₁ h₀ hr,
      tripleRadius_of_notMem hh h₁ h₀ hr', h1, h2]
  rw [hm.tripleProj_coverMap hp hh, hm.tripleProj_coverMap hp' hh, h1, h2, h3]

omit hp hp' ht in
theorem exists_forall_tripleProj_eq : ∃ β : Circle × ℂ → EuclideanSpace ℝ (Fin 3),
    ∀ {p}, p ∈ cutPlane → c.symm (angle p) ∉ Ioo (τ 2) (τ 0 + 1) ∨ 1 ≤ ‖β (tube 0 p)‖ →
      (tripleProj c (coverMap h τ c m) p).2 = β (tube 0 p) := by
  classical
  let β (y : Circle × ℂ) : EuclideanSpace ℝ (Fin 3) :=
    if H : ∃ p ∈ cutPlane, tube 0 p = y ∧ c.symm (angle p) ∉ Ioo (τ 2) (τ 0 + 1) then
      (tripleProj c (coverMap h τ c m) H.choose).2 else 0
  refine ⟨β, fun {p} hp h' => ?_⟩
  by_cases H : ∃ q ∈ cutPlane, tube 0 q = tube 0 p ∧ c.symm (angle q) ∉ Ioo (τ 2) (τ 0 + 1)
  · obtain ⟨h1, h2, h3⟩ := H.choose_spec
    have h4 : β (tube 0 p) = (tripleProj c (coverMap h τ c m) H.choose).2 := dif_pos H
    rw [h4] at h' ⊢
    obtain h' | h' := h'
    · exact hm.tripleProj_eq_of_notMem hp hh h1 h2.symm h₁ h₀ h' h3
    · exact hm.tripleProj_eq_of_le hp hh h1 h2.symm (by nlinarith)
  · have h4 : β (tube 0 p) = 0 := dif_neg H
    rw [h4, norm_zero] at h'
    exact absurd ⟨p, hp, rfl, h'.resolve_right (by norm_num)⟩ H

end IsInnerMap

/-! ### The differential -/

/-- The derivative of the padding vanishes only where the padding does. -/
theorem exists_hasDerivAt_padding (u : ℝ) : ∃ d, 0 ≤ d ∧
    HasDerivAt (fun u => padding (Real.exp u)) d u ∧ (d = 0 → padding (Real.exp u) = 0) := by
  have h1 : DifferentiableAt ℝ (fun u => expNegInvGlue (Real.exp u - 1)) u :=
    ((expNegInvGlue.contDiff (n := 1)).comp
      (Real.contDiff_exp.sub contDiff_const)).differentiable one_ne_zero u
  have h2 := mul_nonneg (Real.exp_pos u).le (h1.hasDerivAt.nonneg_of_monotone
    (expNegInvGlue.monotone.comp fun x y h => sub_le_sub_right (Real.exp_le_exp.2 h) 1))
  have h3 := padding_nonneg (Real.exp u)
  exact ⟨_, add_nonneg h3 h2, (Real.hasDerivAt_exp u).mul h1.hasDerivAt, fun h =>
    ((add_eq_zero_iff_of_nonneg h3 h2).1 h).1⟩

private theorem mfderiv_comp_prodMk_eq_zero_iff {E H N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace N]
    [ChartedSpace H N] {T : ProjectivePlane → N} {u : ProjectivePlane → ℝ} {F : N × ℝ → ℝ}
    (hF : MDifferentiableAt (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F (T p, u p))
    (hT : MDifferentiableAt (𝓡 4) J T p) (hu : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) u p)
    {v : TangentSpace (𝓡 4) p} (hv : mfderiv (𝓡 4) J T p v = 0) {d : ℝ}
    (hd : HasDerivAt (fun x => F (T p, x)) d (u p)) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun p => F (T p, u p)) p v = 0 ↔
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u p v = 0 ∨ d = 0 := by
  let A : E × ℝ →L[ℝ] ℝ := mfderiv (J.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) F (T p, u p)
  let x : ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u p v
  have h1 : A (0, 1) = d := by
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun x => F (T p, x)) (u p) (1 : ℝ) = A (0, 1) :=
      (mfderiv_comp_apply (u p) hF (mdifferentiableAt_const.prodMk mdifferentiableAt_id) _).trans
        (congrArg A (congrArg (fun L : ℝ →L[ℝ] E × ℝ => L 1) mfderiv_prod_right))
    exact h1.symm.trans ((congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
      (mfderiv_eq_fderiv.trans hd.hasFDerivAt.fderiv)).trans (one_smul ℝ d))
  have h2 : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun p => F (T p, u p)) p v = A (0, x) := by
    refine (mfderiv_comp_apply p hF (hT.prodMk hu) v).trans (congrArg A ?_)
    rw [mfderiv_prodMk hT hu]
    exact Prod.ext hv rfl
  have h3 : A (0, x) = x * d := by
    rw [← h1, ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  rw [h2]
  exact (Eq.congr_left h3).trans mul_eq_zero

namespace IsInnerMap

variable (hm : IsInnerMap τ c m) (hp : p ∈ cutPlane) (hc : IsClock τ c) (h₁ : τ 2 + 1 ≤ τ 1)
  (h₀ : τ 1 + 1 ≤ τ 0) (hh : IsSaddleRadius h) (v : TangentSpace (𝓡 4) p)
  (hv : mfderiv (𝓡 4) (𝓡 1) angle p v = 0)
  (hv' : mfderiv (𝓡 4) (𝓘(ℝ, ℝ).prod (𝓡 4)) (coverMap h τ c m) p v = 0)
include hm hp hc h₁ h₀ hh hv hv'

/-- If the factors of the coordinates do not change, then the vector vanishes. -/
theorem eq_zero_of_mfderiv_coverFactor_add (hf : ∀ j, mfderiv (𝓡 4) 𝓘(ℝ, ℝ)
    (fun p => coverFactor h τ c m p + coverWeight m p j) p v = 0) : v = 0 := by
  let E (p : ProjectivePlane) (j : Fin 3) := coverFactor h τ c m p + coverWeight m p j
  let M (x : (Fin 3 → ℝ) × (ℝ × ProjectivePlane)) :=
    monomial (Equiv.refl _) (fun j => -Real.log √(x.1 j)) x.2.2
  have hE : MDifferentiableAt (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) E p := (contMDiffAt_pi_space.2
    (hm.contMDiffAt_coverFactor_add hp hc h₁ h₀ hh)).mdifferentiableAt (by simp)
  have hE' : mfderiv (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) E p v = 0 := by
    refine funext fun j => Eq.trans ?_ (hf j)
    let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact ((mfderiv_comp_apply p L.mdifferentiableAt hE v).trans
      (congrArg (fun A : (Fin 3 → ℝ) →L[ℝ] ℝ => A (mfderiv (𝓡 4) 𝓘(ℝ, Fin 3 → ℝ) E p v))
        L.mfderiv_eq)).symm
  have hC := (hm.contMDiffAt_coverMap hp hc h₁ h₀ hh).mdifferentiableAt (by simp)
  have hM : MDifferentiableAt (𝓘(ℝ, Fin 3 → ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 4))) (𝓡 4) M
      (E p, coverMap h τ c m p) := by
    have h1 : ContDiffAt ℝ ∞ (fun (e : Fin 3 → ℝ) j => -Real.log √(e j)) (E p) :=
      contDiffAt_pi.2 fun j => by
        have h1 := hm.coverFactor_add_pos hp hh j
        exact (((contDiff_apply ℝ ℝ j).contDiffAt.sqrt h1.ne').log (Real.sqrt_pos.2 h1).ne').neg
    exact ((contMDiff_monomial _).contMDiffAt.comp _ ((ContMDiffAt.comp (f := Prod.fst)
      (E p, coverMap h τ c m p) h1.contMDiffAt contMDiffAt_fst).prodMk
        contMDiffAt_snd.snd)).mdifferentiableAt (by simp)
  refine hm.eq_zero v hp hv ?_
  have h1 : M ∘ (fun p => (E p, coverMap h τ c m p)) = m := funext fun p => monomial_coverMap
  rw [← h1, mfderiv_comp_apply p hM (hE.prodMk hC), mfderiv_prodMk hE hC]
  exact (congrArg _ (Prod.ext hE' hv')).trans (map_zero _)

private theorem mfderiv_angle_coverMap :
    MDifferentiableAt (𝓡 4) ((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 4)))
        (fun p => (angle p, coverMap h τ c m p)) p ∧
      mfderiv (𝓡 4) ((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 4)))
        (fun p => (angle p, coverMap h τ c m p)) p v = 0 := by
  have hA := (contMDiffAt_angle hp.1).mdifferentiableAt (by simp)
  have hC := (hm.contMDiffAt_coverMap hp hc h₁ h₀ hh).mdifferentiableAt (by simp)
  refine ⟨hA.prodMk hC, ?_⟩
  rw [mfderiv_prodMk hA hC]
  exact Prod.ext hv hv'

/-- A function of the level, the vector and the distance from the core. -/
private theorem mfderiv_eq_zero_iff (hw : (tube 0 p).2 ≠ 0)
    {F : (Circle × (ℝ × ProjectivePlane)) × ℝ → ℝ}
    (hF : ContMDiffAt (((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 4))).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ F
      ((angle p, coverMap h τ c m p), Real.log ‖(tube 0 p).2‖)) {d : ℝ}
    (hd : HasDerivAt (fun x => F ((angle p, coverMap h τ c m p), x)) d
      (Real.log ‖(tube 0 p).2‖)) :
    mfderiv (𝓡 4) 𝓘(ℝ, ℝ)
        (fun p => F ((angle p, coverMap h τ c m p), Real.log ‖(tube 0 p).2‖)) p v = 0 ↔
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun p => Real.log ‖(tube 0 p).2‖) p v = 0 ∨ d = 0 := by
  obtain ⟨hT, hT'⟩ := hm.mfderiv_angle_coverMap hp hc h₁ h₀ hh v hv hv'
  refine mfderiv_comp_prodMk_eq_zero_iff (T := fun p => (angle p, coverMap h τ c m p))
    (hF.mdifferentiableAt (by simp)) hT ?_ hT' hd
  exact (ContMDiffAt.comp (g := Real.log) p (Real.contDiffAt_log.2 (norm_ne_zero_iff.2
    hw)).contMDiffAt (contMDiffAt_norm_tube hp hw)).mdifferentiableAt (by simp)

/-- **The map is an immersion on the levels.** -/
theorem eq_zero_of_mfderiv_coverMap : v = 0 := by
  refine hm.eq_zero_of_mfderiv_coverFactor_add hp hc h₁ h₀ hh v hv hv' fun j => ?_
  have hp' := isOpen_cutPlane.eventually_mem hp
  have hC := (hm.contMDiffAt_coverMap hp hc h₁ h₀ hh).mdifferentiableAt (by simp)
  by_cases hw : (tube 0 p).2 = 0
  · have h1 : (fun p => coverFactor h τ c m p + coverWeight m p j) =ᶠ[𝓝 p]
        Prod.fst ∘ coverMap h τ c m := by
      filter_upwards [hp', eventually_padding_eq_zero hp hw] with p' hp' h1
      rw [Function.comp_apply, hm.coverMap_fst hp', coverWeight, h1, zero_div, mul_zero]
    rw [h1.mfderiv_eq]
    exact (mfderiv_comp_apply p mdifferentiableAt_fst hC v).trans
      ((congrArg _ hv').trans (map_zero _))
  have hw' := norm_pos_iff.2 hw
  have hN := (contMDiffAt_norm_tube hp hw).continuousAt.eventually_ne hw'.ne'
  set u := Real.log ‖(tube 0 p).2‖ with hu
  set x := coverMap h τ c m p
  -- the functions of the distance from the core
  obtain ⟨d, hd, hd', hd0⟩ := exists_hasDerivAt_padding u
  rw [hu, Real.exp_log hw'] at hd0
  have hS := hm.contMDiffAt_coverSize_rayPoint hc h₁ h₀ (x := (angle p, u)) hp.2
  have hσ : DifferentiableAt ℝ (fun u => coverSize τ c m (rayPoint (angle p, u))) u :=
    (ContMDiffAt.comp (f := fun u : ℝ => (angle p, u)) u hS
      (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt.differentiableAt (by simp)
  have hσ' := hσ.hasDerivAt.nonpos_of_antitone (hm.strictAnti_coverSize hc h₁ h₀ hp.2).antitone
  set σ' := deriv (fun u => coverSize τ c m (rayPoint (angle p, u))) u
  have hu' : ContMDiffAt (((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 4))).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun y : (Circle × (ℝ × ProjectivePlane)) × ℝ => padding (Real.exp y.2))
        ((angle p, x), u) :=
    ContMDiffAt.comp (f := Prod.snd) ((angle p, x), u)
      (contDiff_padding.comp Real.contDiff_exp).contMDiff.contMDiffAt contMDiffAt_snd
  have hz : ContMDiffAt (((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 4))).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
      (fun y : (Circle × (ℝ × ProjectivePlane)) × ℝ => (y.1.1, y.2)) ((angle p, x), u) :=
    contMDiffAt_fst.fst.prodMk contMDiffAt_snd
  -- the size of the diagonal
  have h1 : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (fun p => Real.log ‖(tube 0 p).2‖) p v = 0 ∨
      d = 0 ∧ σ' = 0 := by
    let F (y : (Circle × (ℝ × ProjectivePlane)) × ℝ) :=
      (y.1.2.1 - 3 * padding (Real.exp y.2)) * coverSize τ c m (rayPoint (y.1.1, y.2))
    let κ (y : Circle × (ℝ × ProjectivePlane)) := ((coneMap y.2).1 / tripleAxis τ (c.symm y.1)).re
    have hF : HasDerivAt (fun u => F ((angle p, x), u))
        (-(3 * d) * coverSize τ c m p + coverFactor h τ c m p * σ') u := by
      convert! ((hd'.const_mul 3).const_sub x.1).mul hσ.hasDerivAt using 2
      · rw [hu, hm.coverSize_rayPoint hp hw]
      · rw [hu, Real.exp_log hw']
        exact (sub_eq_of_eq_add (hm.coverMap_fst hp)).symm ▸ rfl
    have hκ : MDifferentiableAt ((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 4))) 𝓘(ℝ, ℝ) κ (angle p, x) := by
      have h1 : ContMDiffAt ((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 4))) 𝓘(ℝ, ℂ) ∞
          (fun y : Circle × (ℝ × ProjectivePlane) => (coneMap y.2).1) (angle p, x) :=
        (contDiff_fst.contMDiff.comp (contMDiff_coneMap.comp contMDiff_snd)).contMDiffAt
      have h2 : ContMDiffAt ((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 4))) 𝓘(ℝ, ℂ) ∞
          (fun y : Circle × (ℝ × ProjectivePlane) => tripleAxis τ (c.symm y.1)) (angle p, x) :=
        ContMDiffAt.comp (f := Prod.fst) (angle p, x)
          ((contDiff_tripleAxis h₁ h₀).contMDiff.contMDiffAt.comp (angle p)
            (hc.contMDiffAt_symm hp.2)) contMDiffAt_fst
      exact (ContMDiffAt.comp (g := fun z : ℂ × ℂ => (z.1 / z.2).re) (angle p, x)
        (contDiffAt_re_div (tripleAxis_ne_zero τ _)).contMDiffAt
          (h1.prodMk_space h2)).mdifferentiableAt (by simp)
    have h1 : (fun p => F ((angle p, coverMap h τ c m p), Real.log ‖(tube 0 p).2‖)) =ᶠ[𝓝 p]
        κ ∘ fun p => (angle p, coverMap h τ c m p) := by
      filter_upwards [hp', hN] with p' hp' h1
      have h2 := norm_ne_zero_iff.1 h1
      simp only [F, κ, Function.comp_apply]
      rw [hm.coverSize_rayPoint hp' h2, Real.exp_log (norm_pos_iff.2 h2),
        hm.coneMap_coverMap hp' hh, (hm.coverSize_spec hp').2, hm.coverMap_fst hp',
        add_sub_cancel_right, ← mul_assoc, mul_div_cancel_right₀ _ (tripleAxis_ne_zero τ _),
        ← Complex.ofReal_mul, Complex.ofReal_re]
    obtain ⟨hT, hT'⟩ := hm.mfderiv_angle_coverMap hp hc h₁ h₀ hh v hv hv'
    have h2 := (hm.mfderiv_eq_zero_iff hp hc h₁ h₀ hh v hv hv' hw (F := F)
      ((contMDiffAt_fst.snd.fst.sub (contMDiffAt_const.mul hu')).mul
        (ContMDiffAt.comp (f := fun y : (Circle × (ℝ × ProjectivePlane)) × ℝ => (y.1.1, y.2))
          ((angle p, x), u) hS hz)) hF).1 (by
      rw [h1.mfderiv_eq]
      exact (mfderiv_comp_apply p hκ hT v).trans ((congrArg _ hT').trans (map_zero _)))
    refine h2.imp_right fun h2 => ?_
    have h3 := (hm.coverSize_spec hp).1
    have h4 := hm.coverFactor_nonneg hp hh
    have h5 : d = 0 := by nlinarith
    have h6 : coverFactor h τ c m p ≠ 0 := fun h6 =>
      (hm.padding_pos_of_coverFactor_eq_zero hp hh h6).ne' (hd0 h5)
    rw [h5, mul_zero, neg_zero, zero_mul, zero_add] at h2
    exact ⟨h5, (mul_eq_zero.1 h2).resolve_left h6⟩
  -- the factors of the coordinates
  let G (y : (Circle × (ℝ × ProjectivePlane)) × ℝ) := y.1.2.1 - 3 * padding (Real.exp y.2) +
    padding (Real.exp y.2) / share j (m (rayPoint (y.1.1, y.2)))
  have hR (p' : ProjectivePlane) (hp' : p' ∈ cutPlane) (h1 : (tube 0 p').2 ≠ 0) :
      share j (m (rayPoint (angle p', Real.log ‖(tube 0 p').2‖))) = share j (m p') := by
    obtain ⟨h2, h3, h4⟩ := rayPoint_spec (x := (angle p', Real.log ‖(tube 0 p').2‖)) hp'.2
    rw [Real.exp_log (norm_pos_iff.2 h1)] at h4
    exact hm.share_eq j h2 hp' h3 h4
  have hR0 : share j (m (rayPoint (angle p, u))) ≠ 0 :=
    (hR p hp hw).trans_ne (hm.share_ne_zero hp hw j)
  have hG : ContMDiffAt (((𝓡 1).prod (𝓘(ℝ, ℝ).prod (𝓡 4))).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ G
      ((angle p, x), u) := by
    refine (contMDiffAt_fst.snd.fst.sub (contMDiffAt_const.mul hu')).add (hu'.div₀ ?_ hR0)
    exact ContMDiffAt.comp (f := fun y : (Circle × (ℝ × ProjectivePlane)) × ℝ =>
      rayPoint (y.1.1, y.2)) ((angle p, x), u) (hm.contMDiffAt_share (rayPoint_spec hp.2).1 j)
        (contMDiff_rayPoint.contMDiffAt.comp _ hz)
  obtain ⟨e, he, he'⟩ : ∃ e, HasDerivAt (fun u => G ((angle p, x), u)) e u ∧
      (d = 0 ∧ σ' = 0 → e = 0) := by
    set α := (tripleAxis τ (c.symm (angle p)) * conj (root j : ℂ)).re
    have h2 : HasDerivAt (fun u => share j (m (rayPoint (angle p, u)))) (2 * (σ' * α) / 3) u := by
      refine ((((hσ.hasDerivAt.mul_const α).const_mul 2).add_const 1).div_const
        3).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
      obtain ⟨h3, h4, -⟩ := rayPoint_spec (x := (angle p, u)) hp.2
      refine (share_eq_re_coneMap _ _).trans ?_
      rw [(hm.coverSize_spec h3).2, h4, mul_assoc, Complex.re_ofReal_mul]
    refine ⟨_, ((hd'.const_mul 3).const_sub x.1).add (hd'.div h2 hR0), ?_⟩
    rintro ⟨h3, h4⟩
    simp [h3, h4]
  have h2 : (fun p => coverFactor h τ c m p + coverWeight m p j) =ᶠ[𝓝 p]
      fun p => G ((angle p, coverMap h τ c m p), Real.log ‖(tube 0 p).2‖) := by
    filter_upwards [hp', hN] with p' hp' h1
    have h2 := norm_ne_zero_iff.1 h1
    simp only [G]
    rw [hR p' hp' h2, Real.exp_log (norm_pos_iff.2 h2), hm.coverMap_fst hp', add_sub_cancel_right,
      coverWeight]
  rw [h2.mfderiv_eq]
  exact (hm.mfderiv_eq_zero_iff hp hc h₁ h₀ hh v hv hv' hw hG he).2 (h1.imp_right he')

end IsInnerMap

/-- **The branched double cover** of the three changes. -/
theorem IsInnerMap.exists_isTripleCover (hm : IsInnerMap τ c m) (hc : IsClock τ c)
    (hh : IsSaddleRadius h) (h₁ : τ 2 + 1 ≤ τ 1) (h₀ : τ 1 + 1 ≤ τ 0) :
    ∃ Θ β, IsTripleCover h τ c Θ β := by
  obtain ⟨β, hβ⟩ := hm.exists_forall_tripleProj_eq hh h₁ h₀
  exact ⟨coverMap h τ c m, β,
    { contMDiffOn := fun p hp => (hm.contMDiffAt_coverMap hp hc h₁ h₀ hh).contMDiffWithinAt
      pos := fun hp => hm.coverMap_pos hp hh
      exists_eq_monomial := fun hp => hm.exists_coverMap_eq_monomial hp
      map_conjugate := fun hp => hm.coverMap_conjugate hp
      coneMap_eq := fun hp => hm.coneMap_coverMap_eq hp hh
      injOn := hm.injOn_coverMap hh hc h₁ h₀
      eq_zero := fun v hp hv hv' => hm.eq_zero_of_mfderiv_coverMap hp hc h₁ h₀ hh v hv hv'
      exists_eq := fun hx hx' => hm.exists_coverMap_eq hh hc h₁ h₀ hx hx'
      eq_of_rest := hβ }⟩

end FurtherProofs.SkeinTriangle
