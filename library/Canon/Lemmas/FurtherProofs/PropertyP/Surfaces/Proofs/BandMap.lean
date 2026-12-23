/-
A map of a surface of positive genus to the circle with a connected regular level.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Lemmas.FundamentalGroup.CircleDisplacement
import Canon.Lemmas.Port.Analysis.SmoothTransition
import Canon.Lemmas.Surface.TwistTransvection.Crossing
import Canon.Lemmas.Surface.TwistTransvection.Twist
import Canon.Lemmas.Topology.BruschlinskyPairing

/-!
# The map across a band

A closed oriented surface of positive genus has a smooth annulus whose core does not separate it.
The map to the circle that winds once across the annulus is regular on its level `-1`, the core,
and winds once along a loop that returns from the top of the annulus to its bottom off the core.

## Main results

* `FurtherProofs.PropertyP.surjective_loopDegree`: one loop with one turn is enough.
* `FurtherProofs.PropertyP.exists_bandMap`: the map.
-/

open Set Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.PropertyP

/-- A map to the circle that winds once along some loop is onto on the fundamental group at every
point. -/
theorem surjective_loopDegree {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    (u : C(X, Circle)) {y : X} {l : Path y y} (h : Circle.displacement u l = 1) (x : X) :
    Surjective (Bruschlinsky.loopDegree x u) := by
  let q := PathConnectedSpace.somePath x y
  have hq : Circle.displacement u (q.trans (l.trans q.symm)) = 1 := by
    rw [Circle.displacement_trans, Circle.displacement_trans, Circle.displacement_symm, h]
    ring
  obtain ⟨L, hL⟩ := Circle.exists_angle u (q.trans (l.trans q.symm))
  rw [Circle.displacement_eq u _ L hL, div_eq_iff Real.two_pi_pos.ne'] at hq
  have h1 : Bruschlinsky.loopDegree x u (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (q.trans (l.trans q.symm)))) = Multiplicative.ofAdd 1 :=
    (Circle.fundamentalGroupEquiv_apply_eq_iff ((q.trans (l.trans q.symm)).map u.continuous) L hL
      1).2 (by push_cast; linarith)
  intro k
  exact ⟨_ ^ k.toAdd, by rw [map_zpow, h1, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

open Surface.AnnulusTwist (profile contDiff_profile profile_of_le profile_of_ge)

/-- The turns across an annulus. -/
private def bandValue (t : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * profile t : ℝ) * Complex.I)

private theorem contDiff_bandValue : ContDiff ℝ ∞ bandValue :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_profile)).mul contDiff_const).cexp

section Annulus

variable {e : C(Circle × Icc (0 : ℝ) 1, S)} {d : C(S, Circle)}
  (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ e)
  (hd : ∀ p, d (e p) = Circle.exp (2 * Real.pi * profile p.2))

include hsm hd

/-- The map across an annulus is smooth. -/
private theorem contMDiff_bandMap (hbij : ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) e p))
    (hdo : ∀ x, x ∉ range e → d x = 1) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (d x : ℂ)) := by
  have h2 : Continuous fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ) := by fun_prop
  have hK : IsClosed (e '' {p | 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3}) :=
    (((isClosed_le continuous_const h2).inter
      (isClosed_le h2 continuous_const)).isCompact.image e.continuous).isClosed
  intro x
  by_cases hx : x ∈ e '' {p | 1 / 3 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 2 / 3}
  · obtain ⟨p, hp, rfl⟩ := hx
    obtain ⟨Φ, hpΦ, heq⟩ := Surface.AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint hsm
      (Surface.AnnulusExtension.isInteriorPoint_annulus (by linarith [hp.1])
        (by linarith [hp.2])) (hbij p)
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun y => bandValue (Φ.symm y).2) (e p) :=
      contDiff_bandValue.contMDiff.contMDiffAt.comp (e p) ((contMDiff_subtypeVal_Icc.comp
        contMDiff_snd).contMDiffAt.comp (e p) (Φ.contMDiffOn_invFun.contMDiffAt
          (Φ.open_target.mem_nhds (heq hpΦ ▸ Φ.map_source hpΦ))))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Φ.open_target.mem_nhds (heq hpΦ ▸ Φ.map_source hpΦ)] with y hy
    have h3 : e (Φ.symm y) = y := (heq (Φ.map_target hy)).trans (Φ.right_inv hy)
    rw [bandValue, ← Circle.coe_exp, ← hd, h3]
  · refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    by_cases h : y ∈ range e
    · obtain ⟨p, rfl⟩ := h
      rw [hd]
      rcases le_or_gt (1 / 3) (p.2 : ℝ) with h1 | h1
      · rw [profile_of_ge (not_le.1 fun h2 => hy ⟨p, ⟨h1, h2⟩, rfl⟩).le]
        simp
      · rw [profile_of_le h1.le]
        simp
    · rw [hdo y h, Circle.coe_one]

omit [IsManifold (𝓡 2) ∞ S] [T2Space S] in
/-- The map across an annulus is regular on the core. -/
private theorem mfderiv_bandMap_ne_zero
    (hdm : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (d x : ℂ))) (z : Circle) :
    mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (d x : ℂ)) (Surface.core e z) ≠ 0 := by
  intro hd0
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  let γ : ℝ → S := fun t => e (z, projIcc 0 1 zero_le_one t)
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) γ (1 / 2) :=
    (hsm.contMDiffAt.comp _ (contMDiffAt_const.prodMk
      (contMDiffOn_projIcc.contMDiffAt hI))).mdifferentiableAt (by simp)
  have hγx : γ (1 / 2) = Surface.core e z := congrArg (fun t => e (z, t)) (projIcc_of_mem _ _)
  have h0 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (d x : ℂ)) (γ (1 / 2)) 0 := by
    rw [hγx, ← hd0]
    exact (hdm.mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : HasFDerivAt bandValue (0 : ℝ →L[ℝ] ℂ) (1 / 2) := by
    have h := (h0.comp (1 / 2) hγ.hasMFDerivAt).hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [hI] with t ht
    show bandValue t = d (e (z, _))
    rw [hd, Circle.coe_exp, projIcc_of_mem _ ht, bandValue]
  have h2 : HasDerivAt profile 6 (1 / 2) := by
    have h := HasDerivAt.comp (1 / 2 : ℝ) (h₂ := Real.smoothTransition) (h := fun t => 3 * t - 1)
      (show HasDerivAt Real.smoothTransition 2 (3 * (1 / 2) - 1) by
        norm_num; exact Port.smoothTransition_hasDerivAt_half)
      (((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 3).sub_const 1)
    norm_num at h
    exact h
  have h3 := ((h2.const_mul (2 * Real.pi)).ofReal_comp.mul_const Complex.I).cexp
  have h4 := h3.unique h1.hasDerivAt
  simp [Real.pi_ne_zero] at h4

end Annulus

/-- **The map across a band**: it is smooth, its level `-1` is connected and regular, and it is onto
on the fundamental group. -/
theorem exists_bandMap {g : ℕ} (Sg : Surface.ClosedOriented S g) (hg : 1 ≤ g) :
    ∃ d : C(S, Circle), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (d x : ℂ)) ∧
      IsConnected {x | d x = -1} ∧
      (∀ x, d x = -1 → mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (d x : ℂ)) x ≠ 0) ∧
      ∀ x, Surjective (Bruschlinsky.loopDegree x d) := by
  obtain ⟨c, hc, htwist⟩ := Sg.exists_humphriesSystem hg
  have hmem : 1 ∈ Surface.humphriesIndices g := by
    unfold Surface.humphriesIndices
    split_ifs <;> simp <;> omega
  obtain ⟨φ, hφ⟩ := htwist 1 hmem
  obtain ⟨e, d, hcore, he, hsm, hbij, hd, hdo, -⟩ := hφ.exists_pullbackModTwo_eq
  have hlevel : {x | d x = -1} = range (Surface.core e) :=
    Set.ext fun x => Surface.dualMap_eq_neg_one_iff hd hdo
  have hdm := contMDiff_bandMap hsm hd hbij hdo
  refine ⟨d, hdm, ?_, fun x hx => ?_, ?_⟩
  · rw [hlevel]
    exact isConnected_range (Surface.core e).continuous
  · obtain ⟨z, rfl⟩ : x ∈ range (Surface.core e) := hlevel ▸ hx
    exact mfderiv_bandMap_ne_zero hsm hd hdm z
  · -- back off the core, and once across the annulus
    have := Sg.isOfType.pathConnectedSpace
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
    let m : I → Icc (0 : ℝ) 1 := fun s => ⟨1 / 4 + s / 2, by linarith [s.2.1], by linarith [s.2.2]⟩
    have hm0 : profile (m 0) = 0 := profile_of_le (by norm_num [m])
    have hm1 : profile (m 1) = 1 := profile_of_ge (by norm_num [m])
    have hoff : ∀ s : I, (s : ℝ) ≠ 1 / 2 → e (1, m s) ∈ (range (Surface.core e))ᶜ := by
      rintro s hs ⟨z, hz⟩
      have : (1 / 2 : ℝ) = 1 / 4 + s / 2 := congrArg (fun q => (q.2 : ℝ)) (he.injective hz)
      exact hs (by linarith)
    have hpc : IsPathConnected (range (Surface.core e))ᶜ :=
      (isCompact_range (Surface.core e).continuous).isClosed.isOpen_compl
        |>.isConnected_iff_isPathConnected.1 (hcore ▸ (hc.isNonseparatingCurve 1 hmem).2)
    obtain ⟨α, hα⟩ := hpc.joinedIn _ (hoff 1 (by norm_num)) _ (hoff 0 (by norm_num))
    let β : Path (e (1, m 0)) (e (1, m 1)) := ⟨⟨fun s => e (1, m s), by fun_prop⟩, rfl, rfl⟩
    have hα0 : Circle.displacement d α = 0 := by
      rw [Circle.displacement_eq d α ⟨fun s => Complex.arg (d (α s)), continuous_iff_continuousAt.2
        fun s => (Complex.continuousAt_arg (Circle.coe_mem_slitPlane fun h =>
          hα s (hlevel ▸ h))).comp (f := fun s => (d (α s) : ℂ)) (by fun_prop)⟩
            fun s => Circle.exp_arg _]
      simp [hd, hm0, hm1]
    have hβ : Circle.displacement d β = 1 := by
      have hp : Continuous fun s => 2 * Real.pi * profile (m s) :=
        continuous_const.mul (contDiff_profile.continuous.comp (by fun_prop))
      rw [Circle.displacement_eq d β ⟨_, hp⟩ fun s => (hd (1, m s)).symm]
      simp [hm0, hm1, Real.pi_ne_zero]
    exact surjective_loopDegree d (l := α.trans β)
      (by rw [Circle.displacement_trans, hα0, hβ, zero_add])

end FurtherProofs.PropertyP
