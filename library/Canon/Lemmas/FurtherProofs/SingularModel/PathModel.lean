/-
The pullback of the flat connection of the Hopf link to space-time.
-/
import Canon.Lemmas.InstantonFloer.CylinderData
import Canon.Lemmas.FurtherProofs.SingularModel.HopfMapSlices
import Canon.Lemmas.FurtherProofs.SingularModel.Submersion

/-!
# Flat models in space-time

The flat connection of the Hopf link is a closed 1-form on pairs of complex numbers.  Its pullback
along a map which describes a surface with a sheet in `ℝ × S³` is a flat model connection for the
two: the holonomies around the circles of a disc in space-time are those of a disc on the sphere.

## Main definitions

* `FurtherProofs.SingularModel.hopfForm`: the flat connection as a 1-form on pairs.
* `FurtherProofs.SingularModel.pullForm`: its pullback along a map.

## Main results

* `FurtherProofs.SingularModel.curvature_pathModel`: the pullback to space-time is flat.
* `FurtherProofs.SingularModel.IsHopfMapAlong.isSingularModelAlong`: it is a model connection.
-/

open scoped Quaternion ContDiff Topology Real Manifold ComplexOrder
open Metric Filter SingularInstanton

noncomputable section

namespace FurtherProofs.SingularModel

/-- The flat connection of the Hopf link as a 1-form on the pairs of complex numbers. -/
def hopfForm (p : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℍ[ℝ] :=
  ((π / 2) • potentialForm p).smulRight (imUnit 1) +
    (((π / 2) • potentialForm p.swap).comp
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ))).smulRight (imUnit 0)

/-- The values of the 1-form. -/
theorem hopfForm_apply (p v : ℂ × ℂ) : hopfForm p v = (π / 2 * potentialForm p v) • imUnit 1 +
    (π / 2 * potentialForm p.swap v.swap) • imUnit 0 :=
  rfl

/-- The 1-form is smooth on the domain. -/
theorem contDiffAt_hopfForm {p : ℂ × ℂ} (hp : p ∈ twoCone) : ContDiffAt ℝ ∞ hopfForm p := by
  have h1 := contDiffAt_potentialForm hp
  have h2 : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => potentialForm q.swap) p :=
    (contDiffAt_potentialForm (swap_mem_twoCone hp)).comp p
      (contDiff_snd.prodMk contDiff_fst).contDiffAt
  have h3 (u : ℍ[ℝ]) {f : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hf : ContDiffAt ℝ ∞ f p) :
      ContDiffAt ℝ ∞ (fun q => ((π / 2) • f q).smulRight u) p :=
    (((ContinuousLinearMap.smulRightL ℝ (ℂ × ℂ) ℍ[ℝ]).flip u).contDiff.contDiffAt).comp p
      (hf.const_smul (π / 2))
  exact (h3 (imUnit 1) h1).add (h3 (imUnit 0) (f := fun q => (potentialForm q.swap).comp
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)))
      (h2.clm_comp contDiffAt_const))

/-- Near each point of the domain the 1-form is a differential. -/
theorem exists_hasFDerivAt_hopfForm {p : ℂ × ℂ} (hp : p ∈ twoCone) :
    ∃ f : ℂ × ℂ → ℍ[ℝ], ∀ᶠ q in 𝓝 p, HasFDerivAt f (hopfForm q) q := by
  have key {p : ℂ × ℂ} (hp : p ∈ twoCone) :
      ∃ f : ℂ × ℂ → ℝ, ∀ᶠ q in 𝓝 p, HasFDerivAt f (potentialForm q) q := by
    obtain h | h := potential_cases hp
    · exact ⟨fun _ => 0, h.mono fun q hq => by simpa [hq.2] using hasFDerivAt_const (0 : ℝ) q⟩
    · exact ⟨_, h⟩
  obtain ⟨f, hf⟩ := key hp
  obtain ⟨g, hg⟩ := key (swap_mem_twoCone hp)
  have hs : Continuous fun q : ℂ × ℂ => q.swap := continuous_swap
  refine ⟨fun q => (π / 2 * f q) • imUnit 1 + (π / 2 * g q.swap) • imUnit 0, ?_⟩
  filter_upwards [hf, (hs.tendsto p).eventually hg] with q h1 h2
  have h3 : HasFDerivAt (fun q : ℂ × ℂ => q.swap)
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)) q :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  exact ((h1.const_mul (π / 2)).smul_const (imUnit 1)).add
    (((h2.comp q h3).const_mul (π / 2)).smul_const (imUnit 0))

/-- At each point of the domain the values of the 1-form commute. -/
theorem lie_hopfForm {p : ℂ × ℂ} (hp : p ∈ twoCone) (v w : ℂ × ℂ) :
    ⁅hopfForm p v, hopfForm p w⁆ = 0 := by
  rcases offBand_or_offBand_swap hp with h | h
  · have h0 : potentialForm p = 0 := (h.eventually hp).self_of_nhds.2
    simp [hopfForm_apply, h0, Ring.lie_def, smul_smul, mul_comm]
  · have h0 : potentialForm p.swap = 0 :=
      (OffBand.eventually (swap_mem_twoCone hp) h).self_of_nhds.2
    simp [hopfForm_apply, h0, Ring.lie_def, smul_smul, mul_comm]

/-- The pullback of the 1-form along a map. -/
def pullForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (Ψ : X → ℂ × ℂ) (x : X) :
    X →L[ℝ] ℍ[ℝ] :=
  (hopfForm (Ψ x)).comp (fderiv ℝ Ψ x)

section Pull

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ψ : X → ℂ × ℂ}

/-- The pullback is smooth where the map takes values in the domain. -/
theorem contDiffAt_pullForm (hΨ : ContDiff ℝ ∞ Ψ) {x : X} (hx : Ψ x ∈ twoCone) :
    ContDiffAt ℝ ∞ (pullForm Ψ) x :=
  ((contDiffAt_hopfForm hx).comp x hΨ.contDiffAt).clm_comp
    (hΨ.fderiv_right (m := ∞) (by simp)).contDiffAt

/-- The pullback is closed where the map takes values in the domain. -/
theorem fderiv_pullForm_comm (hΨ : ContDiff ℝ ∞ Ψ) {x : X} (hx : Ψ x ∈ twoCone) (v w : X) :
    fderiv ℝ (pullForm Ψ) x v w = fderiv ℝ (pullForm Ψ) x w v := by
  obtain ⟨f, hf⟩ := exists_hasFDerivAt_hopfForm hx
  refine second_derivative_symmetric_of_eventually (f := f ∘ Ψ) (f' := pullForm Ψ) ?_
    ((contDiffAt_pullForm hΨ hx).differentiableAt (by simp)).hasFDerivAt v w
  filter_upwards [(hΨ.continuous.tendsto x).eventually hf] with y hy
  exact hy.comp y (hΨ.differentiable (by simp) y).hasFDerivAt

/-- The derivative of a value of the pullback along a curve. -/
theorem hasDerivAt_pullForm (hΨ : ContDiff ℝ ∞ Ψ) {x : X} (hx : Ψ x ∈ twoCone) (v : X) {c : ℝ → X}
    {c' : X} {s : ℝ} (hc : HasDerivAt c c' s) (h : c s = x) :
    HasDerivAt (fun r => pullForm Ψ (c r) v) (fderiv ℝ (pullForm Ψ) x c' v) s := by
  have h1 := ((contDiffAt_pullForm hΨ hx).differentiableAt (by simp)).hasFDerivAt
  exact (ContinuousLinearMap.apply ℝ ℍ[ℝ] v).hasFDerivAt.comp_hasDerivAt s
    (h1.comp_hasDerivAt_of_eq s hc h.symm)

end Pull

/-- The components of the pullback over the sphere. -/
theorem pullModel_eq_pullForm {Ψ : ℍ[ℝ] → ℂ × ℂ} (hΨ : ContDiff ℝ ∞ Ψ) (a : Fin 3) (x : ℍ[ℝ]) :
    pullModel Ψ a x = pullForm Ψ x (x * imUnit a) := by
  have h1 : fderiv ℝ (fun y => (Ψ y).swap) x (x * imUnit a) =
      (fderiv ℝ Ψ x (x * imUnit a)).swap := by
    rw [(((ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp
      x (hΨ.differentiable (by simp) x).hasFDerivAt).fderiv (f := fun y => (Ψ y).swap)]
    rfl
  rw [pullModel, pullTwist, pullTwist, h1]
  rfl

variable {S R : Set (ℝ × ℍ[ℝ])} {Ψ : ℝ × ℍ[ℝ] → ℂ × ℂ}

/-- The electric part of the pullback over space-time. -/
theorem pathModel_fst (Ψ : ℝ × ℍ[ℝ] → ℂ × ℂ) (t : ℝ) (x : ℍ[ℝ]) :
    (pathModel Ψ t).1 x = pullForm Ψ (t, x) (1, 0) :=
  rfl

/-- The magnetic part of the pullback over space-time. -/
theorem pathModel_snd (hΨ : ContDiff ℝ ∞ Ψ) (t : ℝ) (a : Fin 3) (x : ℍ[ℝ]) :
    (pathModel Ψ t).2 a x = pullForm Ψ (t, x) (0, x * imUnit a) := by
  have h1 : HasFDerivAt (fun y => Ψ (t, y))
      ((fderiv ℝ Ψ (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ ℍ[ℝ])) x :=
    (hΨ.differentiable (by simp) (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  refine (pullModel_eq_pullForm (Ψ := fun y => Ψ (t, y))
    (hΨ.comp (contDiff_const.prodMk contDiff_id)) a x).trans ?_
  rw [pullForm, h1.fderiv]
  rfl

/-- The pullback is flat where the map takes values in the domain. -/
theorem curvature_pathModel (hΨ : ContDiff ℝ ∞ Ψ) {t : ℝ} {x : ℍ[ℝ]} (hx : Ψ (t, x) ∈ twoCone)
    (k : Fin 3) : curvatureElectric (pathModel Ψ) t k x = 0 ∧
      curvatureForm (pathModel Ψ t).2 k x = 0 := by
  refine ⟨?_, curvatureForm_pullModel (hΨ.comp (contDiff_const.prodMk contDiff_id)) hx k⟩
  have h1 : HasDerivAt (fun s => (pathModel Ψ s).2 k x)
      (fderiv ℝ (pullForm Ψ) (t, x) (1, 0) (0, x * imUnit k)) t := by
    simp only [pathModel_snd hΨ]
    exact hasDerivAt_pullForm hΨ hx _ ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)) rfl
  have h2 : frameDeriv k (pathModel Ψ t).1 x =
      fderiv ℝ (pullForm Ψ) (t, x) (0, x * imUnit k) (1, 0) :=
    (hasDerivAt_pullForm hΨ hx (1, 0) ((hasDerivAt_const 0 t).prodMk
      (hasDerivAt_frameCurve x (imUnit k))) (by rw [frameCurve_zero])).deriv
  rw [curvatureElectric, h1.deriv, covDeriv, h2, fderiv_pullForm_comm hΨ hx, pathModel_snd hΨ,
    pathModel_fst]
  simp only [pullForm, ContinuousLinearMap.comp_apply, lie_hopfForm hx]
  simp

/-- The value of a connection form on the velocity of a curve on the sphere, if the form is that of
a linear map there. -/
theorem alongCurve_eq_clm {c : ℝ → ℍ[ℝ]} {c' : ℍ[ℝ]} {τ : ℝ} (hd : HasDerivAt c c' τ)
    (hn : ∀ᶠ s in 𝓝 τ, ‖c s‖ = 1) {A : Form} {L : ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (h : ∀ a, A a (c τ) = L (c τ * imUnit a)) : alongCurve A c τ = L c' := by
  have hre : (star (c τ) * c').re = 0 := by
    have h2 : HasDerivAt (fun t => ‖c t‖ ^ 2) 0 τ :=
      (hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq <| by
        filter_upwards [hn] with t ht
        rw [ht, one_pow]
    have h3 := hd.norm_sq.unique h2
    rw [inner_eq_components] at h3
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star]
    linarith
  have hsum : (star (c τ) * c').imI • imUnit 0 + (star (c τ) * c').imJ • imUnit 1 +
      (star (c τ) * c').imK • imUnit 2 = star (c τ) * c' := by
    ext <;> simp [re_imUnit, imUnit_coords]
    simpa using hre.symm
  have hw : c τ * ((star (c τ) * c').imI • imUnit 0 + (star (c τ) * c').imJ • imUnit 1 +
      (star (c τ) * c').imK • imUnit 2) = c' := by
    rw [hsum, ← mul_assoc, mul_star_of_norm_eq_one hn.self_of_nhds, one_mul]
  conv_rhs => rw [← hw]
  simp only [alongCurve, hd.deriv, h, mul_add, mul_smul_comm, map_add, map_smul]

/-- The pullback along a curve on the sphere. -/
theorem alongCurve_pullModel_eq {Ψ : ℍ[ℝ] → ℂ × ℂ} (hΨ : ContDiff ℝ ∞ Ψ) {c : ℝ → ℍ[ℝ]} {τ : ℝ}
    (hc : DifferentiableAt ℝ c τ) (hn : ∀ᶠ s in 𝓝 τ, ‖c s‖ = 1) :
    alongCurve (pullModel Ψ) c τ = hopfForm (Ψ (c τ)) (deriv (fun s => Ψ (c s)) τ) := by
  rw [alongCurve_eq_clm hc.hasDerivAt hn (pullModel_eq_pullForm hΨ · (c τ)), pullForm,
    ((hΨ.differentiable (by simp) (c τ)).hasFDerivAt.comp_hasDerivAt τ hc.hasDerivAt).deriv
      (f := fun s => Ψ (c s))]
  rfl

/-- The pullback along a curve in space-time. -/
theorem alongCurveCylinder_pathModel_eq (hΨ : ContDiff ℝ ∞ Ψ) {γ : ℝ → ℝ × ℍ[ℝ]} {τ : ℝ}
    (hc : DifferentiableAt ℝ γ τ) (hn : ∀ᶠ s in 𝓝 τ, ‖(γ s).2‖ = 1) :
    alongCurveCylinder (pathModel Ψ) γ τ = hopfForm (Ψ (γ τ)) (deriv (fun s => Ψ (γ s)) τ) := by
  have h1 : HasDerivAt γ (deriv (fun s => (γ s).1) τ, deriv (fun s => (γ s).2) τ) τ :=
    hc.fst.hasDerivAt.prodMk hc.snd.hasDerivAt
  have h2 : alongCurve (pathModel Ψ (γ τ).1).2 (fun s => (γ s).2) τ =
      (pullForm Ψ (γ τ)).comp (ContinuousLinearMap.inr ℝ ℝ ℍ[ℝ]) (deriv (fun s => (γ s).2) τ) :=
    alongCurve_eq_clm hc.snd.hasDerivAt hn fun a => pathModel_snd hΨ _ a _
  rw [alongCurveCylinder, h2, pathModel_fst,
    ((hΨ.differentiable (by simp) (γ τ)).hasFDerivAt.comp_hasDerivAt τ h1).deriv
      (f := fun s => Ψ (γ s)), ContinuousLinearMap.comp_apply, ← map_smul, ← map_add]
  simp [pullForm]

/-- The holonomies around two curves along which two connections take the same values. -/
theorem holonomyCylinder_eq_holonomyAround {A : PairPath} {γ : ℝ → ℝ × ℍ[ℝ]} {B : Form}
    {c : ℝ → ℍ[ℝ]} (h : ∀ τ, alongCurveCylinder A γ τ = alongCurve B c τ) :
    holonomyCylinder A γ = holonomyAround B c := by
  have h' : alongCurveCylinder A γ = alongCurve B c := funext h
  unfold holonomyCylinder holonomyAround transport IsTransportCylinder IsTransport
  rw [h']

/-- Every disc of pairs of complex numbers is the image of a disc on the sphere. -/
theorem exists_isPullDisc {f : EuclideanSpace ℝ (Fin 2) → ℂ × ℂ} (hf : ContDiff ℝ ∞ f)
    (h0 : f 0 ≠ 0) (hm : ∀ y, ‖y‖ ≤ 1 → y ≠ 0 → f y ∈ twoCone) :
    ∃ (Φ : ℍ[ℝ] → ℂ × ℂ) (δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]), ContDiff ℝ ∞ Φ ∧
      IsPullDisc Φ δ ∧ ∀ y, ‖y‖ ≤ 2 → Φ (δ y) = f y := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨2, 3, by norm_num, by norm_num⟩
  set q : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun y =>
    √(1 - ‖y‖ ^ 2 / 16) • 1 + (y 0 / 4) • imUnit 0 + (y 1 / 4) • imUnit 1
  set δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ] := fun y => b y • q y
  have hb {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 2) : δ y = q y := by
    simp only [δ]
    rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy), one_smul]
  have hδ : ContDiff ℝ ∞ δ := contDiff_iff_contDiffAt.2 fun y => by
    rcases lt_or_ge ‖y‖ 4 with hy | hy
    · have h1 : 1 - ‖y‖ ^ 2 / 16 ≠ 0 := by nlinarith [norm_nonneg y]
      have h2 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin 2) => √(1 - ‖y‖ ^ 2 / 16)) y :=
        ContDiffAt.sqrt (contDiffAt_const.sub
          ((contDiff_norm_sq ℝ).contDiffAt.div_const 16)) h1
      refine b.contDiff.contDiffAt.smul (((h2.smul contDiffAt_const).add ?_).add ?_)
      · fun_prop
      · fun_prop
    · refine (contDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_norm.tendsto y).eventually_const_lt
        (show (3 : ℝ) < ‖y‖ by linarith)] with z hz
      simp only [δ]
      rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le), zero_smul]
  have hΦ {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 2) :
      !₂[4 * (δ y).imI, 4 * (δ y).imJ] = y := by
    rw [hb hy]
    ext i
    fin_cases i <;> simp [q, imUnit_coords] <;> ring
  refine ⟨fun x => f !₂[4 * x.imI, 4 * x.imJ], δ, hf.comp ?_, ⟨hδ, fun y hy => ?_, ?_, ?_⟩, ?_⟩
  · have h2 := Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff (n := ∞)
    have hI : ContDiff ℝ ∞ fun x : ℍ[ℝ] => x.imI :=
      (EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp h2
    have hJ : ContDiff ℝ ∞ fun x : ℍ[ℝ] => x.imJ :=
      (EuclideanSpace.proj (2 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff.comp h2
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [contDiff_const.mul hI, contDiff_const.mul hJ]
  · rw [hb (hy.trans one_le_two), ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← real_inner_self_eq_norm_sq, inner_eq_components]
    have h1 : 0 ≤ 1 - ‖y‖ ^ 2 / 16 := by nlinarith [norm_nonneg y]
    have h2 := Real.mul_self_sqrt h1
    have h3 := EuclideanSpace.real_norm_sq_eq y
    rw [Fin.sum_univ_two] at h3
    simp [q, imUnit_coords, re_imUnit]
    linarith
  · exact (congrArg f (hΦ (by simp))).trans_ne h0
  · exact fun y hy hy0 => (congrArg (· ∈ twoCone) (congrArg f (hΦ (hy.trans one_le_two)))).mpr
      (hm y hy hy0)
  · exact fun y hy => congrArg f (hΦ hy)

/-- The holonomies of the pullback around the circles of a disc in space-time are those around a
disc on the sphere. -/
theorem exists_pullDisc_cylinder (hΨ : ContDiff ℝ ∞ Ψ) {δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ]}
    (hδ : ContDiff ℝ ∞ δ) (hn : ∀ y, ‖y‖ ≤ 1 → ‖(δ y).2‖ = 1) (h0 : Ψ (δ 0) ≠ 0)
    (hm : ∀ y, ‖y‖ ≤ 1 → y ≠ 0 → Ψ (δ y) ∈ twoCone) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ (Φ : ℍ[ℝ] → ℂ × ℂ) (δ' : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]), ContDiff ℝ ∞ Φ ∧
      IsPullDisc Φ δ' ∧ (∀ y, ‖y‖ ≤ 2 → Φ (δ' y) = Ψ (δ (r • y))) ∧
      holonomyCylinder (pathModel Ψ) (fun τ => δ (r • !₂[Real.cos τ, Real.sin τ])) =
        holonomyAround (pullModel Φ) fun τ => δ' !₂[Real.cos τ, Real.sin τ] := by
  have hrn {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) : ‖r • y‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_one₀ hr1 (norm_nonneg y) hy
  have hδr : ContDiff ℝ ∞ fun y => δ (r • y) := hδ.comp (contDiff_id.const_smul r)
  obtain ⟨Φ, δ', hΦ, hδ', h⟩ := exists_isPullDisc (hΨ.comp hδr) (by simpa using h0)
    fun y hy hy0 => hm _ (hrn hy) (smul_ne_zero hr.ne' hy0)
  refine ⟨Φ, δ', hΦ, hδ', h, holonomyCylinder_eq_holonomyAround fun τ => ?_⟩
  have h1 : (fun s => Φ (δ' (circlePoint s))) = fun s => Ψ (δ (r • circlePoint s)) :=
    funext fun s => h _ ((norm_circlePoint s).le.trans one_le_two)
  refine (alongCurveCylinder_pathModel_eq (γ := fun τ => δ (r • circlePoint τ)) hΨ
    ((hδr.comp contDiff_circlePoint).differentiable (by simp) τ)
    (.of_forall fun s => hn _ (hrn (norm_circlePoint s).le))).trans ?_
  refine Eq.trans ?_ (alongCurve_pullModel_eq (c := fun τ => δ' (circlePoint τ)) hΦ
    ((hδ'.contDiff.comp contDiff_circlePoint).differentiable (by simp) τ)
    (.of_forall fun s => hδ'.norm_eq _ (norm_circlePoint s).le)).symm
  rw [h1, congrFun h1 τ]

/-- The tangent vector of space-time with given components in the frame. -/
def frameMap (x : ℍ[ℝ]) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ × ℍ[ℝ] where
  toFun w := (w 0, ∑ k : Fin 3, w k.succ • (x * imUnit k))
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r w := by simp [mul_smul, Finset.smul_sum]

/-- A vector whose second component is orthogonal to the point has components in the frame. -/
theorem mem_range_frameMap {x : ℍ[ℝ]} (hx : ‖x‖ = 1) {v : ℝ × ℍ[ℝ]} (hv : inner ℝ x v.2 = 0) :
    v ∈ LinearMap.range (frameMap x) := by
  obtain ⟨c, hc⟩ := exists_sum_smul_mul_imUnit_eq hx hv
  exact ⟨Fin.cons v.1 c, Prod.ext rfl hc⟩

/-- A linear map of the plane to a plane which is onto is injective. -/
theorem eq_zero_of_surjective {V W : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (hVW : Module.finrank ℝ V = Module.finrank ℝ W) {L : V →ₗ[ℝ] W} (hL : Function.Surjective L)
    {y : V} (hy : L y = 0) : y = 0 :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hVW).2 hL (hy.trans (map_zero L).symm)

/-- Where a disc crosses the surface, one of the two numbers has a simple zero on it. -/
theorem IsHopfMapAlong.exists_simple_zero (h : IsHopfMapAlong S R Ψ) (hS : ∀ p ∈ S, ‖p.2‖ = 1)
    {δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ]} (hδ : ContDiff ℝ ∞ δ)
    (hn : ∀ᶠ y in 𝓝 0, ‖(δ y).2‖ = 1) (h0 : δ 0 ∈ S)
    (ht : ∀ V ζ, δ 0 ∈ V → IsSurfaceFunctionOn S V ζ → Function.Surjective
      (fderiv ℝ (fun y => ζ (δ y).1 (‖(δ y).2‖⁻¹ • (δ y).2)) 0)) :
    ∃ T : ℂ × ℂ →L[ℝ] ℂ,
      (T = ContinuousLinearMap.snd ℝ ℂ ℂ ∨ T = ContinuousLinearMap.fst ℝ ℂ ℂ) ∧
        T (Ψ (δ 0)) = 0 ∧ ∀ y, T (fderiv ℝ (fun y => Ψ (δ y)) 0 y) = 0 → y = 0 := by
  have hs := ht _ _ (Set.mem_univ _) (h.isSurfaceFunctionOn hS)
  have hd : DifferentiableAt ℝ (fun y => Ψ (δ y)) 0 :=
    (h.contDiff.comp hδ).differentiable (by simp) 0
  have he : (fun y => (Ψ ((δ y).1, ‖(δ y).2‖⁻¹ • (δ y).2)).1 *
      (Ψ ((δ y).1, ‖(δ y).2‖⁻¹ • (δ y).2)).2) =ᶠ[𝓝 0] fun y => (Ψ (δ y)).1 * (Ψ (δ y)).2 := by
    filter_upwards [hn] with y hy
    rw [hy, inv_one, one_smul]
  rw [he.fderiv_eq, fderiv_fun_mul hd.fst hd.snd] at hs
  have h1 (y) : fderiv ℝ (fun y => (Ψ (δ y)).1) 0 y = (fderiv ℝ (fun y => Ψ (δ y)) 0 y).1 := by
    rw [(hd.hasFDerivAt.fst).fderiv]
    rfl
  have h2 (y) : fderiv ℝ (fun y => (Ψ (δ y)).2) 0 y = (fderiv ℝ (fun y => Ψ (δ y)) 0 y).2 := by
    rw [(hd.hasFDerivAt.snd).fderiv]
    rfl
  have hf : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ ℂ := by simp
  rcases (h.mem_surface_iff _ (hS _ h0)).1 h0 with h3 | h3
  · refine ⟨_, .inr rfl, h3, fun y hy => eq_zero_of_surjective hf
      (L := ContinuousLinearMap.toLinearMap ((Ψ (δ 0)).1 • fderiv ℝ (fun y => (Ψ (δ y)).2) 0 +
        (Ψ (δ 0)).2 • fderiv ℝ (fun y => (Ψ (δ y)).1) 0)) hs ?_⟩
    show (Ψ (δ 0)).1 * fderiv ℝ (fun y => (Ψ (δ y)).2) 0 y +
      (Ψ (δ 0)).2 * fderiv ℝ (fun y => (Ψ (δ y)).1) 0 y = 0
    rw [h3, h1, show (fderiv ℝ (fun y => Ψ (δ y)) 0 y).1 = 0 from hy, zero_mul, mul_zero, add_zero]
  · refine ⟨_, .inl rfl, h3, fun y hy => eq_zero_of_surjective hf
      (L := ContinuousLinearMap.toLinearMap ((Ψ (δ 0)).1 • fderiv ℝ (fun y => (Ψ (δ y)).2) 0 +
        (Ψ (δ 0)).2 • fderiv ℝ (fun y => (Ψ (δ y)).1) 0)) hs ?_⟩
    show (Ψ (δ 0)).1 * fderiv ℝ (fun y => (Ψ (δ y)).2) 0 y +
      (Ψ (δ 0)).2 * fderiv ℝ (fun y => (Ψ (δ y)).1) 0 y = 0
    rw [h3, h2, show (fderiv ℝ (fun y => Ψ (δ y)) 0 y).2 = 0 from hy, zero_mul, mul_zero, add_zero]

/-- Where a disc crosses the sheet, the two imaginary parts are coordinates on it. -/
theorem IsHopfMapAlong.eq_zero_of_imPair (h : IsHopfMapAlong S R Ψ) (hR : IsSheet S R)
    {δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ]} (hδ : ContDiff ℝ ∞ δ)
    (hn : ∀ᶠ y in 𝓝 0, ‖(δ y).2‖ = 1) (h0 : δ 0 ∈ R) (h0' : δ 0 ∉ S)
    (ht : ∀ φ : ℝ × ℝ → ℝ × ℍ[ℝ], ContDiff ℝ ∞ φ → φ 0 = δ 0 → (∀ᶠ v in 𝓝 0, φ v ∈ R) →
      Function.Injective (fderiv ℝ φ 0) →
        Function.Injective fun q : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) =>
          fderiv ℝ δ 0 q.1 + fderiv ℝ φ 0 q.2) {y : EuclideanSpace ℝ (Fin 2)}
    (hy : imPair (fderiv ℝ (fun y => Ψ (δ y)) 0 y) = 0) : y = 0 := by
  obtain ⟨-, hR1, hR2⟩ := hR
  obtain ⟨φ, U, ε, hε, hU, h0U, hφ, hφ0, hφi, -, h1⟩ := hR2 _ h0
  have hφR : ∀ᶠ v in 𝓝 0, φ v ∈ R := by
    rcases h1 with ⟨h1, -⟩ | ⟨-, h1, -⟩
    · filter_upwards [ball_mem_nhds (0 : ℝ × ℝ) hε,
        (hφ.continuous.tendsto 0).eventually (hU.mem_nhds (hφ0 ▸ h0U))] with v hv hvU
      exact (h1.symm.subset ⟨⟨v, hv, rfl⟩, hvU⟩).1
    · exact absurd (hφ0 ▸ (h1 0 ⟨mem_ball_self hε, (le_refl (0 : ℝ) :)⟩).2 rfl) h0'
  have hi := ht φ hφ hφ0 hφR hφi
  set x := (δ 0).2
  have hx : ‖x‖ = 1 := hR1 _ h0
  set L : EuclideanSpace ℝ (Fin 2) × (ℝ × ℝ) →ₗ[ℝ] ℝ × ℍ[ℝ] :=
    ((fderiv ℝ δ 0).coprod (fderiv ℝ φ 0)).toLinearMap
  have hL : LinearMap.range L = LinearMap.range (frameMap x) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨q, rfl⟩
      have h2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ × ℍ[ℝ]}
          (hf : ContDiff ℝ ∞ f) (hf1 : ∀ᶠ y in 𝓝 0, ‖(f y).2‖ = 1) (hf0 : f 0 = δ 0) (v : E) :
          fderiv ℝ f 0 v ∈ LinearMap.range (frameMap x) := by
        refine mem_range_frameMap hx ?_
        have h3 := inner_fderiv_eq_zero (hf.snd.differentiable (by simp) 0) hf1 v
        rw [((hf.differentiable (by simp) 0).hasFDerivAt.snd).fderiv, hf0] at h3
        exact h3
      exact add_mem (h2 hδ hn rfl _) (h2 hφ (hφR.mono fun v hv => hR1 _ hv) hφ0 _)
    · rw [LinearMap.finrank_range_of_inj (f := L) hi]
      exact (LinearMap.finrank_range_le _).trans (by simp)
  have hd := h.contDiff.differentiable (by simp) (δ 0)
  have h3 (v) : fderiv ℝ (fun y => Ψ (δ y)) 0 v = fderiv ℝ Ψ (δ 0) (fderiv ℝ δ 0 v) := by
    rw [(hd.hasFDerivAt.comp 0 (hδ.differentiable (by simp) 0).hasFDerivAt).fderiv
      (f := fun y => Ψ (δ y))]
    rfl
  have h4 (v) : imPair (fderiv ℝ Ψ (δ 0) (fderiv ℝ φ 0 v)) = 0 := by
    have hd' : HasFDerivAt Ψ (fderiv ℝ Ψ (δ 0)) (φ 0) := by
      rw [hφ0]
      exact hd.hasFDerivAt
    have h5 : HasFDerivAt (fun v => imPair (Ψ (φ v)))
        (imPair.comp ((fderiv ℝ Ψ (δ 0)).comp (fderiv ℝ φ 0))) 0 :=
      imPair.hasFDerivAt.comp 0 (hd'.comp 0 (hφ.differentiable (by simp) 0).hasFDerivAt)
    have h6 : HasFDerivAt (fun v => imPair (Ψ (φ v))) (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ) 0 :=
      (hasFDerivAt_const (0 : ℝ × ℝ) 0).congr_of_eventuallyEq (hφR.mono fun v hv => by
        obtain ⟨h7, h8⟩ := (h.mem_sheet_iff _ (hR1 _ hv)).1 hv
        exact Prod.ext (Complex.nonneg_iff.1 h7).2.symm (Complex.nonneg_iff.1 h8).2.symm)
    exact congrArg (fun A : ℝ × ℝ →L[ℝ] ℝ × ℝ => A v) (h5.unique h6)
  refine eq_zero_of_surjective (by simp) (L := (imPair.comp
    (fderiv ℝ (fun y => Ψ (δ y)) 0)).toLinearMap) (fun z => ?_) hy
  obtain ⟨w, hw⟩ := h.surjective_im _ hx h0 h0' z
  obtain ⟨q, hq⟩ := hL.symm.le ⟨w, rfl⟩
  refine ⟨q.1, ?_⟩
  rw [surfaceDeriv_eq_of_hasFDerivAt (g := fun p => imPair (Ψ p))
    (imPair.hasFDerivAt.comp _ hd.hasFDerivAt)] at hw
  have h5 : imPair (fderiv ℝ Ψ (δ 0) (fderiv ℝ δ 0 q.1 + fderiv ℝ φ 0 q.2)) = z :=
    (congrArg (fun v => imPair (fderiv ℝ Ψ (δ 0) v)) hq).trans hw
  rw [map_add, map_add, h4, add_zero, ← h3] at h5
  exact h5

/-- **The flat model connection** of a surface with a sheet that a map to the Hopf link
describes. -/
theorem IsHopfMapAlong.isSingularModelAlong (h : IsHopfMapAlong S R Ψ) (hS : ∀ p ∈ S, ‖p.2‖ = 1)
    (hR : IsSheet S R) : IsSingularModelAlong S R (pathModel Ψ) := by
  have hsm {v : ℝ × ℍ[ℝ] → ℝ × ℍ[ℝ]} (hv : ContDiff ℝ ∞ v) {p : ℝ × ℍ[ℝ]}
      (hp : ‖p.2‖⁻¹ • p.2 ∈ sliceComplement S R p.1) : ContDiffAt ℝ ∞
        (fun p => pullForm Ψ (p.1, ‖p.2‖⁻¹ • p.2) (v (p.1, ‖p.2‖⁻¹ • p.2))) p := by
    have hp0 : p.2 ≠ 0 := fun h0 => by simp [h0, sliceComplement] at hp
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℍ[ℝ] => (p.1, ‖p.2‖⁻¹ • p.2)) p :=
      contDiffAt_fst.prodMk (((contDiffAt_snd.norm ℝ hp0).inv (norm_ne_zero_iff.2 hp0)).smul
        contDiffAt_snd)
    exact ((contDiffAt_pullForm h.contDiff (h.mem_twoCone hp)).comp p h1).clm_apply
      (hv.contDiffAt.comp p h1)
  have hre (p v) : (hopfForm p v).re = 0 := by simp [hopfForm_apply, re_imUnit]
  have h1 {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ sliceComplement S R t) :
      (restrict (sliceComplement S R t) (pathModel Ψ t)).1 x = pullForm Ψ (t, x) (1, 0) :=
    Set.indicator_of_mem hx _
  have h2 (a : Fin 3) {t : ℝ} {x : ℍ[ℝ]} (hx : x ∈ sliceComplement S R t) :
      (restrict (sliceComplement S R t) (pathModel Ψ t)).2 a x =
        pullForm Ψ (t, x) (0, x * imUnit a) :=
    (Set.indicator_of_mem hx _).trans (pathModel_snd h.contDiff t a x)
  refine ⟨⟨fun p hp => ?_, fun a p hp => ?_,
      fun t x => ⟨?_, fun hx => ?_, fun a => ⟨?_, fun hx => ?_⟩⟩⟩,
    fun p _ => ⟨Set.univ, fun _ _ => imUnit 0, fun _ _ _ => 0, fun _ _ _ => 0, isOpen_univ,
      Set.mem_univ p, contDiffOn_const, fun k => ⟨contDiffOn_const, contDiffOn_const⟩,
      fun t x hx _ => ⟨re_imUnit 0, ?_, fun k => ?_, fun ⟨k, hk⟩ => ?_⟩⟩, fun δ hδ hball => ?_⟩
  · exact (hsm (v := fun _ => (1, 0)) contDiff_const hp).contDiffWithinAt.congr
      (fun q hq => h1 hq) (h1 hp)
  · exact (hsm (v := fun p => (0, p.2 * imUnit a)) (contDiff_const.prodMk
      (contDiff_snd.mul contDiff_const)) hp).contDiffWithinAt.congr (fun q hq => h2 a hq) (h2 a hp)
  · by_cases hx : x ∈ sliceComplement S R t
    · rw [h1 hx]
      exact hre _ _
    · exact congrArg (fun q : ℍ[ℝ] => q.re) (Set.indicator_of_notMem hx _)
  · exact Set.indicator_of_notMem hx _
  · by_cases hx : x ∈ sliceComplement S R t
    · rw [h2 a hx]
      exact hre _ _
    · exact congrArg (fun q : ℍ[ℝ] => q.re) (Set.indicator_of_notMem hx _)
  · exact Set.indicator_of_notMem hx _
  · exact norm_imUnit 0
  · simpa only [zero_smul] using curvature_pathModel h.contDiff (h.mem_twoCone hx) k
  · simp at hk
  have hn (y) (hy : ‖y‖ ≤ 1) : ‖(δ y).2‖ = 1 := (hball y hy).1
  have hn' : ∀ᶠ y in 𝓝 0, ‖(δ y).2‖ = 1 :=
    eventually_of_mem (closedBall_mem_nhds 0 one_pos) fun y hy =>
      hn y (mem_closedBall_zero_iff.1 hy)
  have hm (y) (hy : ‖y‖ ≤ 1) (hy0 : y ≠ 0) : Ψ (δ y) ∈ twoCone :=
    h.mem_twoCone ⟨hn y hy, fun h1 => (hball y hy).2 hy0 (.inl h1),
      fun h1 => (hball y hy).2 hy0 (.inr h1)⟩
  have h0 : Ψ (δ 0) ≠ 0 := h.ne_zero _ (hn 0 (by simp))
  have hd : DifferentiableAt ℝ (fun y => Ψ (δ y)) 0 :=
    (h.contDiff.comp hδ).differentiable (by simp) 0
  have hder {r : ℝ} {Φ : ℍ[ℝ] → ℂ × ℂ} {δ' : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
      (hΦ : ContDiff ℝ ∞ Φ) (hδ' : IsPullDisc Φ δ') (h1 : ∀ y, ‖y‖ ≤ 2 → Φ (δ' y) = Ψ (δ (r • y)))
      (y : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ Φ (δ' 0) (fderiv ℝ δ' 0 y) = r • fderiv ℝ (fun y => Ψ (δ y)) 0 y := by
    have h2 := (hΦ.differentiable (by simp) (δ' 0)).hasFDerivAt.comp 0
      (hδ'.contDiff.differentiable (by simp) 0).hasFDerivAt
    have h3 : HasFDerivAt (fun y => Ψ (δ (r • y))) (r • fderiv ℝ (fun y => Ψ (δ y)) 0) 0 := by
      refine ((h.contDiff.comp (hδ.comp (contDiff_id.const_smul r))).differentiable (by simp)
        0).hasFDerivAt.congr_fderiv ?_
      exact (fderiv_comp_smul (f := fun y => Ψ (δ y)) r).trans (by rw [smul_zero])
    exact congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ × ℂ => A y)
      (h2.unique (h3.congr_of_eventuallyEq (eventually_of_mem (closedBall_mem_nhds 0 two_pos)
        fun y hy => h1 y (mem_closedBall_zero_iff.1 hy))))
  refine ⟨fun hS0 ht => ?_, fun hR0 hS0 ht => ?_⟩
  · obtain ⟨T, hT, hT0, hT1⟩ := h.exists_simple_zero hS hδ hn' hS0 ht
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
    obtain ⟨Φ, δ', hΦ, hδ', h1, h2⟩ := exists_pullDisc_cylinder h.contDiff hδ hn h0 hm hr.1 hr.2
    rw [h2]
    refine (hδ'.re_holonomyAround_eq_zero hΦ hT ?_ fun y hy => hT1 y ?_).symm
    · rw [h1 0 (by simp), smul_zero, hT0]
    · rw [hder hΦ hδ' h1, map_smul] at hy
      exact (smul_eq_zero.1 hy).resolve_left hr.1.ne'
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
    obtain ⟨Φ, δ', hΦ, hδ', h1, h2⟩ := exists_pullDisc_cylinder h.contDiff hδ hn h0 hm hr.1 hr.2
    have h3 : Φ (δ' 0) = Ψ (δ 0) := by rw [h1 0 (by simp), smul_zero]
    have h4 := (h.mem_sheet_iff _ (hn 0 (by simp))).1 hR0
    have h5 := not_or.1 ((h.mem_surface_iff _ (hn 0 (by simp))).not.1 hS0)
    rw [h2]
    refine (hδ'.holonomyAround_eq_neg_one hΦ ?_ ?_ fun y hy => ?_).symm
    · rw [h3]
      exact ⟨(Complex.pos_iff.1 (h4.1.lt_of_ne' h5.1)).1,
        (Complex.pos_iff.1 (h4.2.lt_of_ne' h5.2)).1⟩
    · rw [h3]
      exact Prod.ext (Complex.nonneg_iff.1 h4.1).2.symm (Complex.nonneg_iff.1 h4.2).2.symm
    · rw [hder hΦ hδ' h1, map_smul] at hy
      exact h.eq_zero_of_imPair hR hδ hn' hR0 hS0 ht ((smul_eq_zero.1 hy).resolve_left hr.1.ne')

end FurtherProofs.SingularModel
