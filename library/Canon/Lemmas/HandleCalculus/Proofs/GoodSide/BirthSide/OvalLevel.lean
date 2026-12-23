/-
The window tube in the new level of a birth.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Graph
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Oval
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.OneTwo
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Crossings.Radial
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Moving

/-!
# The window tube in the new level

The window about the minimum of the pit gives a tube in the new level of a birth over the oval:
its normal coordinate is `-i/5 + w/80` for `‖w‖ ≤ 2` and stays in the disc of radius `1/4`.
Moving the centre and the scaling linearly carries it to the tube of every radial scaling of size
`ε / 2`, and the last coordinate stays less than `ε` on the way.

## Main definitions and results

* `HandleCalculus.BirthSide.normalSwap`, `HandleCalculus.BirthSide.windowFiber`;
* `HandleCalculus.BirthSide.ovalModel_ovalPoint`: the oval and the lower graph;
* `HandleCalculus.BirthSide.exists_windowTube`: the tube in a copy of the new level;
* `HandleCalculus.BirthSide.exists_windowFamily`: the motion to a radial tube.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.BirthSide

open BirthModel Cerf

/-- The exchange of the two normal coordinates. -/
def normalSwap : ℂ →L[ℝ] ℂ := Complex.imCLM.smulRight 1 + Complex.reCLM.smulRight Complex.I

theorem normalSwap_apply (v : ℂ) : (normalSwap v).re = v.im ∧ (normalSwap v).im = v.re := by
  simp [normalSwap]

theorem norm_normalSwap (v : ℂ) : ‖normalSwap v‖ = ‖v‖ := by
  obtain ⟨h1, h2⟩ := normalSwap_apply v
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply, h1, h2,
    add_comm]

/-- The centre of the window. -/
def windowCentre : ℂ := ⟨0, -1 / 5⟩

/-- The scaling of the window: `1 / 80` up to the radius two, bounded times the radius. -/
def windowScale (w : ℂ) : ℝ := squeezeFactor (‖(1 / 2 : ℝ) • w‖ ^ 2) / 80

theorem contDiff_windowScale : ContDiff ℝ ∞ windowScale :=
  (contDiff_squeezeFactor.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.const_smul _))).div_const _

theorem windowScale_pos (w : ℂ) : 0 < windowScale w :=
  div_pos (squeezeFactor_pos _) (by norm_num)

/-- The scaling up to the radius two. -/
theorem windowScale_eq {w : ℂ} (hw : ‖w‖ ≤ 2) : windowScale w = 1 / 80 := by
  have h : ‖(1 / 2 : ℝ) • w‖ ^ 2 ≤ 1 := by
    rw [norm_smul]; norm_num; linarith [abs_norm w]
  rw [windowScale, squeezeFactor, squeezeStretch_of_le h]
  norm_num

/-- The window has the radius `1 / 20`. -/
theorem norm_windowScale_smul_le (w : ℂ) : ‖windowScale w • w‖ ≤ 1 / 20 := by
  have h := Cerf.norm_squeeze_lt ((1 / 2 : ℝ) • w)
  have e : windowScale w • w = (1 / 40 : ℝ) • Cerf.squeeze ((1 / 2 : ℝ) • w) := by
    simp only [Cerf.squeeze, squeezeMix, windowScale, smul_smul]
    congr 1
    ring
  rw [e, norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith

/-- The scaling grows along the rays. -/
theorem rayDeriv_windowScale_pos (w : ℂ) : 0 < rayDeriv windowScale w := by
  set n := ‖(1 / 2 : ℝ) • w‖ ^ 2
  have hl : HasDerivAt (fun t : ℝ => w + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add w
  have hd := (contDiff_windowScale.differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  have hq : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 * n) (2 * n) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).mul_const n
  have hF := ((contDiff_squeezeFactor.differentiable (by simp) n).hasDerivAt.comp_of_eq (0 : ℝ) hq
    (by simp)).div_const 80
  have e : windowScale ∘ (fun t : ℝ => w + t • w) =
      fun t => squeezeFactor ((1 + t) ^ 2 * n) / 80 := funext fun t => by
    simp only [Function.comp_apply, windowScale, n]
    rw [show w + t • w = (1 + t) • w by module, smul_comm, norm_smul (1 + t), mul_pow,
      Real.norm_eq_abs, sq_abs]
  rw [e] at hd
  rw [rayDeriv, hd.unique hF, windowScale, show ‖(1 / 2 : ℝ) • w‖ ^ 2 = n from rfl]
  have := squeezeFactor_slope_pos (x := n) (by positivity)
  linarith

/-- The normal coordinate between the window and a radial scaling. -/
def windowFiber (θ : ℝ) (η : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℂ :=
  (1 - θ) • windowCentre + ((1 - θ) * windowScale p.2 + θ * η p) • p.2

theorem windowFiber_zero (η : ℝ × ℂ → ℝ) (p : ℝ × ℂ) :
    windowFiber 0 η p = windowCentre + windowScale p.2 • p.2 := by
  simp [windowFiber]

theorem windowFiber_one (η : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : windowFiber 1 η p = η p • p.2 := by
  simp [windowFiber]

/-- The coordinate stays in the disc and its imaginary part is less than `ε`. -/
theorem windowFiber_bounds {θ ε : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) (1 / 4))
    {η : ℝ × ℂ → ℝ} {p : ℝ × ℂ} (hη : ‖η p • p.2‖ ≤ ε / 2) :
    ‖windowFiber θ η p‖ ≤ 1 / 4 ∧ (windowFiber θ η p).im < ε := by
  set V₀ := windowCentre + windowScale p.2 • p.2
  have e : windowFiber θ η p = (1 - θ) • V₀ + θ • (η p • p.2) := by
    simp only [windowFiber, V₀, smul_add, smul_smul, add_smul, add_assoc]
  have hc : ‖windowCentre‖ = 1 / 5 := by
    rw [Complex.norm_def, Complex.normSq_apply, windowCentre]
    norm_num [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num]
  have h0 : ‖V₀‖ ≤ 1 / 4 :=
    (norm_add_le _ _).trans (by linarith [norm_windowScale_smul_le p.2])
  have h1 : V₀.im ≤ -3 / 20 := by
    have := (Complex.abs_im_le_norm (windowScale p.2 • p.2)).trans (norm_windowScale_smul_le p.2)
    show windowCentre.im + _ ≤ _
    linarith [(abs_le.1 this).2, show windowCentre.im = -1 / 5 from rfl]
  have h2 : (η p • p.2).im ≤ ε / 2 := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hη)
  rw [e]
  refine ⟨(norm_add_le _ _).trans ?_, ?_⟩
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hθ.2),
      Real.norm_of_nonneg hθ.1]
    nlinarith [hθ.1, hθ.2, hε.2]
  · rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]
    nlinarith [hθ.1, hθ.2, hε.1]

/-- The window of the new level read in the lower side. -/
theorem normalSwap_windowFiber {w : ℂ} (hw : ‖w‖ ≤ 2) (η : ℝ × ℂ → ℝ) (s : ℝ) :
    normalSwap (windowFiber 0 η (s, w)) = ovalWindow (normalSwap w) := by
  rw [windowFiber_zero, windowScale_eq hw, map_add, map_smul, ovalWindow]
  congr 1
  obtain ⟨h1, h2⟩ := normalSwap_apply windowCentre
  exact Complex.ext (h1.trans (by simp [windowCentre])) (h2.trans (by simp [windowCentre]))

/-- The point over the oval is on the lower graph over the point of the lower side. -/
theorem ovalModel_ovalPoint (s : ℝ) {v : ℂ} (hv : ‖v‖ ≤ 1 / 4) (hre : v.im ≤ 0) :
    ovalModel (ovalPoint (s, v)) = sideLift (-1) (ovalTube (s, normalSwap v)) := by
  obtain ⟨h1, h2⟩ := normalSwap_apply v
  obtain ⟨-, hc, -⟩ := planeHeight_ovalTube (p := (s, normalSwap v)) (by rwa [norm_normalSwap])
  obtain ⟨e0, e1, e2, e3⟩ := sideLift_apply (-1) (ovalTube (s, normalSwap v))
  obtain ⟨o0, o1, o2⟩ := ovalTube_apply (s, normalSwap v)
  obtain ⟨m0, m1, m2, m3⟩ := ovalModel_apply (ovalPoint (s, v))
  have hp : (ovalPoint (s, normalSwap v)).1 = (ovalPoint (s, v)).1 := by
    simp [ovalPoint, norm_normalSwap]
  ext i
  fin_cases i
  · exact m0.trans (((congrArg (fun z : ℂ => -1 * (1 + z.re) / (1 - z.re)) hp).symm).trans
      (o0.symm.trans e0.symm))
  · exact m1.trans ((congrArg Complex.im hp).symm.trans (o1.symm.trans e1.symm))
  · exact m2.trans (h2.symm.trans (o2.symm.trans e2.symm))
  · refine m3.trans (Eq.trans ?_ e3.symm)
    show v.im = _
    rw [hc, h1, neg_neg, Real.sqrt_sq_eq_abs, abs_of_nonpos hre]
    ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {G G' : M → ℝ} {a a₀ c₀ : ℝ} {ψ : OpenPartialHomeomorph M (Space 3)}
  {Y : M → EuclideanSpace ℝ (Fin 4)} {h' : M → ℝ} {N' : ClosedOrientedManifold 3}
  {κ' : N'.carrier → M} (hb : IsBirth G G' 1 a₀ c₀ ψ)
  (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
    differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 1) (ψ x))
  (hheight : ∀ x ∈ ψ.source, h' x = a * height (morseSign 1) 0 (ψ x))
include hread hheight

/-- The tubes between the window and a radial scaling in the level. -/
theorem isTubeSystem_windowFiber {θ ε : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) (1 / 4))
    {η : ℝ × ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hpos : ∀ p, 0 < η p)
    (hper : ∀ s w, η (s + 2 * Real.pi, w) = η (s, w))
    (hray : ∀ s w, 0 < rayDeriv (fun v => η (s, v)) w) (hle : ∀ p, ‖η p • p.2‖ ≤ ε / 2) :
    IsTubeSystem {x | h' x = 0} fun _ : Fin 1 => fun p =>
      hb.ovalChart.symm (boxCoords (ovalPoint (p.1, windowFiber θ η p))) := by
  set ξ : ℝ × ℂ → ℝ := fun p => (1 - θ) * windowScale p.2 + θ * η p
  have hξ : ContDiff ℝ ∞ ξ :=
    (contDiff_const.mul (contDiff_windowScale.comp contDiff_snd)).add (contDiff_const.mul hη)
  have hξpos : ∀ p, 0 < ξ p := fun p =>
    convex_Ioi (0 : ℝ) (windowScale_pos p.2) (hpos p) (sub_nonneg.2 hθ.2) hθ.1
      (sub_add_cancel 1 θ)
  have hξray : ∀ s w, 0 < rayDeriv (fun v => ξ (s, v)) w := fun s w =>
    rayDeriv_combination_pos (contDiff_windowScale.differentiable (by simp) w)
      ((hη.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) w)
      (rayDeriv_windowScale_pos w) (hray s w) hθ
  refine hb.isTubeSystem_ovalFiber hread hheight (V := windowFiber θ η)
    (contDiff_const.add (hξ.smul contDiff_snd)) (fun s w => by simp [windowFiber, hper])
    (fun p => ?_) (fun s => ?_) fun p => (windowFiber_bounds hθ hε (hle p)).1
  · have e : (fun p : ℝ × ℂ => (p.1, windowFiber θ η p)) =
        fun p => ((0 : ℝ), (1 - θ) • windowCentre) + (p.1, ξ p • p.2) :=
      funext fun p => by simp [windowFiber, ξ]
    rw [e, fderiv_const_add]
    exact injective_fderiv_scale hξ hξpos hξray p
  · exact (add_right_injective _).comp (injective_radial (η := fun v => ξ (s, v))
      (hξ.comp (contDiff_const.prodMk contDiff_id)) (fun v => hξpos _) (hξray s)).1

omit hread hheight [IsManifold (𝓡 4) ∞ M] in
/-- Where the fibres are in the chart of the birth. -/
theorem windowFiber_spec {θ ε : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hε : ε ∈ Ioc (0 : ℝ) (1 / 4))
    {η : ℝ × ℂ → ℝ} {p : ℝ × ℂ} (hle : ‖η p • p.2‖ ≤ ε / 2) {x : M}
    (hx : x = hb.ovalChart.symm (boxCoords (ovalPoint (p.1, windowFiber θ η p)))) :
    x ∈ ψ.source ∧ ψ x = ovalModel (ovalPoint (p.1, windowFiber θ η p)) ∧ ‖ψ x‖ < 4 ∧
      ψ x 3 < ε := by
  obtain ⟨hV, him⟩ := windowFiber_bounds hθ hε hle
  obtain ⟨-, h1, h2⟩ := hb.ovalPoint_spec (p := (p.1, windowFiber θ η p)) hV
  rw [← hx] at h1 h2
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2]
    exact (ovalModel_bounds (p := (p.1, windowFiber θ η p)) hV).2.1
  · rw [h2, (ovalModel_apply _).2.2.2]
    exact him

variable [Nonempty N'.carrier] (hκ' : Trisect.IsLevelCopy κ' h') (hh' : IsFlowCut Y h')
include hκ' hh'

/-- **The window tube** in a copy of the new level. -/
theorem exists_windowTube :
    ∃ T : ℝ × ℂ → N'.carrier, IsTubes (fun _ : Fin 1 => T) ∧
      (∀ p, κ' (T p) = hb.ovalChart.symm
        (boxCoords (ovalPoint (p.1, windowCentre + windowScale p.2 • p.2)))) ∧
      (∀ p, κ' (T p) ∈ ψ.source ∧ ‖ψ (κ' (T p))‖ < 4 ∧ ψ (κ' (T p)) 3 < 0) ∧
      ∀ s w, ‖w‖ ≤ 2 →
        ψ (κ' (T (s, w))) = sideLift (-1) (ovalTube (s, ovalWindow (normalSwap w))) := by
  set η : ℝ × ℂ → ℝ := fun p => windowScale p.2
  have hle : ∀ p, ‖η p • p.2‖ ≤ (1 / 4 : ℝ) / 2 := fun p =>
    (norm_windowScale_smul_le p.2).trans (by norm_num)
  have hε : (1 / 4 : ℝ) ∈ Ioc (0 : ℝ) (1 / 4) := ⟨by norm_num, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hsys := isTubeSystem_windowFiber hb hread hheight h0 hε
    (contDiff_windowScale.comp contDiff_snd) (fun p => windowScale_pos p.2) (fun _ _ => rfl)
    (fun _ w => rayDeriv_windowScale_pos w) hle
  simp only [windowFiber_zero] at hsys
  obtain ⟨hT, hlift⟩ := hκ'.exists_isTubes hh' hsys
  refine ⟨_, hT, fun p => hlift 0 p, fun p => ?_, fun s w hw => ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ := windowFiber_spec hb h0 hε (hle p) (x := κ' _)
      ((hlift 0 p).trans (by rw [windowFiber_zero]))
    refine ⟨h1, h3, ?_⟩
    rw [h2, (ovalModel_apply _).2.2.2, windowFiber_zero]
    show windowCentre.im + (windowScale p.2 • p.2).im < 0
    have := (abs_le.1 ((Complex.abs_im_le_norm _).trans (norm_windowScale_smul_le p.2))).2
    rw [show windowCentre.im = -1 / 5 from rfl]
    linarith
  · obtain ⟨-, h2, -⟩ := windowFiber_spec hb h0 hε (hle (s, w)) (x := κ' _)
      ((hlift 0 (s, w)).trans (by rw [windowFiber_zero]))
    have him : (windowFiber 0 η (s, w)).im ≤ 0 := by
      have e := normalSwap_windowFiber hw η s
      rw [← (normalSwap_apply _).1, e, (ovalWindow_apply _).1]
      linarith [(abs_le.1 (((Complex.abs_re_le_norm _).trans_eq (norm_normalSwap w)).trans hw)).2]
    rw [h2, ovalModel_ovalPoint s (windowFiber_bounds h0 hε (hle (s, w))).1 him,
      normalSwap_windowFiber hw]

/-- **The motion of the window tube to a radial tube.** -/
theorem exists_windowFamily {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) {η : ℝ × ℂ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hpos : ∀ p, 0 < η p)
    (hper : ∀ s w, η (s + 2 * Real.pi, w) = η (s, w))
    (hray : ∀ s w, 0 < rayDeriv (fun v => η (s, v)) w) (hle : ∀ p, ‖η p • p.2‖ ≤ ε / 2) :
    ∃ H : ℝ → Fin 1 → ℝ × ℂ → N'.carrier,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 3) ∞
        fun q : ℝ × ℝ × ℂ => H q.1 i q.2) ∧
      (∀ u, IsTubes (H u)) ∧
      (∀ u p, κ' (H u 0 p) ∈ ψ.source ∧ ‖ψ (κ' (H u 0 p))‖ < 4 ∧ ψ (κ' (H u 0 p)) 3 < ε) ∧
      (∀ p, κ' (H 0 0 p) = hb.ovalChart.symm
        (boxCoords (ovalPoint (p.1, windowCentre + windowScale p.2 • p.2)))) ∧
      ∀ p, κ' (H 1 0 p) = hb.radialTube η p := by
  set θ : ℝ → ℝ := Real.smoothTransition
  have hθ : ∀ u, θ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set P : ℝ → ℝ × ℂ → M := fun u p =>
    hb.ovalChart.symm (boxCoords (ovalPoint (p.1, windowFiber (θ u) η p)))
  have hsys : ∀ u, IsTubeSystem {x | h' x = 0} fun _ : Fin 1 => P u := fun u =>
    isTubeSystem_windowFiber hb hread hheight (hθ u) hε hη hpos hper hray hle
  have hT := fun u => hκ'.exists_isTubes hh' (hsys u)
  have hPs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => P q.1 q.2 := by
    have hid : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) 𝓘(ℝ, ℝ × ℝ × ℂ) ∞
        fun q : ℝ × ℝ × ℂ => q :=
      contMDiff_fst.prodMk_space ((contMDiff_fst.comp contMDiff_snd).prodMk_space
        (contMDiff_snd.comp contMDiff_snd))
    have hθc : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => θ q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hW : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (q.2.1, windowFiber (θ q.1) η q.2) :=
      (contDiff_fst.comp contDiff_snd).prodMk (((contDiff_const.sub hθc).smul contDiff_const).add
        ((((contDiff_const.sub hθc).mul (contDiff_windowScale.comp
          (contDiff_snd.comp contDiff_snd))).add (hθc.mul (hη.comp contDiff_snd))).smul
            (contDiff_snd.comp contDiff_snd)))
    set F : ℝ × ℝ × ℂ → EuclideanSpace ℝ (Fin 4) :=
      fun q => boxCoords (ovalPoint (q.2.1, windowFiber (θ q.1) η q.2))
    have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun q =>
      boxCoords.contDiff.contDiffAt.comp q ((contDiffAt_ovalPoint
        ((windowFiber_bounds (hθ q.1) hε (hle q.2)).1.trans_lt (by norm_num))).comp
          (f := fun q : ℝ × ℝ × ℂ => (q.2.1, windowFiber (θ q.1) η q.2)) q hW.contDiffAt)
    have he := (hb.isLinearChart_ovalChart hread).mem_atlas
    exact fun q => ((isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he
      (hb.ovalPoint_spec (p := (q.2.1, windowFiber (θ q.1) η q.2))
        (windowFiber_bounds (hθ q.1) hε (hle q.2)).1).1).contMDiffAt).comp
          (f := fun q : ℝ × ℝ × ℂ => F q) q ((hF.contMDiff.comp hid) q)
  refine ⟨fun u _ p => invFun κ' (P u p), fun _ => ?_, fun u => (hT u).1, fun u p => ?_,
    fun p => ?_, fun p => ?_⟩
  · exact contMDiffOn_univ.1 (hκ'.contMDiffOn_invFun hh' hPs.contMDiffOn
      fun q _ => (hsys q.1).mem 0 q.2)
  · obtain ⟨h1, -, h2, h3⟩ := windowFiber_spec hb (hθ u) hε (hle p) (x := κ' _) ((hT u).2 0 p)
    exact ⟨h1, h2, h3⟩
  · rw [(hT 0).2 0 p]
    simp only [P, θ, Real.smoothTransition.zero, windowFiber_zero]
  · rw [(hT 1).2 0 p]
    simp only [P, θ, Real.smoothTransition.one, windowFiber_one]
    rfl

end HandleCalculus.BirthSide

end
