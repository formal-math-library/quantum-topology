/-
A field on the band of the meridian ball with a given winding, and the link it gives.
-/
import Canon.Lemmas.Lasagna.Twist.Handle.BandCrossing
import Canon.Lemmas.Lasagna.Twist.Handle.Codes
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Mathlib.Topology.TietzeExtension

/-!
# Framings of the band

On the cone over the two circles the normal plane is spanned by `e₃` and the tilt, which is
tangent to the spheres.  A field that turns `p` times in this plane along each circle is
homogeneous, so it is the framing of one link on all spheres of the cone, and its code is the
`p`th power of the meridional direction up to an exponential.

## Main results

* `Lasagna.StandardHandle.exists_bandField`: the field and the link.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The determinant changes under a linear map by its determinant. -/
theorem vol_map (A : E4 →L[ℝ] E4) (a b c d : E4) :
    vol (A a) (A b) (A c) (A d) = A.det * vol a b c d := by
  rw [vol, vol, ContinuousLinearMap.det, ← Module.Basis.det_comp]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- A combination in the sense of the determinant is near the product. -/
theorem mem_slitPlane_of_det_pos {g g' u : ℂ} (hd : 0 < g.re * g'.im - g.im * g'.re)
    (hu : u ≠ 0) : (u.re • g + u.im • g') / (g * u) ∈ Complex.slitPlane := by
  have hg : g ≠ 0 := fun e => by simp [e] at hd
  have hn : 0 < g.re ^ 2 + g.im ^ 2 := by
    have := Complex.normSq_pos.2 hg
    rw [Complex.normSq_apply] at this
    linarith
  by_contra h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at h
  set r := ((u.re • g + u.im • g') / (g * u)).re with hr
  have e : u.re • g + u.im • g' = (r : ℂ) * (g * u) := by
    rw [show (r : ℂ) = (u.re • g + u.im • g') / (g * u) from
      Complex.ext (by simp [hr]) (by rw [Complex.ofReal_im, h.2]), div_mul_cancel₀ _ (mul_ne_zero hg hu)]
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul] at e1 e2
  have key : u.im * ((g.re * g'.im - g.im * g'.re) - r * (g.re ^ 2 + g.im ^ 2)) = 0 := by
    linear_combination g.re * e2 - g.im * e1
  have hi : u.im = 0 := (mul_eq_zero.1 key).resolve_right (by nlinarith [h.1])
  have hre : u.re ≠ 0 := fun e' => hu (Complex.ext (by simp [e']) (by simp [hi]))
  have h0 : u.re * (1 - r) ≠ 0 := mul_ne_zero hre (by linarith [h.1])
  rw [hi] at e1 e2
  refine hg (Complex.ext ?_ ?_)
  · exact (mul_eq_zero.1 (show u.re * (1 - r) * g.re = 0 by linear_combination e1)).resolve_left h0
  · exact (mul_eq_zero.1 (show u.re * (1 - r) * g.im = 0 by linear_combination e2)).resolve_left h0

/-- A continuous function without zeros on a preconnected set keeps its sign. -/
theorem mul_pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {f : X → ℝ} (hf : ContinuousOn f s) (h0 : ∀ x ∈ s, f x ≠ 0) {a x : X}
    (ha : a ∈ s) (hx : x ∈ s) : 0 < f a * f x := by
  by_contra hle
  obtain ⟨y, hy, he⟩ := hs.intermediate_value hx ha
    (continuousOn_const.mul hf : ContinuousOn (fun y => f a * f y) s)
    ⟨not_lt.1 hle, (mul_self_pos.2 (h0 a ha)).le⟩
  exact mul_ne_zero (h0 a ha) (h0 y hy) he

namespace StandardHandle

/-- The direction of the circles. -/
def spin (x : E4) : E4 := !₂[0, -x 2, x 1, 0]

/-- The direction across the circles in the spheres. -/
def tilt (x : E4) : E4 := !₂[3 / 4 * x 0, -(4 / 3 * x 1), -(4 / 3 * x 2), 0]

theorem vol_band {x : E4} (hx : x ∈ bandShell) :
    vol x (spin x) (x 0 • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) (tilt x) ≠ 0 := by
  obtain ⟨h0, ha, -⟩ := bandShell_facts hx
  have hr : 0 < x 1 ^ 2 + x 2 ^ 2 := by
    rw [← norm_across_sq]
    positivity
  have e : vol x (spin x) (x 0 • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) (tilt x) =
      -(25 / 12) * x 0 ^ 2 * (x 1 ^ 2 + x 2 ^ 2) := by
    rw [vol_eq]
    simp [spin, tilt, hx.1]
    ring
  rw [e]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h0)) hr.ne'

/-- **The field on the band and its link.** -/
theorem exists_bandField {S : Surface (𝓡 4) E4} (hS : S.carrier = carrier) {m : E4 → E4}
    (hm : S.IsPartner sliceField m) (hmc : ContinuousOn m S.carrier)
    {b : Ball (Manifold.Orientation.euclidean 4)} (hb : IsBand b) (p : ℤ) :
    ∃ (K : SphereLink) (O : Set E4) (w : E4 → E4) (gw : E4 → ℂ),
      (∀ q : sphere (0 : E4) 1, q ∈ K.carrier ↔ (q : E4) ∈ bandShell) ∧
      IsOpen O ∧ b.toFun '' bandShell ⊆ O ∧ ContDiffOn ℝ ∞ w O ∧
      (∀ q ∈ S.frames, q.1.proj ∈ b.toFun '' bandShell → ∃ c d : ℝ, w q.1.proj =
        c • fibreVec q.1 + d • fibreVec q.2 + (gw q.1.proj).re • sliceField q.1.proj +
          (gw q.1.proj).im • m q.1.proj) ∧
      IsLogEquiv (b.toFun '' bandShell) gw (fun z => meridDir (uninvert z) ^ p) ∧
      ∀ (T : Surface (𝓡 4) E4), T.carrier = carrier → T.frames = S.frames →
        (∀ z ∈ b.toFun '' bandShell, (⟨z, w z⟩ : TangentBundle (𝓡 4) E4) ∈ T.normal) →
        ∀ (b' : Ball (Manifold.Orientation.euclidean 4)) (ρ : ℝ), ρ ∈ Icc (4 / 5 : ℝ) 1 →
          (∀ x, b'.toFun x = b.toFun (ρ • x)) → T.Crosses b' K := by
  classical
  obtain ⟨U₂, V, f, hU₂, hcU₂, hV, hVeq, hf, -, hfb, -, hbd, -, htan, -⟩ := b.exists_inverse
  have hsub : bandShell ⊆ closedBall 0 1 := fun x hx => mem_closedBall_zero_iff.2 hx.2.2.2
  obtain ⟨U₁, hU₁, hcU₁, hb₁, -⟩ := b.exists_open'
  set U : Set E4 := U₂ ∩ U₁
  have hU : IsOpen U := hU₂.inter hU₁
  have hcU : closedBall (0 : E4) 1 ⊆ U := subset_inter hcU₂ hcU₁
  have hbs : ContDiffOn ℝ ∞ b.toFun U :=
    (contMDiffOn_iff_contDiffOn.1 hb₁).mono inter_subset_right
  have hdb : ∀ x ∈ U, HasFDerivAt b.toFun (fderiv ℝ b.toFun x) x := fun x hx =>
    (mdifferentiableAt_iff_differentiableAt.1 (hbd x hx.1)).hasFDerivAt
  have hinj : ∀ x ∈ U, Function.Injective (fderiv ℝ b.toFun x) := fun x hx v v' e => by
    have h1 := htan ⟨x, v⟩ hx.1
    have h2 := htan ⟨x, v'⟩ hx.1
    rw [tangentMap_euclidean_apply (f := b.toFun)] at h1 h2
    dsimp only at h1 h2
    rw [e, h2] at h1
    exact (eq_of_heq (Bundle.TotalSpace.mk.inj h1).2).symm
  have hcar : ∀ x ∈ bandShell, b.toFun x ∈ carrier := fun x hx =>
    (hb.mem_iff x hx.2.2.2).2 ((mem_bandShell_iff hx.2.2.1 hx.2.2.2).1 hx)
  have hdc : ∀ F : E4 → E4, ContinuousOn F bandShell →
      ContinuousOn (fun x => fderiv ℝ b.toFun x (F x)) bandShell := fun F hF =>
    ((hbs.continuousOn_fderiv_of_isOpen hU (by simp)).mono (hsub.trans hcU)).clm_apply hF
  have hspinc : ContinuousOn spin bandShell := by
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have htiltc : ContDiff ℝ ∞ tilt := contDiff_euclidean.2 fun i => by
    have h := fun j => contDiff_coord j
    fin_cases i
    · simpa [tilt] using (h 0).const_smul (3 / 4 : ℝ)
    · simpa [tilt] using ((h 1).const_smul (4 / 3 : ℝ)).neg
    · simpa [tilt] using ((h 2).const_smul (4 / 3 : ℝ)).neg
    · simpa [tilt] using contDiff_const
  -- the tangent planes
  have hspan : ∀ x ∈ bandShell, ∀ q ∈ S.frames, q.1.proj = b.toFun x →
      fderiv ℝ b.toFun x x ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) ∧
      fderiv ℝ b.toFun x (spin x) ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
    intro x hx q hq hqx
    obtain ⟨i, t, e⟩ := exists_point_of_bandShell (fun _ => true) hx
    set C := bandCircles fun _ => true
    have hr : ‖x‖ ∈ Icc (4 / 5 : ℝ) 1 := ⟨hx.2.2.1, hx.2.2.2⟩
    generalize hρ : ‖x‖ = ρ at e hr
    have hin : ∀ r ∈ Icc (4 / 5 : ℝ) 1, ∀ s, b.toFun (r • C.point i s) ∈ S.carrier :=
      fun r hr' s => hS ▸ hcar _ (point_mem_bandShell _ i s hr'.1 hr'.2)
    have hd := hdb x (hcU (hsub hx))
    constructor
    · have h1 : HasDerivWithinAt (fun r : ℝ => b.toFun (r • C.point i t))
          (fderiv ℝ b.toFun x (C.point i t)) (Icc (4 / 5) 1) ρ := by
        have hl : HasDerivAt (fun r : ℝ => r • C.point i t) (C.point i t) ρ := by
          simpa using (hasDerivAt_id ρ).smul_const (C.point i t)
        exact (hd.comp_hasDerivAt_of_eq ρ hl e).hasDerivWithinAt
      have h2 := S.mem_span_frames_of_hasDerivWithinAt
        ((uniqueDiffOn_Icc (by norm_num)) ρ hr) hr h1 (fun r hr' => hin r hr' t) hq
        (hqx.trans (by rw [← e]))
      rw [show fderiv ℝ b.toFun x x = ρ • fderiv ℝ b.toFun x (C.point i t) by rw [← map_smul, ← e]]
      exact Submodule.smul_mem _ _ h2
    · have h1 : HasDerivWithinAt (fun s : ℝ => b.toFun (ρ • C.point i s))
          (fderiv ℝ b.toFun x (ρ • C.velocity i t)) univ t :=
        (hd.comp_hasDerivAt_of_eq t ((C.hasFDerivAt_point i t).const_smul ρ) e).hasDerivWithinAt
      have h2 := S.mem_span_frames_of_hasDerivWithinAt uniqueDiffWithinAt_univ (mem_univ t) h1
        (fun s _ => hin ρ hr s) hq (hqx.trans (by rw [← e]))
      have es : spin x = ρ • C.velocity i t := by
        rw [e]
        ext j
        fin_cases j <;> simp [spin, AxisCircles.point, AxisCircles.velocity, C, bandCircles]
      rwa [es]
  -- the two determinants
  let o : E4 → ℝ := fun x => vol (fderiv ℝ b.toFun x x) (fderiv ℝ b.toFun x (spin x))
    (sliceField (b.toFun x)) (m (b.toFun x))
  let h : E4 → ℝ := fun x => vol (fderiv ℝ b.toFun x x) (fderiv ℝ b.toFun x (spin x))
    (fderiv ℝ b.toFun x (x 0 • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))
    (fderiv ℝ b.toFun x (tilt x))
  have hh0 : ∀ x ∈ bandShell, h x ≠ 0 := fun x hx => by
    show vol _ _ _ _ ≠ 0
    rw [vol_map]
    refine mul_ne_zero (fun hd => ?_) (vol_band hx)
    have hker := LinearMap.ker_eq_bot.2 (hinj x (hcU (hsub hx)))
    exact absurd hd (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot _).2 hker)).ne_zero
  have ho0 : ∀ x ∈ bandShell, o x ≠ 0 := fun x hx => by
    obtain ⟨P, T₁, T₂, hP, -, -, hT⟩ := S.exists_local_frames (hS.symm ▸ hcar x hx)
    have hq := hT _ ⟨hS.symm ▸ hcar x hx, mem_of_mem_nhds hP⟩
    obtain ⟨s1, s2⟩ := hspan x hx _ hq rfl
    refine vol_ne_zero_of_mem_span (hm _ hq).ne' s1 s2 fun α β e => ?_
    have e' : fderiv ℝ b.toFun x (α • x + β • spin x) = 0 := by
      rw [map_add, map_smul, map_smul]; exact e
    have e'' := hinj x (hcU (hsub hx)) (e'.trans (map_zero _).symm)
    obtain ⟨h0, ha, -⟩ := bandShell_facts hx
    have c0 := congrArg (fun v : E4 => v 0) e''
    simp [spin, h0] at c0
    subst c0
    refine ⟨rfl, by_contra fun hβ => ha (Complex.ext ?_ ?_)⟩
    · have c2 := congrArg (fun v : E4 => v 2) e''
      simpa [spin, across, hβ] using c2
    · have c1 := congrArg (fun v : E4 => v 1) e''
      simpa [spin, across, hβ] using c1
  have hmb : ContinuousOn b.toFun bandShell := (hbs.continuousOn).mono (hsub.trans hcU)
  have hoh : ContinuousOn (fun x => o x * h x) bandShell :=
    (continuousOn_vol (hdc _ continuousOn_id) (hdc _ hspinc)
      (continuousOn_sliceField.comp hmb hcar)
      (hmc.comp hmb fun x hx => hS.symm ▸ hcar x hx)).mul
    (continuousOn_vol (hdc _ continuousOn_id) (hdc _ hspinc)
      (hdc _ ((contDiff_coord 0).continuous.smul continuous_const).continuousOn)
      (hdc _ htiltc.continuous.continuousOn))
  -- the signs of the two components
  set C₀ := bandCircles fun _ => true
  let s : Fin 2 → ℝ := fun i => o (C₀.point i 0) * h (C₀.point i 0)
  let σ : E4 → ℝ := fun x => if 0 < x 0 then s 0 else s 1
  have hσ : ∀ x ∈ bandShell, 0 < σ x * (o x * h x) := fun x hx => by
    obtain ⟨i, t, e⟩ := exists_point_of_bandShell (fun _ => true) hx
    have hr : ‖x‖ ∈ Icc (4 / 5 : ℝ) 1 := ⟨hx.2.2.1, hx.2.2.2⟩
    have hsi : σ x = s i := by
      have hp : 0 < ‖x‖ := by linarith [hr.1]
      fin_cases i
      · refine if_pos ?_
        rw [e]
        simp [AxisCircles.point, bandCircles, hp]
      · refine if_neg ?_
        rw [e]
        simp [AxisCircles.point, bandCircles]
    let Φ : ℝ × ℝ → E4 := fun a => a.1 • C₀.point i a.2
    have hΦc : Continuous Φ :=
      continuous_fst.smul ((C₀.contDiff_point i).continuous.comp continuous_snd)
    have hk := mul_pos_of_isPreconnected
      ((isPreconnected_Icc.prod isPreconnected_univ).image Φ hΦc.continuousOn
        (s := Icc (4 / 5 : ℝ) 1 ×ˢ univ))
      (hoh.mono ?_) (fun y hy => ?_) (a := Φ (1, 0)) (x := x)
      (mem_image_of_mem _ ⟨⟨by norm_num, le_rfl⟩, trivial⟩)
      ⟨(‖x‖, t), ⟨hr, trivial⟩, e.symm⟩
    · simpa [Φ, hsi, s] using hk
    · rintro _ ⟨a, ha, rfl⟩
      exact point_mem_bandShell _ i a.2 ha.1.1 ha.1.2
    · obtain ⟨a, ha, rfl⟩ := hy
      exact mul_ne_zero (ho0 _ (point_mem_bandShell _ i a.2 ha.1.1 ha.1.2))
        (hh0 _ (point_mem_bandShell _ i a.2 ha.1.1 ha.1.2))
  -- the field in the ball
  let u : E4 → ℂ := fun x => (across x / ‖across x‖) ^ p
  let F : E4 → E4 := fun x => (u x).re • x 0 • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) +
    ((u x).im * σ x) • tilt x
  set G : Set E4 := {x | x 0 ≠ 0 ∧ across x ≠ 0}
  have hGo : IsOpen G := (isOpen_ne_fun (contDiff_coord 0).continuous continuous_const).inter
    (isOpen_ne_fun contDiff_across.continuous continuous_const)
  have hu : ContDiffOn ℝ ∞ u G := fun x hx => by
    refine ContDiffAt.contDiffWithinAt ?_
    have hn : (‖across x‖ : ℂ) ≠ 0 := by simpa using hx.2
    have h1 : ContDiffAt ℝ ∞ (fun y => across y / ‖across y‖) x := by
      refine (((contDiff_across.contDiffAt.norm ℝ hx.2).inv (norm_ne_zero_iff.2 hx.2)).smul
        contDiff_across.contDiffAt).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      show across y / _ = ‖across y‖⁻¹ • across y
      rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    rcases p with k | k
    · simpa [u] using h1.pow k
    · simpa [u, zpow_negSucc, Function.comp_def] using
        (contDiffAt_inv ℝ (pow_ne_zero (k + 1) (div_ne_zero hx.2 hn))).comp x (h1.pow (k + 1))
  have hFs : ContDiffOn ℝ ∞ F G := fun x hx => by
    refine ContDiffAt.contDiffWithinAt ?_
    have hux := hu.contDiffAt (hGo.mem_nhds hx)
    have hσs : ContDiffAt ℝ ∞ σ x := by
      refine contDiffAt_const (c := σ x) |>.congr_of_eventuallyEq ?_
      rcases lt_or_gt_of_ne hx.1 with hl | hl
      · filter_upwards [(isOpen_lt (contDiff_coord 0).continuous continuous_const).mem_nhds hl]
          with y hy
        simp [σ, not_lt.2 hl.le, not_lt.2 (le_of_lt (show y 0 < 0 from hy))]
      · filter_upwards [(isOpen_lt continuous_const (contDiff_coord 0).continuous).mem_nhds hl]
          with y hy
        simp [σ, hl, show 0 < y 0 from hy]
    exact ((Complex.reCLM.contDiff.contDiffAt.comp x hux).smul
      ((contDiff_coord 0).contDiffAt.smul contDiffAt_const)).add
      (((Complex.imCLM.contDiff.contDiffAt.comp x hux).mul hσs).smul htiltc.contDiffAt)
  have hG : bandShell ⊆ G := fun x hx => ⟨(bandShell_facts hx).1, (bandShell_facts hx).2.1⟩
  have hFhom : ∀ (ρ : ℝ) (x : E4), 0 < ρ → F (ρ • x) = ρ • F x := fun ρ x hρ => by
    have e1 : across (ρ • x) = ρ • across x := Complex.ext (by simp [across]) (by simp [across])
    have e2 : σ (ρ • x) = σ x := by simp [σ, mul_pos_iff_of_pos_left hρ]
    have e3 : u (ρ • x) = u x := by
      simp only [u, e1]
      rw [norm_smul, Real.norm_of_nonneg hρ.le, Complex.real_smul, Complex.ofReal_mul,
        mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hρ.ne')]
    have e4 : tilt (ρ • x) = ρ • tilt x := by
      ext j; fin_cases j <;> simp [tilt] <;> ring
    simp only [F, e2, e3, e4, PiLp.smul_apply, smul_eq_mul, smul_smul, smul_add]
    module
  have hun : ∀ x ∈ bandShell, u x ≠ 0 := fun x hx =>
    zpow_ne_zero _ (div_ne_zero (hG hx).2 (by simpa using (hG hx).2))
  -- the link
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → Bool, ∀ i, e i = decide (0 < o (C₀.point i 0)) :=
    ⟨_, fun _ => rfl⟩
  set C := bandCircles e
  have hCmem : ∀ i t, C.point i t ∈ bandShell := fun i t => by
    simpa using point_mem_bandShell e i t (ρ := 1) (by norm_num) le_rfl
  obtain ⟨K, hKt, hKf⟩ := C.exists_framedLink (v := fun i t => F (C.point i t))
    (fun i => contDiffOn_univ.1 (hFs.comp (C.contDiff_point i).contDiffOn fun t _ => hG (hCmem i t)))
    (fun i t => by simp only [C.point_periodic i t])
    (fun i t => by
      have h1 : (C.point i t) 3 = 0 := (hCmem i t).1
      have h2 := (hCmem i t).2.1
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      simp [PiLp.inner_apply, Fin.sum_univ_four, tilt, h1]
      linear_combination (-(4 / 3 : ℝ) * (u (C.point i t)).im * σ (C.point i t)) * h2)
    (fun i t c hc => by
      have h0 := congrArg (fun v : E4 => v 0) hc
      have h3 := congrArg (fun v : E4 => v 3) hc
      simp [F, tilt, AxisCircles.velocity, (hG (hCmem i t)).1]
        at h0 h3
      have hs : σ (C.point i t) ≠ 0 := left_ne_zero_of_mul (hσ _ (hCmem i t)).ne'
      exact hun _ (hCmem i t) (Complex.ext (by simpa using h3) (by simpa [hs] using h0)))
  have hKc : ∀ q : sphere (0 : E4) 1, q ∈ K.carrier ↔ (q : E4) ∈ bandShell := fun q => by
    have hK : K.carrier = C.link.carrier := by
      simp only [OrientedFramedLink.carrier, hKt]
    rw [hK, ← Subtype.val_injective.mem_set_image, C.carrier_link]
    constructor
    · rintro ⟨i, t, e'⟩
      rw [e']
      exact hCmem i t
    · intro hq
      obtain ⟨i, t, e'⟩ := exists_point_of_bandShell e hq
      rw [norm_eq_of_mem_sphere, one_smul] at e'
      exact ⟨i, t, e'⟩
  -- the field near the band, extended for its codes
  set O : Set E4 := V ∩ f ⁻¹' (G ∩ U)
  have hOo : IsOpen O := (hf.continuousOn.isOpen_inter_preimage hV (hGo.inter hU))
  have hbO : b.toFun '' bandShell ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hVeq ▸ mem_image_of_mem _ (hcU (hsub hx)).1, ?_⟩
    show f (b.toFun x) ∈ G ∩ U
    rw [hfb x (hcU (hsub hx)).1]
    exact ⟨hG hx, hcU (hsub hx)⟩
  let w : E4 → E4 := fun z => fderiv ℝ b.toFun (f z) (F (f z))
  have hfO : ContDiffOn ℝ ∞ f O := (contMDiffOn_iff_contDiffOn.1 hf).mono inter_subset_left
  have hw : ContDiffOn ℝ ∞ w O :=
    ((hbs.fderiv_of_isOpen hU (m := ∞) (by simp)).comp hfO fun z hz => hz.2.2).clm_apply
      (hFs.comp hfO fun z hz => hz.2.1)
  have hwx : ∀ x ∈ bandShell, w (b.toFun x) = fderiv ℝ b.toFun x (F x) := fun x hx => by
    simp only [w, hfb x (hcU (hsub hx)).1]
  have hBc : IsClosed (b.toFun '' bandShell) :=
    (isCompact_bandShell.image_of_continuousOn hmb).isClosed
  have hext : ∀ W : E4 → E4, ContinuousOn W bandShell → ∃ W' : E4 → E4, Continuous W' ∧
      ∀ x ∈ bandShell, W' (b.toFun x) = fderiv ℝ b.toFun x (W x) := fun W hW => by
    have hc : ContinuousOn (fun z => fderiv ℝ b.toFun (f z) (W (f z))) (b.toFun '' bandShell) :=
      (hdc W hW).comp (hf.continuousOn.mono (hbO.trans inter_subset_left)) fun z ⟨x, hx, e'⟩ => by
        rwa [← e', hfb x (hcU (hsub hx)).1]
    obtain ⟨W', hW'⟩ := ContinuousMap.exists_restrict_eq hBc ⟨_, hc.domRestrict⟩
    refine ⟨W', W'.continuous, fun x hx => ?_⟩
    have := congrFun (congrArg DFunLike.coe hW') ⟨_, mem_image_of_mem _ hx⟩
    simpa [hfb x (hcU (hsub hx)).1] using this
  obtain ⟨W₁, hW₁, hW₁x⟩ := hext (fun x => x 0 • EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
    ((contDiff_coord 0).continuous.smul continuous_const).continuousOn
  obtain ⟨W₂, hW₂, hW₂x⟩ := hext tilt htiltc.continuous.continuousOn
  obtain ⟨g₁, hg₁c, hg₁⟩ := S.exists_code hm (hS.symm ▸ continuousOn_sliceField) hmc
    hW₁.continuousOn
  obtain ⟨g₂, hg₂c, hg₂⟩ := S.exists_code hm (hS.symm ▸ continuousOn_sliceField) hmc
    hW₂.continuousOn
  let gw : E4 → ℂ := fun z => (u (f z)).re • g₁ z + (u (f z)).im • σ (f z) • g₂ z
  have hfr : ∀ x ∈ bandShell, ∃ q ∈ S.frames, q.1.proj = b.toFun x := fun x hx => by
    obtain ⟨P, T₁, T₂, hP, -, -, hT⟩ := S.exists_local_frames (hS.symm ▸ hcar x hx)
    exact ⟨_, hT _ ⟨hS.symm ▸ hcar x hx, mem_of_mem_nhds hP⟩, rfl⟩
  -- the signs of the codes
  have hdet : ∀ x ∈ bandShell, (g₁ (b.toFun x)).im ≠ 0 ∧
      0 < σ x * ((g₁ (b.toFun x)).re * (g₂ (b.toFun x)).im -
        (g₁ (b.toFun x)).im * (g₂ (b.toFun x)).re) := fun x hx => by
    obtain ⟨q, hq, hqx⟩ := hfr x hx
    constructor
    · intro him
      obtain ⟨α, β, e'⟩ := hg₁ q hq
      obtain ⟨⟨ha, hb'⟩, -⟩ := frames_of_carrier hS hq
      rw [hqx, him, hW₁x x hx] at e'
      obtain ⟨κ, hκ, hk⟩ := hb.fderiv_three x hx.2.2.2 hx.1
      have h3 := congrArg (fun v : E4 => v 3) e'
      simp [hk, ha, hb', sliceField_three (hcar x hx), hκ, (hG hx).1] at h3
    · obtain ⟨s1, s2⟩ := hspan x hx q hq hqx
      obtain ⟨α, β, e1⟩ := Submodule.mem_span_pair.1 s1
      obtain ⟨γ, δ, e2⟩ := Submodule.mem_span_pair.1 s2
      have hh : h x = (α * δ - β * γ) * vol (fibreVec q.1) (fibreVec q.2) (W₁ q.1.proj)
          (W₂ q.1.proj) := by
        rw [hqx, hW₁x x hx, hW₂x x hx, ← vol_change]
        exact congrArg₂ (fun a c => vol a c _ _) e1.symm e2.symm
      have ho : o x = (α * δ - β * γ) * vol (fibreVec q.1) (fibreVec q.2) (sliceField q.1.proj)
          (m q.1.proj) := by
        rw [hqx, ← vol_change]
        exact congrArg₂ (fun a c => vol a c _ _) e1.symm e2.symm
      have hkey := hσ x hx
      rw [hh, ho, hg₁.vol_pair hg₂ hq, hqx] at hkey
      set d := (g₁ (b.toFun x)).re * (g₂ (b.toFun x)).im -
        (g₁ (b.toFun x)).im * (g₂ (b.toFun x)).re
      set P := (α * δ - β * γ) * vol (fibreVec q.1) (fibreVec q.2) (sliceField (b.toFun x))
        (m (b.toFun x))
      have e' : σ x * d * P ^ 2 = σ x * (P * ((α * δ - β * γ) * (d *
          vol (fibreVec q.1) (fibreVec q.2) (sliceField (b.toFun x)) (m (b.toFun x))))) := by
        simp only [P]
        ring
      exact pos_of_mul_pos_left (e' ▸ hkey) (sq_nonneg _)
  refine ⟨K, O, w, gw, hKc, hOo, hbO, hw, fun q hq hqb => ?_, ?_, fun T hTc hTf hTn b' ρ hρ hb' => ?_⟩
  · obtain ⟨x, hx, hqx⟩ := hqb
    obtain ⟨α, β, e1⟩ := hg₁ q hq
    obtain ⟨γ, δ, e2⟩ := hg₂ q hq
    rw [← hqx] at e1 e2 ⊢
    rw [hW₁x x hx] at e1
    rw [hW₂x x hx] at e2
    refine ⟨(u x).re * α + (u x).im * σ x * γ, (u x).re * β + (u x).im * σ x * δ, ?_⟩
    simp only [hwx x hx, gw, hfb x (hcU (hsub hx)).1, F, map_add, map_smul] at e1 ⊢
    rw [e1, e2]
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    module
  · have hbc : b.toFun '' bandShell ⊆ S.carrier := by
      rintro _ ⟨x, hx, rfl⟩
      exact hS.symm ▸ hcar x hx
    have hfm : MapsTo f (b.toFun '' bandShell) bandShell := by
      rintro _ ⟨x, hx, rfl⟩
      rwa [hfb x (hcU (hsub hx)).1]
    have hfc := hf.continuousOn.mono (hbO.trans inter_subset_left)
    have huc : ContinuousOn (fun z => u (f z)) (b.toFun '' bandShell) :=
      (hu.continuousOn.mono hG).comp hfc hfm
    have hσc : ContinuousOn σ bandShell := fun x hx => by
      refine (continuousWithinAt_const (b := σ x)).congr_of_eventuallyEq ?_ rfl
      have hne := (hG hx).1
      rcases lt_or_gt_of_ne hne with hl | hl
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt (contDiff_coord 0).continuous continuous_const).mem_nhds hl)] with y hy
        simp [σ, not_lt.2 hl.le, not_lt.2 (le_of_lt (show y 0 < 0 from hy))]
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const (contDiff_coord 0).continuous).mem_nhds hl)] with y hy
        simp [σ, hl, show 0 < y 0 from hy]
    have hgwc : ContinuousOn gw (b.toFun '' bandShell) :=
      ((Complex.continuous_re.comp_continuousOn huc).smul (hg₁c.mono hbc)).add
        ((Complex.continuous_im.comp_continuousOn huc).smul
          ((hσc.comp hfc hfm).smul (hg₂c.mono hbc)))
    refine IsLogEquiv.trans (g := fun z => g₁ z * u (f z)) ?_ ?_
    · refine IsLogEquiv.of_mem_slitPlane hgwc ((hg₁c.mono hbc).mul huc) ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        rw [hfb x (hcU (hsub hx)).1]
        exact mul_ne_zero (fun e' => (hdet x hx).1 (by simp [e'])) (hun x hx)
      · rintro _ ⟨x, hx, rfl⟩
        simp only [gw, hfb x (hcU (hsub hx)).1]
        refine mem_slitPlane_of_det_pos ?_ (hun x hx)
        refine lt_of_lt_of_eq (hdet x hx).2 ?_
        simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
        ring
    · refine ⟨fun z => Complex.log (g₁ z), (hg₁c.mono hbc).clog ?_, ?_⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact Complex.mem_slitPlane_iff.2 (.inr (hdet x hx).1)
      · rintro _ ⟨x, hx, rfl⟩
        obtain ⟨c, hc, ec⟩ := hb.merid_eq x hx.2.2.2
        have hd : meridDir (uninvert (b.toFun x)) = across x / ‖across x‖ := by
          rw [meridDir, ec, norm_smul, Real.norm_of_nonneg hc.le, Complex.real_smul,
            Complex.ofReal_mul, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 hc.ne')]
        dsimp only
        rw [hd, Complex.exp_log (fun e' => (hdet x hx).1 (by simp [e'])), hfb x (hcU (hsub hx)).1,
          mul_comm]
  · refine crosses_band hb hρ hb' hKt hKc (w := F) hKf (fun x hρ' => hFhom ρ x hρ') hTc
      (fun i t a ha => ?_) fun x hx => hwx x hx ▸ hTn _ (mem_image_of_mem _ hx)
    rw [hTf]
    set P := C.point i t
    have hx : ρ • P ∈ bandShell := point_mem_bandShell e i t hρ.1 hρ.2
    obtain ⟨q, hq, hqx⟩ := hfr _ hx
    obtain ⟨s1, s2⟩ := hspan _ hx q hq hqx
    have es : ρ • a • C.velocity i t = (a * C.sense i) • spin (ρ • P) := by
      ext j
      rcases C.sense_eq' i with hs | hs <;> fin_cases j <;>
        simp [spin, P, AxisCircles.point, AxisCircles.velocity, hs] <;> ring
    rw [es, map_smul (fderiv ℝ b.toFun (ρ • P)) (a * C.sense i)]
    refine Surface.mem_frames_of_vol_pos hm hq hqx s1 (Submodule.smul_mem _ _ s2) ?_
    have hl : vol (fderiv ℝ b.toFun (ρ • P) (ρ • P))
        ((a * C.sense i) • fderiv ℝ b.toFun (ρ • P) (spin (ρ • P)))
        (sliceField (b.toFun (ρ • P))) (m (b.toFun (ρ • P))) =
        a * (C.sense i * o (ρ • P)) := by
      simp only [o, vol_eq, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hl]
    refine mul_pos ha ?_
    -- the sign of `o` along the component
    let Φ : ℝ × ℝ → E4 := fun c => c.1 • C₀.point i c.2
    have hΦc : Continuous Φ :=
      continuous_fst.smul ((C₀.contDiff_point i).continuous.comp continuous_snd)
    have hΦs : Φ '' (Icc (4 / 5 : ℝ) 1 ×ˢ univ) ⊆ bandShell := by
      rintro _ ⟨c, hc, rfl⟩
      exact point_mem_bandShell _ i c.2 hc.1.1 hc.1.2
    have hk := mul_pos_of_isPreconnected
      ((isPreconnected_Icc.prod isPreconnected_univ).image Φ hΦc.continuousOn)
      ((continuousOn_vol (hdc _ continuousOn_id) (hdc _ hspinc)
        (continuousOn_sliceField.comp hmb hcar)
        (hmc.comp hmb fun x hx => hS.symm ▸ hcar x hx)).mono hΦs)
      (fun y hy => ho0 y (hΦs hy)) (a := Φ (1, 0)) (x := ρ • P)
      (mem_image_of_mem _ ⟨⟨by norm_num, le_rfl⟩, trivial⟩)
      ⟨(ρ, C.sense i * t), ⟨hρ, trivial⟩, by
        simp [Φ, P, AxisCircles.point, C, C₀, bandCircles]⟩
    replace hk : 0 < o (C₀.point i 0) * o (ρ • P) := by simpa [Φ, o] using hk
    show 0 < (if e i then (1 : ℝ) else -1) * o (ρ • P)
    rw [he i]
    by_cases hpos : 0 < o (C₀.point i 0)
    · simpa [hpos] using pos_of_mul_pos_right hk hpos.le
    · simp only [hpos, decide_false, Bool.false_eq_true, if_false]
      nlinarith [not_lt.1 hpos]

end StandardHandle

end Lasagna

end
