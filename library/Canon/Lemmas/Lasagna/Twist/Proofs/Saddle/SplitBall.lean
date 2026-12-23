/-
The ball around the split saddle.
-/
import Canon.Lasagna.SphereProduct.Proofs.DotSlide.Cut
import Canon.Lemmas.Lasagna.Cutting.Diagram
import Canon.Lemmas.Lasagna.Twist.Proofs.Saddle.SplitMove

/-!
# The ball around the split saddle

In the coordinates `(w, ρ + i z)` of the cone over the chart the ellipsoid with centre
`(0, 17/32)` and semi-axes `2` along `re w`, `20` along `im w`, `1/4` along `ρ` and `1` along `z`
contains every point where the split along its time differs from the cone over the line.  It meets
that cone in its flat disc.  So the cone dotted in this ball becomes the split when the ball is
filled with what the split has inside it.

## Main results

* `Lasagna.Saddle.exists_splitBall`: the dotted cone and the diagram inside the ball.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Module Metric
open Lasagna.LevelSheet (Slice lift)
open Lasagna.DotSlide (flatPlane mem_flatPlane planeDet planeNormal circlePoint tangentMap_space)

noncomputable section

namespace Lasagna.Saddle

open SphereLink (IsPlanarLevel)
open Winding (heightBump heightBump_eq_zero)

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

/-- The tangent bundle of four-space. -/
private abbrev TE4 : Type := TangentBundle (𝓡 4) E4

/-! ### The axes of the ellipsoid -/

/-- The linear part of the coordinates of the ellipsoid: the plane goes to the radius and
`re w`, the third axis to `z`. -/
private def axes (σ : ℝ) : E4 →L[ℝ] ℂ × ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (⟨2 * x 1, σ * (20 * x 3)⟩, ⟨x 0 / 4, x 2⟩)
      map_add' := fun _ _ => by
        apply Prod.ext <;> apply Complex.ext <;> simp <;> ring
      map_smul' := fun _ _ => by
        apply Prod.ext <;> apply Complex.ext <;> simp <;> ring }

private theorem axes_apply (σ : ℝ) (x : E4) :
    axes σ x = (⟨2 * x 1, σ * (20 * x 3)⟩, ⟨x 0 / 4, x 2⟩) := rfl

/-- The coordinates of the ellipsoid. -/
private def ellipsoid (σ : ℝ) (x : E4) : ℂ × ℂ := (0, ((17 / 32 : ℝ) : ℂ)) + axes σ x

private theorem ellipsoid_apply (σ : ℝ) (x : E4) :
    ellipsoid σ x = (⟨2 * x 1, σ * (20 * x 3)⟩, ⟨17 / 32 + x 0 / 4, x 2⟩) := by
  rw [ellipsoid, axes_apply]
  apply Prod.ext <;> apply Complex.ext <;> simp

private theorem hasFDerivAt_ellipsoid (σ : ℝ) (x : E4) : HasFDerivAt (ellipsoid σ) (axes σ) x :=
  ((axes σ).hasFDerivAt.const_add _ :)

private theorem injective_ellipsoid {σ : ℝ} (hσ : σ ≠ 0) : Injective (ellipsoid σ) := by
  intro x y e
  rw [ellipsoid_apply, ellipsoid_apply] at e
  simp [Complex.ext_iff, hσ] at e
  ext i
  fin_cases i <;> simp [e]

private theorem injective_axes {σ : ℝ} (hσ : σ ≠ 0) : Injective (axes σ) := fun _ _ e =>
  injective_ellipsoid hσ (congrArg (((0 : ℂ), ((17 / 32 : ℝ) : ℂ)) + ·) e)

/-- The last axis turned by `σ`. -/
private def turn (σ : ℝ) : E4 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[x 0, x 1, x 2, σ * x 3]
      map_add' := fun x y => PiLp.ext fun i => by fin_cases i <;> simp; ring
      map_smul' := fun c x => PiLp.ext fun i => by fin_cases i <;> simp; ring }

private theorem turn_apply (σ : ℝ) (x : E4) : turn σ x = !₂[x 0, x 1, x 2, σ * x 3] := rfl

private theorem det_turn (σ : ℝ) : (turn σ).det = σ := by
  rw [DotSlide.det_eq_planeDet_mul (turn σ)
    (fun a ha => by simp [mem_flatPlane, turn_apply, ha.1, ha.2])
    (by simp [turn_apply, planeNormal])]
  simp [turn_apply, planeDet, planeNormal]

private theorem axes_eq_comp_turn (σ : ℝ) : axes σ = (axes 1).comp (turn σ) :=
  ContinuousLinearMap.ext fun x => by
    apply Prod.ext <;> apply Complex.ext <;> simp [axes_apply, turn_apply]
    ring

private theorem abs_apply_le_one {x : E4} (hx : x ∈ closedBall (0 : E4) 1) (i : Fin 4) :
    |x i| ≤ 1 :=
  (PiLp.norm_apply_le x i).trans (mem_closedBall_zero_iff.1 hx)

/-! ### Where the split stands still -/

/-- Off the strip of the bump and off the times of the move the level is the line. -/
private theorem eventuallyEq_im {s : Slice} (h : 1 < |s.1.re| ∨ s.2 < 7 / 16 ∨ 5 / 8 < s.2) :
    (fun x : Slice => splitFn (splitTime x.2, x.1)) =ᶠ[𝓝 s] fun x => x.1.im := by
  rcases h with h | h | h
  · filter_upwards [(isOpen_lt continuous_const (continuous_abs.comp
      (Complex.continuous_re.comp continuous_fst))).mem_nhds h] with x hx
    simp [splitFn, heightBump_eq_zero (show 1 ≤ |x.1.re| from le_of_lt hx)]
  · filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds h] with x hx
    rw [splitTime_eq_zero (.inl (le_of_lt hx)), splitFn_zero]
  · filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds h] with x hx
    rw [splitTime_eq_zero (.inr (le_of_lt hx)), splitFn_zero]

/-- A low point off the ellipsoid is off the strip of the bump or off the times of the move. -/
private theorem far_of_one_le {s : Slice} (him : |s.1.im| ≤ 9)
    (h : 1 ≤ (s.1.re / 2) ^ 2 + (s.1.im / 20) ^ 2 + (4 * (s.2 - 17 / 32)) ^ 2) :
    1 < |s.1.re| ∨ s.2 < 7 / 16 ∨ 5 / 8 < s.2 := by
  by_contra hne
  push Not at hne
  obtain ⟨h1, h2, h3⟩ := hne
  nlinarith [sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2,
    sq_le_sq' (abs_le.1 him).1 (abs_le.1 him).2,
    sq_le_sq' (show -(3 / 32 : ℝ) ≤ s.2 - 17 / 32 by linarith)
      (show s.2 - 17 / 32 ≤ 3 / 32 by linarith)]

variable {q : Slice → S3} {V : Set Slice} {K : SphereLink}

/-! ### The ball -/

/-- **The split happens in a dot ball.**  The cone over a link which in the chart is the real
line, dotted in the ball, is turned into the split along its time by a diagram without balls
inside the ball. -/
theorem exists_splitBall (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    (hinj : InjOn q V) (himm : ∀ p ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p))
    (hsq : ∀ w : ℂ, |w.re| ≤ 2 → |w.im| ≤ 20 → ∀ z : ℝ, ((w, z) : Slice) ∈ V)
    (hK : K.IsPlanarLevel q V fun w => w.im) (C E : Diagram (fun _ : Unit => K) K)
    (hCb : ∀ p ∈ closedBall (0 : E4) 1, (C.ball ()).toFun p = (1 / 4 : ℝ) • p)
    (hEb : ∀ p ∈ closedBall (0 : E4) 1, (E.ball ()).toFun p = (1 / 4 : ℝ) • p)
    (hCc : C.surface.carrier = K.cone (1 / 4)) (hCn : C.surface.normal = K.coneFraming (1 / 4))
    (hCf : C.surface.frames = K.coneFrames (1 / 4))
    (hEc : E.surface.carrier =
      traceCarrier K q V (1 / 4) fun s => splitFn (splitTime s.2, s.1))
    (hEf : E.surface.frames =
      traceFrames K q V (1 / 4) fun s => splitFn (splitTime s.2, s.1))
    (hEn : E.surface.normal =
      traceNormal K q V (1 / 4) fun s => splitFn (splitTime s.2, s.1)) :
    ∃ (F₀ : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K)
      (D₁ : Diagram (fun e : Empty => e.elim) roundUnknot),
      C.IsDottedOn F₀ ∧
      (∃ t : ℝ, 0 < t ∧ (F₀.ball none).toFun 0 = t • (q (0, 0) : E4)) ∧
      IsInsertion D₁ F₀.ball F₀.surface (Sum.elim (fun e : Empty => e.elim) E.ball) E.surface ∧
      (F₀.ball none).toFun '' D₁.surface.carrier = E.surface.carrier ∩ (F₀.ball none).image ∧
      Prod.map (tangentMap (𝓡 4) (𝓡 4) (F₀.ball none).toFun)
          (tangentMap (𝓡 4) (𝓡 4) (F₀.ball none).toFun) '' D₁.surface.frames =
        {p | p ∈ E.surface.frames ∧ p.1.proj ∈ (F₀.ball none).image} ∧
      tangentMap (𝓡 4) (𝓡 4) (F₀.ball none).toFun '' D₁.surface.normal =
        {v | v ∈ E.surface.normal ∧ v.proj ∈ (F₀.ball none).image} := by
  set H : Slice → ℝ := fun s => splitFn (splitTime s.2, s.1)
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  -- the sign which keeps the orientation
  let W : Set (ℂ × ℂ) := coneDomain V
  have hW : IsOpen W := isOpen_coneDomain hV
  have hbox : ∀ {σ : ℝ}, |σ| = 1 → ∀ x ∈ closedBall (0 : E4) 1, ellipsoid σ x ∈ W := by
    intro σ hσ x hx
    have h := abs_apply_le_one hx
    rw [ellipsoid_apply]
    refine ⟨hsq _ ?_ ?_ _, show (0 : ℝ) < 17 / 32 + x 0 / 4 by linarith [(abs_le.1 (h 0)).1]⟩
    · show |2 * x 1| ≤ 2
      rw [abs_mul, abs_two]
      linarith [h 1]
    · show |σ * (20 * x 3)| ≤ 20
      rw [abs_mul, abs_mul, hσ, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
      linarith [h 3]
  let M : ℂ × ℂ → ℂ × ℂ →L[ℝ] E4 := fun p => fderiv ℝ (coneChart q) p
  have h0W : ((0 : ℂ), ((17 / 32 : ℝ) : ℂ)) ∈ W := by
    simpa only [ellipsoid, map_zero, add_zero] using
      hbox abs_one 0 (mem_closedBall_self zero_le_one)
  obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℝ, |σ| = 1 ∧
      0 < ((M (0, ((17 / 32 : ℝ) : ℂ))).comp (axes σ)).det := by
    set A := (M (0, ((17 / 32 : ℝ) : ℂ))).comp (axes 1) with hA
    have hA0 : A.det ≠ 0 := (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective A.toLinearMap
      ⟨(bijective_fderiv_coneChart hV hq himm h0W).1.comp (injective_axes one_ne_zero),
        LinearMap.injective_iff_surjective.1
          ((bijective_fderiv_coneChart hV hq himm h0W).1.comp
            (injective_axes one_ne_zero))⟩)).ne_zero
    have hσ : ∀ σ, ((M (0, ((17 / 32 : ℝ) : ℂ))).comp (axes σ)).det = A.det * σ := fun σ => by
      rw [axes_eq_comp_turn, ← ContinuousLinearMap.comp_assoc, ← hA]
      show LinearMap.det _ = _
      rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact congrArg (A.det * ·) (det_turn σ)
    rcases hA0.lt_or_gt with h | h
    · exact ⟨-1, by simp, by rw [hσ]; linarith⟩
    · exact ⟨1, abs_one, by rw [hσ]; linarith⟩
  have hσne : σ ≠ 0 := fun e => by simp [e] at hσ
  have hσσ : σ * σ = 1 := by rw [← sq, ← sq_abs, hσ, one_pow]
  -- the ball
  set φ : E4 → E4 := fun x => coneChart q (ellipsoid σ x) with hφdef
  set U₀ : Set E4 := ellipsoid σ ⁻¹' W
  have hec : ContDiff ℝ ∞ (ellipsoid σ) := contDiff_const.add (axes σ).contDiff
  have hU₀ : IsOpen U₀ := hW.preimage hec.continuous
  have hsm : ContDiffOn ℝ ∞ φ U₀ :=
    (contDiffOn_coneChart hq).comp hec.contDiffOn fun x hx => hx
  have hinjφ : InjOn φ U₀ := fun x hx y hy e =>
    injective_ellipsoid hσne (injOn_coneChart hinj hx hy e)
  have hd : ∀ x ∈ U₀, fderiv ℝ φ x = (M (ellipsoid σ x)).comp (axes σ) := fun x hx =>
    ((((contDiffOn_coneChart hq).contDiffAt (hW.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.comp x (hasFDerivAt_ellipsoid σ x)).fderiv
  have hne : ∀ x ∈ U₀, (fderiv ℝ φ x).det ≠ 0 := fun x hx => by
    have hi : Injective (fderiv ℝ φ x) := by
      rw [hd x hx]
      exact (bijective_fderiv_coneChart hV hq himm hx).1.comp (injective_axes hσne)
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (fderiv ℝ φ x).toLinearMap
      ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)).ne_zero
  have hdc : ContinuousOn (fun x => (fderiv ℝ φ x).det) U₀ :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hsm.continuousOn_fderiv_of_isOpen hU₀ (by simp))
  have hU₀b : closedBall (0 : E4) 1 ⊆ U₀ := hbox hσ
  have hpos : ∀ x ∈ closedBall (0 : E4) 1, 0 < (fderiv ℝ φ x).det := by
    intro x hx
    by_contra hle
    have h0 : 0 < (fderiv ℝ φ 0).det := by
      rw [hd 0 (hU₀b (mem_closedBall_self zero_le_one))]
      simpa [ellipsoid] using hσ0
    obtain ⟨y, hy, hy0⟩ := (convex_closedBall (0 : E4) 1).isPreconnected.intermediate_value hx
      (mem_closedBall_self zero_le_one) (hdc.mono hU₀b) ⟨not_lt.1 hle, h0.le⟩
    exact hne y (hU₀b hy) hy0
  let U : Set E4 := U₀ ∩ (fun x => (fderiv ℝ φ x).det) ⁻¹' Ioi 0
  let dot : Ball (Manifold.Orientation.euclidean 4) :=
    { toFun := φ
      exists_open' := ⟨U, hdc.isOpen_inter_preimage hU₀ isOpen_Ioi,
        fun x hx => ⟨hU₀b hx, hpos x hx⟩, (hsm.mono inter_subset_left).contMDiffOn,
        hinjφ.mono inter_subset_left,
        fun x hx => Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hx.2,
        fun _ _ => BoundarylessManifold.isInteriorPoint⟩ }
  set B := φ '' ball (0 : E4) 1
  -- the ball in the shell and over the chart
  have hpoint : ∀ x ∈ closedBall (0 : E4) 1,
      (((⟨2 * x 1, σ * (20 * x 3)⟩ : ℂ), x 2) : Slice) ∈ V ∧
        17 / 32 + x 0 / 4 ∈ Ioo (1 / 4 : ℝ) 1 ∧
        φ x = (17 / 32 + x 0 / 4) • (q ((⟨2 * x 1, σ * (20 * x 3)⟩ : ℂ), x 2) : E4) := fun
      x hx => by
    have h := hU₀b hx
    have h0 := abs_le.1 (abs_apply_le_one hx 0)
    simp only [U₀, mem_preimage, ellipsoid_apply] at h
    refine ⟨h.1, ⟨by linarith [h0.1], by linarith [h0.2]⟩, ?_⟩
    simp only [hφdef, ellipsoid_apply, coneChart]
  have hnorm : ∀ x ∈ closedBall (0 : E4) 1, ‖φ x‖ = 17 / 32 + x 0 / 4 := fun x hx => by
    obtain ⟨-, ht, e⟩ := hpoint x hx
    rw [e, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (by linarith [ht.1])]
  have hsmall : ∀ {D : Diagram (fun _ : Unit => K) K},
      (∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = (1 / 4 : ℝ) • p) →
        ∀ i, Disjoint (D.ball i).image dot.image := by
    intro D hD i
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨x, hx, e⟩
    have hn := congrArg norm e
    rw [show ‖dot.toFun x‖ = _ from hnorm x hx, hD p hp, norm_smul,
      Real.norm_of_nonneg hr.le] at hn
    nlinarith [(hpoint x hx).2.1.1, mem_closedBall_zero_iff.1 hp]
  have hdot : dot.image ⊆ ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff, show ‖dot.toFun x‖ = _ from hnorm x hx]
    exact (hpoint x hx).2.1.2
  have hmem : ∀ x ∈ closedBall (0 : E4) 1, φ x ∈ C.surface.carrier ↔ x ∈ flatPlane := by
    intro x hx
    obtain ⟨hxV, ht, e⟩ := hpoint x hx
    rw [hCc, e]
    constructor
    · rintro ⟨p, hp, t, ht', e'⟩
      obtain ⟨-, rfl⟩ := smul_coe_inj (hr.trans ht.1) (hr.trans_le ht'.1) e'
      obtain ⟨h2, h3⟩ := (hK.mem_carrier _ hxV).1 hp
      exact ⟨h2, by simpa [hσne] using h3⟩
    · rintro ⟨h2, h3⟩
      exact ⟨_, (hK.mem_carrier _ hxV).2 ⟨h2, by simp [h3]⟩, _, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  -- along the plane the ball carries the basis and `e₂` to those of the cone
  have hplane : ∀ x ∈ closedBall (0 : E4) 1, x ∈ flatPlane →
      (∀ a ∈ flatPlane, ∀ c ∈ flatPlane, 0 < planeDet a c →
        ((⟨φ x, fderiv ℝ φ x a⟩ : TE4), (⟨φ x, fderiv ℝ φ x c⟩ : TE4)) ∈ K.coneFrames (1 / 4)) ∧
      (⟨φ x, fderiv ℝ φ x planeNormal⟩ : TE4) ∈ K.coneFraming (1 / 4) := by
    intro x hx hxP
    obtain ⟨hxV, ht, e⟩ := hpoint x hx
    set w : ℂ := ⟨2 * x 1, σ * (20 * x 3)⟩ with hw
    set t := 17 / 32 + x 0 / 4 with ht'
    rw [hxP.1] at hxV e
    have him : w.im = 0 := by simp [hw, hxP.2]
    have hD : ∀ a, fderiv ℝ φ x a = (a 0 / 4) • (q (w, 0) : E4) +
        t • chartDiff q (w, 0) ((⟨2 * a 1, σ * (20 * a 3)⟩ : ℂ), a 2) := fun a => by
      rw [hd x (hU₀b hx), ContinuousLinearMap.comp_apply]
      refine (fderiv_coneChart hV hq (hU₀b hx) (axes σ a)).trans ?_
      simp only [ellipsoid_apply, axes_apply, hxP.1, ← hw, ← ht']
    refine ⟨fun a ha c hc hac => ?_, ?_⟩
    · refine ⟨tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
          (⟨(w, (0 : ℝ)), ((1 : ℂ), (0 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice),
        (hK.mem_tangents _ ⟨(w, 0), hxV, rfl⟩).2 ⟨w, 1, hxV, him, ?_, ?_, rfl⟩,
        t, ⟨ht.1.le, ht.2.le⟩, a 0 / 4, t * (2 * a 1), c 0 / 4, t * (2 * c 1), ?_, ?_⟩
      · simp [show fderiv ℝ (fun z : ℂ => z.im) w = Complex.imCLM from Complex.imCLM.fderiv]
      · simp [show fderiv ℝ (fun z : ℂ => z.im) w = Complex.imCLM from Complex.imCLM.fderiv]
      · have := mul_pos (hr.trans ht.1) hac
        simp only [planeDet] at this
        nlinarith
      · have hv : ∀ k : ℝ, ((⟨k, 0⟩ : ℂ), (0 : ℝ)) = k • (((1 : ℂ), (0 : ℝ)) : Slice) := fun k => by
          simp [Complex.ext_iff, Prod.ext_iff]
        rw [sphereVec_tangentMap hV hq hxV, hD a, hD c, ha.1, ha.2, hc.1, hc.2, e]
        simp only [mul_zero, hv, map_smul, smul_smul]
        rfl
    · refine ⟨tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
          (⟨(w, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice),
        (hK.mem_framing _ ⟨(w, 0), hxV, rfl⟩).2 ⟨w, hxV, him, rfl⟩, t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
      have hv : (((⟨2 * planeNormal 1, σ * (20 * planeNormal 3)⟩ : ℂ), planeNormal 2) : Slice) =
          ((0 : ℂ), (1 : ℝ)) := by
        simp [planeNormal, Complex.ext_iff]
      rw [sphereVec_tangentMap hV hq hxV, hD, e, hv,
        show planeNormal 0 = 0 by simp [planeNormal], zero_div, zero_smul, zero_add]
      rfl
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hKim : dot.sphereMap '' roundUnknot.carrier = φ '' (sphere 0 1 ∩ (flatPlane : Set E4)) := by
    rw [← DotSlide.image_roundUnknot_carrier, ← image_comp]
    rfl
  have hinter : dot.image ∩ C.surface.carrier = φ '' flatDisc := by
    ext y
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact mem_image_of_mem φ (DotSlide.mem_flatDisc_iff.2 ⟨hx, (hmem x hx).1 hy⟩)
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hxc, hxP⟩ := DotSlide.mem_flatDisc_iff.1 hx
      exact ⟨mem_image_of_mem φ hxc, (hmem x hxc).2 hxP⟩
  have hcross : C.surface.Crosses dot roundUnknot := by
    have htm : ∀ v : TangentBundle (𝓡 3) S3,
        tangentMap (𝓡 3) (𝓡 4) dot.sphereMap v = tangentMap (𝓡 4) (𝓡 4) φ
          (tangentMap (𝓡 3) (𝓡 4) ((↑) : S3 → E4) v) := fun v =>
      tangentMap_comp_at v (dot.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))
        (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _)
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · rw [hKim]
      ext y
      constructor
      · rintro ⟨hy, p, rfl⟩
        exact mem_image_of_mem φ ⟨p.2, (hmem p (sphere_subset_closedBall p.2)).1 hy⟩
      · rintro ⟨x, ⟨hx, hxP⟩, rfl⟩
        exact ⟨(hmem x (sphere_subset_closedBall hx)).2 hxP, ⟨x, hx⟩, rfl⟩
    · obtain ⟨t, c, hc0, rfl⟩ := hv
      have hcp : ((Knot.SphereTube.greatCircle 0 t : S3) : E4) = circlePoint t := by
        rw [FlatDisc.coe_greatCircle_eq_plane, FlatDisc.plane_apply]
        simp [circlePoint]
      have hP := (DotSlide.circlePoint_mem t).2
      have hxc := sphere_subset_closedBall (DotSlide.circlePoint_mem t).1
      refine ⟨circlePoint t, ?_, ?_⟩
      · rw [hcp, real_inner_self_eq_norm_sq,
          mem_sphere_zero_iff_norm.1 (DotSlide.circlePoint_mem t).1]
        norm_num
      · have e : tangentMap (𝓡 3) (𝓡 4) ((↑) : S3 → E4)
            (⟨Knot.SphereTube.greatCircle 0 t,
              c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) t (1 : ℝ)⟩ :
                TangentBundle (𝓡 3) S3) =
            ⟨circlePoint t, c • !₂[-circlePoint t 1, circlePoint t 0, 0, 0]⟩ := by
          refine Bundle.TotalSpace.ext hcp (heq_of_eq ?_)
          refine (FlatDisc.mfderiv_coe_greatCircle t c).trans ?_
          rw [FlatDisc.plane_apply]
          refine PiLp.ext fun i => ?_
          fin_cases i <;> simp [circlePoint]
        rw [htm, e, tangentMap_space, mfderiv_eq_fderiv, show dot.toFun = φ from rfl, hcp, hCf]
        refine (hplane _ hxc hP).1 _ hP _ (flatPlane.smul_mem _ (by simp [mem_flatPlane])) ?_
        simp [planeDet, circlePoint]
        nlinarith [Real.cos_sq_add_sin_sq t]
    · rintro _ ⟨v, ⟨t, rfl⟩, rfl⟩
      rw [htm, FlatDisc.tangentMap_coe_coreField, tangentMap_space, hCn]
      have e : FlatDisc.plane !₂[Real.cos t, Real.sin t] = circlePoint t := by
        rw [FlatDisc.plane_apply]
        simp [circlePoint]
      rw [e]
      exact (hplane _ (sphere_subset_closedBall (DotSlide.circlePoint_mem t).1)
        (DotSlide.circlePoint_mem t).2).2
  -- outside the ball the split is the cone
  have hout : ∀ (w : ℂ) (t : ℝ), t • (q (w, 0) : E4) ∉ B →
      (H (w, t) = 0 ↔ w.im = 0) ∧ (w.im = 0 → H =ᶠ[𝓝 (w, t)] fun x => x.1.im) := by
    intro w t hB
    have hfar : |w.im| ≤ 9 → H =ᶠ[𝓝 (w, t)] fun x => x.1.im := fun him => by
      refine eventuallyEq_im (far_of_one_le him ?_)
      set x : E4 := !₂[4 * (t - 17 / 32), w.re / 2, 0, σ * (w.im / 20)] with hx
      have hn : 1 ≤ ‖x‖ := not_lt.1 fun hlt => hB ⟨x, mem_ball_zero_iff.2 hlt, by
        rw [hφdef]
        show coneChart q (ellipsoid σ x) = _
        rw [ellipsoid_apply, ← coneChart_lift]
        congr 1
        apply Prod.ext <;> apply Complex.ext <;> simp [hx]
        · linarith
        · linear_combination w.im * hσσ⟩
      have hn' : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ hn
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at hn'
      simp [hx, mul_pow, pow_two σ, hσσ] at hn'
      show (1 : ℝ) ≤ (w.re / 2) ^ 2 + (w.im / 20) ^ 2 + (4 * (t - 17 / 32)) ^ 2
      simp only [mul_pow, div_pow, sq_abs] at hn' ⊢
      linarith
    have hH : H (w, t) = 0 → w.im = 0 := fun h0 => by
      rw [← show H (w, t) = w.im from (hfar (abs_im_le_of_splitFn_eq_zero h0)).eq_of_nhds]
      exact h0
    exact ⟨⟨hH, fun h0 => (hfar (by simp [h0])).eq_of_nhds.trans h0⟩,
      fun h0 => hfar (by simp [h0])⟩
  have hsmooth : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have hcar : ∀ y ∉ B, y ∈ E.surface.carrier ↔ y ∈ C.surface.carrier := by
    intro y hy
    rw [hEc, hCc]
    constructor
    · intro h
      obtain ⟨p, t, ht, rfl⟩ := exists_smul_of_mem_traceCarrier h
      exact ⟨p, (smul_mem_traceCarrier_iff hr hK (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) ht
        fun w _ e => (hout w t (e ▸ hy)).1).1 h, t, ht, rfl⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      exact (smul_mem_traceCarrier_iff hr hK (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) ht
        fun w _ e => (hout w t (e ▸ hy)).1).2 hp
  have hfra : ∀ p : TE4 × TE4, p.1.proj ∉ B → (p ∈ E.surface.frames ↔ p ∈ C.surface.frames) := by
    intro p hp
    rw [hEf, hCf]
    constructor
    · intro h
      rcases id h with ⟨h', -⟩ | ⟨_, ⟨s, u, v, hs, -, -, -, -, rfl⟩, rfl⟩
      · exact h'
      · have e : (Prod.map (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q))
            (tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (coneChart q))
              (LevelSheet.liftVec s u, LevelSheet.liftVec s v)).1.proj =
            s.2 • (q (s.1, 0) : E4) := by
          rw [Prod.map_apply, tangentMap_coneChart_liftVec hV hq hs.1 (hr.trans_le hs.2.1.1)]
        rw [e] at hp
        have h0 : s.1.im = 0 := (hout _ _ hp).1.1 hs.2.2
        exact (traceFrames_iff hV hq hinj hr hK hsmooth hs.1 hs.2.1 h0 ((hout _ _ hp).2 h0) e).1 h
    · intro h
      obtain ⟨v, hv, t, ht, α, β, γ, δ, hdet, e⟩ := id h
      have e1 : p.1.proj = t • (v.proj : E4) := by rw [e]
      by_cases hvV : v.proj ∈ q '' V
      · obtain ⟨⟨w, z⟩, hw, hwp⟩ := hvV
        obtain ⟨hz, h0⟩ := (hK.mem_carrier _ hw).1 (hwp.symm ▸ ⟨v, hv, rfl⟩)
        obtain rfl : z = 0 := hz
        rw [← hwp] at e1
        exact (traceFrames_iff hV hq hinj hr hK hsmooth hw ht h0
          ((hout w t (e1 ▸ hp)).2 h0) e1).2 h
      · exact Or.inl ⟨h, v.proj, ⟨v, hv, rfl⟩, hvV, t, ht, e1⟩
  have hnor : ∀ v : TE4, v.proj ∉ B → (v ∈ E.surface.normal ↔ v ∈ C.surface.normal) := by
    intro v hv
    rw [hEn, hCn]
    constructor
    · rintro (⟨h', -⟩ | ⟨_, ⟨s, hs, rfl⟩, rfl⟩)
      · exact h'
      · have ht : (0 : ℝ) < s.2 := hr.trans_le hs.2.1.1
        rw [tangentMap_coneChart_fieldVec hV hq hs.1 ht] at hv ⊢
        refine ⟨tangentMap 𝓘(ℝ, Slice) (𝓡 3) q
            (⟨(s.1, (0 : ℝ)), ((0 : ℂ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, Slice) Slice),
          (hK.mem_framing _ ⟨_, hs.1, rfl⟩).2 ⟨s.1, hs.1, (hout _ _ hv).1.1 hs.2.2, rfl⟩,
          s.2, hs.2.1, ?_⟩
        rw [sphereVec_tangentMap hV hq hs.1]
        rfl
    · intro h
      obtain ⟨u, hu, t, ht, rfl⟩ := id h
      by_cases huV : u.proj ∈ q '' V
      · obtain ⟨w, hw, h0, rfl⟩ := (hK.mem_framing u huV).1 hu
        refine Or.inr ⟨LevelSheet.fieldVec (w, t), ⟨(w, t), ⟨hw, ht, (hout w t hv).1.2 h0⟩, rfl⟩,
          ?_⟩
        rw [tangentMap_coneChart_fieldVec hV hq (s := (w, t)) hw (hr.trans_le ht.1),
          sphereVec_tangentMap hV hq hw]
        rfl
      · refine Or.inl ⟨h, ?_⟩
        rw [← hCn] at h
        obtain ⟨p, hp, t', ht', e⟩ := hCc.subset (C.surface.proj_mem_carrier_of_mem_normal h)
        obtain ⟨-, e'⟩ := smul_coe_inj (hr.trans_le ht.1) (hr.trans_le ht'.1) e
        exact ⟨u.proj, e' ▸ hp, huV, t, ht, rfl⟩
  -- the two diagrams
  have hball : ∀ i, EqOn (C.ball i).toFun (E.ball i).toFun (closedBall 0 1) :=
    fun _ p hp => (hCb p hp).trans (hEb p hp).symm
  have hs := dot.sphereMap_notMem_image_ball
  have hEcross : E.surface.Crosses dot roundUnknot := by
    obtain ⟨h1, h2, h3⟩ := hcross
    refine ⟨?_, fun v hv => ?_, ?_⟩
    · rw [← h1]
      ext y
      constructor <;> rintro ⟨hy, p, rfl⟩
      exacts [⟨(hcar _ (hs p)).1 hy, p, rfl⟩, ⟨(hcar _ (hs p)).2 hy, p, rfl⟩]
    · obtain ⟨a, ha, hf⟩ := h2 v hv
      exact ⟨a, ha, (hfra _ (hs v.proj)).2 hf⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact (hnor _ (hs v.proj)).2 (h3 (mem_image_of_mem _ hv))
  obtain ⟨F₀, hF₀, hF₀d, hF₀s⟩ := C.exists_isDottedOn_of_crosses dot
    (fun y hy => ⟨hdot hy, fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hsmall hCb i) hi hy⟩) hinter hcross
  obtain ⟨D₁, D₂, hins, hD₂d, hD₂s, hD₂c, hD₂f, hD₂n, hD₁⟩ :=
    E.exists_insertion_of_crosses_outer dot roundUnknot hdot (hsmall hEb) hEcross
  have hb : ∀ i, EqOn (D₂.ball i).toFun (F₀.ball i).toFun (closedBall 0 1) := fun
    | none => by rw [hD₂d, hF₀d]; exact fun _ _ => rfl
    | some i => by rw [hD₂s, hF₀s]; exact fun p hp => (hball i hp).symm
  have hsph : ∀ i, (D₂.ball i).sphereMap = (F₀.ball i).sphereMap := fun i =>
    funext fun p => hb i (sphere_subset_closedBall p.2)
  have hS : D₂.surface = F₀.surface := by
    have key : ∀ S S' : Surface (𝓡 4) E4, S.carrier = S'.carrier → S.boundary = S'.boundary →
        S.frames = S'.frames → S.normal = S'.normal → S = S' := by
      rintro ⟨c, b, f, n, h⟩ ⟨c', b', f', n', h'⟩ rfl rfl rfl rfl
      rfl
    refine key _ _ ?_ ?_ ?_ ?_
    · rw [hD₂c, hF₀.carrier, hF₀d]
      ext y
      exact ⟨fun h => ⟨(hcar y h.2).1 h.1, h.2⟩, fun h => ⟨(hcar y h.2).2 h.1, h.2⟩⟩
    · rw [D₂.boundary_eq', F₀.boundary_eq']
      simp only [hsph]
    · rw [hD₂f, hF₀.frames, hF₀d]
      ext p
      exact ⟨fun h => ⟨(hfra p h.2).1 h.1, h.2⟩, fun h => ⟨(hfra p h.2).2 h.1, h.2⟩⟩
    · rw [hD₂n, hF₀.normal, hF₀d]
      ext v
      exact ⟨fun h => ⟨(hnor v h.2).1 h.1, h.2⟩, fun h => ⟨(hnor v h.2).2 h.1, h.2⟩⟩
  rw [← hF₀d] at hD₁
  obtain ⟨hin₁, hin₂, hun⟩ := hins
  refine ⟨F₀, D₁, hF₀, ⟨17 / 32, by norm_num, ?_⟩,
    ⟨fun j => j.elim, fun j p hp => (hin₂ j p hp).trans (hb (some j) hp), ?_⟩, hD₁⟩
  swap
  · rw [← hS, show F₀.ball none = D₂.ball none from hF₀d.trans hD₂d.symm]
    exact hun
  rw [hF₀d]
  show φ 0 = _
  simp only [hφdef, ellipsoid, map_zero, add_zero, coneChart_lift]

end Lasagna.Saddle

end
