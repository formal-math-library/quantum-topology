/-
Caps with the same standard ball have the same value.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.Lasagna.CapDiagram
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapModel
import Canon.Lemmas.Lasagna.TwoHandle.KhR.SurfaceChart

/-!
# The surface of a cap with standard ball

The surface of a cap whose ball is `p ↦ ofPlane (r • p)` is a disc, oriented by the circle on the
ball, and two framings which agree on the circle are homotopic relative to it, because their
normal parts differ by a map of the disc to `ℂ ∖ 0` which is `1` on the circle.

## Main results

* `Lasagna.CapChart.isIsotopicRel_of_standard`: two such caps are isotopic relative to the boundary.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Bundle Module
open Lasagna.FlatDisc (plane plane_apply)

noncomputable section

namespace Lasagna.CapChart

variable {r : ℝ}

/-- The standard ball of radius `r` in the coordinates. -/
def standardBall (r : ℝ) (p : E4) : E4 := ofPlane (r • p)

/-- The component of a vector at `x` across the small sphere. -/
def normalPart (x v : E4) : ℂ := (inner ℝ x v : ℝ) + (v 3 : ℝ) * Complex.I

/-- A vector at `x` with a given component across the small sphere. -/
def normalLift (x : E4) (z : ℂ) : E4 :=
  (4 * z.re) • x + z.im • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)

theorem normalPart_normalLift {x : E4} (hx : x ∈ smallSphere) (z : ℂ) :
    normalPart x (normalLift x z) = z := by
  have hxx : inner ℝ x x = (1 / 4 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, hx.1]; norm_num
  apply Complex.ext <;>
    simp [normalPart, normalLift, inner_add_right, inner_smul_right, hxx, hx.2,
      EuclideanSpace.inner_single_right, -inner_self_eq_norm_sq_to_K]
  ring

theorem normalPart_add (x v w : E4) :
    normalPart x (v + w) = normalPart x v + normalPart x w := by
  apply Complex.ext <;> simp [normalPart, inner_add_right]

theorem normalPart_smul (x v : E4) (c : ℝ) : normalPart x (c • v) = c * normalPart x v := by
  apply Complex.ext <;> simp [normalPart, inner_smul_right]

theorem normalPart_sub (x v w : E4) :
    normalPart x (v - w) = normalPart x v - normalPart x w := by
  apply Complex.ext <;> simp [normalPart, inner_sub_right]

theorem normalPart_zero (x : E4) : normalPart x 0 = 0 := by simp [normalPart]

theorem contDiff_plane_curve : Continuous fun t : ℝ => (!₂[Real.cos t, Real.sin t] : E2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The tangent plane of the small sphere along the parametrisation. -/
theorem normalPart_fderiv_discMap (hr : 0 < r) (y w : E2) :
    normalPart (discMap r y) (fderiv ℝ (discMap r) y w) = 0 := by
  have hd : DifferentiableAt ℝ (discMap r) y :=
    (contDiff_discMap hr).differentiable (by simp) y
  have h1 : (fun z => inner ℝ (discMap r z) (discMap r z)) = fun _ => (1 / 4 : ℝ) := funext fun z => by
    rw [real_inner_self_eq_norm_sq, (discMap_mem_smallSphere hr z).1]; norm_num
  have e1 := fderiv_inner_apply ℝ hd hd w
  rw [h1] at e1
  simp [real_inner_comm (discMap r y)] at e1
  have h3 := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  rw [show ⇑(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) ∘ discMap r = fun _ => (0 : ℝ) from
    funext fun z => (discMap_mem_smallSphere hr z).2, fderiv_const_apply] at h3
  have e3 : (fderiv ℝ (discMap r) y w) 3 = 0 :=
    (congrArg (fun D : E2 →L[ℝ] ℝ => D w) h3).symm
  simp [normalPart, e3]
  linarith

/-- A vector without component across the sphere is tangent to the parametrisation. -/
theorem exists_of_normalPart_eq_zero (hr : 0 < r) (y : E2) {v : E4}
    (hv : normalPart (discMap r y) v = 0) : ∃ w, fderiv ℝ (discMap r) y w = v := by
  let N : E4 →ₗ[ℝ] ℂ :=
    { toFun := normalPart (discMap r y)
      map_add' := normalPart_add _
      map_smul' := fun c x => by simp [normalPart_smul] }
  have hNs : Surjective N := fun z =>
    ⟨_, normalPart_normalLift (discMap_mem_smallSphere hr y) z⟩
  have hker : finrank ℝ N.ker = 2 := by
    have h := LinearMap.finrank_range_add_finrank_ker N
    rw [LinearMap.range_eq_top.2 hNs, finrank_top, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin] at h
    omega
  have hinj : Injective (fderiv ℝ (discMap r) y) := by
    have h2 : discMap r y 2 + 1 / 2 ≠ 0 := by
      rw [discMap_two hr]
      exact (div_pos (pow_pos hr 2) (denom_pos hr y)).ne'
    have ho : IsOpen {x : E4 | x 2 + 1 / 2 ≠ 0} := isOpen_ne_fun
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.add continuous_const) continuous_const
    have e := fderiv_comp y
      (((contDiffOn_discInv r).contDiffAt (ho.mem_nhds h2)).differentiableAt (by simp))
      ((contDiff_discMap hr).differentiable (by simp) y)
    rw [show discInv r ∘ discMap r = id from funext (discInv_discMap hr), fderiv_id] at e
    intro a b hab
    have ea := congrArg (fun D : E2 →L[ℝ] E2 => D a) e
    have eb := congrArg (fun D : E2 →L[ℝ] E2 => D b) e
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply] at ea eb
    rw [ea, eb, hab]
  have heq : (fderiv ℝ (discMap r) y).toLinearMap.range = N.ker :=
    Submodule.eq_of_le_of_finrank_eq
      (by rintro _ ⟨w, rfl⟩; exact normalPart_fderiv_discMap hr y w)
      (by rw [LinearMap.finrank_range_of_inj hinj, hker, finrank_euclideanSpace_fin])
  exact heq.symm.le (show v ∈ N.ker from hv)

variable {D : Diagram (fun _ : Unit => roundUnknot) emptySphereLink}

/-- A point of the unit circle is carried by the parametrisation to the sphere of the ball. -/
theorem discMap_circle (hr : 0 < r) {y : E2} (hy : ‖y‖ = 1) :
    discMap r y = standardBall r (plane y) := by
  rw [discMap_eq_ofPlane hr (norm_pos_iff.1 (by rw [hy]; exact one_pos)), hy, one_pow, div_one,
    standardBall, map_smul]

/-- **The frames of a cap with standard ball.** -/
theorem frames_of_standard (hr : 0 < r) (hr1 : r ≤ 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = standardBall r p)
    (hc : D.surface.carrier = smallSphere \ (D.ball ()).toFun '' ball 0 1) :
    D.surface.carrier = discMap r '' closedBall 0 1 ∧
      D.surface.frames = {p | ∃ y ∈ closedBall (0 : E2) 1, ∃ u v, frameDet u v < 0 ∧
        p = (⟨discMap r y, fderiv ℝ (discMap r) y u⟩, ⟨discMap r y, fderiv ℝ (discMap r) y v⟩)} := by
  have hcar : D.surface.carrier = discMap r '' closedBall 0 1 := by
    rw [hc, image_discMap_closedBall hr hr1,
      image_congr (fun p hp => hb p (ball_subset_closedBall hp))]
    rfl
  have hsub : D.surface.carrier ⊆ {x | x 2 + 1 / 2 ≠ 0} := by
    rw [hcar]
    rintro _ ⟨y, -, rfl⟩
    rw [Set.mem_ofPred_eq, discMap_two hr]
    exact (div_pos (pow_pos hr 2) (denom_pos hr y)).ne'
  obtain ⟨ε, hε, hfr⟩ := D.surface.exists_sign_frames (contDiffOn_discInv r) (contDiff_discMap hr)
    hsub hcar (convex_closedBall _ _).isPreconnected (discInv_discMap hr)
  refine ⟨hcar, ?_⟩
  suffices h : ε < 0 by
    rw [hfr]
    ext p
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun y => and_congr_right fun _ => exists_congr fun u =>
      exists_congr fun v => and_congr_left fun _ => ?_
    exact ⟨fun h0 => neg_of_mul_pos_right h0 h.le, fun h0 => mul_pos_of_neg_of_neg h h0⟩
  -- the frame at the point `(1, 0, 0, 0)` of the circle
  let e0 : E2 := EuclideanSpace.single (0 : Fin 2) 1
  let v₀ : TangentBundle (𝓡 3) (sphere (0 : E4) 1) := ⟨Knot.SphereTube.greatCircle 0 0,
    (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (Knot.SphereTube.greatCircle 0) 0 (1 : ℝ)⟩
  obtain ⟨a, ha, hmem⟩ := (D.crosses' ()).2.1 v₀ ⟨0, 1, one_pos, rfl⟩
  have he0 : (!₂[Real.cos 0, Real.sin 0] : E2) = e0 := by
    ext i; fin_cases i <;> simp [e0]
  have hp : ((v₀.proj : sphere (0 : E4) 1) : E4) = plane e0 := by
    rw [← he0]
    exact FlatDisc.coe_greatCircle_eq_plane 0
  have hn0 : ‖e0‖ = 1 := by simp [e0]
  have hpc : plane e0 ∈ closedBall (0 : E4) 1 := by
    rw [mem_closedBall_zero_iff, FlatDisc.norm_plane, hn0]
  have hne : r • plane e0 ≠ origin := fun h => origin_notMem_plane <| h ▸
    planeSubmodule.smul_mem r (by simp [mem_planeSubmodule, plane_apply])
  have hFd : HasFDerivAt (standardBall r)
      ((fderiv ℝ ofPlane (r • plane e0)).comp (r • ContinuousLinearMap.id ℝ E4)) (plane e0) :=
    ((contDiffAt_ofPlane hne).differentiableAt (by simp)).hasFDerivAt.comp (plane e0)
      (r • ContinuousLinearMap.id ℝ E4).hasFDerivAt
  set P := (fderiv ℝ ofPlane (r • plane e0)).comp (r • ContinuousLinearMap.id ℝ E4) with hP
  have hPi : Injective P := by
    have hd : DifferentiableAt ℝ toPlane (ofPlane (r • plane e0)) := by
      refine (contDiffAt_toPlane fun h => hne ?_).differentiableAt (by simp)
      rw [← toPlane_ofPlane (r • plane e0), h, toPlane_eq_origin.2 rfl]
    have e := fderiv_comp (r • plane e0) hd
      ((contDiffAt_ofPlane hne).differentiableAt (by simp))
    rw [show toPlane ∘ ofPlane = id from funext toPlane_ofPlane, fderiv_id] at e
    intro x z hxz
    have ex := congrArg (fun D : E4 →L[ℝ] E4 => D (r • x)) e
    have ez := congrArg (fun D : E4 →L[ℝ] E4 => D (r • z)) e
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.id_apply] at ex ez
    have h' : fderiv ℝ ofPlane (r • plane e0) (r • x) = fderiv ℝ ofPlane (r • plane e0) (r • z) := by
      simpa [hP] using hxz
    rw [h'] at ex
    exact smul_right_injective E4 hr.ne' (ex.trans ez.symm)
  obtain ⟨U, hU, hKU, hsm, -⟩ := (D.ball ()).exists_open'
  have hφd : fderiv ℝ (D.ball ()).toFun (plane e0) = P := by
    have h1 := (((contMDiffOn_iff_contDiffOn.1 hsm).contDiffAt
      (hU.mem_nhds (hKU hpc))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
        (s := closedBall (0 : E4) 1)
    have h2 := hFd.hasFDerivWithinAt.congr (fun p hp => hb p hp) (hb _ hpc)
    exact ((uniqueDiffOn_convex (convex_closedBall (0 : E4) 1)
      ⟨0, by simp [interior_closedBall]⟩) _ hpc).eq h1 h2
  have hsecond : mfderiv (𝓡 3) (𝓡 4) (D.ball ()).sphereMap v₀.proj v₀.2 =
      P (plane (EuclideanSpace.single (1 : Fin 2) 1)) := by
    have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    have hcoe : MDifferentiableAt (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) v₀.proj :=
      ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _
    have hφ : DifferentiableAt ℝ (D.ball ()).toFun (v₀.proj : E4) := by
      rw [hp]
      exact ((contMDiffOn_iff_contDiffOn.1 hsm).contDiffAt
        (hU.mem_nhds (hKU hpc))).differentiableAt (by simp)
    have h := (hφ.hasFDerivAt.hasMFDerivAt.comp v₀.proj hcoe.hasMFDerivAt).mfderiv
    rw [show ((D.ball ()).sphereMap) = (D.ball ()).toFun ∘ ((↑) : sphere (0 : E4) 1 → E4) from rfl,
      h]
    show fderiv ℝ (D.ball ()).toFun (v₀.proj : E4)
      (mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) v₀.proj v₀.2) = _
    rw [show mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : E4) 1 → E4) v₀.proj v₀.2 =
      plane ((1 : ℝ) • !₂[-Real.sin 0, Real.cos 0]) from FlatDisc.mfderiv_coe_greatCircle 0 1,
      hp, hφd]
    congr 2
    ext i; fin_cases i <;> simp
  rw [hfr] at hmem
  obtain ⟨y, -, u, v, huv, he⟩ := hmem
  have e1 : (D.ball ()).toFun (v₀.proj : E4) = discMap r y :=
    congrArg (fun q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => q.1.proj) he
  have hy : y = e0 := by
    rw [← discInv_discMap hr y, ← e1, hp, hb _ hpc, ← discMap_circle hr hn0, discInv_discMap hr]
  subst hy
  have eu : mfderiv (𝓡 4) (𝓡 4) (D.ball ()).toFun (v₀.proj : E4) a = fderiv ℝ (discMap r) e0 u :=
    congrArg (fun q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => q.1.2) he
  have ev : mfderiv (𝓡 3) (𝓡 4) (D.ball ()).sphereMap v₀.proj v₀.2 = fderiv ℝ (discMap r) e0 v :=
    congrArg (fun q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => q.2.2) he
  rw [mfderiv_eq_fderiv] at eu
  rw [show fderiv ℝ (D.ball ()).toFun (v₀.proj : E4) = P by rw [hp, hφd]] at eu
  rw [hsecond] at ev
  let G : E2 →L[ℝ] E2 := ContinuousLinearMap.id ℝ E2 +
    (((-1 : ℝ) • (2 : ℝ) • innerSL ℝ e0)).smulRight e0
  have hg : HasFDerivAt (fun z : E2 => (‖z‖ ^ 2)⁻¹ • z) G e0 := by
    have h1 := (hasStrictFDerivAt_norm_sq e0).hasFDerivAt
    have h2 : HasFDerivAt (fun z : E2 => (‖z‖ ^ 2)⁻¹) ((-1 : ℝ) • (2 : ℝ) • innerSL ℝ e0) e0 :=
      ((hasDerivAt_inv (show ‖e0‖ ^ 2 ≠ 0 by simp [hn0])).comp_hasFDerivAt e0 h1).congr_fderiv
        (by simp [hn0, two_smul])
    refine (h2.smul (hasFDerivAt_id e0)).congr_fderiv ?_
    simp [G, hn0]
  have hψd : fderiv ℝ (discMap r) e0 = P.comp (plane.comp G) := by
    have hFd' : HasFDerivAt (standardBall r) P (plane ((‖e0‖ ^ 2)⁻¹ • e0)) := by
      simpa [hn0] using hFd
    have h3 := hFd'.comp e0 (plane.hasFDerivAt.comp e0 hg)
    refine (h3.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [isOpen_compl_singleton.mem_nhds
      (show e0 ≠ (0 : E2) from norm_pos_iff.1 (by rw [hn0]; exact one_pos))] with z hz
    show discMap r z = standardBall r (plane ((‖z‖ ^ 2)⁻¹ • z))
    rw [discMap_eq_ofPlane hr hz, standardBall, ← map_smul, smul_smul, div_eq_mul_inv]
  rw [hψd] at eu ev
  have ea : a = plane (G u) := hPi eu
  have eb : plane (EuclideanSpace.single (1 : Fin 2) 1) = plane (G v) := hPi ev
  have hv := FlatDisc.plane_injective eb
  have hGv : ∀ w, G w = !₂[-w 0, w 1] := fun w => by
    ext i
    fin_cases i <;> simp [G, e0, EuclideanSpace.inner_single_left] <;> ring
  rw [hGv] at ea hv
  have hv0 : v 0 = 0 := by simpa using (congrArg (fun z : E2 => z 0) hv).symm
  have hv1 : v 1 = 1 := by simpa using (congrArg (fun z : E2 => z 1) hv).symm
  rw [hp, ea] at ha
  have hu : u 0 < 0 := by
    simpa [plane_apply, e0, PiLp.inner_apply, Fin.sum_univ_four] using ha
  rw [frameDet, hv0, hv1] at huv
  nlinarith

/-- The field of a surface with one chart. -/
theorem exists_field_of_standard (hr : 0 < r) (hr1 : r ≤ 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = standardBall r p)
    (hc : D.surface.carrier = smallSphere \ (D.ball ()).toFun '' ball 0 1) :
    ∃ n : E4 → E4, ContinuousOn n D.surface.carrier ∧
      D.surface.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier ∧
      ∀ y ∈ closedBall (0 : E2) 1, normalPart (discMap r y) (n (discMap r y)) ≠ 0 := by
  classical
  obtain ⟨hcar, hfr⟩ := frames_of_standard hr hr1 hb hc
  obtain ⟨X, _, _, _, _, _, oS, f, ν, hf, hinj, -, hν, hproj, htan, hcX, -, hfX, hnor⟩ :=
    D.surface.exists_parametrization'
  let K : E4 → E4 := Function.extend f (fun s => (ν s).snd) 0
  have hK : ∀ s, K (f s) = (ν s).snd := fun s => hinj.extend_apply _ _ s
  refine ⟨K, ?_, ?_, fun y hy h0 => ?_⟩
  · have he : Topology.IsClosedEmbedding f := hf.continuous.isClosedEmbedding hinj
    have hcs : Continuous fun s => (ν s).snd :=
      ((tangentBundleModelSpaceHomeomorph (𝓡 4)).continuous.comp hν.continuous).snd
    rw [hcX, continuousOn_iff_continuous_domRestrict]
    exact (he.isEmbedding.toHomeomorph.comp_continuous_iff').1 (hcs.congr fun s => (hK s).symm)
  · rw [hnor, hcX, ← Set.range_comp]
    congr 1
    funext s
    exact Bundle.TotalSpace.ext (hproj s) (heq_of_eq (hK s).symm)
  · obtain ⟨w, hw⟩ := exists_of_normalPart_eq_zero hr y h0
    have hmem : ((⟨discMap r y, fderiv ℝ (discMap r) y (EuclideanSpace.single (1 : Fin 2) 1)⟩ :
        TangentBundle (𝓡 4) E4),
        (⟨discMap r y, fderiv ℝ (discMap r) y (EuclideanSpace.single (0 : Fin 2) 1)⟩ :
          TangentBundle (𝓡 4) E4)) ∈ D.surface.frames :=
      hfr.symm.subset ⟨y, hy, _, _, by simp [frameDet], rfl⟩
    rw [hfX] at hmem
    obtain ⟨s, b, -, he⟩ := hmem
    have e : discMap r y = f s :=
      congrArg (fun q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => q.1.proj) he
    have e1 : fderiv ℝ (discMap r) y (EuclideanSpace.single (1 : Fin 2) 1) =
        mfderiv (𝓡∂ 2) (𝓡 4) f s (b 0) :=
      congrArg (fun q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => q.1.2) he
    have e0 : fderiv ℝ (discMap r) y (EuclideanSpace.single (0 : Fin 2) 1) =
        mfderiv (𝓡∂ 2) (𝓡 4) f s (b 1) :=
      congrArg (fun q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4 => q.2.2) he
    refine htan s (w 1 • b 0 + w 0 • b 1) (Bundle.TotalSpace.ext (hproj s) (heq_of_eq ?_))
    have hdec : w = w 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) +
        w 0 • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp
    rw [e, hK] at hw
    refine hw.symm.trans ?_
    conv_lhs => rw [hdec, map_add, map_smul, map_smul, e1, e0]
    rw [map_add, map_smul, map_smul]
    rfl

/-- Two caps with the same standard ball have the same field on the circle. -/
theorem field_eq_on_circle {D' : Diagram (fun _ : Unit => roundUnknot) emptySphereLink}
    (hr : 0 < r)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = standardBall r p)
    (hb' : ∀ p ∈ closedBall (0 : E4) 1, (D'.ball ()).toFun p = standardBall r p)
    {n n' : E4 → E4}
    (hnor : D.surface.normal = (fun x => (⟨x, n x⟩ : TangentBundle (𝓡 4) E4)) '' D.surface.carrier)
    (hnor' : D'.surface.normal =
      (fun x => (⟨x, n' x⟩ : TangentBundle (𝓡 4) E4)) '' D'.surface.carrier) (t : ℝ) :
    n (discMap r !₂[Real.cos t, Real.sin t]) = n' (discMap r !₂[Real.cos t, Real.sin t]) := by
  have hsph : (D.ball ()).sphereMap = (D'.ball ()).sphereMap := funext fun p =>
    (hb _ (sphere_subset_closedBall p.2)).trans (hb' _ (sphere_subset_closedBall p.2)).symm
  set w := (Knot.SphereTube.tube 0).coreField 1 0 t
  have h1 := (D.crosses' ()).2.2 ⟨w, ⟨t, rfl⟩, rfl⟩
  have h2 := (D'.crosses' ()).2.2 ⟨w, ⟨t, rfl⟩, rfl⟩
  rw [← hsph] at h2
  rw [hnor] at h1
  rw [hnor'] at h2
  obtain ⟨x, -, hx⟩ := h1
  obtain ⟨x', -, hx'⟩ := h2
  obtain rfl : x = x' := (congrArg Bundle.TotalSpace.proj hx).trans
    (congrArg Bundle.TotalSpace.proj hx').symm
  have hxx : x = discMap r !₂[Real.cos t, Real.sin t] := by
    rw [discMap_circle hr (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two])]
    have hp : ((w.proj : sphere (0 : E4) 1) : E4) = plane !₂[Real.cos t, Real.sin t] :=
      congrArg Bundle.TotalSpace.proj (FlatDisc.tangentMap_coe_coreField t)
    rw [← hp, ← hb _ (sphere_subset_closedBall w.proj.2)]
    exact congrArg Bundle.TotalSpace.proj hx
  rw [← hxx]
  exact (eq_of_heq (Bundle.TotalSpace.ext_iff.1 (hx.trans hx'.symm)).2 : n x = n' x)

/-- A function of the disc to `ℂ ∖ 0` which is `1` on the circle has a logarithm which vanishes
there. -/
theorem exists_log {F : E2 → ℂ} (hF : ContinuousOn F (closedBall 0 1))
    (h0 : ∀ y ∈ closedBall (0 : E2) 1, F y ≠ 0)
    (h1 : ∀ t : ℝ, F !₂[Real.cos t, Real.sin t] = 1) :
    ∃ g : E2 → ℂ, ContinuousOn g (closedBall 0 1) ∧
      (∀ y ∈ closedBall (0 : E2) 1, Complex.exp (g y) = F y) ∧
      ∀ t : ℝ, g !₂[Real.cos t, Real.sin t] = 0 := by
  obtain ⟨g, hg, hge⟩ := ContinuousLog.hasLogOn_of_isCompact_convex (isCompact_closedBall _ _)
    (convex_closedBall _ _) hF h0
  have hcirc : ∀ t : ℝ, (!₂[Real.cos t, Real.sin t] : E2) ∈ closedBall (0 : E2) 1 := fun t =>
    mem_closedBall_zero_iff.2 (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two])
  have hexp : ∀ t : ℝ, Complex.exp (g !₂[Real.cos t, Real.sin t]) = 1 := fun t => by
    rw [← hge _ (hcirc t), h1]
  let c : ℂ := g !₂[Real.cos 0, Real.sin 0]
  have hc : Complex.exp c = 1 := hexp 0
  refine ⟨fun y => g y - c, hg.sub continuousOn_const,
    fun y hy => by rw [Complex.exp_sub, hc, div_one, hge y hy], fun t => sub_eq_zero.2 ?_⟩
  have hint : ∀ s : ℝ, ∃ k : ℤ, g !₂[Real.cos s, Real.sin s] - c = k * (2 * Real.pi * Complex.I) :=
    fun s => Complex.exp_eq_one_iff.1 (by rw [Complex.exp_sub, hexp s, hc, div_one])
  let φ : ℝ → ℝ := fun s => (g !₂[Real.cos s, Real.sin s] - c).im / (2 * Real.pi)
  have hφ : Continuous φ := (Complex.continuous_im.comp
    ((hg.comp_continuous contDiff_plane_curve hcirc).sub continuous_const)).div_const _
  have hφk : ∀ s k, g !₂[Real.cos s, Real.sin s] - c = (k : ℤ) * (2 * Real.pi * Complex.I) →
      φ s = k := fun s k h => by
    show (g !₂[Real.cos s, Real.sin s] - c).im / (2 * Real.pi) = k
    rw [h, div_eq_iff (by positivity)]
    simp
  obtain ⟨k, hk⟩ := hint t
  rcases eq_or_ne k 0 with rfl | hne
  · simpa [sub_eq_zero] using hk
  exfalso
  have hmem : (if 0 < k then (1 / 2 : ℝ) else -(1 / 2)) ∈ uIcc (φ 0) (φ t) := by
    rw [show φ 0 = 0 by simp [φ, c], hφk t k hk, mem_uIcc]
    split
    · next h => exact Or.inl ⟨by norm_num, by
        have : (1 : ℝ) ≤ k := by exact_mod_cast h
        linarith⟩
    · next h => exact Or.inr ⟨by
        have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        linarith, by norm_num⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hφ.continuousOn hmem
  obtain ⟨j, hj⟩ := hint s
  rw [hφk s j hj] at hs
  split_ifs at hs with hpos
  · have h2 : ((2 * j : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h2
    omega
  · have h2 : ((2 * j : ℤ) : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h2
    omega

/-- The homotopy between two fields which is built from a logarithm is continuous. -/
theorem continuousOn_homotopy {n n' : E4 → E4} {g : E2 → ℂ} {A B : Set E4}
    (hn : ContinuousOn n A) (hn' : ContinuousOn n' B) (hg : ContinuousOn g (closedBall 0 1))
    (hAB : B ⊆ A) (hU : ∀ x ∈ B, x 2 + 1 / 2 ≠ 0)
    (hK : ∀ x ∈ B, discInv r x ∈ closedBall (0 : E2) 1) :
    ContinuousOn (fun p : ℝ × E4 =>
      normalLift p.2 (Complex.exp ((p.1 : ℂ) * g (discInv r p.2)) * normalPart p.2 (n p.2)) +
        ((1 - p.1) • (n p.2 - normalLift p.2 (normalPart p.2 (n p.2))) +
          p.1 • (n' p.2 - normalLift p.2 (normalPart p.2 (n' p.2))))) (Icc 0 1 ×ˢ B) := by
  have hx : ContinuousOn (fun p : ℝ × E4 => p.2) (Icc (0 : ℝ) 1 ×ˢ B) := continuousOn_snd
  have ht : ContinuousOn (fun p : ℝ × E4 => p.1) (Icc (0 : ℝ) 1 ×ˢ B) := continuousOn_fst
  have hnx : ContinuousOn (fun p : ℝ × E4 => n p.2) (Icc (0 : ℝ) 1 ×ˢ B) :=
    ContinuousOn.comp (g := n) hn hx fun p hp => hAB hp.2
  have hnx' : ContinuousOn (fun p : ℝ × E4 => n' p.2) (Icc (0 : ℝ) 1 ×ˢ B) :=
    ContinuousOn.comp (g := n') hn' hx fun p hp => hp.2
  have hd : ContinuousOn (fun p : ℝ × E4 => discInv r p.2) (Icc (0 : ℝ) 1 ×ˢ B) :=
    ContinuousOn.comp (g := discInv r) (contDiffOn_discInv r).continuousOn hx
      fun p hp => hU p.2 hp.2
  have hgx : ContinuousOn (fun p : ℝ × E4 => g (discInv r p.2)) (Icc (0 : ℝ) 1 ×ˢ B) :=
    ContinuousOn.comp (g := g) hg hd fun p hp => hK p.2 hp.2
  have htc : ContinuousOn (fun p : ℝ × E4 => (p.1 : ℂ)) (Icc (0 : ℝ) 1 ×ˢ B) :=
    Complex.continuous_ofReal.comp_continuousOn ht
  have hNP : Continuous fun p : E4 × E4 => normalPart p.1 p.2 := by
    unfold normalPart
    fun_prop
  have hl : Continuous fun p : E4 × ℂ => normalLift p.1 p.2 := by
    unfold normalLift
    fun_prop
  have hN : ContinuousOn (fun p : ℝ × E4 => normalPart p.2 (n p.2)) (Icc (0 : ℝ) 1 ×ˢ B) :=
    Continuous.comp_continuousOn (g := fun q : E4 × E4 => normalPart q.1 q.2)
      (f := fun p : ℝ × E4 => (p.2, n p.2)) hNP (hx.prodMk hnx)
  have hN' : ContinuousOn (fun p : ℝ × E4 => normalPart p.2 (n' p.2)) (Icc (0 : ℝ) 1 ×ˢ B) :=
    Continuous.comp_continuousOn (g := fun q : E4 × E4 => normalPart q.1 q.2)
      (f := fun p : ℝ × E4 => (p.2, n' p.2)) hNP (hx.prodMk hnx')
  have hlift : ∀ z : ℝ × E4 → ℂ, ContinuousOn z (Icc (0 : ℝ) 1 ×ˢ B) →
      ContinuousOn (fun p => normalLift p.2 (z p)) (Icc (0 : ℝ) 1 ×ˢ B) := fun z hz =>
    Continuous.comp_continuousOn (g := fun q : E4 × ℂ => normalLift q.1 q.2)
      (f := fun p : ℝ × E4 => (p.2, z p)) hl (hx.prodMk hz)
  exact (hlift _ ((htc.mul hgx).cexp.mul hN)).add
    (((continuousOn_const.sub ht).smul (hnx.sub (hlift _ hN))).add
      (ht.smul (hnx'.sub (hlift _ hN'))))

/-- **Caps with the same standard ball are isotopic relative to the boundary.** -/
theorem isIsotopicRel_of_standard {D' : Diagram (fun _ : Unit => roundUnknot) emptySphereLink}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = standardBall r p)
    (hc : D.surface.carrier = smallSphere \ (D.ball ()).toFun '' ball 0 1)
    (hb' : ∀ p ∈ closedBall (0 : E4) 1, (D'.ball ()).toFun p = standardBall r p)
    (hc' : D'.surface.carrier = smallSphere \ (D'.ball ()).toFun '' ball 0 1) :
    D.IsIsotopicRel D' := by
  obtain ⟨hcar, hfr⟩ := frames_of_standard hr hr1 hb hc
  obtain ⟨hcar', hfr'⟩ := frames_of_standard hr hr1 hb' hc'
  obtain ⟨n, hn, hnor, hne⟩ := exists_field_of_standard hr hr1 hb hc
  obtain ⟨n', hn', hnor', hne'⟩ := exists_field_of_standard hr hr1 hb' hc'
  have hcc : D.surface.carrier = D'.surface.carrier := hcar.trans hcar'.symm
  have hbd := field_eq_on_circle hr hb hb' hnor hnor'
  have hmaps : MapsTo (discMap r) (closedBall 0 1) D.surface.carrier := fun y hy =>
    hcar.symm.subset (mem_image_of_mem _ hy)
  have hψ := (contDiff_discMap hr).continuous
  let F : E2 → ℂ := fun y => normalPart (discMap r y) (n' (discMap r y)) /
    normalPart (discMap r y) (n (discMap r y))
  have hNP : Continuous fun p : E4 × E4 => normalPart p.1 p.2 := by
    unfold normalPart
    fun_prop
  have hpart : ∀ m : E4 → E4, ContinuousOn m D.surface.carrier →
      ContinuousOn (fun y => normalPart (discMap r y) (m (discMap r y))) (closedBall 0 1) := by
    intro m hm
    have hq : ContinuousOn (fun y => (discMap r y, m (discMap r y))) (closedBall (0 : E2) 1) :=
      hψ.continuousOn.prodMk (hm.comp hψ.continuousOn hmaps)
    exact Continuous.comp_continuousOn (g := fun p : E4 × E4 => normalPart p.1 p.2)
      (f := fun y => (discMap r y, m (discMap r y))) hNP hq
  have hn'D : ContinuousOn n' D.surface.carrier := by rw [hcc]; exact hn'
  have hF : ContinuousOn F (closedBall 0 1) := ContinuousOn.div
    (f := fun y => normalPart (discMap r y) (n' (discMap r y)))
    (g := fun y => normalPart (discMap r y) (n (discMap r y))) (hpart n' hn'D) (hpart n hn) hne
  obtain ⟨g, hg, hge, hg0⟩ := exists_log hF (fun y hy => div_ne_zero (hne' y hy) (hne y hy))
    fun t => by
      simp only [F, hbd t]
      exact div_self (hne' _ (mem_closedBall_zero_iff.2
        (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two])))
  let T : ℝ → E4 → E4 := fun t x =>
    normalLift x (Complex.exp ((t : ℂ) * g (discInv r x)) * normalPart x (n x)) +
      ((1 - t) • (n x - normalLift x (normalPart x (n x))) +
        t • (n' x - normalLift x (normalPart x (n' x))))
  have hU : ∀ x ∈ D'.surface.carrier, x 2 + 1 / 2 ≠ 0 ∧ discInv r x ∈ closedBall (0 : E2) 1 ∧
      x ∈ smallSphere ∧ x ∈ D.surface.carrier := by
    rw [hcar']
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, by rwa [discInv_discMap hr], discMap_mem_smallSphere hr y, hmaps hy⟩
    rw [discMap_two hr]
    exact (div_pos (pow_pos hr 2) (denom_pos hr y)).ne'
  have hT0 : ∀ x, T 0 x = n x := fun x => by simp [T]
  have hT1 : ∀ x ∈ D'.surface.carrier, T 1 x = n' x := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hcar'.subset hx
    have he : Complex.exp (g y) * normalPart (discMap r y) (n (discMap r y)) =
        normalPart (discMap r y) (n' (discMap r y)) := by
      rw [hge y hy]
      exact div_mul_cancel₀ _ (hne y hy)
    simp [T, discInv_discMap hr, he]
  refine ⟨fun i p hp => (hb p hp).trans (hb' p hp).symm, fun _ => Diffeomorph.refl (𝓡 4) _ ∞, T,
    contDiff_snd, fun _ => rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩, by simpa using hcc,
    by simp [tangentMap_id, hfr, hfr'], ?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_homotopy hn hn' hg hcc.ge (fun x hx => (hU x hx).1)
      fun x hx => (hU x hx).2.1
  · rintro t - q hq hmem
    rw [hfr'] at hq
    obtain ⟨y, hy, u, v, -, rfl⟩ := hq
    obtain ⟨α, β, e⟩ := Submodule.mem_span_pair.1 hmem
    have h := congrArg (normalPart (discMap r y)) e
    rw [normalPart_add, normalPart_smul, normalPart_smul] at h
    erw [normalPart_fderiv_discMap hr, normalPart_fderiv_discMap hr] at h
    simp only [mul_zero, add_zero] at h
    have hN : normalPart (discMap r y) (T t (discMap r y)) =
        Complex.exp ((t : ℂ) * g y) * normalPart (discMap r y) (n (discMap r y)) := by
      simp only [T, normalPart_add, normalPart_smul, normalPart_sub,
        normalPart_normalLift (discMap_mem_smallSphere hr y), sub_self, mul_zero, add_zero,
        discInv_discMap hr]
    exact mul_ne_zero (Complex.exp_ne_zero _) (hne y hy) (hN.symm.trans h.symm)
  · intro t _ x hx
    rw [D'.boundary_eq'] at hx
    rcases hx with hx | hx
    · simp [OrientedFramedLink.empty, OrientedFramedLink.carrier] at hx
    obtain ⟨_, p, hp, rfl⟩ := mem_iUnion.1 hx
    rw [CapDiagram.carrier_roundUnknot] at hp
    obtain ⟨s, rfl⟩ := hp
    have hx' : (D'.ball ()).sphereMap (Knot.SphereTube.greatCircle 0 s) =
        discMap r !₂[Real.cos s, Real.sin s] := by
      rw [discMap_circle hr (by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]),
        ← FlatDisc.coe_greatCircle_eq_plane]
      exact hb' _ (sphere_subset_closedBall (Knot.SphereTube.greatCircle 0 s).2)
    have hnn := hbd s
    rw [hT0, hx']
    simp [T, discInv_discMap hr, hg0 s, hnn]
    module
  · simp only [Diffeomorph.coe_refl, tangentMap_id, image_id, hT0, hnor, hcc]
  · rw [hnor']
    exact image_congr fun x hx => by rw [hT1 x hx]

end Lasagna.CapChart

end
