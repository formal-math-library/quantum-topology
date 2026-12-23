/-
A ball which meets the small two-sphere in a flat disc is standard.
-/
import Canon.Lasagna.CabledHomology
import Canon.Lemmas.Lasagna.TwoHandle.KhR.PlaneFamily
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The balls of caps

A ball which meets the small sphere in the image of the flat disc can be reparametrised off the
closed ball so that it pulls the sphere back to the plane.  A rotation puts a point of the sphere
off the ball at infinity of the chart, and the disc theorem relative to the plane applies.

## Main results

* `Lasagna.CapChart.exists_straightened`: a diffeomorphism of the unit ball which keeps the small
  sphere carries the ball to the small standard one.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Module

noncomputable section

namespace Lasagna.CapChart

/-- The two functions which cut out the small sphere. -/
def sphereEquation (x : E4) : ℂ := (‖x‖ ^ 2 - 1 / 4) • (1 : ℂ) + x 3 • Complex.I

theorem sphereEquation_re (x : E4) : (sphereEquation x).re = ‖x‖ ^ 2 - 1 / 4 := by
  simp [sphereEquation, -Complex.ofReal_pow]

theorem sphereEquation_im (x : E4) : (sphereEquation x).im = x 3 := by
  simp [sphereEquation, -Complex.ofReal_pow]

theorem mem_smallSphere_iff {x : E4} : x ∈ smallSphere ↔ sphereEquation x = 0 := by
  simp only [smallSphere, Set.mem_ofPred_eq, Complex.ext_iff, sphereEquation_re,
    sphereEquation_im, Complex.zero_re, Complex.zero_im, sub_eq_zero]
  refine and_congr_left fun _ => ⟨fun h => by rw [h]; norm_num, fun h => ?_⟩
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 (by rw [h]; norm_num)

theorem contDiff_sphereEquation : ContDiff ℝ ∞ sphereEquation :=
  (((contDiff_norm_sq ℝ).sub contDiff_const).smul contDiff_const).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.smul contDiff_const)

theorem surjective_fderiv_sphereEquation {x : E4} (hx : x ∈ smallSphere) :
    Surjective (fderiv ℝ sphereEquation x) := by
  have h : HasFDerivAt sphereEquation
      (((2 : ℝ) • innerSL ℝ x).smulRight (1 : ℂ) +
        (EuclideanSpace.proj (3 : Fin 4)).smulRight Complex.I) x := by
    refine ((((hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1 / 4)).smul_const
      (1 : ℂ)).add ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.smul_const
        Complex.I)).congr_fderiv ?_
    simp [two_smul]
  rw [h.fderiv]
  intro z
  have hn : ‖x‖ = 1 / 2 := hx.1
  refine ⟨(2 * z.re) • x + z.im • EuclideanSpace.single (3 : Fin 4) 1, ?_⟩
  apply Complex.ext <;>
    simp [inner_add_right, inner_smul_right, hn, -Complex.ofReal_pow,
      EuclideanSpace.inner_single_right, hx.2]
  ring

/-- A linear map `v ↦ (tangential v, h v)` is bijective if `h` is surjective and vanishes on the
plane. -/
theorem bijective_shift {h : E4 →L[ℝ] ℂ} (hs : Surjective h)
    (h0 : ∀ v, transverse v = 0 → h v = 0) {D : E4 →L[ℝ] E4}
    (hD : ∀ v, tangential (D v) = tangential v ∧ transverse (D v) = h v) : Bijective D := by
  let j : ℂ →ₗ[ℝ] E4 :=
    { toFun := fun w => ofPair 0 w
      map_add' := fun a b => by ext i; fin_cases i <;> simp [ofPair]
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [ofPair] }
  have hj : ∀ v, h v = h (j (transverse v)) := fun v => by
    rw [← sub_eq_zero, ← map_sub]
    exact h0 _ (by simp [j])
  have hjs : Surjective (h.toLinearMap.comp j) := fun z => by
    obtain ⟨v, rfl⟩ := hs z
    exact ⟨transverse v, (hj v).symm⟩
  have hji := LinearMap.injective_iff_surjective.2 hjs
  have hi : Injective D := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 := hD v
    rw [hv, map_zero, map_zero] at h1
    have ht : transverse v = 0 := hji (by
      simp only [LinearMap.comp_apply, map_zero, ContinuousLinearMap.coe_coe]
      rw [← hj, ← h1.2])
    exact eq_of_coordinates (by rw [← h1.1, map_zero]) (by rw [ht, map_zero])
  exact ⟨hi, LinearMap.surjective_of_injective (f := D.toLinearMap) hi⟩

/-- A ball which meets the small sphere in the flat disc is, on the closed ball, the restriction of
an embedding which pulls the sphere back to the plane; some point of the sphere is off the ball. -/
theorem exists_flattened (φ : Ball (Manifold.Orientation.euclidean 4))
    (hcap : φ.toFun '' closedBall 0 1 ∩ smallSphere = φ.toFun '' flatDisc) :
    ∃ (g : E4 → E4) (ρ : ℝ), 1 < ρ ∧ ContDiffOn ℝ ∞ g (ball 0 ρ) ∧
      (∀ y ∈ closedBall (0 : E4) 1, g y = φ.toFun y) ∧ InjOn g (closedBall 0 1) ∧
      (∀ y ∈ closedBall (0 : E4) 1, Bijective (fderiv ℝ g y)) ∧ 0 < (fderiv ℝ g 0).det ∧
      (∀ y ∈ ball (0 : E4) ρ, g y ∈ smallSphere ↔ y ∈ planeSubmodule) ∧
      ∃ q ∈ smallSphere, q ∉ φ.toFun '' closedBall 0 1 := by
  obtain ⟨U, hU, hKU, hsm, hinj, hor, -⟩ := φ.exists_open'
  set f := φ.toFun
  have hf : ContDiffOn ℝ ∞ f U := contMDiffOn_iff_contDiffOn.1 hsm
  have hdf : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hdet : ∀ y ∈ U, 0 < (fderiv ℝ f y).det := fun y hy => by
    have h := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1 (hor y hy)
    exact h.trans_eq (Manifold.Orientation.basisFun_det_apply_single
      (fderiv ℝ f y : E4 →ₗ[ℝ] E4))
  have hfb : ∀ y ∈ U, Bijective (fderiv ℝ f y) := fun y hy =>
    (LinearMap.equivOfDetNeZero (fderiv ℝ f y : E4 →ₗ[ℝ] E4) (hdet y hy).ne').bijective
  have hdisc : flatDisc ⊆ closedBall (0 : E4) 1 := fun y hy => mem_closedBall_zero_iff.2 hy.1
  have hdplane : ∀ {y : E4}, y ∈ flatDisc → y ∈ planeSubmodule := fun hy => hy.2
  have hdU : flatDisc ⊆ U := hdisc.trans hKU
  have hdcpt : IsCompact (flatDisc : Set E4) := by
    refine (isCompact_closedBall (0 : E4) 1).of_isClosed_subset ?_ hdisc
    exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_eq (EuclideanSpace.proj (2 : Fin 4)).continuous continuous_const).inter
        (isClosed_eq (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_const))
  have hfs : ∀ y ∈ closedBall (0 : E4) 1, f y ∈ smallSphere ↔ y ∈ flatDisc := fun y hy =>
    ⟨fun h => by
      obtain ⟨p, hp, he⟩ := hcap.subset ⟨mem_image_of_mem _ hy, h⟩
      rwa [← hinj (hdU hp) (hKU hy) he],
    fun h => (hcap.symm.subset (mem_image_of_mem _ h)).2⟩
  -- the equations of the sphere seen in the ball
  let G : E4 → ℂ := sphereEquation ∘ f
  have hG : ContDiffOn ℝ ∞ G U := contDiff_sphereEquation.comp_contDiffOn hf
  have hG0 : ∀ y ∈ flatDisc, G y = 0 := fun y hy =>
    mem_smallSphere_iff.1 ((hfs y (hdisc hy)).2 hy)
  have hGs : ∀ y ∈ flatDisc, Surjective (fderiv ℝ G y) := fun y hy => by
    rw [fderiv_comp y ((contDiff_sphereEquation.differentiable (by simp)) _) (hdf y (hdU hy))]
    exact (surjective_fderiv_sphereEquation ((hfs y (hdisc hy)).2 hy)).comp (hfb y (hdU hy)).2
  have hGp : ∀ y ∈ flatDisc, ∀ v, transverse v = 0 → fderiv ℝ G y v = 0 := by
    intro y hy v hv
    have hc : ContinuousOn (fun z => fderiv ℝ G z v) U :=
      ((hG.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const)
    have hin : ∀ z ∈ flatDisc, ‖z‖ < 1 → fderiv ℝ G z v = 0 := by
      intro z hz hlt
      have hd : HasFDerivAt G (fderiv ℝ G z) z :=
        ((hG.contDiffAt (hU.mem_nhds (hdU hz))).differentiableAt (by simp)).hasFDerivAt
      have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
      have h1 := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
      have hto : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
        simpa using ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const v).const_add z
      have h2 : (G ∘ fun t : ℝ => z + t • v) =ᶠ[𝓝 0] fun _ => (0 : ℂ) := by
        filter_upwards [hto.eventually (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt))] with t ht
        exact hG0 _ ⟨(mem_ball_zero_iff.1 ht).le, mem_planeSubmodule.1 (planeSubmodule.add_mem
          (hdplane hz) (planeSubmodule.smul_mem t (mem_planeSubmodule_iff.2 hv)))⟩
      exact h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq h2)
    have hto : Tendsto (fun t : ℝ => t • y) (𝓝[<] 1) (𝓝 y) := by
      have : Tendsto (fun t : ℝ => t • y) (𝓝 1) (𝓝 y) := by
        simpa using (tendsto_id (α := ℝ) (x := 𝓝 1)).smul_const y
      exact this.mono_left nhdsWithin_le_nhds
    have h1 := ((hc.continuousAt (hU.mem_nhds (hdU hy))).tendsto).comp hto
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    have hn : ‖t • y‖ < 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      nlinarith [ht.2, hy.1, norm_nonneg y, ht.1]
    exact (hin _ ⟨hn.le, mem_planeSubmodule.1 (planeSubmodule.smul_mem t (hdplane hy))⟩ hn).symm
  -- the coordinates along the plane and the equations
  let Φ : E4 → E4 := fun y => ofPair (tangential y) (G y)
  have hΦ : ContDiffOn ℝ ∞ Φ U :=
    contDiff_ofPair.comp_contDiffOn (tangential.contDiff.contDiffOn.prodMk hG)
  have hΦb : ∀ y ∈ flatDisc, Bijective (fderiv ℝ Φ y) := fun y hy => by
    refine bijective_shift (hGs y hy) (hGp y hy) fun v => ⟨?_, ?_⟩
    · have h := congrArg (fun D : E4 →L[ℝ] ℂ => D v) (fderiv_comp y
        (tangential.differentiableAt (x := Φ y))
        ((hΦ.contDiffAt (hU.mem_nhds (hdU hy))).differentiableAt (by simp)))
      rw [show tangential ∘ Φ = tangential from funext fun z => by simp [Φ],
        ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at h
      exact h.symm
    · have h := congrArg (fun D : E4 →L[ℝ] ℂ => D v) (fderiv_comp y
        (transverse.differentiableAt (x := Φ y))
        ((hΦ.contDiffAt (hU.mem_nhds (hdU hy))).differentiableAt (by simp)))
      rw [show transverse ∘ Φ = G from funext fun z => by simp [Φ],
        ContinuousLinearMap.fderiv] at h
      exact h.symm
  have hΦid : ∀ y ∈ flatDisc, Φ y = y := fun y hy => eq_of_coordinates (by simp [Φ])
    (by simp [Φ, hG0 y hy, mem_planeSubmodule_iff.1 (hdplane hy)])
  have hloc : ∀ y ∈ flatDisc, IsLocalDiffeomorphAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ Φ y := fun y hy => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ (by rw [mfderiv_eq_fderiv]; exact hΦb y hy)
    filter_upwards [hU.mem_nhds (hdU hy)] with z hz using
      (hΦ.contDiffAt (hU.mem_nhds hz)).contMDiffAt
  obtain ⟨T, hT, hTinj⟩ := (show InjOn Φ flatDisc from fun a ha b hb e => by
    rwa [hΦid a ha, hΦid b hb] at e).exists_mem_nhdsSet hdcpt
      (fun y hy => (hΦ.contDiffAt (hU.mem_nhds (hdU hy))).continuousAt) fun y hy => by
        obtain ⟨Ψ, hyΨ, hΨ⟩ := hloc y hy
        exact ⟨Ψ.source, Ψ.open_source.mem_nhds hyΨ,
          fun a ha b hb e => Ψ.injOn ha hb (by rwa [← hΨ ha, ← hΨ hb])⟩
  let W₁ : Set E4 := {y | IsLocalDiffeomorphAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ Φ y}
  have hW₁ : IsOpen W₁ := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨Ψ, hyΨ, hΨ⟩ := hy
    exact mem_of_superset (Ψ.open_source.mem_nhds hyΨ) fun z hz => ⟨Ψ, hz, hΨ⟩
  let W₀ : Set E4 := interior T ∩ W₁ ∩ U
  have hW₀ : IsOpen W₀ := (isOpen_interior.inter hW₁).inter hU
  have hdW₀ : flatDisc ⊆ W₀ := fun y hy =>
    ⟨⟨subset_interior_iff_mem_nhdsSet.2 hT hy, hloc y hy⟩, hdU hy⟩
  have hinj₀ : InjOn Φ W₀ := hTinj.mono fun y hy => interior_subset hy.1.1
  let U₀ : Set E4 := Φ '' W₀
  have hU₀ : IsOpen U₀ := Manifold.isOpen_image_of_isLocalDiffeomorphAt hW₀ fun z hz => hz.1.2
  have hdU₀ : flatDisc ⊆ U₀ := fun y hy => ⟨y, hdW₀ hy, hΦid y hy⟩
  let J : E4 → E4 := invFunOn Φ W₀
  have hJl : ∀ y ∈ W₀, J (Φ y) = y := fun y hy => hinj₀.leftInvOn_invFunOn hy
  have hJr : ∀ z ∈ U₀, J z ∈ W₀ ∧ Φ (J z) = z := fun z hz =>
    ⟨invFunOn_mem hz, invFunOn_eq hz⟩
  have hJd : ∀ z ∈ U₀, ContDiffAt ℝ ∞ J z := by
    rintro _ ⟨y, hy, rfl⟩
    exact contMDiffAt_iff_contDiffAt.1
      (Manifold.isLocalDiffeomorphAt_invFunOn hW₀ hinj₀ hy hy.1.2).contMDiffAt
  -- the reparametrisation
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχ0⟩ :=
    Manifold.exists_contDiff_eq_one_near hdcpt hU₀ hdU₀
  classical
  let k₀ : E4 → E4 := fun u => if u ∈ U₀ then χ u • ofPair 0 (transverse (J u)) else 0
  have hk₀ : ContDiff ℝ ∞ k₀ := contDiff_iff_contDiffAt.2 fun u => by
    by_cases hu : u ∈ U₀
    · have h1 : ContDiffAt ℝ ∞ (fun z => ((0 : ℂ), transverse (J z))) u :=
        contDiffAt_const.prodMk (transverse.contDiff.contDiffAt.comp u (hJd u hu))
      have h2 : ContDiffAt ℝ ∞ (fun z => χ z • ofPair 0 (transverse (J z))) u :=
        hχ.contDiffAt.smul (contDiff_ofPair.contDiffAt.comp u h1)
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hU₀.mem_nhds hu] with z hz
      simp [k₀, hz]
    · refine (contDiffAt_const (c := (0 : E4))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hu (hCU h)] with z hz
      by_cases hz' : z ∈ U₀ <;> simp [k₀, hz', hχ0 z hz]
  let P : E4 → E4 := fun y => ofPair (tangential y) 0
  have hP : ContDiff ℝ ∞ P := contDiff_ofPair.comp (tangential.contDiff.prodMk contDiff_const)
  let η : E4 → E4 := fun y => y + k₀ (P y)
  have hη : ContDiff ℝ ∞ η := contDiff_id.add (hk₀.comp hP)
  have hkt : ∀ u, tangential (k₀ u) = 0 := fun u => by
    by_cases hu : u ∈ U₀ <;> simp [k₀, hu, map_smul]
  have hηt : ∀ y, tangential (η y) = tangential y := fun y => by simp [η, hkt]
  have hηinv : ∀ y, η y - k₀ (P (η y)) = y ∧ η (y - k₀ (P y)) = y := fun y => by
    have e : ∀ z, P (η z) = P z := fun z => by simp [P, hηt]
    have e' : P (y - k₀ (P y)) = P y := by simp [P, map_sub, hkt]
    exact ⟨by rw [e]; simp [η], by simp only [η, e']; abel⟩
  have hηb : ∀ y, Bijective (fderiv ℝ η y) := fun y => by
    let ν : E4 → E4 := fun z => z - k₀ (P z)
    have hν : ContDiff ℝ ∞ ν := contDiff_id.sub (hk₀.comp hP)
    have e1 := fderiv_comp y ((hν.differentiable (by simp)) (η y)) ((hη.differentiable (by simp)) y)
    rw [show ν ∘ η = id from funext fun z => (hηinv z).1, fderiv_id] at e1
    have hi : Injective (fderiv ℝ η y) := fun a b hab => by
      have ea := congrArg (fun D : E4 →L[ℝ] E4 => D a) e1
      have eb := congrArg (fun D : E4 →L[ℝ] E4 => D b) e1
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.id_apply] at ea eb
      rw [ea, eb, hab]
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ η y).toLinearMap) hi⟩
  have hηid : ∀ y ∈ closedBall (0 : E4) 1, η y = y := fun y hy => by
    have hu : P y ∈ flatDisc := by
      refine ⟨le_trans ?_ (mem_closedBall_zero_iff.1 hy), by simp [P, ofPair], by simp [P, ofPair]⟩
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      simp [P, Fin.sum_univ_four, ofPair, tangential_apply]
      nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)]
    have hJu : J (P y) = P y := by
      have := hJl _ (hdW₀ hu)
      rwa [hΦid _ hu] at this
    have h0 : transverse (J (P y)) = 0 := by rw [hJu]; simp [P]
    have hz : ofPair 0 0 = 0 := by ext i; fin_cases i <;> simp [ofPair]
    simp [η, k₀, hdU₀ hu, h0, hz]
  -- where the reparametrisation is good
  have hgood : ∀ y₀ ∈ closedBall (0 : E4) 1, ∀ᶠ y in 𝓝 y₀,
      η y ∈ U ∧ (f (η y) ∈ smallSphere ↔ y ∈ planeSubmodule) := by
    intro y₀ hy₀
    have hηU : ∀ᶠ y in 𝓝 y₀, η y ∈ U :=
      hη.continuous.continuousAt (hU.mem_nhds (by rw [hηid y₀ hy₀]; exact hKU hy₀))
    by_cases hd : y₀ ∈ flatDisc
    · have hW : ∀ᶠ y in 𝓝 y₀, η y ∈ W₀ :=
        hη.continuous.continuousAt (hW₀.mem_nhds (by rw [hηid y₀ hy₀]; exact hdW₀ hd))
      have hPy : P y₀ = y₀ := eq_of_coordinates (by simp [P])
        (by simp [P, mem_planeSubmodule_iff.1 (hdplane hd)])
      have hu : ∀ᶠ y in 𝓝 y₀, χ (P y) = 1 ∧ P y ∈ U₀ := by
        have h1 : ∀ᶠ u in 𝓝 (P y₀), χ u = 1 ∧ u ∈ U₀ := by
          rw [hPy]
          exact (eventually_nhdsSet_iff_forall.1 hχ1 y₀ hd).and (hU₀.mem_nhds (hdU₀ hd))
        exact hP.continuous.continuousAt.eventually h1
      filter_upwards [hηU, hW, hu] with y h1 h2 ⟨h3, h4⟩
      refine ⟨h1, ?_⟩
      have hJ := hJr _ h4
      have hJt : tangential (J (P y)) = tangential y := by
        have := congrArg tangential hJ.2
        simpa [Φ, P] using this
      have hk : η y = y + ofPair 0 (transverse (J (P y))) := by simp [η, k₀, h3, h4]
      rw [mem_smallSphere_iff, mem_planeSubmodule_iff]
      constructor
      · intro h0
        have hΦy : Φ (η y) = P y := by simp [Φ, P, G, hηt, h0]
        have hηJ : η y = J (P y) := by rw [← hΦy, hJl _ h2]
        rw [hk] at hηJ
        simpa using congrArg transverse hηJ
      · intro h0
        have hηJ : η y = J (P y) := by
          rw [hk]
          exact eq_of_coordinates (by simp [hJt]) (by simp [h0])
        rw [hηJ]
        simpa [Φ, P, G] using congrArg transverse hJ.2
    · have h1 : f y₀ ∉ smallSphere := fun h => hd ((hfs y₀ hy₀).1 h)
      have h2 : y₀ ∉ planeSubmodule := fun h => hd ⟨mem_closedBall_zero_iff.1 hy₀, h⟩
      have h1' : ∀ᶠ y in 𝓝 y₀, f (η y) ∉ smallSphere := by
        have hc : ContinuousAt (fun y => sphereEquation (f (η y))) y₀ :=
          ((hG.continuousOn.continuousAt (hU.mem_nhds (by rw [hηid y₀ hy₀]; exact hKU hy₀))).comp
            hη.continuous.continuousAt)
        filter_upwards [hc.eventually_ne (y := 0) (by
          rw [hηid y₀ hy₀]; exact fun h => h1 (mem_smallSphere_iff.2 h))] with y hy
        exact fun h => hy (mem_smallSphere_iff.1 h)
      have h2' : ∀ᶠ y in 𝓝 y₀, y ∉ planeSubmodule :=
        planeSubmodule.closed_of_finiteDimensional.isOpen_compl.mem_nhds h2
      filter_upwards [hηU, h1', h2'] with y ha hb hc
      exact ⟨ha, iff_of_false hb hc⟩
  obtain ⟨δ, hδ, hδs⟩ := (isCompact_closedBall (0 : E4) 1).exists_thickening_subset_open
    isOpen_interior fun y hy => mem_interior_iff_mem_nhds.2 (hgood y hy)
  rw [thickening_closedBall hδ zero_le_one] at hδs
  have hV : ∀ y ∈ ball (0 : E4) (δ + 1),
      η y ∈ U ∧ (f (η y) ∈ smallSphere ↔ y ∈ planeSubmodule) := fun y hy =>
    interior_subset (s := {z | η z ∈ U ∧ (f (η z) ∈ smallSphere ↔ z ∈ planeSubmodule)}) (hδs hy)
  refine ⟨f ∘ η, δ + 1, by linarith, hf.comp hη.contDiffOn fun y hy => (hV y hy).1,
    fun y hy => by rw [comp_apply, hηid y hy], fun a ha b hb h => ?_, fun y hy => ?_, ?_,
    fun y hy => (hV y hy).2, ?_⟩
  · simp only [comp_apply, hηid a ha, hηid b hb] at h
    exact hinj (hKU ha) (hKU hb) h
  · have hy' : η y ∈ U := (hV y (closedBall_subset_ball (by linarith) hy)).1
    rw [fderiv_comp y (hdf _ hy') ((hη.differentiable (by simp)) y)]
    exact (hfb _ hy').comp (hηb y)
  · have he : f ∘ η =ᶠ[𝓝 0] f := by
      filter_upwards [ball_mem_nhds (0 : E4) one_pos] with y hy
      rw [comp_apply, hηid y (ball_subset_closedBall hy)]
    rw [he.fderiv_eq]
    exact hdet 0 (hKU (mem_closedBall_self zero_le_one))
  · let y : E4 := EuclideanSpace.single 0 (1 + δ / 2)
    have hn : ‖y‖ = 1 + δ / 2 := by simp [y, abs_of_pos (show (0 : ℝ) < 1 + δ / 2 by linarith)]
    have hy : y ∈ ball (0 : E4) (δ + 1) := mem_ball_zero_iff.2 (by rw [hn]; linarith)
    refine ⟨f (η y), (hV y hy).2.2 (by simp [mem_planeSubmodule, y]), ?_⟩
    rintro ⟨p, hp, he⟩
    have hpy : p = η y := hinj (hKU hp) (hV y hy).1 he
    have h2 : η p = η y := (hηid p hp).trans hpy
    have h3 : p = y := by rw [← (hηinv p).1, h2, (hηinv y).1]
    rw [h3, mem_closedBall_zero_iff, hn] at hp
    linarith

/-- The coordinates preserve orientation. -/
theorem det_fderiv_toPlane_pos {x : E4} (hx : x ≠ centre) : 0 < (fderiv ℝ toPlane x).det := by
  have hne : ∀ z ∈ ({centre}ᶜ : Set E4), (fderiv ℝ toPlane z).det ≠ 0 := by
    intro z hz
    have hd1 : DifferentiableAt ℝ toPlane z := (contDiffAt_toPlane hz).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ ofPlane (toPlane z) :=
      (contDiffAt_ofPlane fun h => hz (toPlane_eq_origin.1 h)).differentiableAt (by simp)
    have e := fderiv_comp z hd2 hd1
    rw [show ofPlane ∘ toPlane = id from funext ofPlane_toPlane, fderiv_id] at e
    intro h0
    have := congrArg ContinuousLinearMap.det e
    simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp] at this h0
    rw [show ((ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) : E4 →ₗ[ℝ] E4) = LinearMap.id from rfl,
      LinearMap.det_id] at this
    rw [h0, mul_zero] at this
    exact one_ne_zero this
  let p : E4 := centre + EuclideanSpace.single (0 : Fin 4) 1
  have hp : p ≠ centre := by
    intro h
    simpa [p, centre] using congrArg (fun z : E4 => z 0) h
  have hpos : 0 < (fderiv ℝ toPlane p).det := by
    let e0 : E4 := EuclideanSpace.single (0 : Fin 4) 1
    have hn : ‖e0‖ = 1 := by simp [e0]
    let R : E4 →L[ℝ] E4 := LinearMap.toContinuousLinearMap
      { toFun := fun v => !₂[-v 0, v 1, v 2, -v 3]
        map_add' := fun a b => by ext i; (fin_cases i <;> simp) <;> ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp }
    let Rr : E4 →L[ℝ] E4 := LinearMap.toContinuousLinearMap
      { toFun := reflect
        map_add' := fun a b => by ext i; fin_cases i <;> simp [reflect] <;> ring
        map_smul' := fun c a => by ext i; fin_cases i <;> simp [reflect] }
    have hi : HasFDerivAt invert (ContinuousLinearMap.id ℝ E4 +
        (((-1 : ℝ) • (2 : ℝ) • innerSL ℝ e0)).smulRight e0) e0 := by
      have h1 := (hasStrictFDerivAt_norm_sq e0).hasFDerivAt
      have h2 : HasFDerivAt (fun v : E4 => (‖v‖ ^ 2)⁻¹) ((-1 : ℝ) • (2 : ℝ) • innerSL ℝ e0) e0 :=
        ((hasDerivAt_inv (show ‖e0‖ ^ 2 ≠ 0 by simp [hn])).comp_hasFDerivAt e0 h1).congr_fderiv
          (by simp [hn, two_smul])
      refine (h2.smul (hasFDerivAt_id e0)).congr_fderiv ?_
      simp [hn]
    have h3 : HasFDerivAt toPlane (Rr.comp (ContinuousLinearMap.id ℝ E4 +
        (((-1 : ℝ) • (2 : ℝ) • innerSL ℝ e0)).smulRight e0)) p := by
      have hs : HasFDerivAt (fun z : E4 => z - centre) (ContinuousLinearMap.id ℝ E4) p :=
        (hasFDerivAt_id p).sub_const centre
      have hpe : p - centre = e0 := by simp [p, e0]
      rw [← hpe] at hi
      have h4 := (Rr.hasFDerivAt.comp (p - centre) hi).comp p hs
      exact (h4.add_const origin).congr_fderiv (by rw [hpe]; simp)
    have h5 : Rr.comp (ContinuousLinearMap.id ℝ E4 +
        (((-1 : ℝ) • (2 : ℝ) • innerSL ℝ e0)).smulRight e0) = R := by
      ext v i
      fin_cases i <;> simp [R, Rr, reflect, e0, EuclideanSpace.inner_single_left] <;> ring
    rw [h3.fderiv, h5, ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
    simp [-LinearMap.det_toMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
      LinearMap.toMatrix_apply, R, Fin.succAbove]
  by_contra hle
  have hpc : IsPreconnected ({centre}ᶜ : Set E4) :=
    (isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) centre).isConnected.isPreconnected
  have hc : ContinuousOn (fun z => (fderiv ℝ toPlane z).det) ({centre}ᶜ : Set E4) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((ContDiffOn.continuousOn_fderiv_of_isOpen (n := ∞)
        (fun z hz => (contDiffAt_toPlane hz).contDiffWithinAt) isOpen_compl_singleton (by simp)))
  obtain ⟨z, hz, hz0⟩ := hpc.intermediate_value hx hp hc ⟨not_lt.1 hle, hpos.le⟩
  exact hne z hz hz0

/-- A rotation about the fourth axis carries a point of the small sphere to `centre`. -/
theorem exists_rotation {q : E4} (hq : q ∈ smallSphere) :
    ∃ R : E4 ≃ₗᵢ[ℝ] E4, R q = centre ∧
      0 < LinearMap.det (R.toLinearEquiv : E4 →ₗ[ℝ] E4) ∧
      ∀ x, R x ∈ smallSphere ↔ x ∈ smallSphere := by
  rcases eq_or_ne q centre with rfl | hne
  · exact ⟨LinearIsometryEquiv.refl ℝ E4, rfl, by simp, fun x => Iff.rfl⟩
  let e0 : E4 := EuclideanSpace.single (0 : Fin 4) 1
  have hc : ‖q‖ = ‖centre‖ := by simp [hq.1, centre]
  have he : e0 ≠ 0 := by simp [e0]
  let R₁ : E4 ≃ₗᵢ[ℝ] E4 := (ℝ ∙ (q - centre))ᗮ.reflection
  let R₂ : E4 ≃ₗᵢ[ℝ] E4 := (ℝ ∙ e0)ᗮ.reflection
  have hdet : ∀ v : E4, v ≠ 0 →
      LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearMap) = -1 := fun v hv => by
    rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal, finrank_span_singleton hv,
      pow_one]
  have hfix : ∀ (v w : E4), inner ℝ v w = (0 : ℝ) → (ℝ ∙ v)ᗮ.reflection w = w := fun v w h =>
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h)
  refine ⟨R₁.trans R₂, ?_, ?_, ?_⟩
  · show R₂ (R₁ q) = centre
    rw [show R₁ q = centre from Submodule.reflection_sub hc]
    exact hfix _ _ (by simp [e0, centre, EuclideanSpace.inner_single_left])
  · rw [show ((R₁.trans R₂).toLinearEquiv : E4 →ₗ[ℝ] E4) =
      R₂.toLinearMap.comp R₁.toLinearMap from rfl, LinearMap.det_comp, hdet _ he,
      hdet _ (sub_ne_zero.2 hne)]
    norm_num
  · intro x
    have h3 : (R₁.trans R₂) x 3 = x 3 := by
      have e3 : (R₁.trans R₂) (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) =
          EuclideanSpace.single (3 : Fin 4) 1 := by
        show R₂ (R₁ _) = _
        rw [show R₁ (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) = _ from hfix _ _
          (by simp [centre, EuclideanSpace.inner_single_right, hq.2])]
        exact hfix _ _ (by simp [e0, EuclideanSpace.inner_single_right])
      have h := (R₁.trans R₂).inner_map_map x (EuclideanSpace.single (3 : Fin 4) 1)
      rw [e3] at h
      simpa [EuclideanSpace.inner_single_right] using h
    simp only [smallSphere, Set.mem_ofPred_eq, LinearIsometryEquiv.norm_map, h3]

/-- A ball which meets the small sphere in the flat disc is carried to the small standard one by a
diffeomorphism of the unit ball which keeps the small sphere and preserves orientation. -/
theorem exists_straightened (φ : Ball (Manifold.Orientation.euclidean 4))
    (hcap : φ.toFun '' closedBall 0 1 ∩ smallSphere = φ.toFun '' flatDisc)
    (hin : φ.image ⊆ ball 0 1) :
    ∃ (L : E4 ≃ₗᵢ[ℝ] E4) (r₀ : ℝ), 0 < r₀ ∧
      0 < LinearMap.det (L.toLinearEquiv : E4 →ₗ[ℝ] E4) ∧
      ∀ r ∈ Ioc (0 : ℝ) r₀, ∃ F : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4,
        F '' closedBall 0 1 = closedBall 0 1 ∧
        (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) F ∧
        (∀ p ∈ sphere (0 : E4) 1, F p = L p) ∧ (∀ x, F x ∈ smallSphere ↔ x ∈ smallSphere) ∧
        ∀ p ∈ closedBall (0 : E4) 1, F (φ.toFun p) = ofPlane (r • p) := by
  obtain ⟨g, ρ, hρ, hg, hgφ, hginj, hgd, hgdet, hgk, q, hq, hqn⟩ := exists_flattened φ hcap
  obtain ⟨R, hRq, hRdet, hRS⟩ := exists_rotation hq
  have hne : ∀ y ∈ closedBall (0 : E4) 1, R (g y) ≠ centre := fun y hy h => by
    rw [← hRq, hgφ y hy] at h
    exact hqn ⟨y, hy, R.injective h⟩
  obtain ⟨δ, hδ, hδs⟩ := (isCompact_closedBall (0 : E4) 1).exists_thickening_subset_open
    ((R.continuous.comp_continuousOn hg.continuousOn).isOpen_inter_preimage isOpen_ball
      (isOpen_compl_singleton (x := centre)))
    fun y hy => ⟨closedBall_subset_ball hρ hy, hne y hy⟩
  rw [thickening_closedBall hδ zero_le_one] at hδs
  have hsmR : ContDiff ℝ ∞ fun z : E4 => R z := R.toContinuousLinearEquiv.contDiff
  let g' : E4 → E4 := fun y => toPlane (R (g y))
  have hg' : ContDiffOn ℝ ∞ g' (ball 0 (δ + 1)) := fun y hy => by
    have h1 : ContDiffAt ℝ ∞ (fun z => R (g z)) y :=
      ContDiffAt.comp (g := fun z : E4 => R z) y hsmR.contDiffAt
        (hg.contDiffAt (isOpen_ball.mem_nhds (hδs hy).1))
    exact (ContDiffAt.comp (g := toPlane) y (contDiffAt_toPlane (hδs hy).2) h1).contDiffWithinAt
  have hfd : ∀ y ∈ closedBall (0 : E4) 1, fderiv ℝ g' y = (fderiv ℝ toPlane (R (g y))).comp
      ((R.toContinuousLinearEquiv : E4 →L[ℝ] E4).comp (fderiv ℝ g y)) := fun y hy => by
    have hdg : DifferentiableAt ℝ g y :=
      (hg.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hρ hy))).differentiableAt
        (by simp)
    exact (((contDiffAt_toPlane (hne y hy)).differentiableAt (by simp)).hasFDerivAt.comp y
      ((R.toContinuousLinearEquiv : E4 →L[ℝ] E4).hasFDerivAt.comp y hdg.hasFDerivAt)).fderiv
  have hinj' : InjOn g' (closedBall 0 1) := fun a ha b hb h =>
    hginj ha hb (R.injective ((LeftInverse.injective ofPlane_toPlane) h))
  have hder' : ∀ y ∈ closedBall (0 : E4) 1, Bijective (fderiv ℝ g' y) := fun y hy => by
    rw [hfd y hy]
    exact (LinearMap.equivOfDetNeZero _ (det_fderiv_toPlane_pos (hne y hy)).ne').bijective.comp
      (R.bijective.comp (hgd y hy))
  have hmaps' : MapsTo g' (closedBall 0 1) chartBall := fun y hy =>
    ⟨fun h => hne y hy (toPlane_eq_origin.1 h), by
      rw [ofPlane_toPlane, R.norm_map, hgφ y hy, ← mem_ball_zero_iff]
      exact hin (mem_image_of_mem _ hy)⟩
  have hdet' : 0 < (fderiv ℝ g' 0).det := by
    rw [hfd 0 (mem_closedBall_self zero_le_one), ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (det_fderiv_toPlane_pos (hne 0 (mem_closedBall_self zero_le_one)))
      (mul_pos hRdet hgdet)
  obtain ⟨σ, hσ, r₀, hr₀, hnorm⟩ := exists_normalised (g := g') (ρ := δ + 1) (by linarith) hg'
    hinj' hder' hmaps'
    (fun y hy => (toPlane_mem_plane (hδs hy).2).trans ((hRS _).trans (hgk y (hδs hy).1))) hdet'
  have hσdet : 0 < LinearMap.det (σ.toLinearEquiv : E4 →ₗ[ℝ] E4) := by
    rcases hσ with rfl | rfl
    · simp
    · rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
      simp [-LinearMap.det_toMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
        LinearMap.toMatrix_apply, halfTurn_apply, Fin.succAbove]
  have hσc : ∀ x, toPlane (σ x) = σ (toPlane x) := fun x => by
    rcases hσ with rfl | rfl
    · rfl
    · conv_lhs => rw [← ofPlane_toPlane x, ← ofPlane_halfTurn, toPlane_ofPlane]
  have hσS : ∀ x, σ x ∈ smallSphere ↔ x ∈ smallSphere := fun x => by
    rcases hσ with rfl | rfl
    · rfl
    · simp only [smallSphere, Set.mem_ofPred_eq, LinearIsometryEquiv.norm_map]
      simp [halfTurn_apply]
  have hdetL : 0 < LinearMap.det ((R.trans σ).toLinearEquiv : E4 →ₗ[ℝ] E4) := by
    rw [show ((R.trans σ).toLinearEquiv : E4 →ₗ[ℝ] E4) =
      (σ.toLinearEquiv : E4 →ₗ[ℝ] E4).comp (R.toLinearEquiv : E4 →ₗ[ℝ] E4) from rfl,
      LinearMap.det_comp]
    exact mul_pos hσdet hRdet
  refine ⟨R.trans σ, r₀, hr₀, hdetL, fun r hr => ?_⟩
  obtain ⟨Θ, hΘ, hkΘ, hΘe⟩ := hnorm r hr
  obtain ⟨F, hF, hFb, hFs, hFo, hFS⟩ := exists_diffeomorph_of_supported hΘ hkΘ
  let L : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 := (R.trans σ).toContinuousLinearEquiv.toDiffeomorph
  refine ⟨L.trans F, ?_, ?_, fun p hp => ?_, fun x => (hFS _).trans ((hσS _).trans (hRS x)),
    fun p hp => ?_⟩
  · show (F ∘ (R.trans σ)) '' _ = _
    rw [image_comp, (R.trans σ).image_closedBall, map_zero, hFb]
  · intro x
    have h1 := Manifold.Orientation.euclidean_preservesAt_iff_det_pos.1 (hFo (L x))
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    refine lt_of_lt_of_eq ?_ (Manifold.Orientation.basisFun_det_apply_single
      (fderiv ℝ (L.trans F) x : E4 →ₗ[ℝ] E4)).symm
    have h2 := h1.trans_eq (Manifold.Orientation.basisFun_det_apply_single
      (fderiv ℝ F (L x) : E4 →ₗ[ℝ] E4))
    have hFd : DifferentiableAt ℝ F (L x) :=
      (F.contMDiff_toFun.contDiff.differentiable (by simp)) _
    rw [show ⇑(L.trans F) = F ∘ L from rfl, fderiv_comp x hFd
        ((R.trans σ).toContinuousLinearEquiv.differentiableAt (x := x) :
          DifferentiableAt ℝ L x),
      show fderiv ℝ L x = fderiv ℝ (R.trans σ).toContinuousLinearEquiv x from rfl,
      ContinuousLinearEquiv.fderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos h2 hdetL
  · exact hFs _ (mem_sphere_zero_iff_norm.2
      (((R.trans σ).norm_map p).trans (mem_sphere_zero_iff_norm.1 hp)))
  · show F (σ (R (φ.toFun p))) = _
    rw [hF, hσc, ← hgφ p hp, show toPlane (R (g p)) = g' p from rfl, hΘe p hp]

end Lasagna.CapChart

end
