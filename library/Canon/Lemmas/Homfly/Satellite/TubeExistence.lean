/-
Tubular families of framed links of three-space.
-/
import Canon.Homfly.Satellite
import Canon.Lemmas.Homfly.Satellite.CoreSqueeze
import Canon.Lemmas.Braid.ClosedBraid.Correction
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Existence of tubular families

Along a component `γ` with field `f` the linear chart sends the point at distance `r` from the
axis, angle `θ` and height `h` to `γ θ + (r - 3/2) (γ' × f)(θ) + h f θ`.  Its Jacobian is positive
on the core circle, so by compactness the charts of all components are injective near the core
circles; the thickened annulus is first shrunk into such a neighbourhood by a radial map.

## Main results

* `Homfly.exists_isTubularFamily`: every framed link has a tubular family.
-/

noncomputable section

namespace Homfly

open Set Function Filter Annulus
open Braid.ClosedBraid (cyl)
open scoped ContDiff Topology Matrix

/-- A periodic smooth function of the angle of a non-zero complex number is smooth. -/
theorem contDiffAt_periodic_arg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : ℝ → F} (hg : ContDiff ℝ ∞ g) (hp : Periodic g (2 * Real.pi)) {w : ℂ} (hw : w ≠ 0) :
    ContDiffAt ℝ ∞ (fun u : ℂ => g (Complex.arg u)) w := by
  have hm : w * (starRingEnd ℂ) w ∈ Complex.slitPlane := by
    rw [Complex.mul_conj]
    exact Complex.ofReal_mem_slitPlane.2 (Complex.normSq_pos.2 hw)
  have hc : ContDiff ℝ ∞ fun u : ℂ => u * (starRingEnd ℂ) w := contDiff_id.mul contDiff_const
  have h1 : ContDiffAt ℝ ∞
      (fun u : ℂ => g (Complex.arg (u * (starRingEnd ℂ) w) + Complex.arg w)) w :=
    hg.contDiffAt.comp w (((Braid.ClosedBraid.contDiffAt_arg_of_mem_slitPlane hm).comp w
      hc.contDiffAt).add contDiffAt_const)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(Complex.isOpen_slitPlane.preimage hc.continuous).mem_nhds hm] with u hu
  have hu0 : u ≠ 0 := fun h => by simp [h] at hu
  have e : (Complex.arg (u * (starRingEnd ℂ) w) + Complex.arg w : Real.Angle) =
      (Complex.arg u : Real.Angle) := by
    rw [Complex.arg_mul_coe_angle hu0 (by simpa using hw), Complex.arg_conj_coe_angle]
    abel
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
  obtain ⟨k, hk⟩ := e
  rw [eq_add_of_sub_eq hk, show 2 * Real.pi * k + Complex.arg u =
    Complex.arg u + k * (2 * Real.pi) by ring, hp.int_mul k]

/-- The velocity vector crossed with the field. -/
def tubeNormal (γ f : ℝ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ((WithLp.ofLp (deriv γ θ)) ⨯₃ (WithLp.ofLp (f θ)))

/-- The linear chart along a closed curve with a field. -/
def tubeChart (γ f : ℝ → EuclideanSpace ℝ (Fin 3)) (p : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  γ (Complex.arg (shadow p)) + (axisDist p - 3 / 2) • tubeNormal γ f (Complex.arg (shadow p)) +
    p 2 • f (Complex.arg (shadow p))

section Chart

variable {γ f : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) (hf : ContDiff ℝ ∞ f)
  (hγp : Periodic γ (2 * Real.pi)) (hfp : Periodic f (2 * Real.pi))

include hγ hf in
/-- The normal of the tube is smooth. -/
theorem contDiff_tubeNormal : ContDiff ℝ ∞ (tubeNormal γ f) := by
  have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
  refine (contDiff_piLp 2).2 fun i => ?_
  have h : ∀ j, ContDiff ℝ ∞ (fun t => deriv γ t j) ∧ ContDiff ℝ ∞ fun t => f t j := fun j =>
    ⟨(contDiff_piLp 2).1 hd j, (contDiff_piLp 2).1 hf j⟩
  fin_cases i <;> simp [tubeNormal, cross_apply]
  exacts [((h 1).1.mul (h 2).2).sub ((h 2).1.mul (h 1).2),
    ((h 2).1.mul (h 0).2).sub ((h 0).1.mul (h 2).2),
    ((h 0).1.mul (h 1).2).sub ((h 1).1.mul (h 0).2)]

include hγp hfp in
/-- The normal of the tube has period `2 π`. -/
theorem periodic_tubeNormal : Periodic (tubeNormal γ f) (2 * Real.pi) := fun t => by
  have hd : deriv γ (t + 2 * Real.pi) = deriv γ t := by
    rw [← deriv_comp_add_const, funext hγp]
  simp [tubeNormal, hd, hfp t]

include hγ hf hγp hfp in
/-- The tube chart is smooth away from the axis. -/
theorem contDiffAt_tubeChart {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < axisDist p) :
    ContDiffAt ℝ ∞ (tubeChart γ f) p := by
  have hs : ContDiff ℝ ∞ shadow := by
    rw [show shadow = fun q : EuclideanSpace ℝ (Fin 3) => (q 0 : ℂ) + (q 1 : ℂ) * Complex.I by
      funext q; apply Complex.ext <;> simp [shadow]]
    exact (Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 contDiff_id 0)).add
      ((Complex.ofRealCLM.contDiff.comp ((contDiff_piLp 2).1 contDiff_id 1)).mul contDiff_const)
  have hw : shadow p ≠ 0 := by
    rw [← norm_pos_iff, norm_shadow, sq, sq]
    exact hp
  have hd : ContDiffAt ℝ ∞ axisDist p := ContDiffAt.sqrt (by fun_prop)
    (by rw [← axisDist_mul_self]; positivity)
  exact (((contDiffAt_periodic_arg hγ hγp hw).comp p hs.contDiffAt).add
    ((hd.sub contDiffAt_const).smul
      ((contDiffAt_periodic_arg (contDiff_tubeNormal hγ hf) (periodic_tubeNormal hγp hfp) hw).comp
        p hs.contDiffAt))).add
    (ContDiffAt.smul (((contDiff_piLp 2).1 contDiff_id 2).contDiffAt)
      ((contDiffAt_periodic_arg hf hfp hw).comp p hs.contDiffAt))

include hγp hfp in
/-- The chart in cylindrical coordinates. -/
theorem tubeChart_cyl {ρ : ℝ} (hρ : 0 < ρ) (h θ : ℝ) :
    tubeChart γ f (cyl (ρ, h) θ) =
      γ θ + (ρ - 3 / 2) • tubeNormal γ f θ + h • f θ := by
  have e : (Complex.arg (shadow (cyl (ρ, h) θ)) : Real.Angle) = (θ : Real.Angle) := by
    rw [← Complex.arg_mul_cos_add_sin_mul_I_coe_angle hρ (θ : Real.Angle), Real.Angle.cos_coe,
      Real.Angle.sin_coe]
    congr 2
    apply Complex.ext <;>
      simp [shadow, cyl, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.cos_ofReal_re,
        Complex.sin_ofReal_re]
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at e
  obtain ⟨k, hk⟩ := e
  rw [tubeChart, axisDist_cyl hρ.le, eq_add_of_sub_eq hk, show 2 * Real.pi * k + θ =
    θ + k * (2 * Real.pi) by ring, hγp.int_mul k, hfp.int_mul k,
    (periodic_tubeNormal hγp hfp).int_mul k]
  simp [cyl]

include hγ hf hγp hfp in
/-- The differential of the chart at a point of the core takes the vertical vector to the field and
has positive determinant when the field is not tangent. -/
theorem fderiv_tubeChart_core (θ : ℝ) (h0 : deriv γ θ ≠ 0)
    (ht : ∀ c : ℝ, f θ ≠ c • deriv γ θ) :
    fderiv ℝ (tubeChart γ f) (cyl (3 / 2, 0) θ) vertical = f θ ∧
      0 < (fderiv ℝ (tubeChart γ f) (cyl (3 / 2, 0) θ)).det := by
  set c := cyl (3 / 2, 0) θ with hc
  set A := fderiv ℝ (tubeChart γ f) c
  have hG : HasFDerivAt (tubeChart γ f) A c :=
    ((contDiffAt_tubeChart hγ hf hγp hfp (by rw [hc, axisDist_cyl (by norm_num)]; norm_num)
      ).differentiableAt (by simp)).hasFDerivAt
  have key : ∀ {P : ℝ → EuclideanSpace ℝ (Fin 3)} {P' v : EuclideanSpace ℝ (Fin 3)}
      {Q : ℝ → EuclideanSpace ℝ (Fin 3)} {s₀ : ℝ}, HasDerivAt P P' s₀ → P s₀ = c →
        HasDerivAt Q v s₀ → (∀ᶠ s in 𝓝 s₀, tubeChart γ f (P s) = Q s) → A P' = v :=
    fun hP hP0 hQ he => ((hP0.symm ▸ hG).comp_hasDerivAt _ hP).unique
      (hQ.congr_of_eventuallyEq he)
  have hr : A !₂[Real.cos θ, Real.sin θ, 0] = tubeNormal γ f θ := by
    refine key (P := fun ρ => cyl (ρ, 0) θ) (s₀ := 3 / 2) ?_ rfl
      (Q := fun ρ => γ θ + (ρ - 3 / 2) • tubeNormal γ f θ) ?_ ?_
    · refine hasDerivAt_of_coord fun i => ?_
      fin_cases i <;> simp [cyl]
      exacts [by simpa using (hasDerivAt_id' (3 / 2 : ℝ)).mul_const (Real.cos θ),
        by simpa using (hasDerivAt_id' (3 / 2 : ℝ)).mul_const (Real.sin θ), hasDerivAt_const _ _]
    · simpa using (((hasDerivAt_id' (3 / 2 : ℝ)).sub_const (3 / 2)).smul_const
        (tubeNormal γ f θ)).const_add (γ θ)
    · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 3 / 2 by norm_num)] with ρ hρ
      rw [tubeChart_cyl hγp hfp hρ]
      simp
  have hθ : A !₂[-(3 / 2 * Real.sin θ), 3 / 2 * Real.cos θ, 0] = deriv γ θ := by
    refine key (P := fun s => cyl (3 / 2, 0) s) (s₀ := θ) ?_ rfl (Q := γ)
      ((hγ.differentiable (by simp)) θ).hasDerivAt (.of_forall fun s => ?_)
    · refine hasDerivAt_of_coord fun i => ?_
      fin_cases i <;> simp [cyl]
      exacts [by simpa using (Real.hasDerivAt_cos θ).const_mul (3 / 2 : ℝ),
        (Real.hasDerivAt_sin θ).const_mul _, hasDerivAt_const _ _]
    · rw [tubeChart_cyl hγp hfp (by norm_num)]
      simp
  have hz : A vertical = f θ := by
    refine key (P := fun h => cyl (3 / 2, h) θ) (s₀ := 0) ?_ rfl
      (Q := fun h => γ θ + h • f θ) ?_ (.of_forall fun h => ?_)
    · refine hasDerivAt_of_coord fun i => ?_
      fin_cases i <;> simp [cyl, vertical]
      exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id' _]
    · simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (f θ)).const_add (γ θ)
    · rw [tubeChart_cyl hγp hfp (by norm_num)]
      simp
  refine ⟨hz, ?_⟩
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
    ![!₂[Real.cos θ, Real.sin θ, 0], !₂[-(3 / 2 * Real.sin θ), 3 / 2 * Real.cos θ, 0], vertical]
  have he : b.det e = 3 / 2 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [b, e, Module.Basis.toMatrix_apply, vertical]
    linear_combination Real.sin_sq_add_cos_sq θ * (3 / 2)
  have hN : WithLp.ofLp (tubeNormal γ f θ) ≠ 0 := by
    show (WithLp.ofLp (deriv γ θ)) ⨯₃ (WithLp.ofLp (f θ)) ≠ 0
    rw [crossProduct_ne_zero_iff_linearIndependent, LinearIndependent.pair_iff' (by simpa using h0)]
    exact fun a ha => ht a (WithLp.ofLp_injective 2 (by simpa using ha.symm))
  have h3 : b.det ((A : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ e) =
      tubeNormal γ f θ 0 ^ 2 + tubeNormal γ f θ 1 ^ 2 + tubeNormal γ f θ 2 ^ 2 := by
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [b, e, Module.Basis.toMatrix_apply, hr, hθ, hz]
    simp [tubeNormal, cross_apply]
    ring
  rw [Module.Basis.det_comp, he] at h3
  have hpos : 0 < tubeNormal γ f θ 0 ^ 2 + tubeNormal γ f θ 1 ^ 2 + tubeNormal γ f θ 2 ^ 2 := by
    by_contra hle
    refine hN (funext fun i => ?_)
    fin_cases i <;>
      · simp
        nlinarith [sq_nonneg (tubeNormal γ f θ 0), sq_nonneg (tubeNormal γ f θ 1),
          sq_nonneg (tubeNormal γ f θ 2)]
  have : A.det * (3 / 2) =
      tubeNormal γ f θ 0 ^ 2 + tubeNormal γ f θ 1 ^ 2 + tubeNormal γ f θ 2 ^ 2 := h3
  nlinarith

end Chart

/-- A map of three-space with positive Jacobian determinant preserves the orientation. -/
theorem preservesAt_euclidean_of_det_pos {h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 0 < (fderiv ℝ h x).det) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) h x := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have e : (fun j => fderiv ℝ h x (EuclideanSpace.single j (1 : ℝ))) =
      (fderiv ℝ h x : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext j
    simp
  rw [e, Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  exact hx

/-- Charts near the core circles that are injective together, follow the framing and have positive
Jacobian determinant. -/
theorem exists_coreCharts {k : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ (G : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (W : Fin k → Set (EuclideanSpace ℝ (Fin 3))),
      (∀ i, IsOpen (W i) ∧ cyl (3 / 2, 0) '' Icc 0 (2 * Real.pi) ⊆ W i) ∧
      (∀ i, ∀ p ∈ W i, ContDiffAt ℝ ∞ (G i) p ∧ 0 < (fderiv ℝ (G i) p).det) ∧
      (∀ i j, ∀ p ∈ W i, ∀ q ∈ W j, G i p = G j q → i = j ∧ p = q) ∧
      ∀ i θ, G i (cyl (3 / 2, 0) θ) = L.toFun i θ ∧
        fderiv ℝ (G i) (cyl (3 / 2, 0) θ) vertical = L.framing i θ := by
  let G : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun i => tubeChart (L.toFun i) (L.framing i)
  have hγ : ∀ i, ContDiff ℝ ∞ (L.toFun i) := fun i => contMDiff_iff_contDiff.1 (L.contMDiff' i)
  have hf : ∀ i, ContDiff ℝ ∞ (L.framing i) := L.contDiff_framing'
  have hd : ∀ i t, deriv (L.toFun i) t ≠ 0 := fun i t h => L.mfderiv_ne_zero' i t (by
    rw [mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext_ring (by rw [fderiv_apply_one_eq_deriv, h]; rfl))
  have hsm : ∀ i p, 0 < axisDist p → ContDiffAt ℝ ∞ (G i) p := fun i _ =>
    contDiffAt_tubeChart (hγ i) (hf i) (L.periodic' i) (L.periodic_framing' i)
  have hcore : ∀ i θ, G i (cyl (3 / 2, 0) θ) = L.toFun i θ ∧
      fderiv ℝ (G i) (cyl (3 / 2, 0) θ) vertical = L.framing i θ ∧
      0 < (fderiv ℝ (G i) (cyl (3 / 2, 0) θ)).det := fun i θ =>
    ⟨by simp [G, tubeChart_cyl (L.periodic' i) (L.periodic_framing' i)],
      fderiv_tubeChart_core (hγ i) (hf i) (L.periodic' i) (L.periodic_framing' i) θ (hd i θ)
        (L.not_tangent' i θ)⟩
  let C : Set (EuclideanSpace ℝ (Fin 3)) := cyl (3 / 2, 0) '' Icc 0 (2 * Real.pi)
  have hC : IsCompact C := isCompact_Icc.image
    (Braid.ClosedBraid.contDiff_cyl contDiff_const contDiff_id).continuous
  have hCall : ∀ θ, cyl (3 / 2, 0) θ ∈ C := fun θ => by
    obtain ⟨t, ht, e⟩ := Periodic.exists_mem_Ico₀ (f := cyl ((3 / 2 : ℝ), (0 : ℝ)))
      (fun t => by simp [cyl]) Real.two_pi_pos θ
    exact ⟨t, Ico_subset_Icc_self ht, e.symm⟩
  have haxis : ∀ θ, 0 < axisDist (cyl (3 / 2, 0) θ) := fun θ => by
    rw [axisDist_cyl (by norm_num)]; norm_num
  obtain ⟨V, hV, hKV, hinj⟩ : ∃ V : Set (Fin k × EuclideanSpace ℝ (Fin 3)), IsOpen V ∧
      univ ×ˢ C ⊆ V ∧ InjOn (fun q => G q.1 q.2) V := by
    have hcont : ∀ q ∈ univ ×ˢ C,
        ContinuousAt (fun q : Fin k × EuclideanSpace ℝ (Fin 3) => G q.1 q.2) q := by
      rintro ⟨i, p⟩ ⟨-, θ, -, rfl⟩
      exact continuousAt_prod_of_discrete_left.2 (hsm i _ (haxis θ)).continuousAt
    have hK : InjOn (fun q : Fin k × EuclideanSpace ℝ (Fin 3) => G q.1 q.2) (univ ×ˢ C) := by
      rintro ⟨i, _⟩ ⟨-, s, -, rfl⟩ ⟨j, _⟩ ⟨-, t, -, rfl⟩ e
      simp only [(hcore _ _).1] at e
      obtain ⟨rfl, m, hm⟩ := L.injective' i j s t e
      rw [show s = t + m * (2 * Real.pi) by linarith,
        Braid.ClosedBraid.cyl_add_int_mul_two_pi]
    refine hK.exists_isOpen_superset (isCompact_univ.prod hC) hcont ?_
    rintro ⟨i, p⟩ ⟨-, θ, -, rfl⟩
    have hne := (hcore i θ).2.2.ne'
    have hS : HasStrictFDerivAt (G i)
        ((fderiv ℝ (G i) (cyl (3 / 2, 0) θ)).toContinuousLinearEquivOfDetNeZero hne :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (cyl (3 / 2, 0) θ) :=
      (hsm i _ (haxis θ)).hasStrictFDerivAt (by simp)
    refine ⟨{i} ×ˢ (hS.toOpenPartialHomeomorph (G i)).source, ?_, ?_⟩
    · exact prod_mem_nhds (by simp) ((hS.toOpenPartialHomeomorph (G i)).open_source.mem_nhds
        hS.mem_toOpenPartialHomeomorph_source)
    · rintro ⟨a, x⟩ ⟨ha, hx⟩ ⟨b, y⟩ ⟨hb, hy⟩ e
      have e' : G i x = G i y := by
        simpa only [show a = i from ha, show b = i from hb] using e
      exact Prod.ext ((show a = i from ha).trans (show b = i from hb).symm)
        ((hS.toOpenPartialHomeomorph (G i)).injOn hx hy e')
  let W : Fin k → Set (EuclideanSpace ℝ (Fin 3)) := fun i =>
    interior {p | (i, p) ∈ V ∧ 0 < axisDist p ∧ 0 < (fderiv ℝ (G i) p).det}
  have hCW : ∀ i, C ⊆ W i := by
    rintro i _ ⟨θ, hθ, rfl⟩
    refine mem_interior_iff_mem_nhds.2 ?_
    have hcd : ContinuousAt (fun p => (fderiv ℝ (G i) p).det) (cyl (3 / 2, 0) θ) :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hsm i _ (haxis θ)).fderiv_right (m := 0) (by simp)).continuousAt
    filter_upwards [((hV.preimage (Continuous.prodMk_right i)).mem_nhds
        (hKV ⟨mem_univ i, θ, hθ, rfl⟩)),
      (isOpen_lt continuous_const (show Continuous axisDist from
        show Continuous fun p : EuclideanSpace ℝ (Fin 3) => Real.sqrt (p 0 * p 0 + p 1 * p 1) by
          fun_prop)).mem_nhds
        (haxis θ), hcd.eventually (lt_mem_nhds (hcore i θ).2.2)] with p h1 h2 h3
    exact ⟨h1, h2, h3⟩
  exact ⟨G, W, fun i => ⟨isOpen_interior, hCW i⟩,
    fun i p hp => ⟨hsm i p (interior_subset hp :).2.1, (interior_subset hp :).2.2⟩,
    fun i j p hp q hq e => Prod.mk.inj (hinj (interior_subset hp :).1 (interior_subset hq :).1 e),
    fun i θ => ⟨(hcore i θ).1, (hcore i θ).2.1⟩⟩

/-- Maps that embed open sets around the cores disjointly, preserve the orientation and follow a
framed link on the cores give a tubular family after a squeeze into these sets. -/
theorem isTubularFamily_comp_coreSqueeze {k : ℕ} {L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k}
    {G : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {W : Fin k → Set (EuclideanSpace ℝ (Fin 3))} {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hσW : ∀ i, ∀ p ∈ thickening region, coreSqueeze ε p ∈ W i)
    (hWd : ∀ i, ∀ p ∈ W i, ContDiffAt ℝ ∞ (G i) p ∧ 0 < (fderiv ℝ (G i) p).det)
    (hinj : ∀ i j, ∀ p ∈ W i, ∀ q ∈ W j, G i p = G j q → i = j ∧ p = q)
    (hcore : ∀ i θ, G i (cyl (3 / 2, 0) θ) = L.toFun i θ ∧
      fderiv ℝ (G i) (cyl (3 / 2, 0) θ) vertical = L.framing i θ) :
    IsTubularFamily L fun i => G i ∘ coreSqueeze ε := by
  let σ := coreSqueeze ε
  have hσ : IsEmbeddingFamily (fun _ => region) region fun _ : Fin 1 => σ :=
    isEmbeddingFamily_coreSqueeze hε hε1
  have hdσ : ∀ p ∈ thickening region, DifferentiableAt ℝ σ p := fun p hp =>
    hσ.differentiableAt 0 hp
  have hfix : ∀ θ, σ (cyl (3 / 2, 0) θ) = cyl (3 / 2, 0) θ := fun θ => by
    simp only [σ, coreSqueeze, radialMap_cyl _ _ _ (show (0 : ℝ) < 3 / 2 by norm_num),
      Real.arctan_zero, mul_zero]
    congr 2
    ring
  refine ⟨⟨fun i p hp => ?_, fun i p hp => ?_, fun i j p hp q hq e => ?_,
    fun i p _ => by simp [thickening]⟩, fun i θ => ⟨?_, ?_⟩⟩
  · exact ((hWd i _ (hσW i p hp)).1.comp p (hσ.contDiffAt 0 hp)).contDiffWithinAt
  · obtain ⟨h2, h3⟩ := hWd i _ (hσW i p hp)
    exact (preservesAt_euclidean_of_det_pos h3).comp (f := σ) (hσ.preservesAt 0 p hp)
      (h2.differentiableAt (by simp)).mdifferentiableAt (hdσ p hp).mdifferentiableAt
  · obtain ⟨h1, h2⟩ := hinj i j _ (hσW i p hp) _ (hσW j q hq) e
    exact ⟨h1, (hσ.eq_imp 0 0 p hp q hq h2).2⟩
  · have hσc : σ (cyl (3 / 2, 0) θ) = cyl (3 / 2, 0) θ := hfix θ
    exact (congrArg (G i) hσc).trans (hcore i θ).1
  · have hc : cyl (3 / 2, 0) θ ∈ thickening region := by
      rw [mem_thickening_region_axisDist, axisDist_cyl (by norm_num)]
      norm_num
    have hσW' : σ (cyl (3 / 2, 0) θ) ∈ W i := hσW i _ hc
    have hσc : σ (cyl (3 / 2, 0) θ) = cyl (3 / 2, 0) θ := hfix θ
    refine ⟨ε, 0, hε, ?_⟩
    have hP : HasDerivAt (fun h => cyl (3 / 2, h) θ) vertical 0 := by
      refine hasDerivAt_of_coord fun l => ?_
      fin_cases l <;> simp [cyl, vertical]
      exacts [hasDerivAt_const _ _, hasDerivAt_const _ _, hasDerivAt_id' _]
    have hQ : HasDerivAt (fun h => cyl (3 / 2, ε * Real.arctan h) θ) (ε • vertical) 0 := by
      refine hasDerivAt_of_coord fun l => ?_
      fin_cases l <;> simp [cyl, vertical]
      exacts [hasDerivAt_const _ _, hasDerivAt_const _ _,
        by simpa using (Real.hasDerivAt_arctan 0).const_mul ε]
    have hv : fderiv ℝ σ (cyl (3 / 2, 0) θ) vertical = ε • vertical :=
      ((hdσ _ hc).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hP).unique
        (hQ.congr_of_eventuallyEq (.of_forall fun h => by
          simp only [comp_apply, σ, coreSqueeze,
            radialMap_cyl _ _ _ (show (0 : ℝ) < 3 / 2 by norm_num)]
          congr 2
          ring))
    rw [hσc] at hσW'
    have hd := (hWd i _ hσW').1.differentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    show fderiv ℝ (G i ∘ σ) (cyl (3 / 2, 0) θ) vertical = _
    rw [fderiv_comp _ (by
        rw [hσc]; exact hd) (hdσ _ hc),
      ContinuousLinearMap.comp_apply, hv, hσc, map_smul, (hcore i θ).2, zero_smul, add_zero]


/-- Every framed link of three-space has a tubular family. -/
theorem exists_isTubularFamily {k : ℕ} (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) :
    ∃ E, IsTubularFamily L E := by
  obtain ⟨G, W, hWo, hWd, hinj, hcore⟩ := exists_coreCharts L
  let C : Set (EuclideanSpace ℝ (Fin 3)) := range fun θ => cyl (3 / 2, 0) θ
  have hCall : ∀ θ, cyl (3 / 2, 0) θ ∈ C := fun θ => mem_range_self θ
  have hCW : ∀ i, C ⊆ W i := by
    rintro i _ ⟨θ, rfl⟩
    obtain ⟨t, ht, h⟩ := Periodic.exists_mem_Ico₀ (f := cyl ((3 / 2 : ℝ), (0 : ℝ)))
      (fun t => by simp [cyl]) Real.two_pi_pos θ
    exact (hWo i).2 ⟨t, Ico_subset_Icc_self ht, h.symm⟩
  obtain ⟨ε, hε, hε1, hεW⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ∀ i, Metric.thickening (3 * ε) C ⊆ W i := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, Metric.thickening (3 * ε) C ⊆ W i := by
      refine eventually_all.2 fun i => ?_
      obtain ⟨δ, hδ, hδW⟩ := isCompact_core.exists_thickening_subset_open (hWo i).1 (hCW i)
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 3 by positivity)] with ε hε
      exact (Metric.thickening_mono (by linarith [hε.2]) C).trans hδW
    obtain ⟨ε, h1, h2⟩ := (h.and (Ioc_mem_nhdsGT one_pos)).exists
    exact ⟨ε, h2.1, h2.2, h1⟩
  exact ⟨_, isTubularFamily_comp_coreSqueeze hε hε1
    (fun i p hp => hεW i (coreSqueeze_mem_thickening hε hp)) hWd hinj hcore⟩

end Homfly
