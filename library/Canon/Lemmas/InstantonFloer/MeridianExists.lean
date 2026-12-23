/-
Meridian disks of links in 3-manifolds and balls away from a link in the 3-sphere exist.
-/
import Canon.InstantonFloer.Meridian
import Canon.Lemmas.Analysis.SphereGeneralPosition
import Canon.Lemmas.InstantonFloer.InfinityBall
import Canon.Lemmas.Manifold.BallChart
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Existence of meridian disks and of balls away from a link

At every point of a link in a 3-manifold a small flat disk of a chart through the point is a
meridian disk with any prescribed normal vector that is not tangent to the link: it is squeezed
radially, which does not change its differential at the centre.  Some point of the sphere is on no
component, by general position, and a small ball around it misses the link.

## Main results

* `SingularInstanton.nonempty_meridianDisk`: meridian disks exist for every transverse vector;
* `SingularInstanton.exists_nonempty_meridianDisk`: every point of a link has a meridian disk;
* `SingularInstanton.nonempty_hopfBall`: every link has a ball away from it.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

noncomputable section

namespace SingularInstanton

variable {n : ℕ}

/-- The radial squeeze of the plane into the disc of radius `M⁻¹`. -/
def radialSqueeze (M : ℝ) (w : ℂ) : ℂ := (Real.sqrt (1 + M ^ 2 * ‖w‖ ^ 2))⁻¹ • w

/-- The radial squeeze is smooth. -/
theorem contDiff_radialSqueeze (M : ℝ) : ContDiff ℝ ∞ (radialSqueeze M) := by
  have h : ContDiff ℝ ∞ fun w : ℂ => (Real.sqrt (1 + M ^ 2 * ‖w‖ ^ 2))⁻¹ := by
    refine ContDiff.inv ?_ fun w => by positivity
    exact (contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt
      fun w => by positivity
  exact h.smul (contDiff_id (E := ℂ))

/-- The radial squeeze fixes the centre. -/
theorem radialSqueeze_zero (M : ℝ) : radialSqueeze M 0 = 0 := by
  simp [radialSqueeze]

/-- The squared norm of a squeezed point. -/
theorem sq_norm_radialSqueeze (M : ℝ) (w : ℂ) :
    ‖radialSqueeze M w‖ ^ 2 = ‖w‖ ^ 2 / (1 + M ^ 2 * ‖w‖ ^ 2) := by
  rw [radialSqueeze, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity)]
  ring

/-- The radial squeeze lands in the disc of radius `M⁻¹`. -/
theorem norm_radialSqueeze_lt {M : ℝ} (hM : 0 < M) (w : ℂ) : ‖radialSqueeze M w‖ < M⁻¹ := by
  refine (sq_lt_sq₀ (norm_nonneg _) (inv_nonneg.2 hM.le)).1 ?_
  rw [sq_norm_radialSqueeze, inv_pow, div_lt_iff₀ (by positivity), mul_add, mul_one,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have : 0 < (M ^ 2)⁻¹ := by positivity
  linarith

/-- The radial squeeze has the inverse `z ↦ z / √(1 - M² |z|²)`. -/
theorem radialSqueeze_leftInverse (M : ℝ) (w : ℂ) :
    (Real.sqrt (1 - M ^ 2 * ‖radialSqueeze M w‖ ^ 2))⁻¹ • radialSqueeze M w = w := by
  have hpos : 0 < 1 + M ^ 2 * ‖w‖ ^ 2 := by positivity
  have e : 1 - M ^ 2 * ‖radialSqueeze M w‖ ^ 2 = (1 + M ^ 2 * ‖w‖ ^ 2)⁻¹ := by
    rw [sq_norm_radialSqueeze]
    field_simp
    ring
  rw [e, Real.sqrt_inv, inv_inv, radialSqueeze,
    smul_inv_smul₀ (Real.sqrt_pos.2 hpos).ne']

/-- The radial squeeze is injective. -/
theorem radialSqueeze_injective (M : ℝ) : Function.Injective (radialSqueeze M) := fun a b h => by
  rw [← radialSqueeze_leftInverse M a, h, radialSqueeze_leftInverse]

/-- The differential of the radial squeeze is injective everywhere. -/
theorem fderiv_radialSqueeze_injective (M : ℝ) (w : ℂ) :
    Function.Injective (fderiv ℝ (radialSqueeze M) w) := by
  let ψ : ℂ → ℂ := fun z => (Real.sqrt (1 - M ^ 2 * ‖z‖ ^ 2))⁻¹ • z
  have hne : 1 - M ^ 2 * ‖radialSqueeze M w‖ ^ 2 ≠ 0 := by
    rw [sq_norm_radialSqueeze]
    have hpos : 0 < 1 + M ^ 2 * ‖w‖ ^ 2 := by positivity
    field_simp
    ring_nf
    positivity
  have hψ : DifferentiableAt ℝ ψ (radialSqueeze M w) := by
    refine DifferentiableAt.fun_smul (DifferentiableAt.fun_inv ?_ ?_) differentiableAt_id
    · exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul
        (differentiableAt_id.norm_sq ℝ))).sqrt hne
    · intro h0
      have := radialSqueeze_leftInverse M w
      rw [h0, inv_zero, zero_smul] at this
      subst this
      simp [radialSqueeze_zero] at h0
  have hsq := (contDiff_radialSqueeze M).differentiable (by simp) w
  have h := fderiv_comp w hψ hsq
  rw [show ψ ∘ radialSqueeze M = id from funext (radialSqueeze_leftInverse M), fderiv_id] at h
  intro a b hab
  have ha := congrArg (fun φ : ℂ →L[ℝ] ℂ => φ a) h
  have hb := congrArg (fun φ : ℂ →L[ℝ] ℂ => φ b) h
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at ha hb
  rw [ha, hab, ← hb]

/-- The differential of the radial squeeze at the centre is the identity. -/
theorem fderiv_radialSqueeze_zero (M : ℝ) :
    fderiv ℝ (radialSqueeze M) 0 = ContinuousLinearMap.id ℝ ℂ := by
  have hφ : DifferentiableAt ℝ (fun w : ℂ => (Real.sqrt (1 + M ^ 2 * ‖w‖ ^ 2))⁻¹) 0 := by
    refine DifferentiableAt.inv ?_ (by simp)
    exact ((differentiableAt_const _).add ((differentiableAt_const _).mul
      (differentiableAt_id.norm_sq ℝ))).sqrt (by simp)
  refine HasFDerivAt.fderiv ?_
  have h := hφ.hasFDerivAt.smul (hasFDerivAt_id (0 : ℂ))
  refine h.congr_fderiv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun w => rfl)
  ext w
  simp

/-- For every point `x` of the 3-sphere a smooth injective map of `ℝ³` with injective differential
carries the origin to `x`. -/
theorem exists_embedding_apply_zero (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      f 0 = x ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ Function.Injective f ∧
        ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f p) := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  let A : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    Submodule.reflection (ℝ ∙ (EuclideanSpace.single 3 (1 : ℝ) - (x : EuclideanSpace ℝ (Fin 4))))ᗮ
  refine ⟨Manifold.sphereEquiv A ∘ southInv, ?_,
    ((Manifold.contMDiff_sphereEquiv A).of_le le_top).comp contMDiff_southInv,
    (Manifold.sphereEquiv A).injective.comp southInv_injective, fun p => ?_⟩
  · apply Subtype.ext
    show A (southInv 0 : EuclideanSpace ℝ (Fin 4)) = _
    rw [southInv_zero]
    exact Submodule.reflection_sub (by simp)
  · rw [mfderiv_comp p
      ((Manifold.contMDiff_sphereEquiv (n := 3) A).mdifferentiableAt (by simp))
      (contMDiff_southInv.mdifferentiableAt (by simp))]
    exact (Knot.Link.injective_mfderiv_sphereEquiv A _).comp (mfderiv_southInv_injective p)

/-- A point of the 3-sphere that is on no component of a given link exists. -/
theorem exists_point_off_link
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ j s, K j s ≠ x := by
  have := Manifold.fact_finrank_euclideanSpace_succ 3
  obtain ⟨p, hp, -, hne⟩ := GeneralPosition.exists_mem_sphere_notMem_range
    (G := fun j s => (K j s : EuclideanSpace ℝ (Fin 4)))
    (fun j => (contMDiff_iff_contDiff.1 (contMDiff_coe_sphere.comp (K.contMDiff j))).of_le
      (by simp))
    (by simp) (x := EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) (by simp) one_pos
  exact ⟨⟨p, mem_sphere_zero_iff_norm.2 hp⟩, fun j s h => hne j ⟨s, congrArg Subtype.val h⟩⟩

/-- A continuous map of `ℝ³` whose value at the origin is off a compact set carries some ball
around the origin off it. -/
theorem exists_radius_off {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : EuclideanSpace ℝ (Fin 3) → X} (hf : Continuous f) {C : Set X} (hC : IsCompact C)
    (h0 : f 0 ∉ C) : ∃ r > 0, ∀ p, ‖p‖ < r → f p ∉ C := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (hC.isClosed.isOpen_compl.preimage hf) 0 h0
  exact ⟨r, hr, fun p hp => hsub (mem_ball_zero_iff.2 hp)⟩

/-- **Balls away from a link exist.** -/
theorem nonempty_hopfBall (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Nonempty (HopfBall K) := by
  obtain ⟨x, hx⟩ := exists_point_off_link K
  obtain ⟨f, hf0, hf, hfi, hfd⟩ := exists_embedding_apply_zero x
  obtain ⟨r, hr, hoff⟩ := exists_radius_off hf.continuous
    (C := ⋃ j, K j '' Icc 0 (2 * Real.pi))
    (isCompact_iUnion fun j => isCompact_Icc.image (K.contMDiff j).continuous) (by
      rw [hf0, mem_iUnion]
      rintro ⟨j, s, -, hs⟩
      exact hx j s hs)
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (r / 2) • ContinuousLinearMap.id ℝ _
  have hLi : Function.Injective L := smul_right_injective _ (half_pos hr).ne'
  refine ⟨{ toFun := fun p => f (L p), contMDiff' := hf.comp L.contMDiff, mfderiv_injective' := ?_,
            injOn' := fun a _ b _ h => hLi (hfi h), apply_ne' := ?_ }⟩
  · intro p _
    have h := Knot.Link.mfderiv_comp_map (I := 𝓡 3) (f := f) (g := ⇑L) (w := p)
      (hf.mdifferentiableAt (by simp)) L.differentiableAt
    have hL' : Function.Injective (fderiv ℝ (⇑L) p) := by
      have e : fderiv ℝ (⇑L) p = L := L.hasFDerivAt.fderiv
      rw [e]; exact hLi
    rw [h]
    exact (hfd _).comp hL'
  · intro p hp j s h
    refine hoff (L p) ?_ (mem_iUnion.2 ⟨j, ?_⟩)
    · show ‖(r / 2) • p‖ < r
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      nlinarith
    · have e := (K.periodic j).image_Icc Real.two_pi_pos 0
      rw [zero_add] at e
      rw [e]
      exact ⟨s, h.symm⟩

/-- An injective linear map `ℂ → ℝ³` whose first value is `a` and whose range misses a vector `b`
that is not a multiple of `a`, for `a` that is not a multiple of `b`. -/
theorem exists_plane_map (a b : EuclideanSpace ℝ (Fin 3)) (hab : ∀ c : ℝ, a ≠ c • b)
    (hb : b ≠ 0) :
    ∃ L : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      L 1 = a ∧ ∀ (w : ℂ) (s : ℝ), L w = s • b → w = 0 ∧ s = 0 := by
  have hlt : Submodule.span ℝ ({a, b} : Set (EuclideanSpace ℝ (Fin 3))) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have h1 := finrank_span_le_card (R := ℝ) ({a, b} : Set (EuclideanSpace ℝ (Fin 3)))
    rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
    have h2 : ({a, b} : Set (EuclideanSpace ℝ (Fin 3))).toFinset.card ≤ 2 := by
      simp only [Set.toFinset_insert, Set.toFinset_singleton]
      exact Finset.card_le_two
    omega
  obtain ⟨c, -, hc⟩ := SetLike.exists_of_lt hlt
  refine ⟨Complex.reCLM.smulRight a + Complex.imCLM.smulRight c, by simp, fun w s h => ?_⟩
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply, Complex.imCLM_apply] at h
  have him : w.im = 0 := by
    by_contra hne
    refine hc ?_
    have : c = w.im⁻¹ • (s • b - w.re • a) := by
      rw [← h, add_sub_cancel_left, inv_smul_smul₀ hne]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
  rw [him, zero_smul, add_zero] at h
  have hre : w.re = 0 := by
    by_contra hne
    exact hab (w.re⁻¹ * s) (by rw [mul_smul, ← h, inv_smul_smul₀ hne])
  rw [hre, zero_smul] at h
  exact ⟨Complex.ext hre him, (smul_eq_zero.1 h.symm).resolve_right hb⟩

/-- A map `f` with injective differential, composed with a plane through the origin, meets a curve
through `f 0` whose velocity is not in the image of the plane only at the centre, near the
centre. -/
theorem exists_radius_plane_inter {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {γ : ℝ → G} {φ : ℂ → G} {t : ℝ} {V : G} {Φ : ℂ →L[ℝ] G}
    (hγ : HasDerivAt γ V t) (hφ : HasFDerivAt φ Φ 0)
    (hΦ : ∀ (w : ℂ) (s : ℝ), Φ w = s • V → w = 0 ∧ s = 0) :
    ∃ δ > 0, ∀ (w : ℂ) (s : ℝ), ‖w‖ < δ → |s - t| < δ → γ s = φ w → w = 0 := by
  let Ψ : ℝ × ℂ →L[ℝ] G :=
    (ContinuousLinearMap.toSpanSingleton ℝ V).comp (ContinuousLinearMap.fst ℝ ℝ ℂ) -
      Φ.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hF : HasFDerivAt (fun q : ℝ × ℂ => γ q.1 - φ q.2) Ψ ((t, 0) : ℝ × ℂ) :=
    (hγ.hasFDerivAt.comp (f := Prod.fst) ((t, 0) : ℝ × ℂ) hasFDerivAt_fst).sub
      (hφ.comp (f := Prod.snd) ((t, 0) : ℝ × ℂ) hasFDerivAt_snd)
  have hker : (Ψ : ℝ × ℂ →ₗ[ℝ] G).ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨s, w⟩ h
    have h' : Φ w = s • V := (sub_eq_zero.1 h).symm
    obtain ⟨rfl, rfl⟩ := hΦ w s h'
    rfl
  obtain ⟨C, -, hC⟩ := LinearMap.exists_antilipschitzWith _ hker
  have hev := hF.eventually_ne (c := 0) ⟨C, hC⟩
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨δ, hδ, fun w s hw hs h => by_contra fun hne => ?_⟩
  refine hδ' (show (s, w) ∈ ball ((t, 0) : ℝ × ℂ) δ ∩ {((t, 0) : ℝ × ℂ)}ᶜ from ⟨?_, ?_⟩)
    (sub_eq_zero.2 h)
  · rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by rwa [Real.dist_eq], by simpa using hw⟩
  · exact fun e => hne (congrArg Prod.snd (mem_singleton_iff.1 e))

/-- **Meridian disks exist.**  At every point of a link in a 3-manifold and for every tangent
vector that is not a multiple of the velocity there is a meridian disk with that normal vector. -/
theorem nonempty_meridianDisk {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (K : Knot.Link (𝓡 3) M n) (i : Fin n) (t : ℝ)
    (v : TangentSpace (𝓡 3) (K i t))
    (hv : ∀ c : ℝ, v ≠ c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)) :
    Nonempty (MeridianDisk K i t v) := by
  have := K.isManifold
  have := K.t2Space
  obtain ⟨f, hfl, hfi, hf0⟩ :=
    Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 3)) (K i t)
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := hfl.contMDiff
  have hfd : ∀ p, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f p) := fun p =>
    ((hfl p).mfderivToContinuousLinearEquiv (by simp)).injective
  let T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) f 0
  have hTs : Function.Surjective T :=
    LinearMap.surjective_of_injective (f := (T : _ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) (hfd 0)
  let vel : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)
  obtain ⟨a, ha⟩ := hTs v
  obtain ⟨b, hb⟩ := hTs vel
  have hab : ∀ c : ℝ, a ≠ c • b := fun c h => hv c (by
    show (v : EuclideanSpace ℝ (Fin 3)) = c • vel
    rw [← ha, ← hb, h, map_smul])
  have hvel : vel ≠ 0 := fun h => K.mfderiv_ne_zero i t
    (ContinuousLinearMap.ext_ring h)
  have hb0 : b ≠ 0 := fun h => hvel (by rw [← hb, h, map_zero])
  obtain ⟨L, hL1, hL⟩ := exists_plane_map a b hab hb0
  have hLi : Function.Injective L := (injective_iff_map_eq_zero L).2 fun w hw =>
    (hL w 0 (by rw [hw, zero_smul])).1
  -- the local statement in a chart
  let χ : M → EuclideanSpace ℝ (Fin 3) := extChartAt (𝓡 3) (K i t)
  let ι : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) χ (K i t)
  have hιi : Function.Injective ι :=
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (I := 𝓡 3) (K i t))).injective
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) χ (K i t) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ (K i t))
  have hγ : HasDerivAt (fun s => χ (K i s)) (ι vel) t := by
    have h := (hcoe.hasMFDerivAt.comp t
      ((K.contMDiff i).mdifferentiableAt (by simp)).hasMFDerivAt)
    have h' : HasFDerivAt (fun s => χ (K i s))
        (ι.comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3))) t :=
      hasMFDerivAt_iff_hasFDerivAt.1 h
    exact h'.hasDerivAt
  have hφ : HasFDerivAt (fun w : ℂ => χ (f (L w))) (ι.comp (T.comp L)) 0 := by
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun p => χ (f p)) 0
        (ι.comp T) := by
      have hcoe' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) χ (f 0) ι := by
        rw [hf0]
        exact hcoe.hasMFDerivAt
      exact hcoe'.comp 0 (hf.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 : HasFDerivAt (fun p => χ (f p)) (ι.comp T) (L 0) := by
      rw [map_zero]
      exact hasMFDerivAt_iff_hasFDerivAt.1 h1
    exact h2.comp (0 : ℂ) L.hasFDerivAt
  obtain ⟨δ, hδ, hloc⟩ := exists_radius_plane_inter hγ hφ fun w s h => by
    refine hL w s (hfd 0 (hιi ?_))
    have e : T (s • b) = s • vel := by rw [map_smul, hb]
    show ι (T (L w)) = ι (T (s • b))
    rw [e, map_smul]
    exact h
  -- the pieces of the link away from the basepoint
  let δ' := min δ Real.pi
  have hδ' : 0 < δ' := lt_min hδ Real.pi_pos
  have hperj : ∀ j, K j '' Icc 0 (2 * Real.pi) = range (K j) := fun j => by
    simpa using (K.periodic j).image_Icc Real.two_pi_pos 0
  let C : Set M :=
    (⋃ j ∈ {j | j ≠ i}, K j '' Icc 0 (2 * Real.pi)) ∪
      K i '' Icc (t + δ') (t + 2 * Real.pi - δ')
  obtain ⟨r, hr, hoff⟩ := exists_radius_off hf.continuous (C := C)
    (((Set.toFinite _).isCompact_biUnion fun j _ =>
      isCompact_Icc.image (K.contMDiff j).continuous).union
        (isCompact_Icc.image (K.contMDiff i).continuous)) (by
      rw [hf0]
      rintro (h | ⟨s, ⟨hs1, hs2⟩, hs⟩)
      · simp only [mem_iUnion] at h
        obtain ⟨j, hj, s, -, hs⟩ := h
        exact hj (K.injective hs).1
      · obtain ⟨-, k, hk⟩ := K.injective hs
        have hpi := Real.pi_pos
        have hk0 : 0 < k := by
          by_contra hk0
          have : (k : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hk0
          nlinarith
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        nlinarith)
  -- a squeeze that is small enough
  let μ : ℝ := max δ⁻¹ ((‖L‖ + 1) / r)
  have hμ : 0 < μ := lt_max_of_lt_left (inv_pos.2 hδ)
  have hsmall : ∀ w, ‖radialSqueeze μ w‖ < δ ∧ ‖L (radialSqueeze μ w)‖ < r := fun w => by
    have h := norm_radialSqueeze_lt hμ w
    refine ⟨h.trans_le (inv_le_of_inv_le₀ hδ (le_max_left _ _)), ?_⟩
    have h1 : μ⁻¹ ≤ r / (‖L‖ + 1) := by
      rw [← inv_div]
      exact inv_anti₀ (by positivity) (le_max_right _ _)
    have h2 : ‖radialSqueeze μ w‖ * (‖L‖ + 1) < r :=
      (lt_div_iff₀ (by positivity)).1 (h.trans_le h1)
    calc ‖L (radialSqueeze μ w)‖ ≤ ‖L‖ * ‖radialSqueeze μ w‖ := L.le_opNorm _
      _ < r := by nlinarith [norm_nonneg (radialSqueeze μ w)]
  let g : ℂ → EuclideanSpace ℝ (Fin 3) := fun w => L (radialSqueeze μ w)
  have hg : ContDiff ℝ ∞ g := L.contDiff.comp (contDiff_radialSqueeze μ)
  have hgd : ∀ w, fderiv ℝ g w = L.comp (fderiv ℝ (radialSqueeze μ) w) := fun w => by
    rw [show g = L ∘ radialSqueeze μ from rfl, fderiv_comp w L.differentiableAt
      ((contDiff_radialSqueeze μ).differentiable (by simp) w), L.fderiv]
  have hmd : ∀ w, mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => f (g w)) w =
      (mfderiv (𝓡 3) (𝓡 3) f (g w)).comp (fderiv ℝ g w) := fun w =>
    Knot.Link.mfderiv_comp_map (hf.mdifferentiableAt (by simp))
      (hg.differentiable (by simp) w)
  have hg0 : g 0 = 0 := by simp [g, radialSqueeze_zero]
  have hd0 : ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => f (g w)) 0 w :
      EuclideanSpace ℝ (Fin 3)) = T (L w) := fun w => by
    have e : fderiv ℝ g 0 w = L w := by
      rw [hgd 0, fderiv_radialSqueeze_zero]; rfl
    have key : ∀ p, p = 0 → (mfderiv (𝓡 3) (𝓡 3) f p (fderiv ℝ g 0 w) :
        EuclideanSpace ℝ (Fin 3)) = T (fderiv ℝ g 0 w) := by
      rintro p rfl
      rfl
    exact (congrArg (fun φ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => φ w) (hmd 0)).trans
      ((key (g 0) hg0).trans (congrArg T e))
  refine ⟨{ toFun := fun w => f (g w), contMDiff' := hf.comp hg.contMDiff,
            mfderiv_injective' := ?_,
            injOn' := fun w _ w' _ h => radialSqueeze_injective μ (hLi (hfi h)),
            apply_zero' := by rw [hg0, hf0], eq_zero_of_apply_eq' := ?_, mfderiv_ne' := ?_,
            mfderiv_one' := ?_ }⟩
  · intro w _
    have hi : Function.Injective (fderiv ℝ g w) := by
      rw [hgd w]
      exact hLi.comp (fderiv_radialSqueeze_injective μ w)
    rw [hmd w]
    exact (hfd _).comp hi
  · intro w _ j s h
    refine radialSqueeze_injective μ (Eq.trans ?_ (radialSqueeze_zero μ).symm)
    by_cases hj : j = i
    · subst hj
      let s' := toIcoMod Real.two_pi_pos (t - δ') s
      have hs' : K j s' = K j s := (K.periodic j).sub_zsmul_eq _
      obtain ⟨h1, h2⟩ := toIcoMod_mem_Ico Real.two_pi_pos (t - δ') s
      by_cases hlt : s' < t + δ'
      · refine hloc _ s' (hsmall w).1 ?_ ?_
        · rcases h1.eq_or_lt with he | he
          · exfalso
            refine hoff _ (hsmall w).2 (Or.inr ⟨t + 2 * Real.pi - δ',
              ⟨by have := min_le_right δ Real.pi; linarith, le_rfl⟩, ?_⟩)
            rw [show t + 2 * Real.pi - δ' = s' + 2 * Real.pi by linarith, K.periodic j, hs']
            exact h.symm
          · rw [abs_lt]
            have := min_le_left δ Real.pi
            exact ⟨by linarith, by linarith⟩
        · rw [hs', ← h]
      · exact absurd (Or.inr ⟨s', ⟨not_lt.1 hlt, by linarith⟩, hs'.trans h.symm⟩)
          (hoff _ (hsmall w).2)
    · refine absurd (Or.inl (mem_iUnion₂.2 ⟨j, hj, ?_⟩)) (hoff _ (hsmall w).2)
      rw [hperj]
      exact ⟨s, h.symm⟩
  · intro w e
    have h : T (L w) = T b := ((hd0 w).symm.trans e).trans hb.symm
    exact one_ne_zero (hL w 1 (by rw [one_smul]; exact hfd 0 h)).2
  · exact (hd0 1).trans ((congrArg T hL1).trans ha)

/-- Every point of a link in a 3-manifold is the centre of a meridian disk. -/
theorem exists_nonempty_meridianDisk {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (K : Knot.Link (𝓡 3) M n) (i : Fin n) (t : ℝ) :
    ∃ v : TangentSpace (𝓡 3) (K i t), Nonempty (MeridianDisk K i t v) := by
  let b : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K i) t (1 : ℝ)
  have hlt : (ℝ ∙ b) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have h1 := finrank_span_le_card (R := ℝ) ({b} : Set (EuclideanSpace ℝ (Fin 3)))
    rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
    simp at h1
  obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt hlt
  exact ⟨v, nonempty_meridianDisk K i t v fun c h =>
    hv (Submodule.mem_span_singleton.2 ⟨c, h.symm⟩)⟩

end SingularInstanton
