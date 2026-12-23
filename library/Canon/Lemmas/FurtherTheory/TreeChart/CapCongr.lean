/-
The value of a lasagna diagram depends on its balls through their caps alone.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Squeezed
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.Twist.Base.Cylinder
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Balls with equal caps

Two input balls whose parametrisations agree on the sphere near a cap differ, near this cap, by a
germ that fixes the sphere.  After a reparametrisation that fixes the sphere they agree near the
cap, and they are squeezed to the same ball.

## Main results

* `FurtherTheory.TreeChart.exists_capChange`: the reparametrisation.
-/

open Set Function Filter Metric Lasagna Knot
open scoped ContDiff Topology Manifold DirectSum InnerProductSpace

noncomputable section

namespace FurtherTheory.TreeChart

universe v w

/-- A linear map that fixes the vectors orthogonal to a unit vector. -/
theorem det_eq_inner {A : R4 →L[ℝ] R4} {x : R4} (hx : ‖x‖ = 1)
    (hA : ∀ v, ⟪x, v⟫_ℝ = 0 → A v = v) : LinearMap.det (A : R4 →ₗ[ℝ] R4) = ⟪x, A x⟫_ℝ := by
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have e : (A : R4 →ₗ[ℝ] R4) =
      LinearMap.transvection ((innerSL ℝ x : R4 →L[ℝ] ℝ) : R4 →ₗ[ℝ] ℝ) (A x - x) := by
    ext1 v
    have hv := hA (v - ⟪x, v⟫_ℝ • x) (by rw [inner_sub_right, inner_smul_right, hxx]; ring)
    rw [map_sub, map_smul, sub_eq_iff_eq_add] at hv
    simp only [LinearMap.transvection.apply, ContinuousLinearMap.coe_coe, innerSL_apply_apply, hv]
    module
  rw [e, LinearMap.transvection.det]
  simp [inner_sub_right, hx]

/-- The points of the sphere near a cap. -/
theorem exists_isOpen_cap {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) :
    ∃ W : Set R4, IsOpen W ∧ ∀ p : sphere (0 : R4) 1, (p : R4) ∈ W ↔ ∃ x ∈ V, stereoInv x = p := by
  obtain ⟨W, hW, h⟩ := isOpen_induced_iff.1 (isOpenMap_stereoInv V hV)
  exact ⟨W, hW, fun p => Set.ext_iff.1 h p⟩

/-- The parametrisation of a ball has positive Jacobian on the sphere. -/
theorem det_fderiv_pos (b : Ball (Manifold.Orientation.euclidean 4)) {p : R4} (hp : ‖p‖ = 1) :
    0 < LinearMap.det (fderiv ℝ b.toFun p : R4 →ₗ[ℝ] R4) := by
  obtain ⟨U, -, hcU, -, -, h, -⟩ := b.exists_open'
  exact Manifold.Orientation.det_pos_of_preservesAt_euclidean
    (h p (hcU (mem_closedBall_zero_iff.2 hp.le)))

/-- **Balls with equal caps** differ by a diffeomorphism that fixes the sphere. -/
theorem exists_capChange (b c : Ball (Manifold.Orientation.euclidean 4))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K)
    (h : ∀ᶠ x in 𝓝ˢ K, c.sphereMap (stereoInv x) = b.sphereMap (stereoInv x)) :
    ∃ Θ : ℝ → R4 → R4, Manifold.IsSupportedFamily univ Θ ∧ (∀ t x, ‖x‖ = 1 → Θ t x = x) ∧
      ∃ O : Set R4, IsOpen O ∧ (∀ x ∈ K, (stereoInv x : R4) ∈ O) ∧
        ∀ p ∈ O, c.toFun (Θ 1 p) = b.toFun p := by
  obtain ⟨V, hV, hKV, hVc⟩ := mem_nhdsSet_iff_exists.1 h
  obtain ⟨W₁, hW₁, hW₁V⟩ := exists_isOpen_cap hV
  obtain ⟨ε, hε, hs, hi, hd, -⟩ := exists_beyond c isOpen_univ (subset_univ _)
  obtain ⟨ε', hε', hs', hi', hd', -⟩ := exists_beyond b isOpen_univ (subset_univ _)
  obtain ⟨hcG, hinv⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_ball hs hi hd
  set G : Set R4 := ball 0 (1 + ε) with hG
  set G' : Set R4 := ball 0 (1 + ε') with hG'
  have hSG : ∀ p : sphere (0 : R4) 1, (p : R4) ∈ G ∧ (p : R4) ∈ G' := fun p => by
    have hp := norm_eq_of_mem_sphere p
    simp only [hG, hG', mem_ball_zero_iff, hp]
    constructor <;> linarith
  set W : Set R4 := W₁ ∩ (G' ∩ b.toFun ⁻¹' (c.toFun '' G)) with hW
  have hWo : IsOpen W := hW₁.inter (hs'.continuousOn.isOpen_inter_preimage isOpen_ball hcG)
  set g : R4 → R4 := fun p => invFunOn c.toFun G (b.toFun p) with hg
  have hgW : ∀ p ∈ W, g p ∈ G ∧ c.toFun (g p) = b.toFun p := fun p hp =>
    ⟨invFunOn_mem hp.2.2, invFunOn_eq hp.2.2⟩
  have hgs : ContDiffOn ℝ ∞ g W := hinv.comp (hs'.mono fun p hp => hp.2.1) fun p hp => hp.2.2
  have hfix : ∀ p ∈ W, ‖p‖ = 1 → g p = p := fun p hp h1 => by
    obtain ⟨x, hx, e⟩ := (hW₁V ⟨p, mem_sphere_zero_iff_norm.2 h1⟩).1 hp.1
    refine hi (hgW p hp).1 (hSG ⟨p, mem_sphere_zero_iff_norm.2 h1⟩).1 ((hgW p hp).2.trans ?_)
    have := hVc hx
    simp only [mem_ofPred_eq, e] at this
    exact this.symm
  have hKW : ∀ x ∈ K, (stereoInv x : R4) ∈ W := fun x hx => by
    refine ⟨(hW₁V _).2 ⟨x, hKV hx, rfl⟩, (hSG _).2, stereoInv x, (hSG _).1, hVc (hKV hx)⟩
  obtain ⟨Θ, hΘ, hΘf, hΘg⟩ := exists_supportedFamily_extending_sphereGerm
    (C := (fun x => (stereoInv x : R4)) '' K) (W := W) (O := univ) (g := g)
    (hK.image (continuous_subtype_val.comp continuous_stereoInv)) hWo (image_subset_iff.2 hKW)
    (image_subset_iff.2 fun x _ => (stereoInv x).2) hgs hfix (by
      rintro _ ⟨x, hx, rfl⟩
      have hp : ‖(stereoInv x : R4)‖ = 1 := norm_eq_of_mem_sphere _
      have hWn := hWo.mem_nhds (hKW x hx)
      have hgd : DifferentiableAt ℝ g (stereoInv x : R4) :=
        (hgs.contDiffAt hWn).differentiableAt (by simp)
      have hgx : g (stereoInv x : R4) = stereoInv x := hfix _ (hKW x hx) hp
      have hcd : DifferentiableAt ℝ c.toFun (g (stereoInv x : R4)) := by
        rw [hgx]
        exact (hs.contDiffAt (isOpen_ball.mem_nhds (hSG _).1)).differentiableAt (by simp)
      have hcomp : (fderiv ℝ c.toFun (stereoInv x : R4)).comp (fderiv ℝ g (stereoInv x : R4)) =
          fderiv ℝ b.toFun (stereoInv x : R4) := by
        have := fderiv_comp (stereoInv x : R4) hcd hgd
        rw [hgx] at this
        rw [← this]
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [hWn] with p hp using (hgW p hp).2
      have hdet : LinearMap.det (fderiv ℝ c.toFun (stereoInv x : R4) : R4 →ₗ[ℝ] R4) *
          LinearMap.det (fderiv ℝ g (stereoInv x : R4) : R4 →ₗ[ℝ] R4) =
          LinearMap.det (fderiv ℝ b.toFun (stereoInv x : R4) : R4 →ₗ[ℝ] R4) := by
        rw [← LinearMap.det_comp, ← hcomp]
        rfl
      rw [← det_eq_inner hp fun v hv => fderiv_eq_of_tangent hp hgd
        (by filter_upwards [hWn] with y hy using hfix y hy) hv]
      have h1 := det_fderiv_pos c hp
      have h2 := det_fderiv_pos b hp
      rw [← hdet] at h2
      exact (mul_pos_iff_of_pos_left h1).1 h2) isOpen_univ (subset_univ _)
  obtain ⟨O, hO, hKO, hOg⟩ := mem_nhdsSet_iff_exists.1 hΘg
  refine ⟨Θ, hΘ, hΘf, O ∩ W, hO.inter hWo, fun x hx => ⟨hKO (mem_image_of_mem _ hx), hKW x hx⟩,
    fun p hp => ?_⟩
  have e : Θ 1 p = g p := hOg hp.1
  rw [e, (hgW p hp.2).2]

/-- On tangent vectors of the sphere the differential of the parametrisation of a ball is that of
its restriction to the sphere. -/
theorem fderiv_congr_of_sphereMap {b c : Ball (Manifold.Orientation.euclidean 4)}
    {p : sphere (0 : R4) 1} (h : c.sphereMap =ᶠ[𝓝 p] b.sphereMap) {u : R4}
    (hu : ⟪(p : R4), u⟫_ℝ = 0) : fderiv ℝ c.toFun p u = fderiv ℝ b.toFun p u := by
  have : Fact (Module.finrank ℝ R4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨z, hz⟩ : u ∈ (mvfderiv (𝓡 3) (Subtype.val : sphere (0 : R4) 1 → R4) p).range := by
    rw [range_mvfderiv_subtypeVal (n := 3) p]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu
  have key : ∀ φ : Ball (Manifold.Orientation.euclidean 4),
      fderiv ℝ φ.toFun p u = mfderiv (𝓡 3) (𝓡 4) φ.sphereMap p z := fun φ => by
    have hd : MDifferentiableAt (𝓡 3) (𝓡 4) (Subtype.val : sphere (0 : R4) 1 → R4) p :=
      (contMDiff_coe_sphere (m := ∞) p).mdifferentiableAt (by simp)
    have e := mfderiv_comp p (φ.mdifferentiableAt_toFun (sphere_subset_closedBall p.2)) hd
    rw [← hz, ← mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun e z).symm
  rw [key, key]
  exact DFunLike.congr_fun (h.mfderiv_eq (I := 𝓡 3) (I' := 𝓡 4)) z

/-- Where a surface crosses the sphere of a ball along a link, it has the positive bases and the
framing of a crossing for every ball with the same parametrisation of the sphere near the link. -/
theorem crossing_of_eventually {S : Surface (𝓡 4) R4}
    {b c : Ball (Manifold.Orientation.euclidean 4)} {K : SphereLink} (h : S.Crosses b K)
    (hc : ∀ p ∈ K.carrier, c.sphereMap =ᶠ[𝓝 p] b.sphereMap) :
    (∀ v ∈ K.tangents, ∃ a : R4, 0 < ⟪a, (v.proj : R4)⟫_ℝ ∧
      ((⟨c.toFun v.proj, mfderiv (𝓡 4) (𝓡 4) c.toFun v.proj a⟩ : TangentBundle (𝓡 4) R4),
        tangentMap (𝓡 3) (𝓡 4) c.sphereMap v) ∈ S.frames) ∧
    tangentMap (𝓡 3) (𝓡 4) c.sphereMap '' K.framing ⊆ S.normal := by
  have ht : ∀ v : TangentBundle (𝓡 3) (sphere (0 : R4) 1), v.proj ∈ K.carrier →
      tangentMap (𝓡 3) (𝓡 4) c.sphereMap v = tangentMap (𝓡 3) (𝓡 4) b.sphereMap v := fun v hv =>
    Bundle.TotalSpace.ext (hc _ hv).eq_of_nhds (heq_of_eq
      (DFunLike.congr_fun ((hc _ hv).mfderiv_eq (I := 𝓡 3) (I' := 𝓡 4)) v.2))
  refine ⟨fun v hv => ?_, ?_⟩
  · have hvK : v.proj ∈ K.carrier := mem_image_of_mem _ hv
    obtain ⟨a, ha, hf⟩ := h.2.1 v hv
    obtain ⟨p, hp⟩ : ∃ p : R4, p = (v.proj : sphere (0 : R4) 1) := ⟨_, rfl⟩
    have hp1 : ‖p‖ = 1 := hp ▸ norm_eq_of_mem_sphere _
    have hB := det_fderiv_pos b hp1
    have hC := det_fderiv_pos c hp1
    obtain ⟨C, hCe⟩ : ∃ C : R4 ≃L[ℝ] R4, (C : R4 →L[ℝ] R4) = fderiv ℝ c.toFun p :=
      ⟨(LinearMap.equivOfDetNeZero _ hC.ne').toContinuousLinearEquiv, by ext1 w; rfl⟩
    have hCw : ∀ w, C w = fderiv ℝ c.toFun p w := fun w => DFunLike.congr_fun hCe w
    have hA : ∀ w, ⟪p, w⟫_ℝ = 0 →
        ((C.symm : R4 →L[ℝ] R4).comp (fderiv ℝ b.toFun p)) w = w := fun w hw => by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_eq, hCw, hp]
      rw [hp] at hw
      exact (fderiv_congr_of_sphereMap (hc _ hvK) hw).symm
    have hdet := det_eq_inner hp1 hA
    have hpos : 0 < ⟪p, ((C.symm : R4 →L[ℝ] R4).comp (fderiv ℝ b.toFun p)) p⟫_ℝ := by
      rw [← hdet]
      have h1 : LinearMap.det ((C : R4 →L[ℝ] R4) : R4 →ₗ[ℝ] R4) *
          LinearMap.det (((C.symm : R4 →L[ℝ] R4).comp (fderiv ℝ b.toFun p)) : R4 →ₗ[ℝ] R4) =
          LinearMap.det (fderiv ℝ b.toFun p : R4 →ₗ[ℝ] R4) := by
        rw [← LinearMap.det_comp]
        congr 1
        ext1 w
        simp
      rw [hCe] at h1
      rw [← h1] at hB
      exact (mul_pos_iff_of_pos_left hC).1 hB
    refine ⟨C.symm (fderiv ℝ b.toFun p a), ?_, ?_⟩
    · have hdec : C.symm (fderiv ℝ b.toFun p a) =
          (a - ⟪p, a⟫_ℝ • p) + ⟪p, a⟫_ℝ • C.symm (fderiv ℝ b.toFun p p) := by
        have h1 := hA (a - ⟪p, a⟫_ℝ • p) (by
          rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hp1]; ring)
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, map_sub,
          map_smul] at h1
        rw [← h1]
        abel
      rw [← hp] at ha ⊢
      rw [real_inner_comm] at ha ⊢
      rw [hdec, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hp1]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hpos
      have := mul_pos ha hpos
      linarith
    · rw [ht v hvK]
      have e1 : c.toFun (v.proj : R4) = b.toFun (v.proj : R4) := (hc _ hvK).eq_of_nhds
      have e2 : mfderiv (𝓡 4) (𝓡 4) c.toFun (v.proj : R4) (C.symm (fderiv ℝ b.toFun p a)) =
          mfderiv (𝓡 4) (𝓡 4) b.toFun (v.proj : R4) a := by
        rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, ← hp]
        exact (hCw _).symm.trans (C.apply_symm_apply _)
      have e3 : (⟨c.toFun (v.proj : R4),
          mfderiv (𝓡 4) (𝓡 4) c.toFun (v.proj : R4) (C.symm (fderiv ℝ b.toFun p a))⟩ :
            TangentBundle (𝓡 4) R4) =
          ⟨b.toFun (v.proj : R4), mfderiv (𝓡 4) (𝓡 4) b.toFun (v.proj : R4) a⟩ :=
        Bundle.TotalSpace.ext e1 (heq_of_eq e2)
      rw [e3]
      exact hf
  · rintro _ ⟨v, hv, rfl⟩
    rw [ht v (K.proj_mem_carrier_of_mem_framing hv)]
    exact h.2.2 (mem_image_of_mem _ hv)

/-- A surface that crosses the sphere of a ball along a link crosses the sphere of every ball with
the same parametrisation of the sphere near the link. -/
theorem crosses_of_eventually {S : Surface (𝓡 4) R4} {b c : Ball (Manifold.Orientation.euclidean 4)}
    {K : SphereLink} (h : S.Crosses b K)
    (hc : ∀ p ∈ K.carrier, c.sphereMap =ᶠ[𝓝 p] b.sphereMap)
    (hS : S.carrier ∩ range c.sphereMap = c.sphereMap '' K.carrier) : S.Crosses c K :=
  ⟨hS, crossing_of_eventually h hc⟩

end FurtherTheory.TreeChart

end
