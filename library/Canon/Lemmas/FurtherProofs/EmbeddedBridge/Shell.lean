/-
A shell around an embedded sphere in which a curve that crosses the sphere is a ray.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Canon.InstantonFloer.Webs.Web
import Canon.Lemmas.GaugeAnalysis.WebAtlas.LocalDiffeo
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.RadialCollar
import Canon.Lemmas.Schoenflies.SmoothShell

/-!
# A shell around an embedded sphere, adapted to a crossing curve

An embedded sphere has a collar in which a curve that crosses the sphere once runs along a ray.
The collar is the sum of the embedding, extended along rays, and of a transverse field that near
the crossing is replaced by the curve.

## Main results

* `FurtherProofs.EmbeddedBridge.exists_shell`: the collar of a sphere and a curve.
* `FurtherProofs.EmbeddedBridge.exists_adapted_shell`: the thin shell around a sphere that a
  closed set crosses once.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric GaugeAnalysis.WebAtlas

noncomputable section

namespace FurtherProofs.EmbeddedBridge

/-- The extension of a map of the unit sphere to space that is constant along rays. -/
def radial (f : sphere (0 : E3) 1 → E3) (y : E3) : E3 := f (Schoenflies.sphereRetraction 2 y)

variable {f : sphere (0 : E3) 1 → E3}

/-- It extends the map. -/
theorem radial_coe (s : sphere (0 : E3) 1) : radial f s = f s := by
  rw [radial, Schoenflies.sphereRetraction_coe]

/-- It is constant along rays. -/
theorem radial_smul {t : ℝ} (ht : 0 < t) (y : E3) : radial f (t • y) = radial f y := by
  rw [radial, Schoenflies.sphereRetraction_smul ht, radial]

/-- It is smooth off the origin. -/
theorem contDiffAt_radial (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) {y : E3} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ (radial f) y :=
  contMDiffAt_iff_contDiffAt.1
    ((hf.contMDiffAt (x := Schoenflies.sphereRetraction 2 y)).comp y
      (Manifold.contMDiffAt_sphereRetraction hy))

/-- The points of the unit sphere are not the origin. -/
theorem ne_zero_of_mem {x : E3} (hx : x ∈ sphere (0 : E3) 1) : x ≠ 0 := by
  rintro rfl
  simp at hx

/-- Along the rays the derivative vanishes. -/
theorem fderiv_radial_self (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) {x : E3} (hx : x ≠ 0) :
    fderiv ℝ (radial f) x x = 0 := by
  have hd : HasFDerivAt (radial f) (fderiv ℝ (radial f) x) ((1 : ℝ) • x) := by
    rw [one_smul]
    exact ((contDiffAt_radial hf hx).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  refine (hd.comp_hasDerivAt 1 hline).unique
    ((hasDerivAt_const (1 : ℝ) (radial f x)).congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  exact radial_smul ht x

/-- The derivative of the extension at a point of the sphere is that of the map, applied to a
tangent vector that vanishes along the ray alone. -/
theorem exists_mfderiv_eq (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (s : sphere (0 : E3) 1) (w : E3) :
    ∃ u : TangentSpace (𝓡 2) s, mfderiv (𝓡 2) (𝓡 3) f s u = fderiv ℝ (radial f) s w ∧
      (u = 0 → w = inner ℝ (s : E3) w • (s : E3)) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hs0 := ne_zero_of_mem s.2
  suffices h : ∀ s', Schoenflies.sphereRetraction 2 (s : E3) = s' →
      ∃ u : TangentSpace (𝓡 2) s', mfderiv (𝓡 2) (𝓡 3) f s' u = fderiv ℝ (radial f) s w ∧
        (u = 0 → w = inner ℝ (s : E3) w • (s : E3)) from h s (Schoenflies.sphereRetraction_coe s)
  rintro _ rfl
  have hr : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 2) (Schoenflies.sphereRetraction 2) (s : E3) :=
    (Manifold.contMDiffAt_sphereRetraction hs0).mdifferentiableAt (by simp)
  refine ⟨mfderiv 𝓘(ℝ, E3) (𝓡 2) (Schoenflies.sphereRetraction 2) (s : E3) w, ?_, fun h0 => ?_⟩
  · rw [← mfderiv_eq_fderiv]
    exact (DFunLike.congr_fun (mfderiv_comp (s : E3) ((hf _).mdifferentiableAt (by simp)) hr)
      w).symm
  · have hc := mfderiv_comp (s : E3) ((contMDiff_coe_sphere (n := 2) (m := 1)
      (E := E3)).mdifferentiableAt (by simp)) hr
    have hev : (Subtype.val ∘ Schoenflies.sphereRetraction 2) =ᶠ[𝓝 (s : E3)]
        fun y : E3 => ‖y‖⁻¹ • y := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs0] with y hy
      exact Schoenflies.coe_sphereRetraction hy
    rw [mfderiv_eq_fderiv, hev.fderiv_eq, (Schoenflies.hasFDerivAt_inv_norm_smul
      (mem_sphere_zero_iff_norm.1 s.2)).fderiv] at hc
    have h1 := DFunLike.congr_fun hc w
    have e : (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (s : E3)).smulRight (s : E3)) w =
        w - inner ℝ (s : E3) w • (s : E3) := by simp
    refine sub_eq_zero.1 (e.symm.trans (h1.trans ?_))
    change (mfderiv (𝓡 2) 𝓘(ℝ, E3) Subtype.val (Schoenflies.sphereRetraction 2 (s : E3)))
      (mfderiv 𝓘(ℝ, E3) (𝓡 2) (Schoenflies.sphereRetraction 2) (s : E3) w) = 0
    rw [h0, map_zero]

/-- The cofactor field is normal to the image of the derivative. -/
theorem inner_cofactorField {g : E3 → E3} {x : E3} (hx : x ≠ 0) (hgx : fderiv ℝ g x x = 0)
    (w : E3) : inner ℝ (Schoenflies.cofactorField g x) (fderiv ℝ g x w) = 0 := by
  rw [Schoenflies.inner_eq_dotProduct, Schoenflies.ofLp_apply_eq_mulVec]
  refine Schoenflies.adjugate_transpose_mulVec_dotProduct_mulVec
    (Matrix.exists_mulVec_eq_zero_iff.1
      ⟨WithLp.ofLp x, fun h => hx ((WithLp.ofLp_eq_zero 2).1 h), ?_⟩) _ _
  rw [← Schoenflies.ofLp_apply_eq_mulVec, hgx]
  rfl

/-- The points at which a map is a local diffeomorphism form an open set. -/
theorem isOpen_setOf_isDiffeoAt (g : E3 → E3) : IsOpen {y | IsDiffeoAt g y} :=
  isOpen_iff_mem_nhds.2 fun _ hy => by
    obtain ⟨e, -, hye, he, -⟩ := IsDiffeoAt.exists_chart hy
    exact mem_of_superset (e.open_source.mem_nhds hye) he

/-- **A shell around an embedded sphere, adapted to a crossing curve.**  Let `f` be an embedding of
the unit sphere in space and `c` a curve that crosses its image at the time zero at the point `f x`.
Then `f` extends to a diffeomorphism of a neighbourhood of the sphere onto an open set that carries
the ray through `x` near `x` to the curve. -/
theorem exists_shell (hf : ContMDiff (𝓡 2) (𝓡 3) ∞ f) (hinj : Function.Injective f)
    (himm : ∀ s, Function.Injective (mfderiv (𝓡 2) (𝓡 3) f s)) (x : sphere (0 : E3) 1)
    {c : ℝ → E3} (hc : ∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ c t) (hc0 : c 0 = f x)
    (hcross : ∀ u, mfderiv (𝓡 2) (𝓡 3) f x u ≠ deriv c 0) :
    ∃ (V : Set E3) (Φ : E3 → E3), IsOpen V ∧ sphere (0 : E3) 1 ⊆ V ∧ InjOn Φ V ∧
      (∀ y ∈ V, IsDiffeoAt Φ y) ∧ (∀ s : sphere (0 : E3) 1, Φ s = f s) ∧
        ∀ᶠ r in 𝓝 (1 : ℝ), Φ (r • (x : E3)) = c ((r ^ 2 - 1) / 2) := by
  classical
  set F := radial f
  set ν := Schoenflies.cofactorField F
  set u := deriv c 0
  set τ : E3 → ℝ := fun y => (‖y‖ ^ 2 - 1) / 2
  have hF : ContDiffOn ℝ ∞ F {0}ᶜ := fun y hy => (contDiffAt_radial hf hy).contDiffWithinAt
  have hν : ContDiffOn ℝ ∞ ν {0}ᶜ :=
    Schoenflies.contDiffOn_cofactorField_top isOpen_compl_singleton hF
  have hself : ∀ s : sphere (0 : E3) 1, fderiv ℝ F s s = 0 := fun s =>
    fderiv_radial_self hf (ne_zero_of_mem s.2)
  have hker : ∀ (s : sphere (0 : E3) 1) (w : E3), fderiv ℝ F s w = 0 → inner ℝ (s : E3) w = 0 →
      w = 0 := fun s w hw hsw => by
    obtain ⟨a, ha, ha'⟩ := exists_mfderiv_eq hf s w
    have := ha' (himm s ((ha.trans hw).trans (map_zero _).symm))
    rwa [hsw, zero_smul] at this
  have hν0 : ∀ s : sphere (0 : E3) 1, ν s ≠ 0 := fun s h => by
    have hs0 := ne_zero_of_mem s.2
    refine hs0 (Schoenflies.eq_zero_of_fderiv_add_inner_smul_cofactorField hs0 (hself s) (hker s)
      (w := (s : E3)) ?_)
    rw [hself s, show Schoenflies.cofactorField F s = 0 from h, smul_zero, add_zero]
  have hx0 := ne_zero_of_mem x.2
  have hνu : inner ℝ (ν x) u ≠ 0 := by
    set T : E3 →L[ℝ] E3 := fderiv ℝ F x + (innerSL ℝ (x : E3)).smulRight u
    have hT : ∀ w, T w = fderiv ℝ F x w + inner ℝ (x : E3) w • u := fun w => by simp [T]
    have hTinj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun w hw => by
      rw [hT] at hw
      have h0 : inner ℝ (x : E3) w = 0 := by
        by_contra h0
        obtain ⟨a, ha, -⟩ := exists_mfderiv_eq hf x (-(inner ℝ (x : E3) w)⁻¹ • w)
        refine hcross a (ha.trans ?_)
        rw [map_smul, eq_neg_of_add_eq_zero_left hw, smul_neg, neg_smul, neg_neg, smul_smul,
          inv_mul_cancel₀ h0, one_smul]
      rw [h0, zero_smul, add_zero] at hw
      exact hker x w hw h0
    obtain ⟨w, hw⟩ := (bijective_of_injective hTinj).2 (ν x)
    intro h0
    refine hν0 x (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    nth_rw 2 [← hw]
    rw [hT, inner_add_right, inner_cofactorField hx0 (hself x), inner_smul_right, h0, mul_zero,
      add_zero]
  -- the field along the sphere, equal to the velocity of the curve near the crossing
  obtain ⟨σ, hσ, hσu⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 < σ * inner ℝ (ν x) u := by
    rcases lt_or_gt_of_ne hνu with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  have hνc : ContinuousAt (fun y => σ * inner ℝ (ν y) u) (x : E3) :=
    continuousAt_const.mul ((hν.contDiffAt
      (isOpen_compl_singleton.mem_nhds hx0)).continuousAt.inner continuousAt_const)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hνc.eventually (lt_mem_nhds hσu))
  let β : ContDiffBump (x : E3) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  set X : E3 → E3 := fun y => ((1 - β y) * σ) • ν y + β y • u
  have hX : ∀ s : sphere (0 : E3) 1, inner ℝ (ν s) (X s) ≠ 0 := fun s h => by
    have h1 : 0 < inner ℝ (ν s) (ν s) := real_inner_self_pos.2 (hν0 s)
    have h2 : σ * inner ℝ (ν s) (X s) =
        (1 - β s) * inner ℝ (ν s) (ν s) + β s * (σ * inner ℝ (ν s) u) := by
      simp only [X, inner_add_right, inner_smul_right]
      linear_combination (1 - β s) * inner ℝ (ν s) (ν s) * hσ
    rw [h, mul_zero] at h2
    by_cases hs : (s : E3) ∈ ball (x : E3) δ
    · have h3 := hball _ hs
      have h4 := β.nonneg' (s : E3)
      have h5 := β.le_one (x := (s : E3))
      rcases h5.lt_or_eq with h5 | h5
      · nlinarith [mul_pos (sub_pos.2 h5) h1, mul_nonneg h4 h3.le]
      · rw [h5] at h2
        linarith
    · rw [β.zero_of_le_dist (not_lt.1 hs)] at h2
      linarith
  set Φ : E3 → E3 := fun y =>
    F y + (τ y * ((1 - β y) * σ)) • ν y + β y • (c (τ y) - c 0)
  have hτ : ContDiff ℝ ∞ τ := ((contDiff_norm_sq ℝ).sub contDiff_const).div_const 2
  have hτ0 : ∀ s : sphere (0 : E3) 1, τ s = 0 := fun s => by simp [τ]
  have hΦs : ∀ s : sphere (0 : E3) 1, Φ s = f s := fun s => by
    simp only [Φ, hτ0, zero_mul, zero_smul, sub_self, smul_zero, add_zero, F, radial_coe]
  have hsm : ∀ s : sphere (0 : E3) 1, SmoothNear Φ s := fun s => by
    have hτs : Tendsto τ (𝓝 (s : E3)) (𝓝 0) := hτ0 s ▸ hτ.continuous.continuousAt.tendsto
    filter_upwards [isOpen_compl_singleton.mem_nhds (ne_zero_of_mem s.2), hτs.eventually hc]
      with y hy hcy
    exact ((contDiffAt_radial hf hy).add ((hτ.contDiffAt.mul ((contDiffAt_const.sub
      β.contDiffAt).mul contDiffAt_const)).smul (hν.contDiffAt
        (isOpen_compl_singleton.mem_nhds hy)))).add
          (β.contDiffAt.smul ((hcy.comp y hτ.contDiffAt).sub contDiffAt_const))
  have hd : ∀ s : sphere (0 : E3) 1,
      HasFDerivAt Φ (fderiv ℝ F s + (innerSL ℝ (s : E3)).smulRight (X s)) s := fun s => by
    have h1 : HasFDerivAt F (fderiv ℝ F s) s :=
      ((contDiffAt_radial hf (ne_zero_of_mem s.2)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt τ (innerSL ℝ (s : E3)) s := by
      have h := ((hasStrictFDerivAt_norm_sq (s : E3)).hasFDerivAt.sub_const 1).const_mul (1 / 2 : ℝ)
      refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
      · simp only [τ]
        ring
      · ext w
        simp
    have hβ : HasFDerivAt β (fderiv ℝ β s) s :=
      ((β.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt
    have hνs : HasFDerivAt ν (fderiv ℝ ν s) s := ((hν.contDiffAt (isOpen_compl_singleton.mem_nhds
      (ne_zero_of_mem s.2))).differentiableAt (by simp)).hasFDerivAt
    have hcs : HasFDerivAt c (fderiv ℝ c 0) (τ s) := by
      rw [hτ0]
      exact (hc.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h3 := (h2.mul ((hβ.const_sub 1).mul_const σ)).smul hνs
    have h4 := hβ.smul ((hcs.comp (s : E3) h2).sub_const (c 0))
    refine ((h1.add h3).add h4).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    have hw : fderiv ℝ c 0 (inner ℝ (s : E3) w) = inner ℝ (s : E3) w • u := by
      rw [show u = fderiv ℝ c 0 1 from fderiv_apply_one_eq_deriv.symm, ← map_smul, smul_eq_mul,
        mul_one]
    simp [hτ0, X, hw, add_assoc, smul_smul, mul_comm]
  -- it is a local diffeomorphism along the sphere, so near it
  have hdiffeo : ∀ s : sphere (0 : E3) 1, IsDiffeoAt Φ s := fun s => by
    refine ⟨hsm s, bijective_of_injective ((injective_iff_map_eq_zero _).2 fun w hw => ?_)⟩
    rw [(hd s).fderiv] at hw
    have hw' : fderiv ℝ F s w + inner ℝ (s : E3) w • X s = 0 := by simpa using hw
    have h0 := congrArg (inner ℝ (ν s)) hw'
    rw [inner_add_right, inner_cofactorField (ne_zero_of_mem s.2) (hself s), inner_smul_right,
      zero_add, inner_zero_right] at h0
    have h1 := (mul_eq_zero.1 h0).resolve_right (hX s)
    rw [h1, zero_smul, add_zero] at hw'
    exact hker s w hw' h1
  have hinjS : InjOn Φ (sphere (0 : E3) 1) := fun y hy z hz h => by
    have := (hΦs ⟨y, hy⟩).symm.trans (h.trans (hΦs ⟨z, hz⟩))
    exact congrArg Subtype.val (hinj this)
  obtain ⟨t, ht, hSt, htinj⟩ := hinjS.exists_isOpen_superset (isCompact_sphere 0 1)
    (fun y hy => (hdiffeo ⟨y, hy⟩).differentiableAt.continuousAt)
    (fun y hy => (hdiffeo ⟨y, hy⟩).injOn_nhds)
  refine ⟨t ∩ {y | IsDiffeoAt Φ y}, Φ, ht.inter (isOpen_setOf_isDiffeoAt Φ),
    fun y hy => ⟨hSt hy, hdiffeo ⟨y, hy⟩⟩, htinj.mono inter_subset_left, fun y hy => hy.2, hΦs, ?_⟩
  have hray : Tendsto (fun r : ℝ => r • (x : E3)) (𝓝 1) (𝓝 (x : E3)) := by
    have : Continuous fun r : ℝ => r • (x : E3) := by fun_prop
    simpa using this.tendsto 1
  filter_upwards [hray.eventually β.eventuallyEq_one, lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)]
    with r hr hr0
  have hτr : τ (r • (x : E3)) = (r ^ 2 - 1) / 2 := by simp [τ, norm_smul]
  simp only [Φ, hr, Pi.one_apply, sub_self, zero_mul, mul_zero, zero_smul, add_zero, one_smul, hτr,
    hc0]
  rw [show F (r • (x : E3)) = f x from (radial_smul hr0 _).trans (radial_coe x)]
  exact add_sub_cancel _ _

/-- A set that looks like a line at a point is a smooth curve there, and every tangent vector is a
multiple of its velocity. -/
theorem exists_curve {K : Set E3} {p v : E3}
    (h : InstantonWeb.HasLocalModel K p {x | x 1 = 0 ∧ x 2 = 0}) (hv : v ∈ tangentConeAt ℝ K p) :
    ∃ (c : ℝ → E3) (g : E3 → ℝ), (∀ᶠ t in 𝓝 0, ContDiffAt ℝ ∞ c t) ∧ c 0 = p ∧
      (∃ a : ℝ, a • deriv c 0 = v) ∧ (∀ᶠ t in 𝓝 0, c t ∈ K) ∧ ContinuousAt g p ∧ g p = 0 ∧
        ∀ᶠ y in 𝓝 p, y ∈ K → c (g y) = y := by
  obtain ⟨φ, hp, hp0, hφ, hφs, hK⟩ := h
  set e : E3 := EuclideanSpace.single 0 1
  have h0 : (0 : E3) ∈ φ.target := hp0 ▸ φ.map_source hp
  have hs0 : φ.symm 0 = p := by rw [← hp0, φ.left_inv hp]
  have hline : Tendsto (fun t : ℝ => t • e) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => t • e := by fun_prop
    simpa using this.tendsto 0
  have hmem : ∀ᶠ t : ℝ in 𝓝 0, t • e ∈ φ.target := hline.eventually (φ.open_target.mem_nhds h0)
  have hcd : ∀ t : ℝ, t • e ∈ φ.target → ContDiffAt ℝ ∞ (fun t : ℝ => φ.symm (t • e)) t :=
    fun t ht => (hφs.contDiffAt (φ.open_target.mem_nhds ht)).comp t
      (contDiff_id.smul contDiff_const).contDiffAt
  have hdir : ∀ y ∈ φ.source, y ∈ K → φ y = φ y 0 • e := fun y hy hyK => by
    obtain ⟨h1, h2⟩ := (hK y hy).1 hyK
    ext k
    fin_cases k <;> simp [e, h1, h2]
  refine ⟨fun t => φ.symm (t • e), fun y => φ y 0, hmem.mono hcd, by simp [hs0], ?_,
    hmem.mono fun t ht => ?_, (PiLp.continuous_apply 2 _ 0).continuousAt.comp (φ.continuousAt hp),
    by simp [hp0], ?_⟩
  · set L := fderiv ℝ φ p
    have hL : HasFDerivAt φ L p :=
      ((hφ.contDiffAt (φ.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hS : HasFDerivAt φ.symm (fderiv ℝ φ.symm 0) (φ p) := by
      rw [hp0]
      exact ((hφs.contDiffAt (φ.open_target.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
    have hv' : v ∈ tangentConeAt ℝ (K ∩ φ.source) p := by
      refine tangentConeAt_mono_nhds (le_inf nhdsWithin_le_nhds ?_) hv
      refine le_principal_iff.2 (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hp)))
    have key : ∀ k : Fin 3, k ≠ 0 → L v k = 0 := fun k hk => by
      have hd : HasFDerivWithinAt (fun y => φ y k) ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).comp L)
          (K ∩ φ.source) p :=
        ((EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt.comp p hL).hasFDerivWithinAt
      have hsub : (fun y => φ y k) '' (K ∩ φ.source) ⊆ {0} := by
        rintro _ ⟨y, ⟨hyK, hys⟩, rfl⟩
        have h1 := congrArg (fun z : E3 => z k) (hdir y hys hyK)
        simpa [e, hk] using h1
      refine tangentConeAt_subset_zero (fun hacc => ?_)
        (tangentConeAt_mono hsub (hd.mapsTo_tangent_cone hv'))
      obtain ⟨y, ⟨-, rfl⟩, hy⟩ := accPt_iff_nhds.1 hacc univ Filter.univ_mem
      exact hy (by simp [hp0])
    refine ⟨L v 0, ?_⟩
    have hd : HasDerivAt (fun t : ℝ => φ.symm (t • e)) (fderiv ℝ φ.symm 0 e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • e) e 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const e
      refine HasFDerivAt.comp_hasDerivAt 0 ?_ h1
      rw [zero_smul, ← hp0]
      exact hp0 ▸ hS
    have hLv : L v = L v 0 • e := by
      ext k
      by_cases hk : k = 0
      · subst hk; simp [e]
      · simp [e, hk, key k hk]
    have hid := (hS.comp p hL).unique ((hasFDerivAt_id p).congr_of_eventuallyEq
      (show φ.symm ∘ φ =ᶠ[𝓝 p] id from (φ.eventually_left_inverse hp)))
    rw [hd.deriv, ← map_smul, ← hLv]
    exact DFunLike.congr_fun hid v
  · rw [hK _ (φ.map_target ht), φ.right_inv ht]
    simp [e]
  · filter_upwards [φ.open_source.mem_nhds hp] with y hy hyK
    rw [← hdir y hy hyK, φ.left_inv hy]

/-- The open shell of width `δ` around the unit sphere. -/
def shell (δ : ℝ) : Set E3 := {y | |‖y‖ - 1| < δ}

/-- A thin shell lies in any neighbourhood of the sphere. -/
theorem shell_subset_cthickening {δ : ℝ} (hδ : δ < 1) :
    shell δ ⊆ cthickening δ (sphere (0 : E3) 1) := fun y hy => by
  have hy' : |‖y‖ - 1| < δ := hy
  have hy0 : 0 < ‖y‖ := by linarith [(abs_lt.1 hy').1]
  refine mem_cthickening_of_dist_le y (‖y‖⁻¹ • y) δ _ ?_ ?_
  · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  · rw [dist_eq_norm, show y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y by rw [sub_smul, one_smul], norm_smul,
      Real.norm_eq_abs, ← abs_of_pos hy0, ← abs_mul, abs_of_pos hy0, sub_mul, one_mul,
      inv_mul_cancel₀ hy0.ne']
    exact hy'.le

/-- **The shell around a sphere that a set crosses once.**  If a closed set meets an embedded
sphere in one point, at which it is a smooth curve that crosses the sphere, then a thin shell
around the sphere has coordinates in which the set is a ray. -/
theorem exists_adapted_shell {K : Set E3} (hKc : IsClosed K)
    (hf : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f) {x : sphere (0 : E3) 1}
    (hK : range f ∩ K = {f x}) (hline : InstantonWeb.HasLocalModel K (f x) {x | x 1 = 0 ∧ x 2 = 0})
    {v : E3} (hv : v ∈ tangentConeAt ℝ K (f x))
    (hcross : ¬ ∃ w : TangentSpace (𝓡 2) x, mfderiv (𝓡 2) (𝓡 3) f x w = v) :
    ∃ (δ : ℝ) (Φ : E3 → E3), 0 < δ ∧ δ < 1 ∧ InjOn Φ (shell δ) ∧ (∀ y ∈ shell δ, IsDiffeoAt Φ y) ∧
      (∀ s : sphere (0 : E3) 1, Φ s = f s) ∧ (∀ y ∈ shell δ, Φ y ∈ K ↔ y = ‖y‖ • (x : E3)) ∧
        Bornology.IsBounded (Φ '' shell δ) := by
  obtain ⟨c, g, hc, hc0, ⟨a, ha⟩, hcK, hg, hg0, hcg⟩ := exists_curve hline hv
  obtain ⟨V, Φ, hV, hSV, hinj, hdiff, hΦ, hray⟩ := exists_shell hf.contMDiff
    hf.isEmbedding.injective
    (fun s => Manifold.IsImmersion.injective_mfderiv (by decide) hf.isImmersion s) x hc hc0
    (fun u hu => hcross ⟨a • u, (map_smul _ a u).trans ((congrArg (a • ·) hu).trans ha)⟩)
  have honly : ∀ s : sphere (0 : E3) 1, f s ∈ K → s = x := fun s hs =>
    hf.isEmbedding.injective (hK.le ⟨mem_range_self s, hs⟩)
  have hΦc : ∀ s : sphere (0 : E3) 1, ContinuousAt Φ s := fun s =>
    (hdiff s (hSV s.2)).differentiableAt.continuousAt
  have hmem : ∀ s : sphere (0 : E3) 1, ∀ᶠ y in 𝓝 (s : E3), Φ y ∈ K ↔ y = ‖y‖ • (x : E3) := by
    intro s
    by_cases hs : s = x
    · subst hs
      have hn : Tendsto (fun y : E3 => ‖y‖) (𝓝 (s : E3)) (𝓝 1) := by
        simpa using (continuous_norm (E := E3)).tendsto (s : E3)
      have hτ : Tendsto (fun r : ℝ => (r ^ 2 - 1) / 2) (𝓝 1) (𝓝 0) := by
        have : Continuous fun r : ℝ => (r ^ 2 - 1) / 2 := by fun_prop
        simpa using this.tendsto 1
      have hgs : Tendsto (fun y => g (Φ y)) (𝓝 (s : E3)) (𝓝 0) := by
        have h1 : Tendsto Φ (𝓝 (s : E3)) (𝓝 (f s)) := hΦ s ▸ (hΦc s).tendsto
        exact hg0 ▸ hg.tendsto.comp h1
      have hsq : Tendsto (fun t : ℝ => √(1 + 2 * t)) (𝓝 0) (𝓝 1) := by
        have : Continuous fun t : ℝ => √(1 + 2 * t) := by fun_prop
        simpa using this.tendsto 0
      have hsV : ∀ᶠ r : ℝ in 𝓝 1, r • (s : E3) ∈ V := by
        have : Continuous fun r : ℝ => r • (s : E3) := by fun_prop
        exact this.continuousAt.preimage_mem_nhds (hV.mem_nhds (by simpa using hSV s.2))
      filter_upwards [hn.eventually hray, (hτ.comp hn).eventually hcK,
        (hsq.comp hgs).eventually hray, (hsq.comp hgs).eventually hsV,
        hgs.eventually (lt_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)),
        hV.mem_nhds (hSV s.2), (hΦ s ▸ (hΦc s).tendsto).eventually hcg] with y h1 h2 h3 h4 h5 h6 h7
      constructor
      · intro hyK
        simp only [Function.comp_apply] at h3 h4
        have h8 := h7 hyK
        rw [Real.sq_sqrt (by linarith), show (1 + 2 * g (Φ y) - 1) / 2 = g (Φ y) by ring, h8] at h3
        have h9 := hinj h4 h6 h3
        rw [← h9, norm_smul, mem_sphere_zero_iff_norm.1 s.2, mul_one,
          Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      · intro hy
        rw [hy, h1]
        exact h2
    · have h1 : ∀ᶠ y in 𝓝 (s : E3), Φ y ∉ K :=
        (hΦc s).preimage_mem_nhds (hKc.isOpen_compl.mem_nhds (by
          rw [hΦ]; exact fun h => hs (honly s h)))
      have h2 : ∀ᶠ y in 𝓝 (s : E3), y ≠ ‖y‖ • (x : E3) := by
        have : IsClosed {y : E3 | y = ‖y‖ • (x : E3)} :=
          isClosed_eq continuous_id (by fun_prop)
        refine this.isOpen_compl.mem_nhds fun h => hs (Subtype.ext ?_)
        have h3 : (s : E3) = ‖(s : E3)‖ • (x : E3) := h
        rwa [mem_sphere_zero_iff_norm.1 s.2, one_smul] at h3
      filter_upwards [h1, h2] with y hy hy' using iff_of_false hy hy'
  obtain ⟨δ, hδ, hδV⟩ := (isCompact_sphere (0 : E3) 1).exists_cthickening_subset_open
    (hV.inter isOpen_interior) fun y hy =>
      ⟨hSV hy, mem_interior_iff_mem_nhds.2 (hmem ⟨y, hy⟩)⟩
  have hδ' : min δ (1 / 2) ≤ δ := min_le_left _ _
  have hlt : min δ (1 / 2) < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hsub : shell (min δ (1 / 2)) ⊆ cthickening δ (sphere (0 : E3) 1) :=
    (shell_subset_cthickening hlt).trans (cthickening_mono hδ' _)
  refine ⟨min δ (1 / 2), Φ, lt_min hδ (by norm_num), hlt, hinj.mono fun y hy => (hδV (hsub hy)).1,
    fun y hy => hdiff y (hδV (hsub hy)).1, hΦ, fun y hy =>
      interior_subset (s := {y | Φ y ∈ K ↔ y = ‖y‖ • (x : E3)}) (hδV (hsub hy)).2, ?_⟩
  refine IsCompact.isBounded ?_ |>.subset (image_mono hsub)
  exact (isCompact_sphere (0 : E3) 1).cthickening.image_of_continuousOn fun y hy =>
    (hdiff y (hδV hy).1).differentiableAt.continuousAt.continuousWithinAt

end FurtherProofs.EmbeddedBridge

end
