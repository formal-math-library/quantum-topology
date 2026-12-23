/-
Germs of maps of four-space along the unit sphere.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.BallIsotopyExtension
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Germs along the unit sphere

Maps that are smooth on one side of the unit sphere of `ℝ⁴` extend smoothly across it, and a germ
of a diffeomorphism along the sphere that fixes it pointwise and keeps its two sides is, near the
sphere, the last stage of an isotopy supported in a thin shell.  This is the uniqueness of collars
in the coordinates of a ball.

## Main results

* `FloerLinks.LinkedBall.exists_contDiff_eqOn_closedBall`: extension from the closed ball.
* `FloerLinks.LinkedBall.exists_contDiff_eventually_eq_inner`,
  `FloerLinks.LinkedBall.exists_contDiff_eventually_eq_outer`: extension across the sphere.
* `FloerLinks.LinkedBall.exists_openPartialHomeomorph_of_compact`: the inverse function
  theorem on a neighbourhood of a compact set.
* `FloerLinks.LinkedBall.inner_fderiv_self_pos`,
  `FloerLinks.LinkedBall.inner_fderiv_self_pos_of_outer`: a map that keeps the sphere and one of
  its sides has positive radial derivative.
* `FloerLinks.LinkedBall.exists_supportedFamily_sphereGerm`: the isotopy.
-/

open Set Metric Function Filter
open scoped ContDiff Topology Manifold RealInnerProductSpace

noncomputable section

namespace FloerLinks.LinkedBall

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A map smooth on the closed ball, up to the sphere, extends to a smooth map of the space. -/
theorem exists_contDiff_eqOn_closedBall {f : E4 → E4}
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) :
    ∃ g : E4 → E4, ContDiff ℝ ∞ g ∧ EqOn g f (closedBall 0 1) := by
  obtain ⟨g, hg, hgf⟩ := Manifold.exists_contDiff_eqOn_univ_prod_closedBall
    (f := fun q : ℝ × E4 => f q.2) (hf.comp contDiffOn_snd fun q hq => hq.2)
  exact ⟨fun x => g (0, x), hg.comp (contDiff_const.prodMk contDiff_id),
    fun x hx => hgf (mk_mem_prod (mem_univ _) hx)⟩

/-- A map smooth on a shell inside the sphere, up to the sphere, agrees near the sphere on that
side with a smooth map of the space. -/
theorem exists_contDiff_eventually_eq_inner {f : E4 → E4} {a : ℝ} (ha : a < 1)
    (hf : ContDiffOn ℝ ∞ f {x | a < ‖x‖ ∧ ‖x‖ ≤ 1}) :
    ∃ g : E4 → E4, ContDiff ℝ ∞ g ∧ ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), ‖x‖ ≤ 1 → g x = f x := by
  set b := (max a 0 + 1) / 2 with hb
  have hab : max a 0 < b := by rw [hb]; linarith [max_lt ha (zero_lt_one (α := ℝ))]
  have hb1 : b < 1 := by rw [hb]; linarith [max_lt ha (zero_lt_one (α := ℝ))]
  have hb0 : 0 < b := (le_max_right a 0).trans_lt hab
  set χ : E4 → ℝ := fun x =>
    Real.smoothTransition ((‖x‖ - b) / ((1 - b) / 2)) with hχ
  have hχc : ∀ x : E4, x ≠ 0 → ContDiffAt ℝ ∞ χ x := fun x hx =>
    Real.smoothTransition.contDiff.contDiffAt.comp x
      (((contDiffAt_norm ℝ hx).sub contDiffAt_const).div_const _)
  have hχ0 : ∀ x : E4, ‖x‖ ≤ b → χ x = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hχ1 : ∀ x : E4, (1 + b) / 2 ≤ ‖x‖ → χ x = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hext : ContDiffOn ℝ ∞ (fun x => χ x • f x) (closedBall 0 1) := by
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    by_cases hxb : ‖x‖ < b
    · refine (contDiffWithinAt_const (c := (0 : E4))).congr_of_eventuallyEq ?_ (by
        rw [hχ0 x hxb.le, zero_smul])
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_norm continuous_const).mem_nhds hxb)] with y hy
      rw [hχ0 y (le_of_lt hy), zero_smul]
    · have hxa : a < ‖x‖ := lt_of_le_of_lt (le_max_left a 0) (hab.trans_le (not_lt.1 hxb))
      have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hxb; exact hxb hb0
      refine (hχc x hx0).contDiffWithinAt.smul ((hf x ⟨hxa, hx⟩).mono_of_mem_nhdsWithin ?_)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const continuous_norm).mem_nhds hxa)] with y hy hy'
      exact ⟨hy', mem_closedBall_zero_iff.1 hy⟩
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_eqOn_closedBall hext
  refine ⟨g, hg, eventually_nhdsSet_iff_forall.2 fun x hx => ?_⟩
  have h1 : (1 + b) / 2 < ‖x‖ := by rw [mem_sphere_zero_iff_norm.1 hx]; linarith
  filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with y hy hy1
  rw [hgf (mem_closedBall_zero_iff.2 hy1)]
  show χ y • f y = f y
  rw [hχ1 y (le_of_lt hy), one_smul]

/-- The inversion in the unit sphere is smooth away from the origin. -/
theorem contDiffAt_sphereInversion {x : E4} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y : E4 => (‖y‖ ^ 2)⁻¹ • y) x :=
  ((contDiffAt_id.norm_sq ℝ).inv (by simpa using hx)).smul contDiffAt_id

/-- A map smooth on a shell outside the sphere, up to the sphere, agrees near the sphere on that
side with a map smooth away from the origin. -/
theorem exists_contDiff_eventually_eq_outer {f : E4 → E4} {b : ℝ} (hb : 1 < b)
    (hf : ContDiffOn ℝ ∞ f {x | 1 ≤ ‖x‖ ∧ ‖x‖ < b}) :
    ∃ g : E4 → E4, ContDiffOn ℝ ∞ g {0}ᶜ ∧
      ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), 1 ≤ ‖x‖ → g x = f x := by
  set J : E4 → E4 := fun y => (‖y‖ ^ 2)⁻¹ • y with hJ
  have hJn : ∀ y, ‖J y‖ = ‖y‖⁻¹ := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp [hJ]
    · rw [hJ, norm_smul, norm_inv, norm_pow, norm_norm]
      field_simp
  have hJJ : ∀ y, y ≠ 0 → J (J y) = y := fun y hy => by
    show (‖J y‖ ^ 2)⁻¹ • J y = y
    rw [hJn, hJ, smul_smul, inv_pow, inv_inv, mul_inv_cancel₀ (by simpa using hy), one_smul]
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_eventually_eq_inner (f := f ∘ J) (a := b⁻¹)
    (inv_lt_one_of_one_lt₀ hb) (hf.comp
      (fun y hy => (contDiffAt_sphereInversion (fun h => by
        subst h; exact absurd hy.1 (not_lt.2 (by rw [norm_zero]; positivity)))).contDiffWithinAt)
      fun y hy => by
        have hy0 : 0 < ‖y‖ := lt_trans (by positivity) hy.1
        exact ⟨by rw [hJn]; exact (one_le_inv₀ hy0).2 hy.2,
          by rw [hJn]; exact (inv_lt_comm₀ hy0 (zero_lt_one.trans hb)).2 hy.1⟩)
  refine ⟨g ∘ J, fun y hy => (hg.contDiffAt.comp y
    (contDiffAt_sphereInversion hy)).contDiffWithinAt,
    eventually_nhdsSet_iff_forall.2 fun x hx => ?_⟩
  have hx0 : x ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨x, hx⟩
  have hJx : J x = x := by
    show (‖x‖ ^ 2)⁻¹ • x = x
    rw [mem_sphere_zero_iff_norm.1 hx, one_pow, inv_one, one_smul]
  have h1 := (eventually_nhdsSet_iff_forall.1 hgf x hx)
  have h2 : Tendsto J (𝓝 x) (𝓝 x) := by
    have h := (contDiffAt_sphereInversion hx0).continuousAt.tendsto
    rwa [show (‖x‖ ^ 2)⁻¹ • x = x from hJx] at h
  filter_upwards [h2.eventually h1, isOpen_compl_singleton.mem_nhds hx0] with y hy hy0 hy1
  rw [Function.comp_apply, hy (by rw [hJn]; exact inv_le_one_of_one_le₀ hy1), Function.comp_apply,
    hJJ y hy0]

/-- A map that is smooth near a compact set, injective on it and with bijective differentials
there, restricts to an open partial diffeomorphism around the set. -/
theorem exists_openPartialHomeomorph_of_compact {K W : Set E4} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {g : E4 → E4} (hg : ContDiffOn ℝ ∞ g W) (hinj : InjOn g K)
    (hd : ∀ x ∈ K, Bijective (fderiv ℝ g x)) :
    ∃ e : OpenPartialHomeomorph E4 E4, K ⊆ e.source ∧ e.source ⊆ W ∧ ⇑e = g ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ x ∈ e.source, Bijective (fderiv ℝ g x) := by
  have hloc : ∀ x ∈ W, Bijective (fderiv ℝ g x) →
      ∃ Γ : OpenPartialHomeomorph E4 E4, x ∈ Γ.source ∧ Γ.source ⊆ W ∧ (∀ y, Γ y = g y) ∧
        ContDiffOn ℝ ∞ Γ Γ.source ∧ ContDiffOn ℝ ∞ Γ.symm Γ.target := fun x hx hb => by
    refine Manifold.exists_openPartialHomeomorph_contDiffOn hW hx hg
      (A := (LinearEquiv.ofBijective (fderiv ℝ g x).toLinearMap hb).toContinuousLinearEquiv) ?_
    refine (((hg.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).congr_fderiv
      ?_
    ext v
    rfl
  obtain ⟨O, hO, hKO, hOinj⟩ := hinj.exists_isOpen_superset hK
    (fun x hx => (hg.continuousOn.continuousAt (hW.mem_nhds (hKW hx))))
    (fun x hx => by
      obtain ⟨Γ, h1, -, h3, -, -⟩ := hloc x (hKW hx) (hd x hx)
      exact ⟨Γ.source, Γ.open_source.mem_nhds h1, fun y hy z hz e => Γ.injOn hy hz (by
        rw [h3, h3]; exact e)⟩)
  set B := W ∩ fderiv ℝ g ⁻¹' range ((↑) : (E4 ≃L[ℝ] E4) → E4 →L[ℝ] E4) with hBdef
  have hB : IsOpen B := (hg.continuousOn_fderiv_of_isOpen hW (by simp)).isOpen_inter_preimage hW
    ContinuousLinearEquiv.isOpen
  have hBb : ∀ x ∈ B, Bijective (fderiv ℝ g x) := fun x ⟨_, A, hA⟩ => hA ▸ A.bijective
  set U := O ∩ B with hU
  have hUopen : IsOpen U := hO.inter hB
  have hKU : K ⊆ U := fun x hx => ⟨hKO hx, hKW hx,
    (LinearEquiv.ofBijective (fderiv ℝ g x).toLinearMap (hd x hx)).toContinuousLinearEquiv,
    ContinuousLinearMap.ext fun _ => rfl⟩
  have hopen : IsOpenMap (U.domRestrict g) := by
    refine IsOpenMap.of_nhds_le fun ⟨x, hx⟩ => ?_
    obtain ⟨Γ, h1, -, h3, -, -⟩ := hloc x hx.2.1 (hBb x hx.2)
    rw [show U.domRestrict g = g ∘ Subtype.val from rfl, ← Filter.map_map,
      map_nhds_subtype_coe_eq_nhds hx (hUopen.mem_nhds hx), ← funext h3, Γ.map_nhds_eq h1]
    exact le_of_eq (by simp [h3])
  let e : OpenPartialHomeomorph E4 E4 :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict ((hOinj.mono inter_subset_left).toPartialEquiv
      g U) (hg.continuousOn.mono fun x hx => hx.2.1) hopen hUopen
  refine ⟨e, hKU, fun x hx => hx.2.1, rfl, hg.mono fun x hx => hx.2.1, ?_,
    fun x hx => hBb x hx.2⟩
  intro y hy
  have hx := e.map_target hy
  obtain ⟨Γ, h1, -, h3, -, h5⟩ := hloc (e.symm y) hx.2.1 (hBb _ hx.2)
  refine (e.contDiffAt_symm hy (f₀' := (LinearEquiv.ofBijective (fderiv ℝ g (e.symm y)).toLinearMap
    (hBb _ hx.2)).toContinuousLinearEquiv) ?_ ?_).contDiffWithinAt
  · refine (((hg.contDiffAt (hW.mem_nhds hx.2.1)).differentiableAt
      (by simp)).hasFDerivAt).congr_fderiv ?_
    ext v
    rfl
  · exact hg.contDiffAt (hW.mem_nhds hx.2.1)

/-- The normalisation has at a unit vector the orthogonal projection as differential. -/
theorem hasFDerivAt_normalise {x : E4} (hx : ‖x‖ = 1) :
    HasFDerivAt (fun y : E4 => ‖y‖⁻¹ • y)
      (ContinuousLinearMap.id ℝ E4 - (innerSL ℝ x).smulRight x) x := by
  have h1 : HasFDerivAt (fun y : E4 => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := ((hasDerivAt_inv (by simp [hx])).comp_hasFDerivAt x
    (h1.sqrt (by simp [hx]))).smul (hasFDerivAt_id x)
  simp only [Real.sqrt_sq (norm_nonneg _), Function.comp_def, id] at h2
  refine h2.congr_fderiv ?_
  ext v i
  simp [hx]
  exact rfl

/-- A map that keeps the sphere sends tangent vectors to tangent vectors. -/
theorem inner_fderiv_tangent {g : E4 → E4} {x : E4} (hx : ‖x‖ = 1)
    (hg : DifferentiableAt ℝ g x) (hs : ∀ y ∈ sphere (0 : E4) 1, ‖g y‖ = 1) {v : E4}
    (hv : ⟪x, v⟫ = 0) : ⟪g x, fderiv ℝ g x v⟫ = 0 := by
  set n : E4 → E4 := fun y => ‖y‖⁻¹ • y with hn
  have hnx : n x = x := by simp [hn, hx]
  have hcomp := (hnx.symm ▸ hg.hasFDerivAt : HasFDerivAt g (fderiv ℝ g x) (n x)).comp x
    (hasFDerivAt_normalise hx)
  have h0 : x ≠ 0 := fun h => by simp [h] at hx
  have hconst : (fun y => ‖g (n y)‖ ^ 2) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds h0] with y hy
    rw [hs (n y) (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy)), one_pow]
  have h := hcomp.norm_sq.unique ((hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq hconst)
  have := DFunLike.congr_fun h v
  simpa [hnx, hv] using this

/-- A local diffeomorphism that keeps the sphere has nonzero radial derivative. -/
theorem inner_fderiv_self_ne_zero {g : E4 → E4} {x : E4} (hx : ‖x‖ = 1)
    (hg : DifferentiableAt ℝ g x) (hd : Bijective (fderiv ℝ g x))
    (hs : ∀ y ∈ sphere (0 : E4) 1, ‖g y‖ = 1) : ⟪g x, fderiv ℝ g x x⟫ ≠ 0 := fun h0 => by
  obtain ⟨v, hv⟩ := hd.2 (g x)
  have hdecomp : v = (v - ⟪x, v⟫ • x) + ⟪x, v⟫ • x := by simp
  have ht : ⟪x, v - ⟪x, v⟫ • x⟫ = 0 := by
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  have : ⟪g x, fderiv ℝ g x v⟫ = 0 := by
    rw [hdecomp, map_add, map_smul, inner_add_right, inner_fderiv_tangent hx hg hs ht,
      inner_smul_right, h0, mul_zero, add_zero]
  rw [hv, real_inner_self_eq_norm_sq, hs x (mem_sphere_zero_iff_norm.2 hx)] at this
  norm_num at this

/-- The squared norm along the ray through a point has twice the radial derivative. -/
theorem hasDerivAt_norm_sq_ray {g : E4 → E4} {x : E4} (hg : DifferentiableAt ℝ g x) :
    HasDerivAt (fun s : ℝ => ‖g (s • x)‖ ^ 2) (2 * ⟪g x, fderiv ℝ g x x⟫) 1 := by
  have h1 : HasDerivAt (fun s : ℝ => s • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 := (show HasFDerivAt g (fderiv ℝ g x) ((1 : ℝ) • x) by
    rw [one_smul]; exact hg.hasFDerivAt).comp_hasDerivAt 1 h1
  simpa using h2.norm_sq

/-- A property that holds near a point holds on its ray near `1`. -/
theorem eventually_ray {x : E4} {P : E4 → Prop} (h : ∀ᶠ y in 𝓝 x, P y) (t : Set ℝ) :
    ∀ᶠ s in 𝓝[t] (1 : ℝ), P (s • x) := by
  have hc : Continuous fun s : ℝ => s • x := continuous_id'.smul continuous_const
  have h1 := hc.tendsto 1
  rw [one_smul] at h1
  exact (h1.mono_left nhdsWithin_le_nhds).eventually h

/-- A local diffeomorphism that keeps the sphere and sends the inner side into the ball has
positive radial derivative. -/
theorem inner_fderiv_self_pos {g : E4 → E4} {x : E4} (hx : ‖x‖ = 1)
    (hg : DifferentiableAt ℝ g x) (hd : Bijective (fderiv ℝ g x))
    (hs : ∀ y ∈ sphere (0 : E4) 1, ‖g y‖ = 1)
    (hin : ∀ᶠ y in 𝓝 x, ‖y‖ ≤ 1 → ‖g y‖ ≤ 1) : 0 < ⟪g x, fderiv ℝ g x x⟫ := by
  have hmax : IsLocalMaxOn (fun s : ℝ => ‖g (s • x)‖ ^ 2) (Iic 1) 1 := by
    filter_upwards [eventually_ray hin _, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs1 hs2 hs3
    rw [one_smul, hs x (mem_sphere_zero_iff_norm.2 hx), one_pow, sq_le_one_iff₀ (norm_nonneg _)]
    refine hs1 ?_
    rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (le_of_lt hs3)]
    exact hs2
  have hnonneg := hmax.hasFDerivWithinAt_nonpos
    (hasDerivAt_norm_sq_ray hg).hasFDerivAt.hasFDerivWithinAt
    (y := (-1 : ℝ)) (mem_posTangentConeAt_of_segment_subset
      ((convex_Iic (1 : ℝ)).segment_subset self_mem_Iic (by norm_num)))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hnonneg
  exact lt_of_le_of_ne (by linarith) (Ne.symm (inner_fderiv_self_ne_zero hx hg hd hs))

/-- A local diffeomorphism that keeps the sphere and sends the outer side out of the open ball has
positive radial derivative. -/
theorem inner_fderiv_self_pos_of_outer {g : E4 → E4} {x : E4} (hx : ‖x‖ = 1)
    (hg : DifferentiableAt ℝ g x) (hd : Bijective (fderiv ℝ g x))
    (hs : ∀ y ∈ sphere (0 : E4) 1, ‖g y‖ = 1)
    (hout : ∀ᶠ y in 𝓝 x, 1 ≤ ‖y‖ → 1 ≤ ‖g y‖) : 0 < ⟪g x, fderiv ℝ g x x⟫ := by
  have hmin : IsLocalMinOn (fun s : ℝ => ‖g (s • x)‖ ^ 2) (Ici 1) 1 := by
    filter_upwards [eventually_ray hout _, self_mem_nhdsWithin] with s hs1 hs2
    rw [one_smul, hs x (mem_sphere_zero_iff_norm.2 hx), one_pow]
    refine one_le_pow₀ (hs1 ?_)
    rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (zero_le_one.trans hs2)]
    exact hs2
  have hnonneg := hmin.hasFDerivWithinAt_nonneg
    (hasDerivAt_norm_sq_ray hg).hasFDerivAt.hasFDerivWithinAt
    (y := (1 : ℝ)) (mem_posTangentConeAt_of_segment_subset
      ((convex_Ici (1 : ℝ)).segment_subset self_mem_Ici (by norm_num)))
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hnonneg
  exact lt_of_le_of_ne (by linarith) (Ne.symm (inner_fderiv_self_ne_zero hx hg hd hs))

/-- **Uniqueness of collars in a ball.**  A germ of a map along the sphere that fixes the sphere
pointwise and has positive radial derivative is, near the sphere, the last stage of an isotopy
supported in a thin shell, which fixes the sphere and keeps the ball. -/
theorem exists_supportedFamily_sphereGerm {W : Set E4} (hW : IsOpen W)
    (hsW : sphere (0 : E4) 1 ⊆ W) {Φ : E4 → E4} (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hfix : ∀ x ∈ sphere (0 : E4) 1, Φ x = x)
    (hrad : ∀ x ∈ sphere (0 : E4) 1, 0 < ⟪x, fderiv ℝ Φ x x⟫) {r : ℝ} (hr : r < 1) :
    ∃ Θ : ℝ → E4 → E4, Manifold.IsSupportedFamily {x | r < ‖x‖ ∧ ‖x‖ < 2} Θ ∧
      (∀ t, ∀ x ∈ sphere (0 : E4) 1, Θ t x = x) ∧ (∀ t x, ‖Θ t x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      ∀ᶠ x in 𝓝ˢ (sphere (0 : E4) 1), Θ 1 x = Φ x := by
  have hO : IsOpen {x : E4 | r < ‖x‖ ∧ ‖x‖ < 2} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let f : ℝ → E4 → E4 := fun s y => y + s • (Φ y - y)
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ W) :=
    contDiff_snd.contDiffOn.add (contDiff_fst.contDiffOn.smul
      ((hΦ.comp contDiffOn_snd fun q hq => hq.2).sub contDiff_snd.contDiffOn))
  have hfs : ∀ s, ∀ y ∈ sphere (0 : E4) 1, f s y = y := fun s y hy => by simp [f, hfix y hy]
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ sphere (0 : E4) 1, Bijective (fderiv ℝ (f s) x) := by
    intro s hs x hx
    have hx1 := mem_sphere_zero_iff_norm.1 hx
    have hd := ((hΦ.contDiffAt (hW.mem_nhds (hsW hx))).differentiableAt (by simp)).hasFDerivAt
    have hfd : HasFDerivAt (f s)
        (ContinuousLinearMap.id ℝ E4 + s • (fderiv ℝ Φ x - ContinuousLinearMap.id ℝ E4)) x :=
      (hasFDerivAt_id x).add ((hd.sub (hasFDerivAt_id x)).const_smul s)
    rw [hfd.fderiv]
    set n : E4 → E4 := fun y => ‖y‖⁻¹ • y with hn
    have hnx : n x = x := by simp [hn, hx1]
    have h0 : x ≠ 0 := fun h => by simp [h] at hx1
    have hcomp := (hnx.symm ▸ hd : HasFDerivAt Φ (fderiv ℝ Φ x) (n x)).comp x
      (hasFDerivAt_normalise hx1)
    have heq : Φ ∘ n =ᶠ[𝓝 x] n := by
      filter_upwards [isOpen_compl_singleton.mem_nhds h0] with y hy
      exact hfix _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hy))
    have huniq := hcomp.unique ((hasFDerivAt_normalise hx1).congr_of_eventuallyEq heq)
    have hinj : Injective
        (ContinuousLinearMap.id ℝ E4 + s • (fderiv ℝ Φ x - ContinuousLinearMap.id ℝ E4)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hv' : fderiv ℝ Φ x v = v + ⟪x, v⟫ • (fderiv ℝ Φ x x - x) := by
        have := DFunLike.congr_fun huniq v
        simp only [ContinuousLinearMap.comp_apply, sub_apply,
          ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
          map_sub, map_smul] at this
        rw [smul_sub]
        linear_combination (norm := module) this
      simp only [add_apply, ContinuousLinearMap.id_apply,
        smul_apply, sub_apply, hv', add_sub_cancel_left]
        at hv
      have hxv : ⟪x, v⟫ * (1 + s * (⟪x, fderiv ℝ Φ x x⟫ - 1)) = 0 := by
        have h := congrArg (fun z => ⟪x, z⟫) hv
        simp only [inner_add_right, inner_smul_right, inner_sub_right,
          real_inner_self_eq_norm_sq, hx1, inner_zero_right, one_pow] at h
        linear_combination h
      rcases mul_eq_zero.1 hxv with h | h
      · simpa [h] using hv
      · exfalso
        rcases hs.1.eq_or_lt with rfl | hs0
        · simp at h
        · nlinarith [mul_pos hs0 (hrad x hx), hs.2]
    exact ⟨hinj, LinearMap.surjective_of_injective (f := LinearMap.id + s •
      ((fderiv ℝ Φ x).toLinearMap - LinearMap.id)) hinj⟩
  obtain ⟨Θ, τ, hΘ, -, -, hA, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_fixing (isCompact_sphere (0 : E4) 1) hW hsW hf
      (fun y _ => by simp [f]) hO isOpen_empty (fun s y hy => hy.1.elim)
      (fun s _ y hy z hz e => by rwa [hfs s y hy, hfs s z hz] at e) hder
      (fun s _ y hy => Or.inl (by
        rw [hfs s y hy]
        exact ⟨by rwa [mem_sphere_zero_iff_norm.1 hy], by
          rw [mem_sphere_zero_iff_norm.1 hy]; norm_num⟩))
      (A₀ := sphere (0 : E4) 1) isClosed_sphere (fun s _ y hy => hfs s y hy.1)
      (fun s _ y hy _ => hy)
  refine ⟨Θ, hΘ, hA, fun t x => ?_, ?_⟩
  · obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
    have hne : ∀ y : E4, ‖y‖ ≠ 1 → ∀ s, ‖Θ s y‖ ≠ 1 := fun y hy s he => hy (by
      have := (hΘ.bijective s).1 (hA s (Θ s y) (mem_sphere_zero_iff_norm.2 he))
      rw [← this]; exact he)
    have hc : Continuous fun s => ‖Θ s x‖ :=
      (hΘ.1.continuous.comp (continuous_id.prodMk continuous_const)).norm
    by_cases hx : ‖x‖ = 1
    · simp [hA t x (mem_sphere_zero_iff_norm.2 hx), hx]
    · have h0 : ‖Θ 0 x‖ = ‖x‖ := by rw [hΘ.2.1]
      constructor
      · intro ht
        by_contra hgt
        obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t) hc.continuousOn
          (show (1 : ℝ) ∈ uIcc ‖Θ 0 x‖ ‖Θ t x‖ from mem_uIcc.2 (Or.inr ⟨ht, by
            rw [h0]; exact (not_le.1 hgt).le⟩))
        exact hne x hx s hs
      · intro hle
        by_contra hgt
        obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t) hc.continuousOn
          (show (1 : ℝ) ∈ uIcc ‖Θ 0 x‖ ‖Θ t x‖ from mem_uIcc.2 (Or.inl ⟨by
            rw [h0]; exact hle, (not_le.1 hgt).le⟩))
        exact hne x hx s hs
  · filter_upwards [hag] with x hx
    rw [hx 1, hτ1]
    simp [f]

end FloerLinks.LinkedBall

end
