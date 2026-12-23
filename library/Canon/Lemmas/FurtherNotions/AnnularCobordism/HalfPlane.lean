/-
A surface between round curves is a surface of revolution near some half-plane.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PictureStrip
import Canon.Lemmas.FurtherNotions.AnnularCobordism.PlanarCut
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Straighten

/-!
# Cutting a surface along a half-plane

Every morphism between round curves in the thickened annulus is a combination of dotted surfaces
that are, near some half-plane, the surface of revolution of a picture without closed components:
choose a half-plane transversal to the surface, straighten the surface near it, and cut it along
the discs bounded by the closed components of the slice.

## Main definitions

* `FurtherNotions.AnnularCobordism.slicePicture`: the slice as a picture.

## Main results

* `FurtherNotions.AnnularCobordism.cls_mem_of_slices`
-/

open Set TopologicalSpace Function Manifold Jordan
open scoped ContDiff Topology Real

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {n m : ℕ} {k : Type*} [CommRing k]

/-- The point of the half-plane at the angle `θ` with radius `p.re` at the level `p.im`. -/
def ray (θ : ℝ) (p : ℂ) : ℂ × ℝ := (p.re * Complex.exp (θ * Complex.I), p.im)

/-- The window around a half-plane is at the height `0` the half-plane itself, in its logarithmic
coordinates. -/
theorem ray_halfPlane (θ : ℝ) (x : ℂ) : ray θ (halfPlane x) = polarWindow θ (x, 0) := by
  rw [polarWindow_zero]
  refine Prod.ext ?_ rfl
  show ((Real.exp x.re : ℝ) : ℂ) * _ = Complex.exp (x.re + θ * Complex.I)
  rw [Complex.exp_add, Complex.ofReal_exp]

/-- The point of a half-plane with radius `p.re` has the distance `p.re` from the axis. -/
theorem norm_ray (θ : ℝ) {p : ℂ} (hp : 0 ≤ p.re) : ‖(ray θ p).1‖ = p.re := by
  show ‖(p.re : ℂ) * Complex.exp (θ * Complex.I)‖ = p.re
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hp]

/-- The parametrisation of a half-plane by radius and level is continuous. -/
theorem continuous_ray (θ : ℝ) : Continuous (ray θ) :=
  ((Complex.continuous_ofReal.comp Complex.continuous_re).mul continuous_const).prodMk
    Complex.continuous_im

variable {W : DottedSurface (roundCurve n) (roundCurve m)} {θ δ : ℝ} {Y : Set ℂ}

/-- A surface that is a product near a half-plane is round near it. -/
theorem mem_iff_of_isProductNear (hW : IsProductNear (polarWindow θ) Y δ W) {p : ℂ} (hp : 0 < p.re)
    {s : ℝ} (hs : |s| < δ) : ((polarWindow θ (Real.log p.re, s)).1, p.im) ∈ W.carrier ↔
      ray θ p ∈ W.carrier := by
  by_cases h : p.im ∈ Ioo (0 : ℝ) 1
  · obtain ⟨y, hy⟩ := exists_level h
    have h1 : ((polarWindow θ (Real.log p.re, s)).1, p.im) =
        polarWindow θ (⟨Real.log p.re, y⟩, s) := Prod.ext rfl hy.symm
    have h2 : ray θ p = polarWindow θ (⟨Real.log p.re, y⟩, 0) := by
      rw [← ray_halfPlane]
      congr 1
      exact Complex.ext (Real.exp_log hp).symm hy.symm
    rw [h1, h2, (hW _ s hs).1, (hW _ 0 (by rw [abs_zero]; exact (abs_nonneg s).trans_lt hs)).1]
  · have hn : ‖(polarWindow θ (Real.log p.re, s)).1‖ = ‖(ray θ p).1‖ := by
      have h1 := congrArg Complex.re (profile_polar (θ + 2 * Real.arctan s, (Real.log p.re : ℂ)))
      simp only [profile_re, Complex.ofReal_re, Real.exp_log hp] at h1
      exact h1.trans (norm_ray θ hp.le).symm
    obtain ⟨ε, hε, hcol⟩ := W.exists_collar
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
    rcases h with h | h
    · rw [(hcol _ _).1 (h.trans_lt hε), show ray θ p = ((ray θ p).1, p.im) from rfl,
        (hcol _ _).1 (h.trans_lt hε)]
      show (∃ i < n, _) ↔ ∃ i < n, _
      rw [hn]
    · have h' : 1 - ε < p.im := by linarith
      rw [(hcol _ _).2 h', show ray θ p = ((ray θ p).1, p.im) from rfl, (hcol _ _).2 h']
      show (∃ i < m, _) ↔ ∃ i < m, _
      rw [hn]

/-- A surface that is a product near a half-plane is smooth along it. -/
theorem isCurveAt_slice (hδ : 0 < δ) (hW : IsProductNear (polarWindow θ) Y δ W) {p : ℂ}
    (hp : 0 < p.re) (hpW : ray θ p ∈ W.carrier) :
    PlaneCurve.IsCurveAt {p | 0 < p.re ∧ ray θ p ∈ W.carrier} p := by
  obtain ⟨U, f, hU, hpU, hf, hz, hdf⟩ := W.isSurfaceAt _ hpW
  let L : ℂ →L[ℝ] ℂ × ℝ :=
    (Complex.reCLM.smulRight (Complex.exp (θ * Complex.I))).prod Complex.imCLM
  have hL : ∀ p, ray θ p = L p := fun p => Prod.ext (Complex.real_smul (x := p.re)).symm rfl
  have hfd : HasFDerivAt f (fderiv ℝ f (ray θ p)) (ray θ p) :=
    ((hf.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  refine ⟨{p | 0 < p.re} ∩ ray θ ⁻¹' U, f ∘ ray θ, (isOpen_lt continuous_const
    Complex.continuous_re).inter (hU.preimage (continuous_ray θ)), ⟨hp, hpU⟩, ?_, fun h0 => hdf ?_,
    ?_⟩
  · rw [show ray θ = L from funext hL]
    exact hf.comp L.contDiff.contDiffOn fun x hx => hx.2
  · -- the function vanishes along the circle through the point
    have h1 : ∀ v, fderiv ℝ f (ray θ p) (L v) = 0 := fun v => by
      have h2 : HasFDerivAt (f ∘ ray θ) ((fderiv ℝ f (ray θ p)).comp L) p :=
        hfd.comp p (by rw [show ray θ = L from funext hL]; exact L.hasFDerivAt)
      rw [← ContinuousLinearMap.comp_apply, ← h2.fderiv, h0]
      rfl
    let c : ℝ → ℂ × ℝ := fun s => ((polarWindow θ (Real.log p.re, s)).1, p.im)
    have hc0 : c 0 = ray θ p := by
      refine Prod.ext ?_ rfl
      show Complex.exp ((Real.log p.re : ℝ) + ((θ + 2 * Real.arctan 0 : ℝ) : ℂ) * Complex.I) =
        p.re * Complex.exp (θ * Complex.I)
      rw [Real.arctan_zero, mul_zero, add_zero, Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log hp]
    have hc : HasDerivAt c ((ray θ p).1 * (2 * Complex.I), 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      have h3 := (((((Real.hasDerivAt_arctan 0).const_mul 2).const_add θ).ofReal_comp.mul_const
        Complex.I).const_add ((Real.log p.re : ℝ) : ℂ)).cexp
      have h4 : Complex.exp ((Real.log p.re : ℝ) + ((θ + 2 * Real.arctan 0 : ℝ) : ℂ) * Complex.I) =
        (ray θ p).1 := congrArg Prod.fst hc0
      rw [h4] at h3
      have h5 : ((2 * (1 / (1 + (0 : ℝ) ^ 2)) : ℝ) : ℂ) = 2 := by norm_num
      rw [h5] at h3
      exact h3
    have h2 : fderiv ℝ f (ray θ p) ((ray θ p).1 * (2 * Complex.I), 0) = 0 := by
      refine (hfd.comp_hasDerivAt_of_eq (0 : ℝ) hc hc0.symm).unique ((hasDerivAt_const (0 : ℝ)
        (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hU.mem_nhds (hc0 ▸ hpU)),
        Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs hsδ
      rw [Metric.mem_ball, Real.dist_0_eq_abs] at hsδ
      exact (hz _ hs).1 ((mem_iff_of_isProductNear hW hp hsδ).2 hpW)
    refine ContinuousLinearMap.ext fun v => ?_
    set w := v.1 / Complex.exp (θ * Complex.I) with hw
    have h3 : v = L ⟨w.re, v.2⟩ +
        (w.im / (2 * p.re)) • ((ray θ p).1 * (2 * Complex.I), (0 : ℝ)) := by
      rw [← hL]
      refine Prod.ext ?_ (by simp [ray])
      show v.1 = w.re * Complex.exp (θ * Complex.I) +
        (w.im / (2 * p.re)) • (p.re * Complex.exp (θ * Complex.I) * (2 * Complex.I))
      have h4 : v.1 = (w.re + w.im * Complex.I) * Complex.exp (θ * Complex.I) := by
        rw [Complex.re_add_im, hw, div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
      have h5 : (p.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
      rw [Complex.real_smul, h4]
      push_cast
      field_simp
    rw [h3, map_add, map_smul, h1, h2, smul_zero, add_zero]
    rfl
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, comp_apply]
    constructor
    · exact fun h => ⟨(hz _ h.2.2).1 h.1.2, h.2⟩
    · exact fun h => ⟨⟨h.2.1, (hz _ h.2.2).2 h.1⟩, h.2⟩

/-- The slice of a surface along a half-plane near which it is a product. -/
def slicePicture (hδ : 0 < δ) (hW : IsProductNear (polarWindow θ) Y δ W) : Picture n m where
  carrier := {p | 0 < p.re ∧ ray θ p ∈ W.carrier}
  isClosed := by
    obtain ⟨a, b, ha, hab⟩ := exists_norm_bounds W
    have h : {p | 0 < p.re ∧ ray θ p ∈ W.carrier} = {p | a ≤ p.re} ∩ ray θ ⁻¹' W.carrier := by
      ext p
      refine ⟨fun hp => ⟨?_, hp.2⟩, fun hp => ⟨ha.trans_le hp.1, hp.2⟩⟩
      have h1 := (hab _ hp.2).1
      rwa [norm_ray θ hp.1.le] at h1
    rw [h]
    exact (isClosed_le continuous_const Complex.continuous_re).inter
      (W.isClosed.preimage (continuous_ray θ))
  isCurveAt p hp := isCurveAt_slice hδ hW hp.1 hp.2
  exists_bound := by
    obtain ⟨a, b, ha, hab⟩ := exists_norm_bounds W
    refine ⟨a, b, ha, fun p hp => ?_⟩
    have h1 := hab _ hp.2
    rwa [norm_ray θ hp.1.le] at h1
  exists_collar := by
    obtain ⟨ε, hε, hcol⟩ := W.exists_collar
    have key : ∀ (l : ℕ) (p : ℂ), 0 < p.re ∧ (ray θ p).1 ∈ circles l ↔ ∃ i < l, p.re = i + 1 := by
      intro l p
      constructor
      · rintro ⟨hp, i, hi, h⟩
        exact ⟨i, hi, (norm_ray θ hp.le).symm.trans h⟩
      · rintro ⟨i, hi, h⟩
        have hp : 0 < p.re := h ▸ by positivity
        exact ⟨hp, i, hi, (norm_ray θ hp.le).trans h⟩
    exact ⟨ε, hε, fun p => ⟨fun hp => (and_congr_right' ((hcol _ _).1 hp)).trans (key n p),
      fun hp => (and_congr_right' ((hcol _ _).2 hp)).trans (key m p)⟩⟩

/-- A point of the half-plane, in its logarithmic coordinates, lies in the slice of a surface
exactly if it belongs to the set of which the surface is a product there. -/
theorem halfPlane_mem_slicePicture (hδ : 0 < δ) (hW : IsProductNear (polarWindow θ) Y δ W) {x : ℂ} :
    halfPlane x ∈ (slicePicture hδ hW).carrier ↔ x ∈ Y := by
  rw [← (hW x 0 (by rwa [abs_zero])).1, ← ray_halfPlane]
  exact and_iff_right (Real.exp_pos x.re)

/-- **Cutting along a half-plane.**  A submodule contains all classes if it contains the classes of
the surfaces that are, near some half-plane, the surface of revolution of a picture without closed
components. -/
theorem cls_mem_of_slices (S : Submodule k (Mor k (roundCurve n) (roundCurve m)))
    (hS : ∀ (W : DottedSurface (roundCurve n) (roundCurve m)) (α : Picture n m) (θ δ : ℝ), 0 < δ →
      (∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p)) →
      IsProductNear (polarWindow θ) (halfPlane ⁻¹' α.carrier) δ W → cls k W ∈ S)
    (W : DottedSurface (roundCurve n) (roundCurve m)) : cls k W ∈ S := by
  obtain ⟨G, hG⟩ := IsHypersurface.exists_isSubmersiveLevelSet (S := W.carrier) W.isSurfaceAt
    W.isClosed
  obtain ⟨θ, hθ, hθd⟩ := exists_regular_angle hG W.finite_dots
  have he := isWindow_polarWindow θ
  have hGs : ContDiff ℝ ∞ (G ∘ polarWindow θ) := hG.contDiff.comp he.contDiff
  -- the surface is round far out in the half-plane
  obtain ⟨R, hR⟩ := exists_standard W
  have hK : IsCompact (Icc (-R) R ×ℂ Icc (-R) R) := isCompact_Icc.reProdIm isCompact_Icc
  have hout : ∀ x ∉ Icc (-R) R ×ℂ Icc (-R) R, ∀ s, |s| < (1 : ℝ) →
      ((G ∘ polarWindow θ) (x, s) = 0 ↔ (G ∘ polarWindow θ) (x, 0) = 0) := fun x hx s _ => by
    simp only [comp_apply, ← hG.mem_iff]
    rw [Complex.mem_reProdIm, mem_Icc, ← abs_le, mem_Icc, not_and_or, not_and_or, not_le,
      not_le, not_le] at hx
    rcases hx with hx | hx | hx
    · exact iff_of_false (fun h => hx.not_ge ((hR _ x).1 h)) fun h => hx.not_ge ((hR _ x).1 h)
    · exact ((hR _ x).2.1 hx).trans ((hR _ x).2.1 hx).symm
    · exact ((hR _ x).2.2 hx).trans ((hR _ x).2.2 hx).symm
  obtain ⟨V, δ, hδ, hVW, hV⟩ := exists_straighten (k := k) W he hGs (fun q => hG.mem_iff _) hK
    one_pos hout (fun x _ hx => by
      simp only [comp_apply, polarWindow_zero] at hx ⊢
      exact hθ x hx) fun x => by
        rw [polarWindow_zero]
        exact hθd x
  -- the slice without its closed components
  have hXm : ∀ x, (G ∘ polarWindow θ) (x, 0) = 0 ↔ polar (θ, x) ∈ W.carrier := fun x => by
    rw [comp_apply, ← hG.mem_iff, polarWindow_zero]
  have hX : IsClosed {x | (G ∘ polarWindow θ) (x, 0) = 0} :=
    isClosed_eq (hGs.continuous.comp (by fun_prop)) continuous_const
  have hXc : ∀ p ∈ {x | (G ∘ polarWindow θ) (x, 0) = 0},
      PlaneCurve.IsCurveAt {x | (G ∘ polarWindow θ) (x, 0) = 0} p := fun p hp =>
    ⟨univ, fun x => (G ∘ polarWindow θ) (x, 0), isOpen_univ, mem_univ p,
      (hGs.comp (contDiff_id.prodMk contDiff_const)).contDiffOn, by
        simp only [mem_ofPred_eq, comp_apply, polarWindow_zero] at hp ⊢
        exact hθ p hp, rfl⟩
  obtain ⟨𝒞, hXY, hf, hd, h𝒞⟩ := exists_union_circles hX hXc hK.isBounded fun p hp hc => by
    have hp' := (hXm p).1 hp
    refine ⟨abs_le.1 ((hR θ p).1 hp'), ?_, ?_⟩
    · by_contra! h1
      exact not_isCompact_of_ray (Or.inl fun t ht => (hXm _).2 (((hR θ ⟨p.re, t⟩).2.1
        (ht.trans_lt h1)).2 (((hR θ p).2.1 h1).1 hp'))) hc
    · by_contra! h1
      exact not_isCompact_of_ray (Or.inr fun t ht => (hXm _).2 (((hR θ ⟨p.re, t⟩).2.2
        (h1.trans_le ht)).2 (((hR θ p).2.2 h1).1 hp'))) hc
  rw [← hVW]
  refine cls_mem_of_circles S he (isClosed_longPart hX hXc) (fun W' δ' hδ' hW' => ?_) hf hd h𝒞 V hδ
    fun x s hs => ?_
  · have h1 : halfPlane ⁻¹' (slicePicture hδ' hW').carrier =
        longPart {x | (G ∘ polarWindow θ) (x, 0) = 0} :=
      Set.ext fun x => halfPlane_mem_slicePicture hδ' hW'
    refine hS W' (slicePicture hδ' hW') θ δ' hδ' (fun p =>
      Picture.not_isCompact_component _ fun x hx => ?_) (by rwa [h1])
    rw [h1] at hx ⊢
    exact not_isCompact_component_longPart hx
  · rw [← hXY]
    exact hV x s hs

end FurtherNotions.AnnularCobordism
