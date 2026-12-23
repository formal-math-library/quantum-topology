/-
The change of coordinates between two half tubes round the same band.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.CircleGerm
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.HalfTubeCoordinates
import Canon.Lemmas.Skein.SameBands.EdgeReparam

/-!
# Two half tubes round the same band

The band of the model half tube is in coordinates the annulus `e⁻¹ ≤ |z| ≤ e` of the plane
`t = d = 0`.  Let two half tubes have the same band.  The change of coordinates between them maps
the band to itself and keeps the sides of the hyperplane `d = 0`, and it carries the inner circle of
the band to a boundary circle of it, with a triangular differential
(`Skein.IsBandFamily.exists_edge_eq`).

## Main results

* `FurtherNotions.RelativeHandlebody.HalfTube.exists_coordinateChange_band`: the change of coordinates.
* `FurtherNotions.RelativeHandlebody.HalfTube.exists_edge`: its differential along the inner circle.
-/

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.HalfTube

/-! ### Maps that keep a half-space -/

section HalfSpace

variable {G G' : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ} {x : ℂ × ℝ × ℝ}

/-- A map with a left inverse on a half-space has differentials with a left inverse there. -/
theorem fderiv_fderiv_apply_of_halfSpace (hG : DifferentiableAt ℝ G x)
    (hG' : DifferentiableAt ℝ G' (G x)) (hx : 0 ≤ x.2.2)
    (h : ∀ᶠ y in 𝓝 x, 0 ≤ y.2.2 → G' (G y) = y) (v : ℂ × ℝ × ℝ) :
    fderiv ℝ G' (G x) (fderiv ℝ G x v) = v := by
  set D : Set (ℂ × ℝ × ℝ) := {y | 0 ≤ y.2.2}
  have hu : UniqueDiffWithinAt ℝ D x := by
    refine uniqueDiffOn_convex ?_ ?_ x hx
    · exact convex_halfSpace_ge (f := fun y : ℂ × ℝ × ℝ => y.2.2) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0
    · exact ⟨(0, 0, 1), mem_interior.2 ⟨{y | 0 < y.2.2}, fun y hy => (show 0 < y.2.2 from hy).le,
        isOpen_lt continuous_const (by fun_prop), show (0 : ℝ) < 1 from zero_lt_one⟩⟩
  have h1 : HasFDerivWithinAt (fun y => G' (G y)) ((fderiv ℝ G' (G x)).comp (fderiv ℝ G x)) D x :=
    (hG'.hasFDerivAt.comp x hG.hasFDerivAt).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y => G' (G y)) (ContinuousLinearMap.id ℝ (ℂ × ℝ × ℝ)) D x :=
    (hasFDerivWithinAt_id x D).congr_of_eventuallyEq (eventually_nhdsWithin_iff.2 h)
      (h.self_of_nhds hx)
  exact congrArg (fun L => L v) (hu.eq h1 h2)

/-- The differential of a map that keeps the half-space and its boundary. -/
theorem fderiv_snd_snd (hG : DifferentiableAt ℝ G x) (hx : x.2.2 = 0)
    (h : ∀ᶠ y in 𝓝 x, 0 ≤ y.2.2 → 0 ≤ (G y).2.2 ∧ (y.2.2 = 0 → (G y).2.2 = 0))
    (hs : Surjective (fderiv ℝ G x)) :
    (∀ v : ℂ × ℝ × ℝ, v.2.2 = 0 → (fderiv ℝ G x v).2.2 = 0) ∧
      0 < (fderiv ℝ G x (0, 0, 1)).2.2 := by
  have h0 : ∀ v : ℂ × ℝ × ℝ,
      HasDerivAt (fun s : ℝ => (G (x + s • v)).2.2) (fderiv ℝ G x v).2.2 0 := by
    intro v
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h2 : HasFDerivAt G (fderiv ℝ G x) (x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact hG.hasFDerivAt
    exact hasFDerivAt_snd.comp_hasDerivAt 0
      (hasFDerivAt_snd.comp_hasDerivAt 0 (h2.comp_hasDerivAt 0 h1))
  have hc : ∀ v : ℂ × ℝ × ℝ, ∀ᶠ s : ℝ in 𝓝 0, 0 ≤ (x + s • v).2.2 → 0 ≤ (G (x + s • v)).2.2 ∧
      ((x + s • v).2.2 = 0 → (G (x + s • v)).2.2 = 0) := by
    intro v
    have h1 : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
      have h2 : Continuous fun s : ℝ => x + s • v := by fun_prop
      simpa using h2.tendsto 0
    exact h1.eventually h
  have h1 : ∀ v : ℂ × ℝ × ℝ, v.2.2 = 0 → (fderiv ℝ G x v).2.2 = 0 := by
    intro v hv
    refine (h0 v).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hc v] with s hs
    have h2 : (x + s • v).2.2 = 0 := by simp [hx, hv]
    exact (hs h2.ge).2 h2
  refine ⟨h1, lt_of_le_of_ne ?_ fun h2 => ?_⟩
  · have h2 : (G x).2.2 = 0 := (h.self_of_nhds hx.ge).2 hx
    refine ge_of_tendsto (h0 (0, 0, 1)).tendsto_slope_zero_right ?_
    filter_upwards [(hc (0, 0, 1)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with s hs (h3 : 0 < s)
    have h4 : 0 ≤ (x + s • ((0, 0, 1) : ℂ × ℝ × ℝ)).2.2 := by simpa [hx] using h3.le
    rw [zero_add, zero_smul, add_zero, h2, sub_zero]
    exact smul_nonneg (inv_nonneg.2 h3.le) (hs h4).1
  · obtain ⟨v, hv⟩ := hs (0, 0, 1)
    have h3 : v = (v.1, v.2.1, 0) + v.2.2 • ((0, 0, 1) : ℂ × ℝ × ℝ) := by
      refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    rw [h3, map_add, map_smul] at hv
    have h4 := congrArg (fun w : ℂ × ℝ × ℝ => w.2.2) hv
    simp [h1 (v.1, v.2.1, 0) rfl, ← h2] at h4

/-- Such a map keeps the two sides of the boundary of the half-space. -/
theorem eventually_sign_snd_snd (hG : ContDiff ℝ ∞ G) (hx : x.2.2 = 0)
    (h : ∀ᶠ y in 𝓝 x, y.2.2 = 0 → (G y).2.2 = 0) (hpos : 0 < (fderiv ℝ G x (0, 0, 1)).2.2) :
    ∀ᶠ y in 𝓝 x, SignType.sign (G y).2.2 = SignType.sign y.2.2 := by
  have hc : Continuous fun y => (fderiv ℝ G y (0, 0, 1)).2.2 :=
    ((hG.continuous_fderiv (by simp)).clm_apply continuous_const).snd.snd
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h.and (hc.continuousAt.eventually_const_lt hpos))
  filter_upwards [ball_mem_nhds x hε] with y hy
  rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, hx, dist_zero_right] at hy
  have hmem : ∀ s ∈ Ioo (-ε) ε, ((y.1, y.2.1, s) : ℂ × ℝ × ℝ) ∈ ball x ε := by
    intro s hs
    rw [mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff, hx, dist_zero_right]
    exact ⟨hy.1, hy.2.1, abs_lt.2 hs⟩
  have hy' : y.2.2 ∈ Ioo (-ε) ε := abs_lt.1 hy.2.2
  have h0' : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => (G (y.1, y.2.1, s)).2.2)
      (fderiv ℝ G (y.1, y.2.1, s) (0, 0, 1)).2.2 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => ((y.1, y.2.1, s) : ℂ × ℝ × ℝ)) (0, 0, 1) s :=
      (hasDerivAt_const s y.1).prodMk ((hasDerivAt_const s y.2.1).prodMk (hasDerivAt_id s))
    have h2 := (hG.differentiable (by simp) (y.1, y.2.1, s)).hasFDerivAt
    exact hasFDerivAt_snd.comp_hasDerivAt s (hasFDerivAt_snd.comp_hasDerivAt s
      (h2.comp_hasDerivAt s h1))
  have hmono : StrictMonoOn (fun s : ℝ => (G (y.1, y.2.1, s)).2.2) (Ioo (-ε) ε) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s _ => (hder s).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [(hder s).deriv]
    exact (hball _ (hmem s (interior_subset hs))).2
  have h0 : (G (y.1, y.2.1, 0)).2.2 = 0 := (hball _ (hmem 0 h0')).1 rfl
  rcases lt_trichotomy y.2.2 0 with h1 | h1 | h1
  · have h2 : (G y).2.2 < (G (y.1, y.2.1, 0)).2.2 := hmono hy' h0' h1
    rw [sign_neg h1, sign_neg (h2.trans_eq h0)]
  · have h2 : y = (y.1, y.2.1, 0) := Prod.ext rfl (Prod.ext rfl h1)
    rw [h1, h2, h0]
  · have h2 : (G (y.1, y.2.1, 0)).2.2 < (G y).2.2 := hmono h0' hy' h1
    rw [sign_pos h1, sign_pos (h0.symm.trans_lt h2)]

end HalfSpace

/-! ### The band of the model half tube -/

/-- The parametrisation of the plane without the origin by angles and logarithms of radii. -/
def bandParam (p : ℝ × ℝ) : ℂ × ℝ × ℝ := (Real.exp p.2 * turn p.1, 0, 0)

/-- The parametrisation of the plane is smooth. -/
theorem contDiff_bandParam : ContDiff ℝ ∞ bandParam := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (Real.exp p.2 * turn p.1 : ℂ) := by
    unfold turn
    exact (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp contDiff_snd)).mul
      ((((contDiff_const (c := (2 * Real.pi : ℂ))).mul
        (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul contDiff_const).cexp)
  exact h.prodMk contDiff_const

/-- The derivative of the parametrisation of the plane. -/
theorem fderiv_bandParam (p v : ℝ × ℝ) : fderiv ℝ bandParam p v =
    (Real.exp p.2 * turn p.1 * (v.2 + 2 * Real.pi * v.1 * Complex.I), 0, 0) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => (Real.exp p.2 : ℂ)) _ p :=
    Complex.ofRealCLM.hasFDerivAt.comp p
      ((Real.hasDerivAt_exp p.2).comp_hasFDerivAt p hasFDerivAt_snd)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => turn p.1) _ p :=
    (((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).const_mul
      (2 * Real.pi : ℂ)).mul_const Complex.I).cexp
  have h3 : HasFDerivAt bandParam _ p := (h1.mul h2).prodMk (hasFDerivAt_const (0 : ℝ × ℝ) p)
  rw [h3.fderiv]
  refine Prod.ext ?_ rfl
  simp [turn]
  ring

/-- The radius of a point is the exponential of its second parameter. -/
theorem norm_bandParam_fst (p : ℝ × ℝ) : ‖(bandParam p).1‖ = Real.exp p.2 := by
  show ‖(Real.exp p.2 * turn p.1 : ℂ)‖ = _
  rw [norm_mul, norm_turn, mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le]

/-- The parametrisation avoids the origin of the plane. -/
theorem bandParam_fst_ne_zero (p : ℝ × ℝ) : (bandParam p).1 ≠ 0 :=
  norm_pos_iff.1 (by rw [norm_bandParam_fst]; exact Real.exp_pos _)

/-- Two parameters give the same point exactly when their radii agree and their angles differ by an
integer. -/
theorem bandParam_eq_iff {p p' : ℝ × ℝ} :
    bandParam p = bandParam p' ↔ p.2 = p'.2 ∧ ∃ k : ℤ, p.1 = p'.1 + k := by
  rw [← turn_eq_turn_iff]
  constructor
  · intro h
    have h1 : p.2 = p'.2 := Real.exp_injective (by
      rw [← norm_bandParam_fst, h, norm_bandParam_fst])
    have h2 : (Real.exp p.2 * turn p.1 : ℂ) = Real.exp p'.2 * turn p'.1 := congrArg Prod.fst h
    rw [h1] at h2
    exact ⟨h1, mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) h2⟩
  · rintro ⟨h1, h2⟩
    rw [bandParam, bandParam, h1, h2]

/-- The parametrisation of the plane is an immersion. -/
theorem injective_fderiv_bandParam (p : ℝ × ℝ) : Injective (fderiv ℝ bandParam p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [fderiv_bandParam] at hv
  have h1 := (mul_eq_zero.1 (congrArg Prod.fst hv)).resolve_left (bandParam_fst_ne_zero p)
  have h2 : v.2 = 0 := by simpa using congrArg Complex.re h1
  have h3 : v.1 = 0 := by simpa [Real.pi_ne_zero] using congrArg Complex.im h1
  exact Prod.ext h3 h2

/-- The band of the model half tube, in coordinates. -/
def band : Set (ℂ × ℝ × ℝ) := bandParam '' (univ ×ˢ Icc (-1) 1)

/-- The band consists of the points whose radius has a logarithm between `-1` and `1`. -/
theorem mem_band_iff {x : ℂ × ℝ × ℝ} : x ∈ band ↔ ∃ s t, |t| ≤ 1 ∧ bandParam (s, t) = x := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p.1, p.2, abs_le.2 hp.2, rfl⟩
  · rintro ⟨s, t, ht, rfl⟩
    exact ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩

/-- A point of the band lies in the plane and is not its origin. -/
theorem fst_ne_zero_of_mem_band {x : ℂ × ℝ × ℝ} (hx : x ∈ band) : x.1 ≠ 0 ∧ x.2 = 0 := by
  obtain ⟨p, -, rfl⟩ := hx
  exact ⟨bandParam_fst_ne_zero p, rfl⟩

/-- The band is compact. -/
theorem isCompact_band : IsCompact band := by
  have h : band = bandParam '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    refine subset_antisymm ?_ (image_mono (prod_mono_left (subset_univ _)))
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨(Int.fract p.1, p.2), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hp.2⟩, ?_⟩
    exact bandParam_eq_iff.2 ⟨rfl, -⌊p.1⌋, by
      rw [Int.cast_neg, ← sub_eq_add_neg]
      exact rfl⟩
  rw [h]
  exact (isCompact_Icc.prod isCompact_Icc).image contDiff_bandParam.continuous

/-- The circles whose radius has a logarithm between `-1` and `1` lie in the band. -/
theorem sphere_subset_band {t : ℝ} (ht : |t| ≤ 1) :
    sphere (0 : ℂ) (Real.exp t) ×ˢ {(0 : ℝ × ℝ)} ⊆ band := by
  intro x hx
  obtain ⟨s, rfl⟩ := exists_eq_of_mem_sphere hx
  exact mem_band_iff.2 ⟨s, t, ht, rfl⟩

/-! ### Maps of the band to itself -/

variable {G : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ}

/-- A map that is injective on the band with injective differentials there embeds the band. -/
theorem isBandFamily_comp_bandParam (hG : ContDiff ℝ ∞ G) (hinj : InjOn G band)
    (hder : ∀ x ∈ band, Injective (fderiv ℝ G x)) :
    Skein.IsBandFamily 𝓘(ℝ, ℂ × ℝ × ℝ) fun (_ : Fin 1) p => G (bandParam p) := by
  have hmem : ∀ {s t : ℝ}, |t| ≤ 1 → bandParam (s, t) ∈ band := fun h =>
    mem_band_iff.2 ⟨_, _, h, rfl⟩
  refine ⟨fun _ => (hG.comp contDiff_bandParam).contMDiff, fun _ s t => ?_, fun _ s t ht => ?_,
    fun i j s t s' t' ht ht' h => ⟨Subsingleton.elim i j, ?_⟩, fun _ _ _ _ =>
      BoundarylessManifold.isInteriorPoint⟩
  · exact congrArg G (bandParam_eq_iff.2 ⟨rfl, 1, by simp⟩)
  · rw [mfderiv_eq_fderiv]
    have h1 := fderiv_comp (s, t) (hG.differentiable (by simp) (bandParam (s, t)))
      (contDiff_bandParam.differentiable (by simp) (s, t))
    have h2 : Injective (fderiv ℝ (G ∘ bandParam) (s, t)) := by
      rw [h1]
      exact (hder _ (hmem ht)).comp (injective_fderiv_bandParam _)
    exact h2
  · obtain ⟨h1, k, hk⟩ := bandParam_eq_iff.1 (hinj (hmem ht) (hmem ht') h)
    have hk' : s = s' + k := hk
    exact ⟨h1, -k, by
      rw [Int.cast_neg, hk']
      ring⟩

/-- **The inner circle of the band** goes to a boundary circle of the band, and the differential
along it is triangular. -/
theorem exists_edge (hG : ContDiff ℝ ∞ G) (hinj : InjOn G band) (himage : G '' band = band)
    (hder : ∀ x ∈ band, Injective (fderiv ℝ G x)) :
    ∃ (κ e : ℝ) (φ : ℝ → ℝ), (κ = 1 ∨ κ = -1) ∧ (e = 1 ∨ e = -1) ∧ Continuous φ ∧
      (∀ t, φ (t + 1) = φ t + 1) ∧ StrictMono φ ∧
      ∀ t, G (bandParam (t, -1)) = bandParam (κ * φ t, -e) ∧ ∃ a c δ : ℝ, 0 < a ∧ 0 < δ ∧
        fderiv ℝ G (bandParam (t, -1)) (fderiv ℝ bandParam (t, -1) (1, 0)) =
          a • fderiv ℝ bandParam (κ * φ t, -e) (κ, 0) ∧
        fderiv ℝ G (bandParam (t, -1)) (fderiv ℝ bandParam (t, -1) (0, 1)) =
          c • fderiv ℝ bandParam (κ * φ t, -e) (κ, 0) +
            δ • fderiv ℝ bandParam (κ * φ t, -e) (0, e) := by
  have h1 := isBandFamily_comp_bandParam hG hinj hder
  have h2 := isBandFamily_comp_bandParam (G := id) contDiff_id (injOn_id _) fun x _ => by
    rw [fderiv_id]
    exact injective_id
  have h3 : Skein.bandSet (fun (_ : Fin 1) p => G (bandParam p)) =
      Skein.bandSet fun (_ : Fin 1) p => id (bandParam p) := by
    have h4 : ∀ F : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ,
        Skein.bandSet (fun (_ : Fin 1) p => F (bandParam p)) = F '' band := by
      intro F
      ext x
      constructor
      · rintro ⟨-, s, t, ht, rfl⟩
        exact mem_image_of_mem F (mem_band_iff.2 ⟨s, t, ht, rfl⟩)
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨s, t, ht, rfl⟩ := mem_band_iff.1 hy
        exact ⟨0, s, t, ht, rfl⟩
    rw [h4, h4, himage, image_id]
  obtain ⟨σ, hσ⟩ := h1.exists_edge_eq h2 h3
  obtain ⟨κ, e, φ, a, c, δ, hκ, he, hφ, hφ1, ha, hδ, h⟩ := hσ 0
  have hmem : ∀ t, bandParam (t, -1) ∈ band := fun t => mem_band_iff.2 ⟨t, -1, by simp, rfl⟩
  have hφinj : Injective φ := by
    intro s t hst
    have h4 := (h s).1
    rw [hst, ← (h t).1] at h4
    obtain ⟨-, k, hk⟩ := bandParam_eq_iff.1 (hinj (hmem s) (hmem t) h4)
    have hk' : s = t + k := hk
    rw [hk', apply_add_int hφ1] at hst
    rw [hk']
    linarith
  have hφ2 : StrictMono φ := (hφ.strictMono_of_inj hφinj).resolve_right fun h4 => by
    have h5 := h4 (zero_lt_one (α := ℝ))
    have h6 := hφ1 0
    rw [zero_add] at h6
    linarith
  refine ⟨κ, e, φ, hκ, he, hφ, hφ1, hφ2, fun t => ⟨(h t).1, a t, c t, δ t, ha t, hδ t, ?_⟩⟩
  have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ × ℝ × ℝ) (fun p => G (bandParam p)) (t, -1) =
      (fderiv ℝ G (bandParam (t, -1))).comp (fderiv ℝ bandParam (t, -1)) := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_comp (t, -1) (hG.differentiable (by simp) _)
      (contDiff_bandParam.differentiable (by simp) _)
  have h5 := (h t).2
  rw [h4] at h5
  rw [show (fun p => id (bandParam p)) = bandParam from rfl, mfderiv_eq_fderiv] at h5
  exact h5

/-! ### Two half tubes -/

variable {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace 4) B]
  {q q' : Circle × EuclideanHalfSpace 3 → B}

/-- **The change of coordinates between two half tubes round the same band.** -/
theorem exists_coordinateChange_band (hq : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q)
    (hinj : Injective q) (hq' : IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 3)) (𝓡∂ 4) ∞ q')
    (hinj' : Injective q') (hband : q '' (point '' band) = q' '' (point '' band)) :
    ∃ G : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ, ContDiff ℝ ∞ G ∧ InjOn G band ∧ G '' band = band ∧
      (∀ᶠ x in 𝓝ˢ band, 0 ≤ x.2.2 → q' (point (G x)) = q (point x)) ∧
      (∀ᶠ x in 𝓝ˢ band, SignType.sign (G x).2.2 = SignType.sign x.2.2) ∧
      ∀ x ∈ band, Bijective (fderiv ℝ G x) ∧ (∀ v, v.2.2 = 0 → (fderiv ℝ G x v).2.2 = 0) ∧
        0 < (fderiv ℝ G x (0, 0, 1)).2.2 := by
  have h0 : ∀ x ∈ band, x.2.2 = 0 := fun x hx => by rw [(fst_ne_zero_of_mem_band hx).2]; rfl
  have hrange : ∀ {q q' : Circle × EuclideanHalfSpace 3 → B},
      q '' (point '' band) = q' '' (point '' band) →
      ∀ x ∈ band, x.1 ≠ 0 ∧ 0 ≤ x.2.2 ∧ q (point x) ∈ range q' := by
    intro q q' h x hx
    obtain ⟨p, -, hp⟩ := h.le (mem_image_of_mem q (mem_image_of_mem point hx))
    exact ⟨(fst_ne_zero_of_mem_band hx).1, (h0 x hx).ge, p, hp⟩
  obtain ⟨G, hG, hGq⟩ := exists_coordinateChange hq hq' hinj' isCompact_band (hrange hband)
  obtain ⟨G', hG', hGq'⟩ := exists_coordinateChange hq' hq hinj isCompact_band (hrange hband.symm)
  have key : ∀ {q q' : Circle × EuclideanHalfSpace 3 → B} {G G' : ℂ × ℝ × ℝ → ℂ × ℝ × ℝ},
      Injective q → Injective q' → q '' (point '' band) = q' '' (point '' band) →
      ContDiff ℝ ∞ G → (∀ᶠ x in 𝓝ˢ band, 0 ≤ x.2.2 →
        (G x).1 ≠ 0 ∧ 0 ≤ (G x).2.2 ∧ q' (point (G x)) = q (point x)) →
      (∀ᶠ x in 𝓝ˢ band, 0 ≤ x.2.2 →
        (G' x).1 ≠ 0 ∧ 0 ≤ (G' x).2.2 ∧ q (point (G' x)) = q' (point x)) →
      MapsTo G band band ∧ ∀ x ∈ band, ∀ᶠ y in 𝓝 x, 0 ≤ y.2.2 → G' (G y) = y := by
    intro q q' G G' hinj hinj' hband hG hGq hGq'
    have hmaps : MapsTo G band band := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := (eventually_nhdsSet_iff_forall.1 hGq x hx).self_of_nhds (h0 x hx).ge
      obtain ⟨-, ⟨y, hy, rfl⟩, hyx⟩ := hband.le (mem_image_of_mem q (mem_image_of_mem point hx))
      have h4 := congrArg coord (hinj' (h3.trans hyx.symm))
      rw [coord_point h1 h2, coord_point (fst_ne_zero_of_mem_band hy).1 (h0 y hy).ge] at h4
      rwa [h4]
    refine ⟨hmaps, fun x hx => ?_⟩
    have h1 := hG.continuous.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.1 hGq' (G x) (hmaps hx))
    filter_upwards [eventually_nhdsSet_iff_forall.1 hGq x hx, h1,
      continuousAt_fst.eventually_ne (fst_ne_zero_of_mem_band hx).1] with y h2 h3 h4 h5
    obtain ⟨-, h6, h7⟩ := h2 h5
    obtain ⟨h8, h9, h10⟩ := h3 h6
    have h11 := congrArg coord (hinj (h10.trans h7))
    rwa [coord_point h8 h9, coord_point h4 h5] at h11
  obtain ⟨hmaps, hleft⟩ := key hinj hinj' hband hG hGq hGq'
  obtain ⟨hmaps', hright⟩ := key hinj' hinj hband.symm hG' hGq' hGq
  have hbd : ∀ x ∈ band, ∀ᶠ y in 𝓝 x, 0 ≤ y.2.2 →
      0 ≤ (G y).2.2 ∧ (y.2.2 = 0 → (G y).2.2 = 0) := by
    intro x hx
    filter_upwards [eventually_nhdsSet_iff_forall.1 hGq x hx] with y h1 h2
    obtain ⟨-, h3, h4⟩ := h1 h2
    refine ⟨h3, fun h5 => h3.antisymm' (not_lt.1 fun h6 => ?_)⟩
    exact h5.not_gt ((pos_iff_of_apply_eq hq hq' h2 h3 h4).1 h6)
  have hder : ∀ x ∈ band, Bijective (fderiv ℝ G x) := by
    intro x hx
    have h1 : Injective (fderiv ℝ G x) := LeftInverse.injective
      (g := fderiv ℝ G' (G x)) (fderiv_fderiv_apply_of_halfSpace (hG.differentiable (by simp) x)
        (hG'.differentiable (by simp) _) (h0 x hx).ge (hleft x hx))
    exact ⟨h1, (LinearMap.injective_iff_surjective (f := (fderiv ℝ G x).toLinearMap)).1 h1⟩
  have hder' : ∀ x ∈ band, _ := fun x hx =>
    fderiv_snd_snd (hG.differentiable (by simp) x) (h0 x hx) (hbd x hx) (hder x hx).2
  have hl : LeftInvOn G' G band := fun x hx => (hleft x hx).self_of_nhds (h0 x hx).ge
  refine ⟨G, hG, hl.injOn, (hmaps.image_subset).antisymm fun x hx =>
    ⟨G' x, hmaps' hx, (hright x hx).self_of_nhds (h0 x hx).ge⟩, hGq.mono fun x h1 h2 => (h1 h2).2.2,
    eventually_nhdsSet_iff_forall.2 fun x hx => ?_, fun x hx => ⟨hder x hx, hder' x hx⟩⟩
  exact eventually_sign_snd_snd hG (h0 x hx) ((hbd x hx).mono fun y h1 h2 => (h1 h2.ge).2 h2)
    (hder' x hx).2

end FurtherNotions.RelativeHandlebody.HalfTube
