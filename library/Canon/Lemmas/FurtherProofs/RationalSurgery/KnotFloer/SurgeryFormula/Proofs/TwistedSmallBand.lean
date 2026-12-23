/-
The band along a curve of fractional slope on the surface of a tube frame.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandOrientation
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TubeFrame
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.FractionalStrands

/-!
# The band along a curve of fractional slope

The points of the boundary torus within a small angle of the loop of a slope function are on the
surface and form a band about the curve, whose core is the curve and whose height is the angle
to it in units of the width.  The band is positive, as over the middle of a window its first
coordinate runs down the heights of the band of the meridian and its second one up the levels.

## Main definitions

* `KnotFloer.SurgeryFormula.IsCurveBand`: the band.

## Main results

* `KnotFloer.SurgeryFormula.exists_isCurveBand_of_tube`: it exists inside a tube of the loop.
* `KnotFloer.SurgeryFormula.exists_isCurveBand`: it exists for all small widths.
* `KnotFloer.SurgeryFormula.IsCurveBand.bandArea_pos`: it is positive.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {q : ℕ} {N : ℤ} {Λ : ℝ → ℝ}

/-- Near the graph of a slope function there is no other branch, and no point of a closed set that
misses it. -/
theorem IsSlopeLevel.exists_tube (h : IsSlopeLevel q N Λ) {Z : Set Y} (hZ : IsClosed Z)
    (hoff : ∀ x, torusPoint T x (Λ x) ∉ Z) :
    ∃ g > 0, ∀ x d, |d| < g → torusPoint T x (Λ x + d) ∉ Z ∧
      ∀ k l : ℤ, Λ (x + k * (2 * π)) = Λ x + d + l * (2 * π) →
        d = 0 ∧ ∃ c : ℤ, k = c * q := by
  have hq : (0 : ℤ) < q := by exact_mod_cast h.pos
  have hper : 0 < (q : ℝ) * (2 * π) := mul_pos (by exact_mod_cast h.pos) Real.two_pi_pos
  have hc := h.contDiff.continuous
  set P : ℝ × ℝ → Prop := fun p => torusPoint T p.1 (Λ p.1 + p.2) ∉ Z ∧
    ∀ r ∈ Ioo 0 q, Circle.exp (Λ (p.1 + (r : ℕ) * (2 * π))) ≠ Circle.exp (Λ p.1 + p.2) with hP
  have hopen : ∀ x ∈ Icc (0 : ℝ) (q * (2 * π)), ∀ᶠ z in 𝓝 ((0 : ℝ), x), P (z.2, z.1) := by
    intro x _
    refine Filter.Eventually.and ?_ ((finite_Ioo 0 q).eventually_all.2 fun r hr => ?_)
    · refine ((continuous_torusPoint (T := T)).comp
        (continuous_snd.prodMk ((hc.comp continuous_snd).add continuous_fst))).continuousAt
          |>.preimage_mem_nhds (hZ.isOpen_compl.mem_nhds ?_)
      simpa using hoff x
    · refine ((Circle.exp.continuous.comp (hc.comp (continuous_snd.add continuous_const))).prodMk
        (Circle.exp.continuous.comp ((hc.comp continuous_snd).add continuous_fst))).continuousAt
          |>.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds ?_)
      simp only [mem_compl_iff, mem_diagonal_iff, comp_apply, Pi.add_apply, add_zero]
      intro e
      obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 e
      obtain ⟨c, hc'⟩ := h.separated x r l (by push_cast; exact hl)
      obtain ⟨hr0, hrq⟩ := hr
      have h1 : (q : ℤ) * c < q * 1 := by omega
      have h2 : (q : ℤ) * 0 < q * c := by omega
      have := lt_of_mul_lt_mul_left h1 hq.le
      have := lt_of_mul_lt_mul_left h2 hq.le
      omega
  obtain ⟨g, hg, hball⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := q * (2 * π))).eventually_forall_of_forall_eventually
      (P := fun d x => P (x, d)) hopen)
  refine ⟨min g π, lt_min hg Real.pi_pos, fun x d hd => ?_⟩
  obtain ⟨hdg, hdπ⟩ := lt_min_iff.1 hd
  set k₀ := toIcoDiv hper 0 x
  set x₀ := toIcoMod hper 0 x
  have hx₀ := toIcoMod_mem_Ico hper 0 x
  have hx : x = x₀ + k₀ * (q * (2 * π)) := by
    rw [← zsmul_eq_mul]
    exact (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm
  have hgood : P (x₀, d) := hball (by rwa [Real.dist_eq, sub_zero]) x₀
    ⟨hx₀.1, by linarith [hx₀.2]⟩
  refine ⟨?_, fun k l hkl => ?_⟩
  · rw [hx, h.add_int_mul, show torusPoint T (x₀ + k₀ * (q * (2 * π))) (Λ x₀ +
      k₀ * (N * (2 * π)) + d) = torusPoint T x₀ (Λ x₀ + d) from
      torusPoint_eq_iff.2 ⟨⟨k₀ * q, by push_cast; ring⟩, k₀ * N, by push_cast; ring⟩]
    exact hgood.1
  · have hk := Int.emod_add_mul_ediv k q
    set r := k % (q : ℤ)
    set c := k / (q : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hq.ne'
    have hrq : r < q := Int.emod_lt_of_pos _ hq
    have hsplit : Λ (x₀ + r * (2 * π)) = Λ x₀ + d + ((l - c * N : ℤ) : ℝ) * (2 * π) := by
      have e : x + k * (2 * π) =
          x₀ + r * (2 * π) + ((k₀ + c : ℤ) : ℝ) * (q * (2 * π)) := by
        rw [hx, ← hk]
        push_cast
        ring
      rw [e, h.add_int_mul, hx, h.add_int_mul] at hkl
      push_cast at hkl ⊢
      linarith
    rcases hr0.eq_or_lt with e | e
    · rw [← e, Int.cast_zero, zero_mul, add_zero] at hsplit
      obtain ⟨hd1, hd2⟩ := abs_lt.1 hdπ
      have hl1 : (((l - c * N : ℤ)) : ℝ) < 1 := by nlinarith [Real.pi_pos]
      have hl2 : (-1 : ℝ) < ((l - c * N : ℤ)) := by nlinarith [Real.pi_pos]
      have hl1' : l - c * N < 1 := by exact_mod_cast hl1
      have hl2' : -1 < l - c * N := by exact_mod_cast hl2
      rw [show l - c * N = 0 by omega, Int.cast_zero, zero_mul] at hsplit
      exact ⟨by linarith, c, by linarith⟩
    · exfalso
      lift r to ℕ using hr0 with r'
      refine hgood.2 r' ⟨by exact_mod_cast e, by exact_mod_cast hrq⟩
        (Circle.exp_eq_exp.2 ⟨l - c * N, ?_⟩)
      simpa using hsplit

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : S → Y}

/-- *A band along the loop of a slope function* of width `ρ`: on the strip its height is the
angle to the loop in units of `ρ`. -/
structure IsCurveBand (T : Knot.Tube K) (ι : S → Y) (q : ℕ) (Λ : ℝ → ℝ) (ρ : ℝ)
    (G : ℝ × ℝ → S) : Prop where
  isBand : IsBand G
  pos : 0 < ρ
  apply_eq : ∀ p : ℝ × ℝ, |p.2| < 1 →
    ι (G p) = torusPoint T ((q : ℝ) * p.1) (Λ (q * p.1) + ρ * p.2)

namespace IsCurveBand

variable {ρ : ℝ} {G : ℝ × ℝ → S} (hG : IsCurveBand T ι q Λ ρ G) (hι : Injective ι)

include hG hι

/-- A curve with the angle `Λ + ρ u` at a parameter is there the point at the height `u`. -/
theorem eq_of_torusPoint {p : S} {y u w : ℝ} (hu : |u| < 1) (hp : ι p = torusPoint T (q * y) w)
    {l : ℤ} (hw : w = Λ (q * y) + ρ * u + l * (2 * π)) : p = G (y, u) :=
  hι (by
    rw [hp, hG.apply_eq _ hu]
    exact torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, l, hw⟩)

/-- The core is the curve. -/
theorem apply_zero {γ : Circle → S} (h : IsSlopeLevel q N Λ)
    (hγ : ∀ u, ι (γ u) = torusLoop T q Λ u) (y : ℝ) : γ (Circle.exp y) = G (y, 0) :=
  hG.eq_of_torusPoint hι (l := 0) (w := Λ (q * y)) (by simp)
    (by rw [hγ, h.torusLoop_exp]) (by simp)

end IsCurveBand

section Existence

variable [T2Space Y] [IsManifold (𝓡 3) ∞ Y] {oY : Manifold.Orientation (𝓡 3) Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  [IsManifold 𝓘(ℝ, ℂ) ∞ S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}

omit [T2Space X] in
/-- **The band in a tube**: the width may be a quarter of that of a tube about the loop that
misses the feet and the other branches. -/
theorem exists_isCurveBand_of_tube (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) (hΛ : IsSlopeLevel q N Λ) {g ρ : ℝ} (hρ : 0 < ρ)
    (hρg : ρ ≤ g / 4)
    (htube : ∀ x d, |d| < g → torusPoint T x (Λ x + d) ∉ ⋃ i, φ i '' closedFeet ∧
      ∀ k l : ℤ, Λ (x + k * (2 * π)) = Λ x + d + l * (2 * π) → d = 0 ∧ ∃ c : ℤ, k = c * q) :
    ∃ G, IsCurveBand T (level C ∘ Φ) q Λ ρ G := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast hΛ.pos.ne'
  have hg : 0 < g := by linarith
  set plane : ℝ × ℝ → Y := fun p =>
    torusPoint T ((q : ℝ) * p.1) (Λ (q * p.1) + ρ * clampParam p.2) with hplane
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ plane := by
    refine (T.contMDiff 0).comp (ContMDiff.prodMk
      (contDiff_const.mul contDiff_fst).contMDiff ?_)
    simp only [Circle.coe_exp]
    exact (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      ((hΛ.contDiff.comp (contDiff_const.mul contDiff_fst)).add
        (contDiff_const.mul (contDiff_clampParam.comp contDiff_snd)))).mul
      contDiff_const)).contMDiff
  have hsmall : ∀ u, |ρ * clampParam u| < g := fun u => by
    rw [abs_mul, abs_of_pos hρ]
    calc ρ * |clampParam u| ≤ ρ * 2 := mul_le_mul_of_nonneg_left (abs_clampParam_le u) hρ.le
      _ < g := by linarith
  obtain ⟨γ, hγs, hγ⟩ := exists_contMDiff_lift (X := X) h.isLocalDiffeomorph h.injective hsm (by
    rw [h.range_level, frontier_tunnelBody hφ]
    rintro _ ⟨x, rfl⟩
    exact Or.inl ⟨torusPoint_mem_boundaryTorus _ _, fun hm => (htube _ _ (hsmall x.2)).1
      (iUnion_mono (fun i => image_mono fun y (hy : y ∈ tunnelFeet) =>
        (⟨hy.1, hy.2.le⟩ : y ∈ closedFeet)) hm)⟩)
  set G : ℝ × ℝ → S := Φ.symm ∘ γ with hGd
  have hGs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ G := Φ.symm.contMDiff.comp hγs
  have hlev : ∀ x, level C (Φ (G x)) = plane x := fun x => by
    rw [hGd, comp_apply, Φ.apply_symm_apply, hγ]
  have hlevi : Injective (level C) := fun _ _ e => congrArg Prod.fst (h.injective e)
  refine ⟨G, ⟨hGs, fun s u => Φ.injective (hlevi ?_), fun x hx => ?_, fun x y hx hy e => ?_⟩, hρ,
    fun p hp => by
    simp only [comp_apply]
    rw [hlev]
    simp only [hplane, clampParam_of_abs_le hp.le]⟩
  · refine (hlev _).trans (Eq.trans ?_ (hlev _).symm)
    refine torusPoint_eq_iff.2 ⟨⟨q, by push_cast; ring⟩, N, ?_⟩
    simp only
    rw [mul_add, hΛ.add_period]
    ring
  · set z : ℝ × ℝ → ℂ := fun p => (Circle.exp (Λ (q * p.1) + ρ * p.2) : ℂ) with hz
    have he : plane =ᶠ[𝓝 x] T 0 ∘ fun p : ℝ × ℝ => ((q : ℝ) * p.1, z p) := by
      filter_upwards [(continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds hx)] with y hy
      simp only [hplane, hz, torusPoint, comp_apply, clampParam_of_abs_le (le_of_lt hy)]
    have hZ : HasFDerivAt z
        ((ContinuousLinearMap.toSpanSingleton ℝ ((z x) * Complex.I)).comp
          ((deriv Λ (q * x.1) * q) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            ρ • ContinuousLinearMap.snd ℝ ℝ ℝ)) x := by
      have h1 : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ))
          ((Circle.exp (Λ (q * x.1) + ρ * x.2) : ℂ) * Complex.I) (Λ (q * x.1) + ρ * x.2) := by
        simpa only [Circle.coe_exp, id_eq, Complex.ofReal_one, one_mul] using
          (((hasDerivAt_id (Λ (q * x.1) + ρ * x.2)).ofReal_comp).mul_const Complex.I).cexp
      refine HasFDerivAt.comp (g := fun u : ℝ => (Circle.exp u : ℂ))
        (f := fun p : ℝ × ℝ => Λ (q * p.1) + ρ * p.2) x h1.hasFDerivAt ?_
      refine HasFDerivAt.add ?_ (hasFDerivAt_snd.const_mul ρ)
      exact (((hΛ.contDiff.differentiable (by simp) _).hasDerivAt.comp x.1
        (((hasDerivAt_id x.1).const_mul (q : ℝ)).congr_deriv (mul_one _))).comp_hasFDerivAt x
          hasFDerivAt_fst)
    have hcomp := ((T.contMDiff 0).mdifferentiable (by simp) ((q : ℝ) * x.1, z x)).hasMFDerivAt.comp
      x
      ((hasFDerivAt_fst (p := x)).const_mul (q : ℝ) |>.hasMFDerivAt.prodMk hZ.hasMFDerivAt)
    have hinjY : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) plane x) := by
      rw [he.mfderiv_eq, hcomp.mfderiv]
      refine Injective.comp (g := mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T 0)
        ((q : ℝ) * x.1, z x)) (T.mfderiv_injective 0 _) ?_
      intro v w hvw
      have hvw' : ((q : ℝ) * (v : ℝ × ℝ).1,
            (deriv Λ (q * x.1) * q * (v : ℝ × ℝ).1 + ρ * (v : ℝ × ℝ).2) • (z x * Complex.I)) =
          ((q : ℝ) * (w : ℝ × ℝ).1,
            (deriv Λ (q * x.1) * q * (w : ℝ × ℝ).1 + ρ * (w : ℝ × ℝ).2) • (z x * Complex.I)) := hvw
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hvw'
      simp only at h1 h2
      have h3 := smul_left_injective ℝ
        (mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero) h2
      have h4 : (v : ℝ × ℝ).1 = (w : ℝ × ℝ).1 := mul_left_cancel₀ hq h1
      simp only [h4] at h3
      exact Prod.ext h4 (mul_left_cancel₀ hρ.ne' (by linarith))
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x) := by
      rw [hGd, mfderiv_comp x (Φ.symm.contMDiff.mdifferentiable (by simp) _)
        (hγs.mdifferentiable (by simp) _)]
      refine Injective.comp (g := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) Φ.symm (γ x)) ?_
        (injective_mfderiv_of_level h.isLocalDiffeomorph hγ (hγs.mdifferentiable (by simp) _) hinjY)
      rw [← Φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (Φ.symm.mfderivToContinuousLinearEquiv (by simp) (γ x)).injective
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hGs y) ?_
    set A : (ℝ × ℝ) →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) G x
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A.toLinearMap) (by simp [Complex.finrank_real_complex])).1 hinj⟩
  · have e' := congrArg (fun p => level C (Φ p)) e
    simp only [hlev, hplane, clampParam_of_abs_le hx.le, clampParam_of_abs_le hy.le] at e'
    obtain ⟨⟨k, hk⟩, l, hl⟩ := torusPoint_eq_iff.1 e'
    have hd : |ρ * (y.2 - x.2)| < g := by
      rw [abs_mul, abs_of_pos hρ]
      have := abs_sub y.2 x.2
      nlinarith
    rw [hk] at hl
    obtain ⟨h0, c, rfl⟩ := (htube _ _ hd).2 k l (by linarith)
    refine ⟨by linarith [(mul_eq_zero.1 h0).resolve_left hρ.ne'], c, ?_⟩
    refine mul_left_cancel₀ hq ?_
    push_cast at hk
    linarith

omit [T2Space X] in
/-- **The band exists** for all small widths when the loop misses the feet. -/
theorem exists_isCurveBand (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (hΛ : IsSlopeLevel q N Λ)
    (hoff : ∀ x, torusPoint T x (Λ x) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ G, IsCurveBand T (level C ∘ Φ) q Λ ρ G := by
  obtain ⟨g, hg, htube⟩ := hΛ.exists_tube (T := T)
    (isClosed_iUnion_of_finite fun i =>
      (isCompact_closedFeet.image (continuous_chart hφ i)).isClosed) hoff
  exact ⟨g / 4, by linarith, fun ρ hρ hρg => exists_isCurveBand_of_tube h hφ hΛ hρ hρg htube⟩

end Existence

section Positive

variable [RiemannSurface S] {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {ρ : ℝ}
  {G : ℝ × ℝ → S}

/-- **The band is positive**: its area has the sign of that of the band of the meridian. -/
theorem IsCurveBand.bandArea_pos {A : ℤ → ℝ → ℝ}
    (hG : IsCurveBand T ι q (stackedLevel N a₀ δ₀ A) ρ G) (W : IsTubeFrame T φ ι F a₀ δ₀ σ)
    (hι : Injective ι) (hA : IsAngleStrands q N A) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    0 < HS.bandArea G (G p) p := by
  set Λ := stackedLevel N a₀ δ₀ A
  have hq : (0 : ℝ) < q := by exact_mod_cast hA.pos
  have hδ := W.pos
  set y₀ := a₀ / q with hy₀
  set p₀ : ℝ × ℝ := (y₀, 0) with hp₀
  set B := F.band F.μ with hB
  obtain ⟨z, hz⟩ : ∃ z, G p₀ = B (z, 0) := ⟨Λ a₀, hι (by
    rw [hG.apply_eq p₀ (by simp [hp₀]), W.level_band _ (by simp), hp₀, hy₀]
    simp only [mul_div_cancel₀ _ hq.ne', W.angle_zero, mul_zero, add_zero, sub_zero]
    rfl)⟩
  have hloc := (F.isBand F.μ).isLocalDiffeomorphAt (z, 0) (by simp)
  set R : ℝ × ℝ → ℝ × ℝ := fun r => hloc.localInverse (G r) with hRd
  have hsrc : G p₀ ∈ hloc.localInverse.source := hz ▸ hloc.localInverse_mem_source
  have hR0 : R p₀ = (z, 0) := by
    simp only [hRd, hz, hB]
    exact hloc.localInverse_eqOn_left hloc.localInverse_mem_target
  have hRs : ContDiffAt ℝ ∞ R p₀ := contMDiffAt_iff_contDiffAt.1
    ((hloc.contmdiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hsrc)).comp p₀ (hG.isBand.contMDiff p₀))
  have hRc := hRs.continuousAt
  have hnear : ∀ᶠ r in 𝓝 p₀, G r = B (R r) := by
    filter_upwards [hG.isBand.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hloc.localInverse_open_source.mem_nhds hsrc)] with r hr
    exact (hloc.localInverse_right_inv hr).symm
  -- the two coordinates
  have hc1 : ∀ᶠ r in 𝓝 p₀, |(R r).2| < 1 / 2 ∧ |r.2| < 1 / 2 ∧
      |(q : ℝ) * r.1 - a₀| < 1 := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · exact (continuous_abs.comp continuous_snd).continuousAt.comp hRc
        |>.preimage_mem_nhds (Iio_mem_nhds (by simp [comp_apply, hR0]))
    · exact (continuous_abs.comp continuous_snd).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simp [comp_apply, hp₀]))
    · exact (by fun_prop : Continuous fun r : ℝ × ℝ => |(q : ℝ) * r.1 - a₀|).continuousAt
        |>.preimage_mem_nhds (Iio_mem_nhds (by simp [hp₀, hy₀, mul_div_cancel₀ _ hq.ne']))
  have heq : ∀ᶠ r in 𝓝 p₀, (R r).2 = -((q : ℝ) * r.1 - a₀) / δ₀ ∧
      ∃ l : ℤ, σ (R r) = Λ (q * r.1) + ρ * r.2 + l * (2 * π) := by
    filter_upwards [hnear, hc1] with r hr ⟨h1, h2, h3⟩
    have e := hG.apply_eq r (h2.trans (by norm_num))
    rw [hr, hB, W.level_band _ (h1.trans (by norm_num))] at e
    obtain ⟨⟨k, hk⟩, l, hl⟩ := torusPoint_eq_iff.1 e
    have hk0 : k = 0 := by
      have hb : |δ₀ * (R r).2| < 1 := by
        rw [abs_mul, abs_of_pos hδ]
        nlinarith [W.le_one, abs_nonneg (R r).2]
      obtain ⟨a1, a2⟩ := abs_lt.1 hb
      obtain ⟨b1, b2⟩ := abs_lt.1 h3
      have k1 : (k : ℝ) < 1 := by nlinarith [Real.pi_gt_three]
      have k2 : (-1 : ℝ) < k := by nlinarith [Real.pi_gt_three]
      have k1' : k < 1 := by exact_mod_cast k1
      have k2' : -1 < k := by exact_mod_cast k2
      omega
    refine ⟨?_, l, hl⟩
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
    rw [eq_div_iff hδ.ne']
    linarith
  set DR := fderiv ℝ R p₀
  have hDR : HasFDerivAt R DR p₀ := (hRs.differentiableAt (by simp)).hasFDerivAt
  have hd2 : (DR (1, 0)).2 = -(q : ℝ) / δ₀ ∧ (DR (0, 1)).2 = 0 := by
    have h1 : HasFDerivAt (fun r => (R r).2)
        ((-(q : ℝ) / δ₀) • ContinuousLinearMap.fst ℝ ℝ ℝ) p₀ := by
      have h2 : HasFDerivAt (fun r : ℝ × ℝ => -((q : ℝ) * r.1 - a₀) * (1 / δ₀))
          ((1 / δ₀) • -((q : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p₀ :=
        ((hasFDerivAt_fst.const_mul (q : ℝ)).sub_const a₀).neg.mul_const (1 / δ₀)
      refine (h2.congr_fderiv ?_).congr_of_eventuallyEq ?_
      · ext <;> simp; ring
      · filter_upwards [heq] with r hr
        rw [hr.1]
        ring
    have e := (hasFDerivAt_snd.comp p₀ hDR).unique h1
    have e1 := DFunLike.congr_fun e (1, 0)
    have e2 := DFunLike.congr_fun e (0, 1)
    exact ⟨by simpa using e1, by simpa using e2⟩
  have hd1 : (DR (0, 1)).1 = ρ := by
    have hline : HasDerivAt (fun u : ℝ => (R (y₀, u)).1) (DR (0, 1)).1 0 :=
      (hasFDerivAt_fst (p := R p₀)).comp_hasDerivAt (f := fun u : ℝ => R (y₀, u)) 0
        (hDR.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 y₀).prodMk (hasDerivAt_id 0)) rfl)
    set g : ℝ → ℝ := fun u => ((R (y₀, u)).1 - Λ a₀ - ρ * u) / (2 * π) with hgd
    have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∃ l : ℤ, g u = l := by
      filter_upwards [((by fun_prop : Continuous fun u : ℝ => (y₀, u)).tendsto' 0 p₀ rfl).eventually
        heq] with u ⟨hu, l, hl⟩
      have hu0 : (R (y₀, u)).2 = 0 := by
        rw [hu]
        simp [hy₀, mul_div_cancel₀ _ hq.ne']
      refine ⟨l, ?_⟩
      rw [show R (y₀, u) = ((R (y₀, u)).1, 0) from Prod.ext rfl hu0, W.angle_zero] at hl
      simp only [hy₀, mul_div_cancel₀ _ hq.ne'] at hl
      rw [hgd, div_eq_iff Real.two_pi_pos.ne']
      linarith
    have hgc : ContinuousAt g 0 := ((hline.continuousAt.sub continuousAt_const).sub
      (continuousAt_const.mul continuousAt_id)).div_const _
    have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
      filter_upwards [hev, hgc.preimage_mem_nhds (Ioo_mem_nhds (by linarith : g 0 - 1 / 2 < g 0)
        (by linarith : g 0 < g 0 + 1 / 2))] with u ⟨l, hl⟩ hu
      obtain ⟨l₀, hl₀⟩ := hev.self_of_nhds
      simp only [mem_preimage, mem_Ioo, hl, hl₀] at hu ⊢
      have k1 : ((l - l₀ : ℤ) : ℝ) < 1 := by push_cast; linarith [hu.2]
      have k2 : (-1 : ℝ) < ((l - l₀ : ℤ) : ℝ) := by push_cast; linarith [hu.1]
      have k1' : l - l₀ < 1 := by exact_mod_cast k1
      have k2' : -1 < l - l₀ := by exact_mod_cast k2
      rw [show l = l₀ by omega]
    have h2 : HasDerivAt (fun u : ℝ => (R (y₀, u)).1) ρ 0 := by
      refine (((hasDerivAt_id 0).const_mul ρ).const_add (Λ a₀ + 2 * π * g 0)).congr_deriv
        (mul_one ρ) |>.congr_of_eventuallyEq ?_
      filter_upwards [hconst] with u hu
      rw [← hu, hgd]
      simp only [id_eq]
      field_simp
      ring
    exact hline.unique h2
  -- the area
  rw [hG.isBand.bandArea_pos_iff hp, ← hG.isBand.bandArea_pos_iff (p := p₀) (by simp [hp₀]),
    HS.bandArea]
  have hcomp : fderiv ℝ (fun r => chartAt ℂ (G p₀) (G r)) p₀ =
      (bandDeriv B (z, 0)).comp DR := by
    refine HasFDerivAt.fderiv ?_
    have hb := (F.isBand F.μ).hasFDerivAt_bandDeriv (z, 0)
    rw [← hB, ← hz] at hb
    refine (HasFDerivAt.comp (g := chartAt ℂ (G p₀) ∘ B) (g' := bandDeriv B (z, 0)) p₀
      (by rw [hR0]; exact hb) hDR).congr_of_eventuallyEq ?_
    filter_upwards [hnear] with r hr
    rw [comp_apply, comp_apply, hr]
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    FloerAnalysis.Isotopy.signedArea_map, hd2.1, hd2.2, hd1]
  refine mul_pos ?_ (F.band_pos F.μ (z, 0) (by simp))
  have : 0 < (q : ℝ) / δ₀ * ρ := mul_pos (div_pos hq hδ) hG.pos
  rw [neg_div]
  linarith

end Positive

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
