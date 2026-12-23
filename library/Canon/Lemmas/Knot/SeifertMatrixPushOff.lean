/-
Pushing a surface in Euclidean 3-space off itself along a normal field.
-/
import Canon.Knot.Seifert
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.GaussLinking
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Pushing a surface off itself

Let `F` be a compact smooth surface in `ℝ³`, with or without boundary, and `ν` a field of vectors
that is continuous on `F` and orthogonal to the velocities of the curves of `F`.  This file
proves, in terms that do not mention Seifert matrices, that

* for every `κ > 0`, a point `p` of `F` moved by a short vector `u ≠ 0` in the cone
  `⟨ν p, u⟩ ≥ κ |u|` is no longer in `F` (`Knot.exists_pos_forall_add_notMem_of_cone`);
* in particular, when `ν` has length one on `F`, the map `p ↦ p + ε ν(p)` carries `F` off itself
  for every small enough `ε > 0` (`Knot.eventually_forall_add_smul_notMem`);
* hence, when `ν` is smooth, the linking number of a smooth closed curve of `F` with the
  push-off by `ε` of another one is the same for all small `ε > 0`
  (`Knot.exists_eventually_curveLinkingNumber_add_smul_eq`).

The first statement is local and then follows by compactness.  Near a point `p₀` of `F` a chart
of `ℝ³` flattens `F` into the plane `y₀ = 0`, and the pairing with `ν p₀` is a multiple of the
first coordinate of the differential of the chart (`Knot.inner_eq_mul_of_surface_chart`).  So this
first coordinate has a derivative of constant sign along short segments in the cone that start
at points of `F` near `p₀`, and by the mean value theorem it cannot vanish at both ends of such a
segment (`Knot.exists_pos_forall_add_notMem_of_chart`).
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- Near a point `p₀` at which a chart `φ` flattens `F` into the coordinate plane `y₀ = 0` and the
vector `ν p₀` pairs with every vector as a multiple of the first coordinate of its image under
the differential of the chart, a point `q` of `F` moved by a short vector `u` in the cone
`⟨ν q, u⟩ ≥ κ |u|` around the direction of `ν q` is no longer in `F`: by the mean value theorem the
first coordinate of the chart cannot vanish at both ends of the segment from `q` to `q + u`. -/
theorem exists_pos_forall_add_notMem_of_chart {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : p₀ ∈ φ.source) (hν : ContinuousWithinAt ν F p₀)
    (hF : ∀ q ∈ φ.source ∩ F, φ q 0 = 0) {c : ℝ}
    (hc : ∀ x, inner ℝ (ν p₀) x = fderiv ℝ φ p₀ x 0 * c) {κ : ℝ} (hκ : 0 < κ) :
    ∃ r > 0, ∀ q ∈ F, dist q p₀ < r → ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 → ‖u‖ < r →
      κ * ‖u‖ ≤ inner ℝ (ν q) u → q + u ∉ F := by
  have hsm : ContDiffOn ℝ ∞ φ φ.source := (contMDiffOn_of_mem_maximalAtlas hφ).contDiffOn
  have hcf : ContinuousAt (fderiv ℝ φ) p₀ :=
    (hsm.continuousOn_fderiv_of_isOpen φ.open_source (by simp)).continuousAt
      (φ.open_source.mem_nhds hp₀)
  set η : ℝ := κ / (4 * (|c| + 1)) with hη
  have hc1 : 0 < |c| + 1 := by positivity
  have hη0 : 0 < η := by positivity
  have hηc : η * |c| ≤ κ / 4 := by
    rw [hη, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg c]
  obtain ⟨r₁, hr₁, hd⟩ := Metric.continuousAt_iff.1 hcf η hη0
  obtain ⟨r₂, hr₂, hball⟩ := Metric.isOpen_iff.1 φ.open_source p₀ hp₀
  obtain ⟨r₃, hr₃, hn⟩ := Metric.continuousWithinAt_iff.1 hν (κ / 2) (by positivity)
  refine ⟨min (min r₁ r₂ / 2) r₃, by positivity, ?_⟩
  intro q hq hqd u hu hur hcone hmem
  have hqd' : dist q p₀ < min r₁ r₂ / 2 := lt_of_lt_of_le hqd (min_le_left _ _)
  have hur' : ‖u‖ < min r₁ r₂ / 2 := lt_of_lt_of_le hur (min_le_left _ _)
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, dist (q + s • u) p₀ < min r₁ r₂ := by
    intro s hs
    calc dist (q + s • u) p₀ ≤ dist (q + s • u) q + dist q p₀ := dist_triangle _ _ _
      _ = ‖s • u‖ + dist q p₀ := by rw [dist_eq_norm, add_sub_cancel_left]
      _ ≤ ‖u‖ + dist q p₀ := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        have := mul_le_of_le_one_left (norm_nonneg u) hs.2
        linarith
      _ < min r₁ r₂ := by linarith
  have hsrc : ∀ s ∈ Set.Icc (0 : ℝ) 1, q + s • u ∈ φ.source := fun s hs =>
    hball (Metric.mem_ball.2 (lt_of_lt_of_le (hseg s hs) (min_le_right _ _)))
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => φ (q + s • u) 0)
      (fderiv ℝ φ (q + s • u) u 0) s := by
    intro s hs
    have hline : HasDerivAt (fun s : ℝ => q + s • u) u s := by
      simpa using ((hasDerivAt_id s).smul_const u).const_add q
    have hcomp := (differentiableAt_chart hφ (hsrc s hs)).hasFDerivAt.comp_hasDerivAt s hline
    exact (EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s hcomp
  have hends : (fun s : ℝ => φ (q + s • u) 0) 0 = (fun s : ℝ => φ (q + s • u) 0) 1 := by
    have e1 : φ (q + (0 : ℝ) • u) 0 = 0 := by
      have := hF q ⟨by simpa using hsrc 0 ⟨le_rfl, zero_le_one⟩, hq⟩
      simpa using this
    have e2 : φ (q + (1 : ℝ) • u) 0 = 0 := by
      rw [one_smul]
      exact hF _ ⟨by simpa using hsrc 1 ⟨zero_le_one, le_rfl⟩, hmem⟩
    exact e1.trans e2.symm
  obtain ⟨s, hs, hs0⟩ := exists_hasDerivAt_eq_zero (zero_lt_one' ℝ)
    (fun s hs => (hder s hs).continuousAt.continuousWithinAt) hends
    (fun s hs => hder s ⟨hs.1.le, hs.2.le⟩)
  have hs' : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  -- the pairing with `ν p₀` is at least half of that with `ν q`
  have h1 : κ / 2 * ‖u‖ ≤ fderiv ℝ φ p₀ u 0 * c := by
    rw [← hc u]
    have e : inner ℝ (ν p₀) u = inner ℝ (ν q) u - inner ℝ (ν q - ν p₀) u := by
      rw [inner_sub_left]
      ring
    have hb : inner ℝ (ν q - ν p₀) u ≤ κ / 2 * ‖u‖ := by
      refine (real_inner_le_norm _ _).trans ?_
      have := hn hq (lt_of_lt_of_le hqd (min_le_right _ _))
      rw [dist_eq_norm] at this
      exact mul_le_mul_of_nonneg_right this.le (norm_nonneg u)
    rw [e]
    linarith
  -- the differential of the chart moves little along the segment
  have h2 : |(fderiv ℝ φ (q + s • u) u 0 - fderiv ℝ φ p₀ u 0) * c| ≤ κ / 4 * ‖u‖ := by
    have hd' := hd (lt_of_lt_of_le (hseg s hs') (min_le_left _ _))
    rw [dist_eq_norm] at hd'
    have e : fderiv ℝ φ (q + s • u) u 0 - fderiv ℝ φ p₀ u 0 =
        ((fderiv ℝ φ (q + s • u) - fderiv ℝ φ p₀) u) 0 := by
      simp
    have hb : |((fderiv ℝ φ (q + s • u) - fderiv ℝ φ p₀) u) 0| ≤ η * ‖u‖ := by
      have h3 := PiLp.norm_apply_le ((fderiv ℝ φ (q + s • u) - fderiv ℝ φ p₀) u) (0 : Fin 3)
      rw [Real.norm_eq_abs] at h3
      refine h3.trans (((fderiv ℝ φ (q + s • u) - fderiv ℝ φ p₀).le_opNorm u).trans ?_)
      exact mul_le_mul_of_nonneg_right hd'.le (norm_nonneg u)
    rw [e, abs_mul]
    calc |((fderiv ℝ φ (q + s • u) - fderiv ℝ φ p₀) u) 0| * |c| ≤ η * ‖u‖ * |c| :=
          mul_le_mul_of_nonneg_right hb (abs_nonneg c)
      _ = η * |c| * ‖u‖ := by ring
      _ ≤ κ / 4 * ‖u‖ := mul_le_mul_of_nonneg_right hηc (norm_nonneg u)
  rw [hs0, zero_sub, neg_mul, abs_neg] at h2
  have h3 := le_abs_self (fderiv ℝ φ p₀ u 0 * c)
  nlinarith

/-- **Pushing a surface off itself, in a cone of directions.**  Let `F` be a compact smooth
surface in `ℝ³` with boundary curve `C`, and `ν` a field of vectors, continuous on `F`, orthogonal
to the curves of `F`.  For every `κ > 0` there is `δ > 0` such that a point `p` of `F` moved by a
vector `u ≠ 0` shorter than `δ` with `⟨ν p, u⟩ ≥ κ |u|` is no longer in `F`. -/
theorem exists_pos_forall_add_notMem_of_cone {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsCompact F) (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContinuousOn ν F)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ p ∈ F, ∀ u : EuclideanSpace ℝ (Fin 3), u ≠ 0 → ‖u‖ < δ →
      κ * ‖u‖ ≤ inner ℝ (ν p) u → p + u ∉ F := by
  have hloc : ∀ p₀ ∈ F, ∃ r > 0, ∀ q ∈ F, dist q p₀ < r → ∀ u : EuclideanSpace ℝ (Fin 3),
      u ≠ 0 → ‖u‖ < r → κ * ‖u‖ ≤ inner ℝ (ν q) u → q + u ∉ F := by
    intro p₀ hp₀
    have ha : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 = p₀ → HasDerivWithinAt γ w (Set.Ici 0) 0 →
          inner ℝ (ν p₀) w = 0 := fun γ w hγ h0 hw => h0 ▸ ho γ w hγ hw
    by_cases hC : p₀ ∈ C
    · obtain ⟨φ, hφ, hps, himg, -⟩ := hedge p₀ hC
      have hH := chart_mem_of_mem himg hps hp₀
      refine exists_pos_forall_add_notMem_of_chart hφ hps (hν p₀ hp₀)
        (fun q hq => (chart_mem_of_mem himg hq.1 hq.2).1)
        (inner_eq_mul_of_surface_chart hφ himg hps (fun s hs => ?_) (fun s hs => ?_) ha) hκ
      · have h0 := hH.1
        have h1 := hH.2
        constructor
        · simpa using h0
        · simpa using add_nonneg h1 hs
      · have h0 := hH.1
        have h1 := hH.2
        constructor
        · simpa using h0
        · simpa using h1
    · obtain ⟨φ, hφ, hps, himg⟩ := hint p₀ ⟨hp₀, hC⟩
      have hH : φ p₀ 0 = 0 := chart_mem_of_mem himg hps hp₀
      refine exists_pos_forall_add_notMem_of_chart hφ hps (hν p₀ hp₀)
        (fun q hq => chart_mem_of_mem himg hq.1 hq.2)
        (inner_eq_mul_of_surface_chart hφ himg hps (fun s hs => ?_) (fun s hs => ?_) ha) hκ
      · show (φ p₀ + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = 0
        simpa using hH
      · show (φ p₀ + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = 0
        simpa using hH
  have hall := hF.eventually_forall_of_forall_eventually (x₀ := (0 : EuclideanSpace ℝ (Fin 3)))
    (P := fun u q => q ∈ F → u ≠ 0 → κ * ‖u‖ ≤ inner ℝ (ν q) u → q + u ∉ F) (fun p₀ hp₀ => by
      obtain ⟨r, hr, h⟩ := hloc p₀ hp₀
      refine Metric.eventually_nhds_iff.2 ⟨r, hr, ?_⟩
      rintro ⟨u, q⟩ hz hq hu hcone
      rw [Prod.dist_eq] at hz
      obtain ⟨hz1, hz2⟩ := max_lt_iff.1 hz
      rw [dist_zero_right] at hz1
      exact h q hq hz2 u hu hz1 hcone)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hall
  exact ⟨δ, hδ, fun p hp u hu hur hcone => h (by rwa [dist_zero_right]) p hp hp hu hcone⟩

/-- **Pushing a surface off itself.**  Let `F` be a compact smooth surface in `ℝ³` with boundary
curve `C`, and `ν` a field of unit vectors, continuous on `F`, orthogonal to the curves of `F`.
Then for every small enough `ε > 0` the push-off `p ↦ p + ε ν(p)` carries `F` off itself. -/
theorem eventually_forall_add_smul_notMem {F C : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContinuousOn ν F) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (hperp : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ F, p + ε • ν p ∉ F := by
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_add_notMem_of_cone hF hint hedge hν hperp
    (zero_lt_one' ℝ)
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε p hp
  have hn : ‖ε • ν p‖ = ε := by
    rw [norm_smul, hunit p hp, mul_one, Real.norm_of_nonneg hε.1.le]
  refine h p hp (ε • ν p) (fun h0 => ?_) (by rw [hn]; exact hε.2) ?_
  · rw [h0, norm_zero] at hn
    exact hε.1.ne hn
  · rw [hn, one_mul, inner_smul_right, real_inner_self_eq_norm_sq, hunit p hp]
    norm_num

/-- If small push-offs along a smooth vector field `ν` carry the set `F` off itself, then the
linking number of a smooth closed curve `a` of `F` with the push-off of a smooth closed curve `b`
of `F` by `ε` does not depend on `ε`, as long as `ε > 0` is small enough: the push-offs of `b`
for two small values of `ε` are joined by push-offs, which do not meet `a`. -/
theorem exists_eventually_curveLinkingNumber_add_smul_eq {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    (hoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ F, p + ε • ν p ∉ F)
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpb : Function.Periodic b (2 * Real.pi))
    (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) :
    ∃ m : ℤ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), curveLinkingNumber a (fun t => b t + ε • ν (b t)) = m := by
  obtain ⟨ε₀, hε₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hoff
  have hε₀' : (0 : ℝ) < ε₀ := hε₀
  refine ⟨curveLinkingNumber a (fun t => b t + (ε₀ / 2) • ν (b t)), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀'] with ε hε
  have hσ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hg₂ : ContDiff ℝ 2 fun p : ℝ × ℝ =>
      b p.2 + (ε + Real.smoothTransition p.1 * (ε₀ / 2 - ε)) • ν (b p.2) :=
    ((hb.comp contDiff_snd).add
      ((contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        contDiff_const)).smul (hν.comp (hb.comp contDiff_snd)))).of_le ENat.LEInfty.out
  have key := linkingIntegral_eq_of_contDiff_family (g₁ := fun _ s => a s)
    (g₂ := fun u t => b t + (ε + Real.smoothTransition u * (ε₀ / 2 - ε)) • ν (b t))
    ((ha.comp contDiff_snd).of_le ENat.LEInfty.out) hg₂ (fun _ => hpa)
    (fun u t => by simp only [hpb t])
    (fun u s t he => by
      have hmem : ε + Real.smoothTransition u * (ε₀ / 2 - ε) ∈ Set.Ioo (0 : ℝ) ε₀ := by
        obtain ⟨h1, h2⟩ := hσ u
        obtain ⟨h3, h4⟩ := hε
        constructor <;> nlinarith
      exact hsub hmem (b t) (hbF t) (he ▸ haF s)) 0 1
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, zero_mul, add_zero, one_mul,
    add_sub_cancel] at key
  unfold curveLinkingNumber
  rw [key]

end Knot
