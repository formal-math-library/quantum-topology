/-
Band germs become straight at a page of the front boundary.
-/
import Canon.Lemmas.FurtherNotions.KirbyFullness.Straight
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.Directions
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.DisjointSupports
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.Pages
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.RadialGerms

/-!
# Straightening band germs at a page

By the theorem of Sard the cores of a family of band germs cross almost every page of the front
boundary transversely, in finitely many points.  In the tube of each handle an isotopy then makes
the bands radial near the page, and the isotopies in the different tubes are composed.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.legDirection`: the directions of the legs.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_transverse`: the theorem of Sard.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isRadialAt`: straightening at one foot.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isRadial`,
  `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isStraight`: straightening at a page.
-/

open Set Function Filter Metric Topology TopologicalSpace Skein MeasureTheory
open FurtherNotions.KirbyFullness FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {s t : ℕ} {V : OneHandlebody s t} {x₀ : V.region.Front} {n : ℕ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {c : ℝ}

/-! ### The theorem of Sard -/

/-- The points of a page have coordinates in a tube. -/
theorem exists_tube_eq {x : V.region.Front} (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (hx : x ∈ V.region.pages {c}) :
    ∃ φ ∈ V.region.feet, ∃ v ∈ V.region.collar φ, ‖v‖ = c ∧ V.region.tube x₀ φ v = x := by
  obtain ⟨φ, hφ, v, rfl, h⟩ := exists_mem_trace hc hx
  obtain ⟨h1, h2⟩ := Region.mem_trace_singleton_iff.1 h
  exact ⟨φ, hφ, v, ⟨hc, h1⟩, rfl, h2⟩

/-- The distance of the points of a core from the centre of a foot is differentiable. -/
theorem differentiableAt_radius (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (g i)) {i : Fin n} {s : ℝ}
    (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (hs : g i (s, 0) ∈ V.region.pages {c}) :
    DifferentiableAt ℝ (fun s => V.region.radius (g i (s, 0))) s := by
  obtain ⟨φ, hφ, v, hv, -, h⟩ := exists_tube_eq (x₀ := g i (s, 0)) hc hs
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ V.region.radius (g i (s, 0)) := by
    have := Region.contMDiffAt_radius (x₀ := g i (s, 0)) hφ hv
    rwa [h] at this
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun s => g i (s, 0)) s :=
    ((hg i).comp (contDiff_id.prodMk contDiff_const).contMDiff).contMDiffAt
  exact (h1.comp s h2).contDiffAt.differentiableAt (by simp)

/-- **The theorem of Sard.**  In every interval of radii there is one at which the cores cross the
page transversely. -/
theorem exists_transverse (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (g i)) {a b : ℝ} (ha : 1 / 2 ≤ a)
    (hab : a < b) (hb : b ≤ 2) : ∃ c ∈ Ioo a b, ∀ i s, g i (s, 0) ∈ V.region.pages {c} →
      deriv (fun s => V.region.radius (g i (s, 0))) s ≠ 0 := by
  let f : Fin n → ℝ → ℝ := fun i s => V.region.radius (g i (s, 0))
  let C : Fin n → Set ℝ := fun i => {s | DifferentiableAt ℝ (f i) s ∧ deriv (f i) s = 0}
  have hcrit : ∀ i, volume (f i '' C i) = 0 := fun i =>
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun s hs => hs.1.hasDerivAt.hasFDerivAt.hasFDerivWithinAt)
      fun s hs => by simp [hs.2, ContinuousLinearMap.det]
  obtain ⟨c, hc, hcN⟩ : ∃ c ∈ Ioo a b, c ∉ ⋃ i, f i '' C i := by
    refine Set.not_subset.1 fun hsub => ?_
    have h := measure_mono (μ := volume) hsub
    rw [measure_iUnion_null hcrit, Real.volume_Ioo, nonpos_iff_eq_zero,
      ENNReal.ofReal_eq_zero] at h
    linarith
  have hc' : c ∈ Ioo (1 / 2 : ℝ) 2 := Ioo_subset_Ioo ha hb hc
  exact ⟨c, hc, fun i s hs h0 => hcN (mem_iUnion.2 ⟨i, s, ⟨differentiableAt_radius hg hc' hs, h0⟩,
    Region.radius_eq hc' hs⟩)⟩

/-- A page which the cores cross transversely is crossed in finitely many points. -/
theorem finite_setOf_mem_pages (hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (g i))
    (hc : c ∈ Ioo (1 / 2 : ℝ) 2) (ht : ∀ i s, g i (s, 0) ∈ V.region.pages {c} →
      deriv (fun s => V.region.radius (g i (s, 0))) s ≠ 0) (i : Fin n) :
    {s | s ∈ Icc (0 : ℝ) 1 ∧ g i (s, 0) ∈ V.region.pages {c}}.Finite := by
  have hcl : IsClosed (V.region.pages {c}) := by
    rw [← Icc_self]
    exact Region.isClosed_pages hc.1 hc.2
  have hS : IsCompact {s | s ∈ Icc (0 : ℝ) 1 ∧ g i (s, 0) ∈ V.region.pages {c}} :=
    isCompact_Icc.inter_right
      (hcl.preimage ((hg i).continuous.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨T, -, hT⟩ := hS.elim_nhds_subcover (fun s => {s' | g i (s', 0) ∈ V.region.pages {c} →
    s' = s}) fun s hs => by
      have hd := (differentiableAt_radius hg hc hs.2).hasDerivAt.eventually_ne (c := c)
        (ht i s hs.2)
      filter_upwards [eventually_nhdsWithin_iff.1 hd] with s' h1 h2
      by_contra hne
      exact h1 hne (Region.radius_eq hc h2)
  refine T.finite_toSet.subset fun s hs => ?_
  obtain ⟨s', hs', h⟩ := mem_iUnion₂.1 (hT hs)
  rwa [h hs.2]

/-- The coordinates of the crossings in one tube. -/
theorem finite_setOf_tube_eq (hg : IsBandGerm (𝓡 3) g) (hc : c ∈ Ioo (1 / 2 : ℝ) 2)
    (ht : ∀ i s, g i (s, 0) ∈ V.region.pages {c} →
      deriv (fun s => V.region.radius (g i (s, 0))) s ≠ 0) {φ : AttachingMap}
    (hφ : φ ∈ V.region.feet) :
    {v | v ∈ V.region.collar φ ∧ ‖v‖ = c ∧ ∃ i s, V.region.tube x₀ φ v = g i (s, 0)}.Finite := by
  refine Finite.of_finite_image (f := V.region.tube x₀ φ) ?_
    ((Region.injOn_tube hφ).mono fun v hv => hv.1)
  refine (finite_iUnion fun i => (finite_setOf_mem_pages hg.1 hc ht i).image
    fun s => g i (s, 0)).subset ?_
  rintro _ ⟨v, ⟨hv, hvc, i, s, h⟩, rfl⟩
  have h1 := Region.tube_mem_pages (x₀ := x₀) hφ hv
  have h2 : g i (Int.fract s, 0) = g i (s, 0) := by
    rw [← apply_add_int_of_periodic (hg.2.1 i) ⌊s⌋ (Int.fract s) 0, Int.fract_add_floor]
  rw [hvc, h, ← h2] at h1
  exact mem_iUnion.2 ⟨i, Int.fract s, ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, h1⟩,
    h2.trans h.symm⟩

/-! ### Straightening at one foot -/

/-- The unit vectors in the directions of the points `(a, -t, σ)`. -/
def legDirection (a σ t : ℝ) : Space :=
  ‖(!₂[a, -t, σ] : Space)‖⁻¹ • !₂[a, -t, σ]

/-- The points `(a, -t, σ)` with `|σ| = 1` are not the origin. -/
theorem norm_leg_pos {a σ t : ℝ} (hσ : |σ| = 1) : 0 < ‖(!₂[a, -t, σ] : Space)‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have h2 : σ = 0 := congrArg (fun v : Space => v 2) h
  simp [h2] at hσ

/-- The points `(a, -t, σ)` depend smoothly on `t`. -/
theorem contDiff_leg (a σ : ℝ) : ContDiff ℝ ∞ fun t : ℝ => (!₂[a, -t, σ] : Space) :=
  contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [contDiff_const, contDiff_neg, contDiff_const]

/-- The inverse norm of the point `(a, -t, σ)` depends smoothly on `t`. -/
theorem contDiff_norm_leg {a σ : ℝ} (hσ : |σ| = 1) :
    ContDiff ℝ ∞ fun t : ℝ => ‖(!₂[a, -t, σ] : Space)‖⁻¹ :=
  ((contDiff_leg a σ).norm ℝ fun _ => norm_pos_iff.1 (norm_leg_pos hσ)).inv
    fun _ => (norm_leg_pos hσ).ne'

/-- The direction of the point `(a, -t, σ)` depends smoothly on `t`. -/
theorem contDiff_legDirection {a σ : ℝ} (hσ : |σ| = 1) : ContDiff ℝ ∞ (legDirection a σ) :=
  (contDiff_norm_leg hσ).smul (contDiff_leg a σ)

/-- The direction of the point `(a, -t, σ)` is a unit vector. -/
theorem norm_legDirection {a σ t : ℝ} (hσ : |σ| = 1) : ‖legDirection a σ t‖ = 1 := by
  rw [legDirection, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_leg_pos hσ).ne']

/-- The direction of the point `(a, -t, σ)` moves with `t` at `t = 0`. -/
theorem deriv_legDirection_ne_zero {a σ : ℝ} (hσ : |σ| = 1) : deriv (legDirection a σ) 0 ≠ 0 := by
  intro h
  have h1 : HasDerivAt (legDirection a σ) 0 0 := by
    rw [← h]
    exact ((contDiff_legDirection hσ).differentiable (by simp) 0).hasDerivAt
  have h2 : HasDerivAt (fun t => legDirection a σ t 1) 0 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h3 := (((contDiff_norm_leg (a := a) hσ).differentiable (by simp) 0).hasDerivAt.mul
    (hasDerivAt_neg (0 : ℝ))).unique h2
  have h4 : ∀ x y : ℝ, x * -0 + y * -1 = 0 → y = 0 := fun x y h => by simpa using h
  exact inv_ne_zero (norm_leg_pos hσ).ne' (h4 _ _ h3)

/-- The direction of the point `(a, 0, σ)` determines `a`. -/
theorem eq_of_legDirection_eq {a a' σ : ℝ} (hσ : |σ| = 1)
    (h : legDirection a σ 0 = legDirection a' σ 0) : a = a' := by
  have hσ0 : σ ≠ 0 := abs_pos.1 (by rw [hσ]; exact one_pos)
  have h0 : ‖(!₂[a, -0, σ] : Space)‖⁻¹ * a = ‖(!₂[a', -0, σ] : Space)‖⁻¹ * a' :=
    congrArg (fun v : Space => v 0) h
  have h2 : ‖(!₂[a, -0, σ] : Space)‖⁻¹ * σ = ‖(!₂[a', -0, σ] : Space)‖⁻¹ * σ :=
    congrArg (fun v : Space => v 2) h
  rw [mul_right_cancel₀ hσ0 h2] at h0
  exact mul_left_cancel₀ (inv_ne_zero (norm_leg_pos hσ).ne') h0

/-- **Straightening at one foot.**  Band germs that cross the sphere of radius `c` in the tube of a
handle transversely, in the directions of a chart, become radial there by an isotopy in the tube. -/
theorem exists_isRadialAt {N : E2 → Space} {P : Space → E2} (h : IsDirectionChart N P)
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) (hg : IsBandGerm (𝓡 3) g) {a b : ℝ}
    (ha : 1 / 2 ≤ a) (hb : b ≤ 2) (hc : c ∈ Ioo a b)
    (ht : ∀ i s, g i (s, 0) ∈ V.region.pages {c} →
      deriv (fun s => V.region.radius (g i (s, 0))) s ≠ 0)
    (hN : ∀ r ∈ Ioo a b, ∀ x, r • N x ∈ V.region.collar φ)
    (hgN : ∀ v ∈ V.region.collar φ, ‖v‖ = c → (∃ i s, V.region.tube x₀ φ v = g i (s, 0)) →
      ∃ x, v = c • N x) {σ : ℝ} (hσ : |σ| = 1)
    (hσN : ∀ d t, |d| < 1 → N (P (legDirection d σ t)) = legDirection d σ t) :
    ∃ F, IsIsotopyEnd (𝓡 3) (V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b}) F ∧
      (∀ x, F x ∈ V.region.pages {c} ↔ x ∈ V.region.pages {c}) ∧
      V.region.IsRadialAt (fun i => F ∘ g i) φ c σ := by
  have h0 : ∀ r ∈ Ioo a b, 0 < r := fun r hr => by linarith [hr.1]
  have hc' : c ∈ Ioo (1 / 2 : ℝ) 2 := Ioo_subset_Ioo ha hb hc
  let χ : ℝ × E2 → V.region.Front := fun z => V.region.tube x₀ φ (z.1 • N z.2)
  have hbox : IsBox (𝓡 3) (Ioo a b) univ χ := h.isBox hφ isOpen_Ioo hN h0
  have hrad : ∀ z ∈ Ioo a b ×ˢ (univ : Set E2), V.region.radius (χ z) = z.1 := fun z hz => by
    rw [Region.radius_tube hφ (hN _ hz.1 _), h.norm_smul_eq (h0 _ hz.1)]
  have hpage : ∀ {x}, x ∈ χ '' ({c} ×ˢ univ) → x ∈ V.region.pages {c} := by
    rintro _ ⟨⟨r, x⟩, ⟨rfl, -⟩, rfl⟩
    have h1 := Region.tube_mem_pages (x₀ := x₀) hφ (hN _ hc x)
    rwa [h.norm_smul_eq (h0 _ hc)] at h1
  have hsub : χ '' ({c} ×ˢ univ) ⊆ χ '' (Ioo a b ×ˢ univ) :=
    image_mono (prod_mono (singleton_subset_iff.2 hc) subset_rfl)
  have htr : IsTransverseTo (Ioo a b) univ χ g c := fun i s hs => by
    have h1 := hbox.hasDerivAt_coord (hg.1 i) (hsub hs)
    rw [← h1.deriv]
    refine fun h2 => ht i s (hpage hs) (Eq.trans (EventuallyEq.deriv_eq ?_) h2)
    have h3 : ContinuousAt (fun s : ℝ => (s, (0 : ℝ))) s :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [h3.eventually (hbox.eventually_contDiffAt_coord (hg.1 i) (hsub hs))] with s' hs'
    rw [← hrad _ (invFunOn_mem hs'.1), invFunOn_eq hs'.1]
  -- the places of the crossings and of the legs
  have hK := (finite_setOf_tube_eq (x₀ := x₀) hg hc' ht hφ).image fun v => P (c⁻¹ • v)
  have hcN : ∀ x, P (c⁻¹ • c • N x) = x := fun x => by
    rw [smul_smul, inv_mul_cancel₀ (h0 c hc).ne', one_smul, h.leftInverse]
  let d : ∀ k, Fin k → ℝ := fun k j => j / (k + 1)
  have hd : ∀ k j, |d k j| < 1 := fun k j => by
    have hj : (j : ℝ) < k + 1 := by exact_mod_cast j.2.trans (Nat.lt_succ_self k)
    rw [abs_of_nonneg (by positivity)]
    exact (div_lt_one (by positivity)).2 hj
  have hγ : ∀ k j, ContDiff ℝ ∞ fun t => P (legDirection (d k j) σ t) := fun k j =>
    contDiff_iff_contDiffAt.2 fun t => by
      refine ContDiffAt.comp t ?_ (contDiff_legDirection hσ).contDiffAt
      rw [← hσN _ t (hd k j)]
      exact h.contDiffAt _
  have hγ0 : ∀ k, Injective fun j => P (legDirection (d k j) σ 0) := fun k j j' hj => by
    have h1 := congrArg N hj
    simp only [hσN _ _ (hd k _)] at h1
    have h2 := eq_of_legDirection_eq hσ h1
    have h3 : (k + 1 : ℝ) ≠ 0 := by positivity
    exact Fin.ext (by exact_mod_cast (div_left_inj' h3).1 h2)
  have hγ' : ∀ k j, deriv (fun t => P (legDirection (d k j) σ t)) 0 ≠ 0 := fun k j hj => by
    refine deriv_legDirection_ne_zero (a := d k j) hσ ?_
    have h1 : legDirection (d k j) σ = fun t => N (P (legDirection (d k j) σ t)) :=
      funext fun t => (hσN _ t (hd k j)).symm
    have h2 := ((h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (((hγ k j).differentiable (by simp)) 0).hasDerivAt).deriv
    rw [hj, map_zero] at h2
    rw [h1]
    exact h2
  obtain ⟨F, hF, ⟨C, -, hCU, hFC⟩, hFp, hst⟩ := hbox.exists_isStraightAt_ncard hg hc htr
    hK.isCompact (subset_univ _) (fun i s hs => by
      obtain ⟨⟨r, x⟩, ⟨hr, -⟩, hx⟩ := hs
      obtain rfl : r = c := hr
      exact ⟨(r, x), ⟨rfl, r • N x, ⟨hN r hc x, h.norm_smul_eq (h0 r hc) x, i, s, hx⟩, hcN x⟩, hx⟩)
    hγ hγ0 (fun _ _ => mem_univ _) hγ'
  generalize (crossings univ χ g c).ncard = k at hst
  obtain ⟨i, τ, ρ, hρ, hcomp⟩ := hst
  refine ⟨F, hF.mono ?_, fun x => ?_, fun i' s v hv hvt => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨hN _ hz.1 _, by rw [h.norm_smul_eq (h0 _ hz.1)]; exact hz.1⟩, rfl⟩
  · have key : ∀ y ∈ χ '' (Ioo a b ×ˢ univ), (y ∈ V.region.pages {c} ↔ y ∈ χ '' ({c} ×ˢ univ)) := by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨fun h1 => ⟨z, ⟨(hrad z hz).symm.trans (Region.radius_eq hc' h1), mem_univ _⟩, rfl⟩,
        hpage⟩
    by_cases hx : x ∈ χ '' (Ioo a b ×ˢ univ)
    · rw [key x hx, key _ (hF.mem_iff.2 hx), hFp]
    · rw [hF.eq_of_notMem hx]
  obtain ⟨hv1, hv2⟩ := (Region.mem_trace_singleton_iff (x₀ := x₀)).1 hvt
  have hvc : v ∈ V.region.collar φ := ⟨by rw [shell, mem_ofPred_eq, hv]; exact hc', hv1⟩
  -- the crossing lies over the chart
  obtain ⟨x, rfl⟩ : ∃ x, v = c • N x := by
    by_contra hn
    have h1 : V.region.tube x₀ φ v ∉ χ '' C := by
      rintro ⟨z, hz, e⟩
      have h2 : z.1 • N z.2 = v := Region.injOn_tube hφ (hN _ (hCU hz).1 _) hvc e
      have h3 : z.1 = c := by rw [← hv, ← h2, h.norm_smul_eq (h0 _ (hCU hz).1)]
      exact hn ⟨z.2, by rw [← h3, h2]⟩
    refine hn (hgN v hvc hv ⟨i', s, hF.injective ?_⟩)
    rw [hFC _ h1, hv2]
    rfl
  obtain ⟨j, rfl, m, rfl⟩ := hcomp i' s ⟨(c, x), ⟨rfl, mem_univ _⟩, hv2⟩
  obtain ⟨h1, h2, -, h4⟩ := hρ j
  have hS : Tendsto (fun q : ℝ × ℝ => (q.1 - m, q.2)) (𝓝 (τ j + m, 0)) (𝓝 (τ j, 0)) := by
    have h5 : Continuous fun q : ℝ × ℝ => (q.1 - m, q.2) := by fun_prop
    have h6 := h5.tendsto (τ j + m, 0)
    rwa [add_sub_cancel_right] at h6
  have hev : ∀ᶠ q in 𝓝 (τ j + m, 0), V.region.tube x₀ φ ((ρ j (q.1 - m, q.2) *
      ‖(!₂[d k j, -q.2, σ] : Space)‖⁻¹) • !₂[d k j, -q.2, σ]) = F (g (i j) q) := by
    filter_upwards [hS.eventually h4] with q hq
    have h5 : g (i j) (q.1 - m, q.2) = g (i j) q := by
      have := apply_add_int_of_periodic (hg.2.1 (i j)) m (q.1 - m) q.2
      rw [sub_add_cancel] at this
      exact this.symm
    rw [h5] at hq
    rw [hq, mul_smul]
    show _ = V.region.tube x₀ φ (ρ j (q.1 - m, q.2) • N (P (legDirection (d k j) σ q.2)))
    rw [hσN _ _ (hd k j)]
    rfl
  have hρ' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => ρ j (q.1 - m, q.2) *
      ‖(!₂[d k j, -q.2, σ] : Space)‖⁻¹) (τ j + m, 0) := by
    refine ContDiffAt.mul (ContDiffAt.comp (τ j + (m : ℝ), (0 : ℝ)) ?_ (by fun_prop))
      ((contDiff_norm_leg hσ).comp contDiff_snd).contDiffAt
    rwa [add_sub_cancel_right]
  have e0 : (ρ j (τ j + m - m, 0) * ‖(!₂[d k j, -0, σ] : Space)‖⁻¹) • !₂[d k j, -0, σ] =
      c • N (P (legDirection (d k j) σ 0)) := by
    rw [add_sub_cancel_right, h2, mul_smul, hσN _ _ (hd k j)]
    rfl
  have h3 := hN c hc (P (legDirection (d k j) σ 0))
  rw [← e0] at h3
  have e1 := Region.injOn_tube hφ hvc h3 (hv2.trans hev.self_of_nhds.symm)
  refine ⟨d k j, _, hd k j, hρ', ?_, ?_, ?_⟩
  · rw [add_sub_cancel_right, h2]
    exact mul_pos (h0 c hc) (inv_pos.2 (norm_leg_pos hσ))
  · rw [e1, neg_zero]
  · have h5 : ContinuousAt (fun q : ℝ × ℝ => (ρ j (q.1 - m, q.2) *
        ‖(!₂[d k j, -q.2, σ] : Space)‖⁻¹) • (!₂[d k j, -q.2, σ] : Space)) (τ j + m, 0) :=
      hρ'.continuousAt.smul ((contDiff_leg _ σ).continuous.comp continuous_snd).continuousAt
    filter_upwards [hev, h5.eventually ((Region.isOpen_collar hφ).mem_nhds h3)] with q h6 h7
    exact Region.mem_trace_singleton_iff.2 ⟨h7.2, h6⟩

/-- The direction of the point `(a, -t, σ)` lies in the half of the ball that `σ` names. -/
theorem legDirection_two_pos {a σ t : ℝ} (hσ : |σ| = 1) : 0 < σ * legDirection a σ t 2 := by
  have h : σ * legDirection a σ t 2 = ‖(!₂[a, -t, σ] : Space)‖⁻¹ * (σ * σ) := by
    show σ * (‖(!₂[a, -t, σ] : Space)‖⁻¹ * σ) = _
    ring
  rw [h, ← abs_mul_abs_self, hσ, one_mul, mul_one]
  exact inv_pos.2 (norm_leg_pos hσ)

variable {φ : AttachingMap} (hg : IsBandGerm (𝓡 3) g) {a b : ℝ} (ha : 1 / 2 ≤ a) (hb : b ≤ 2)
  (hc : c ∈ Ioo a b) (ht : ∀ i s, g i (s, 0) ∈ V.region.pages {c} →
    deriv (fun s => V.region.radius (g i (s, 0))) s ≠ 0)
include hg ha hb hc ht

/-- Straightening at a foot of which only one half lies in the slab. -/
theorem exists_isRadialAt_half (hφ : φ ∈ V.region.feet) {σ : ℝ} (hσ : |σ| = 1)
    (h : ∀ v ∈ shell, φ false v ∈ slab V.height ↔ 0 < σ * v 2) :
    ∃ F, IsIsotopyEnd (𝓡 3) (V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b}) F ∧
      (∀ x, F x ∈ V.region.pages {c} ↔ x ∈ V.region.pages {c}) ∧
      V.region.IsRadialAt (fun i => F ∘ g i) φ c σ := by
  obtain ⟨N, P, hN, hN2, hP, -⟩ := exists_isDirectionChart_half hσ
  have h0 : 0 < c := by linarith [hc.1]
  refine exists_isRadialAt hN hφ hg ha hb hc ht (fun r hr x => ?_) (fun v hv hvc _ => ?_) hσ
    fun d t _ => hP _ (norm_legDirection hσ) (legDirection_two_pos hσ)
  · have hr0 : 0 < r := by linarith [hr.1]
    have h1 : r • N x ∈ shell := by
      rw [shell, mem_ofPred_eq, hN.norm_smul_eq hr0]
      exact Ioo_subset_Ioo ha hb hr
    refine ⟨h1, apply_mem_outside hφ h1 ((h _ h1).2 ?_)⟩
    have h2 : σ * (r • N x) 2 = r * (σ * N x 2) := by
      rw [PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h2]
    exact mul_pos hr0 (hN2 x)
  · refine ⟨P (c⁻¹ • v), ?_⟩
    have h1 := (h v hv.1).1 hv.2.1
    rw [hP, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    · rw [norm_smul, hvc, Real.norm_of_nonneg (inv_nonneg.2 h0.le), inv_mul_cancel₀ h0.ne']
    · have h2 : σ * (c⁻¹ • v) 2 = c⁻¹ * (σ * v 2) := by
        rw [PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h2]
      exact mul_pos (inv_pos.2 h0) h1

/-- Straightening at a foot in the slab. -/
theorem exists_isRadialAt_inner (hφ : φ ∈ V.handles) :
    ∃ F, IsIsotopyEnd (𝓡 3) (V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b}) F ∧
      (∀ x, F x ∈ V.region.pages {c} ↔ x ∈ V.region.pages {c}) ∧
      V.region.IsRadialAt (fun i => F ∘ g i) φ c 1 := by
  have hφ' : φ ∈ V.region.feet := Or.inl (Or.inr hφ)
  have h0 : 0 < c := by linarith [hc.1]
  have hσ : |(1 : ℝ)| = 1 := abs_one
  have hσ' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
  have hfin := finite_setOf_tube_eq (x₀ := x₀) hg (Ioo_subset_Ioo ha hb hc) ht hφ'
  obtain ⟨u, hu⟩ := (hfin.preimage (f := fun u : ℝ => c • legDirection u (-1) 0)
    fun u _ u' _ e => eq_of_legDirection_eq hσ' (smul_right_injective _ h0.ne' e)).exists_notMem
  obtain ⟨N, P, hN, hP, -⟩ := exists_isDirectionChart (norm_legDirection (a := u) (t := 0) hσ')
  refine exists_isRadialAt hN hφ' hg ha hb hc ht (fun r hr x => ?_) (fun v hv hvc hvg => ?_) hσ
    fun d t _ => hP _ (norm_legDirection hσ) fun e => ?_
  · have hr0 : 0 < r := by linarith [hr.1]
    have h1 : r • N x ∈ shell := by
      rw [shell, mem_ofPred_eq, hN.norm_smul_eq hr0]
      exact Ioo_subset_Ioo ha hb hr
    exact ⟨h1, apply_mem_outside hφ' h1 (V.mem_slab φ hφ false _ (mem_closedBall_of_mem_shell h1))⟩
  · refine ⟨P (c⁻¹ • v), ?_⟩
    rw [hP, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
    · rw [norm_smul, hvc, Real.norm_of_nonneg (inv_nonneg.2 h0.le), inv_mul_cancel₀ h0.ne']
    · intro e
      refine hu ?_
      rw [mem_preimage, ← e, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
      exact ⟨hv, hvc, hvg⟩
  · have h1 := legDirection_two_pos (a := d) (t := t) hσ
    have h2 := legDirection_two_pos (a := u) (t := 0) hσ'
    rw [e] at h1
    linarith

omit hg ha hb hc ht

/-- **Radial bands at a page.**  By an isotopy in the pages of a given interval of radii, a family
of band germs becomes radial at one of these pages, in the lower half of the balls on the ceiling
and in the upper half of all others.  The isotopy keeps this page and moves the points of every
handle in this handle. -/
theorem exists_isRadial (V : OneHandlebody s t) (x₀ : V.region.Front)
    {g : Fin n → ℝ × ℝ → V.region.Front} (hg : IsBandGerm (𝓡 3) g) {a b : ℝ} (ha : 1 / 2 ≤ a)
    (hab : a < b) (hb : b ≤ 2) :
    ∃ c ∈ Ioo a b, ∃ f, IsIsotopyEnd (𝓡 3) (⋃ c' ∈ Ioo a b, V.region.pages {c'}) f ∧
      (∀ x, f x ∈ V.region.pages {c} ↔ x ∈ V.region.pages {c}) ∧
      (∀ φ ∈ V.region.feet, ∀ x,
        f x ∈ V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b} ↔
          x ∈ V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b}) ∧
      (∀ φ ∈ standardFeet s 0 ∪ V.handles, V.region.IsRadialAt (fun i => f ∘ g i) φ c 1) ∧
      ∀ φ ∈ V.region.feet \ (standardFeet s 0 ∪ V.handles),
        V.region.IsRadialAt (fun i => f ∘ g i) φ c (-1) := by
  classical
  obtain ⟨c, hc, ht⟩ := exists_transverse hg.1 ha hab hb
  have hc' : c ∈ Ioo (1 / 2 : ℝ) 2 := Ioo_subset_Ioo ha hb hc
  let σ : AttachingMap → ℝ := fun φ => if φ ∈ standardFeet s 0 ∪ V.handles then 1 else -1
  have hσ : ∀ φ, |σ φ| = 1 := fun φ => by
    simp only [σ]
    split_ifs
    exacts [abs_one, by rw [abs_neg, abs_one]]
  let U : AttachingMap → Set V.region.Front := fun φ =>
    V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b}
  have key : ∀ φ ∈ V.region.feet, ∃ F, IsIsotopyEnd (𝓡 3) (U φ) F ∧
      (∀ x, F x ∈ V.region.pages {c} ↔ x ∈ V.region.pages {c}) ∧
      V.region.IsRadialAt (fun i => F ∘ g i) φ c (σ φ) := fun φ hφ => by
    have hv2 : ∀ v ∈ shell, |v 2| ≤ 2 := fun v hv =>
      abs_apply_two_le (mem_closedBall_of_mem_shell hv)
    have h1 := V.one_le_height
    by_cases h : φ ∈ standardFeet s 0 ∪ V.handles
    · have e : σ φ = 1 := if_pos h
      rw [e]
      obtain h | h := h
      · obtain ⟨i, -, rfl⟩ := id h
        refine exists_isRadialAt_half hg ha hb hc ht hφ abs_one fun v hv => ?_
        show 0 < standardFoot i 0 false v 2 ∧ standardFoot i 0 false v 2 < V.height ↔ _
        rw [standardFoot_apply_two]
        have h2 := abs_le.1 (hv2 v hv)
        exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith [h2.2]⟩⟩
      · exact exists_isRadialAt_inner hg ha hb hc ht h
    · have e : σ φ = -1 := if_neg h
      rw [e]
      obtain ⟨i, -, rfl⟩ := hφ.resolve_left h
      refine exists_isRadialAt_half hg ha hb hc ht hφ (by rw [abs_neg, abs_one]) fun v hv => ?_
      show 0 < standardFoot i V.height false v 2 ∧ standardFoot i V.height false v 2 < V.height ↔ _
      rw [standardFoot_apply_two]
      have h2 := abs_le.1 (hv2 v hv)
      exact ⟨fun h => by linarith [h.2], fun h => ⟨by linarith [h2.1], by linarith⟩⟩
  choose! F hF hFc hFr using key
  have hd : V.region.feet.PairwiseDisjoint U := fun φ hφ ψ hψ hne => disjoint_left.2 (by
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
    exact hne (Region.eq_of_tube_eq hψ hφ hw.1 hv.1 e).symm)
  obtain ⟨f, hf, hfF⟩ := exists_isIsotopyEnd_biUnion V.region.isFeet.finite hd hF
  have hfr : ∀ φ ∈ V.region.feet, V.region.IsRadialAt (fun i => f ∘ g i) φ c (σ φ) := by
    intro φ hφ i s v hv hvt
    obtain ⟨hv1, hv2⟩ := (Region.mem_trace_singleton_iff (x₀ := x₀)).1 hvt
    have hvc : v ∈ V.region.collar φ := ⟨by rw [shell, mem_ofPred_eq, hv]; exact hc', hv1⟩
    have hU : IsOpen (U φ) := Manifold.isOpen_image_of_isLocalDiffeomorphAt (E' := Space)
      ((Region.isOpen_collar hφ).inter (isOpen_Ioo.preimage continuous_norm))
      fun v hv => Region.isLocalDiffeomorphAt_tube hφ hv.1
    have hgU : g i (s, 0) ∈ U φ := ((hF φ hφ).mem_iff_of_eqOn hf.injective (hfF φ hφ)).1
      ⟨v, ⟨hvc, by rw [hv]; exact hc⟩, hv2⟩
    have e : ∀ᶠ q in 𝓝 (s, (0 : ℝ)), f (g i q) = F φ (g i q) := by
      filter_upwards [(hg.1 i).continuous.continuousAt.eventually (hU.mem_nhds hgU)] with q hq
      exact hfF φ hφ hq
    obtain ⟨d, ρ, h1, h2, h3, h4, h5⟩ := hFr φ hφ i s v hv (by
      show _ ∈ V.region.trace {F φ (g i (s, 0))}
      rw [← e.self_of_nhds]
      exact hvt)
    refine ⟨d, ρ, h1, h2, h3, h4, ?_⟩
    filter_upwards [e, h5] with q h6 h7
    show _ ∈ V.region.trace {f (g i q)}
    rw [h6]
    exact h7
  refine ⟨c, hc, f, hf.mono ?_, fun x => ?_, fun φ hφ x =>
    (hF φ hφ).mem_iff_of_eqOn hf.injective (hfF φ hφ), fun φ hφ => ?_, fun φ hφ => ?_⟩
  · refine iUnion₂_subset fun φ hφ => ?_
    rintro _ ⟨v, hv, rfl⟩
    exact mem_biUnion hv.2 (Region.tube_mem_pages hφ hv.1)
  · by_cases hx : x ∈ ⋃ φ ∈ V.region.feet, U φ
    · obtain ⟨φ, hφ, h⟩ := mem_iUnion₂.1 hx
      rw [hfF φ hφ h, hFc φ hφ]
    · rw [hf.eq_of_notMem hx]
  · have h := hfr φ (Or.inl hφ)
    rwa [show σ φ = 1 from if_pos hφ] at h
  · have h := hfr φ hφ.1
    rwa [show σ φ = -1 from if_neg hφ.2] at h

/-- **Straightening at a page.**  By an isotopy in the pages of a given interval of radii, a family
of band germs becomes straight at one of these pages, with legs that leave the balls upwards at all
feet but those on the ceiling.  The isotopy keeps this page and moves the points of every handle in
this handle. -/
theorem exists_isStraight_page (V : OneHandlebody s t) (x₀ : V.region.Front)
    {g : Fin n → ℝ × ℝ → V.region.Front} (hg : IsBandGerm (𝓡 3) g) {a b : ℝ} (ha : 1 / 2 ≤ a)
    (hab : a < b) (hb : b ≤ 2) :
    ∃ c ∈ Ioo a b, ∃ f, IsIsotopyEnd (𝓡 3) (⋃ c' ∈ Ioo a b, V.region.pages {c'}) f ∧
      (∀ x, f x ∈ V.region.pages {c} ↔ x ∈ V.region.pages {c}) ∧
      (∀ φ ∈ V.region.feet, ∀ x,
        f x ∈ V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b} ↔
          x ∈ V.region.tube x₀ φ '' {v | v ∈ V.region.collar φ ∧ ‖v‖ ∈ Ioo a b}) ∧
      V.IsStraight (cutRadius fun _ => c) (fun i => f ∘ g i) ∧
      ∀ φ ∈ standardFeet s 0 ∪ V.handles, ∀ e,
        V.legs (cutRadius fun _ => c) (fun i => f ∘ g i) φ e false = ∅ := by
  classical
  obtain ⟨c, hc, f, hf, hfc, hft, h1, h2⟩ := exists_isRadial V x₀ hg ha hab hb
  have hc' : c ∈ Ioo (1 / 2 : ℝ) 2 := Ioo_subset_Ioo ha hb hc
  let σ : AttachingMap → ℝ := fun φ => if φ ∈ standardFeet s 0 ∪ V.handles then 1 else -1
  have hσ : ∀ φ, |σ φ| = 1 := fun φ => by
    simp only [σ]
    split_ifs
    exacts [abs_one, by rw [abs_neg, abs_one]]
  have hfr : ∀ φ ∈ V.region.feet, V.region.IsRadialAt (fun i => f ∘ g i) φ c (σ φ) :=
    fun φ hφ => by
      simp only [σ]
      split_ifs with h
      exacts [h1 φ h, h2 φ ⟨hφ, h⟩]
  have hfg := hf.isBandGerm hg
  refine ⟨c, hc, f, hf, hfc, hft, isStraight_of_isRadialAt hfg hc' (fun φ _ => hσ φ) hfr,
    fun φ hφ e => legs_eq_empty hfg hc' (fun φ _ => hσ φ) hfr (Or.inl hφ) e ?_⟩
  rw [show σ φ = 1 from if_pos hφ]
  simp [RibbonGraphB.outward]

/-- The same, without the properties of the isotopy. -/
theorem exists_isStraight (V : OneHandlebody s t) {g : Fin n → ℝ × ℝ → V.region.Front}
    (hg : IsBandGerm (𝓡 3) g) {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a < b) (hb : b ≤ 2) :
    ∃ c ∈ Ioo a b, ∃ f, IsIsotopyEnd (𝓡 3) (⋃ c' ∈ Ioo a b, V.region.pages {c'}) f ∧
      V.IsStraight (cutRadius fun _ => c) (fun i => f ∘ g i) ∧
      ∀ φ ∈ standardFeet s 0 ∪ V.handles, ∀ e,
        V.legs (cutRadius fun _ => c) (fun i => f ∘ g i) φ e false = ∅ := by
  obtain ⟨c, hc, f, hf, -, -, h⟩ :=
    exists_isStraight_page V (Classical.arbitrary _) hg ha hab hb
  exact ⟨c, hc, f, hf, h⟩

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
