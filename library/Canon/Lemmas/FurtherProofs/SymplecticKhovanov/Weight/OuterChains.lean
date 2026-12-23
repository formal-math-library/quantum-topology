/-
Breaking of strips that solve Floer's equation off small squares about two points of the edges.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Compactness
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OuterStrips

/-!
# Breaking off two points of the edges

Let maps of the strip solve Floer's equation for converging structures off squares about the points
`0` and `1` of the edges, whose radii tend to zero.  A subsequence converges off these points to a
holomorphic disc.  The middle half of the strip breaks into a chain, of which this disc is a member,
so the degree falls along it by no more than along the maps.

## Main results

* `SeidelSmith.IsConfinedPair.exists_outer_limit`: the limit disc and its degrees.
* `SeidelSmith.IsConfinedPair.exists_annulus_of_tendsto`: near the points the maps are near discs.
-/

open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

/-! ### Parts of the strip -/

/-- The strip as its part between the vertical lines over `a` and `b`. -/
def partPoint (a b : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (a + (b - a) * z.1, z.2)

variable {a b : ℝ}

/-- The linear part of this map. -/
def partMap (hab : a < b) : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (b - a) (sub_pos.2 hab).ne')).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)

theorem partPoint_eq (hab : a < b) (z : ℝ × ℝ) : partPoint a b z = partMap hab z + (a, 0) := by
  ext
  · simp [partPoint, partMap]
    ring
  · simp [partPoint, partMap]

theorem partPoint_mem (hab : a < b) {B : Set ℝ} {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ B) :
    partPoint a b z ∈ Icc a b ×ˢ B :=
  ⟨⟨by simp only [partPoint]; nlinarith [hz.1.1], by simp only [partPoint]; nlinarith [hz.1.2]⟩,
    hz.2⟩

theorem partPoint_mem_interior (hab : a < b) {B : Set ℝ} {z : ℝ × ℝ}
    (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ B) : partPoint a b z ∈ Ioo a b ×ˢ B :=
  ⟨⟨by simp only [partPoint]; nlinarith [hz.1.1], by simp only [partPoint]; nlinarith [hz.1.2]⟩,
    hz.2⟩

/-- Locally uniform convergence along another filter. -/
theorem _root_.TendstoLocallyUniformlyOn.comp_tendsto {α β ι ι' : Type*} [TopologicalSpace α]
    [UniformSpace β] {F : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (h : TendstoLocallyUniformlyOn F f p s) {σ : ι' → ι} {p' : Filter ι'} (hσ : Tendsto σ p' p) :
    TendstoLocallyUniformlyOn (fun n => F (σ n)) f p' s := fun u hu x hx =>
  (h u hu x hx).imp fun _ ht => ⟨ht.1, hσ.eventually ht.2⟩

/-- Moving the maps moves the times of a chain. -/
theorem _root_.FloerAnalysis.IsChainLimit.translate {W : Type*} [MetricSpace W]
    {f : ℕ → ℝ × ℝ → W} {m : ℕ} {p : Fin (m + 1) → W} {v : Fin m → ℝ × ℝ → W} {c : ℕ → Fin m → ℝ}
    (h : IsChainLimit f m p v c) (τ : ℕ → ℝ) :
    IsChainLimit (fun n z => f n (z.1, z.2 + τ n)) m p v fun n i => c n i - τ n := by
  refine ⟨fun i j hij => (h.gap i j hij).congr fun n => by ring, fun i R ε hε => ?_, h.end_bot,
    h.end_top, fun ε hε => ?_⟩
  · filter_upwards [h.tendsto i R ε hε] with n hn z hz
    rw [show z.2 + (c n i - τ n) + τ n = z.2 + c n i by ring]
    exact hn z hz
  · obtain ⟨R, hR⟩ := h.neck ε hε
    exact ⟨R, hR.mono fun n hn j z hz h1 h2 => hn j (z.1, z.2 + τ n) ⟨hz.1, mem_univ _⟩
      (fun i hi => by linarith [h1 i hi]) fun i hi => by linarith [h2 i hi]⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ W] in
/-- A map of the strip has one lower end. -/
theorem eq_of_ends_bot {f : ℝ × ℝ → W} {a b : W}
    (ha : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (f z) a < ε)
    (hb : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (f z) b < ε) : a = b :=
  eq_of_forall_dist_le fun ε hε => by
    obtain ⟨R, hR⟩ := ha (ε / 2) (half_pos hε)
    obtain ⟨R', hR'⟩ := hb (ε / 2) (half_pos hε)
    have h1 := hR (0, -max R R') ⟨by simp, mem_Iic.2 (neg_le_neg (le_max_left _ _))⟩
    have h2 := hR' (0, -max R R') ⟨by simp, mem_Iic.2 (neg_le_neg (le_max_right _ _))⟩
    linarith [dist_triangle_left a b (f (0, -max R R'))]

omit [NormedSpace ℝ W] in
/-- A map of the strip has one upper end. -/
theorem eq_of_ends_top {f : ℝ × ℝ → W} {a b : W}
    (ha : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (f z) a < ε)
    (hb : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (f z) b < ε) : a = b :=
  eq_of_forall_dist_le fun ε hε => by
    obtain ⟨R, hR⟩ := ha (ε / 2) (half_pos hε)
    obtain ⟨R', hR'⟩ := hb (ε / 2) (half_pos hε)
    have h1 := hR (0, max R R') ⟨by simp, mem_Ici.2 (le_max_left _ _)⟩
    have h2 := hR' (0, max R R') ⟨by simp, mem_Ici.2 (le_max_right _ _)⟩
    linarith [dist_triangle_left a b (f (0, max R R'))]

theorem fderiv_comp_partPoint (hab : a < b) (f : ℝ × ℝ → W) (z : ℝ × ℝ) :
    fderiv ℝ (fun z => f (partPoint a b z)) z =
      (fderiv ℝ f (partPoint a b z)).comp (partMap hab : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) := by
  have h1 : (fun z => f (partPoint a b z)) = (fun y => f (y + (a, 0))) ∘ partMap hab :=
    funext fun z => congrArg f (partPoint_eq hab z)
  rw [h1, ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_right, ← partPoint_eq]

/-- The energy of a part of a map is bounded by its energy. -/
theorem exists_dirichletIntegral_part_le (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : ℝ × ℝ → W, dirichletIntegral (fun z => f (partPoint a b z)) univ ≤
      ENNReal.ofReal c * dirichletIntegral f univ := by
  set M := (partMap hab : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) with hM
  have hdet : 0 < |M.det| := abs_pos.2 (partMap hab).toLinearEquiv.isUnit_det'.ne_zero
  refine ⟨‖M‖ ^ 2 * |M.det|⁻¹, by positivity, fun f => ?_⟩
  set s : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ univ with hs
  set g : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2) with hg
  have hsub : partPoint a b '' s ⊆ s := by
    rintro _ ⟨z, hz, rfl⟩
    exact prod_mono (Ioo_subset_Ioo ha hb) subset_rfl (partPoint_mem_interior hab hz)
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  have h1 := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_Ioo.prod MeasurableSet.univ : MeasurableSet s) (f := partPoint a b)
    (f' := fun _ => M)
    (fun z _ => by
      have := (M.hasFDerivAt (x := z)).add_const ((a, 0) : ℝ × ℝ)
      exact (this.congr_of_eventuallyEq
        (Eventually.of_forall (partPoint_eq hab))).hasFDerivWithinAt)
    (fun z _ z' _ hzz => by
      rw [partPoint_eq hab, partPoint_eq hab] at hzz
      exact (partMap hab).injective (add_right_cancel hzz)) g
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
  have h2 : ∫⁻ z in s, g (partPoint a b z) ≤ ENNReal.ofReal |M.det|⁻¹ * ∫⁻ z in s, g z := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (lintegral_mono_set hsub) _)
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hdet.ne',
      ENNReal.ofReal_one, one_mul]
  rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  refine le_trans ?_ (mul_le_mul_right h2 _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  rw [hg, ← ENNReal.ofReal_mul (by positivity), fderiv_comp_partPoint hab, ← mul_pow, mul_comm ‖M‖]
  gcongr
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- A finite set of points of the strip lies off a part of the strip. -/
theorem exists_part_off {P : Set (ℝ × ℝ)} (hP : P.Finite) : ∃ a b ρ : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧
    0 < ρ ∧ ∀ z ∈ Icc a b ×ˢ (univ : Set ℝ), ∀ p ∈ P, ρ < dist z p := by
  have hF := hP.image Prod.fst
  obtain ⟨c, hc, hcF⟩ := ((Ioo_infinite (zero_lt_one (α := ℝ))).sdiff hF).nonempty
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo.sdiff hF.isClosed) c ⟨hc, hcF⟩
  have hmem : ∀ t, |t - c| < ρ → t ∈ Ioo (0 : ℝ) 1 \ Prod.fst '' P := fun t ht =>
    hball (mem_ball.2 (by rwa [Real.dist_eq]))
  refine ⟨c - ρ / 3, c + ρ / 3, ρ / 3, (hmem _ (abs_lt.2 ⟨by linarith, by linarith⟩)).1.1,
    by linarith, (hmem _ (abs_lt.2 ⟨by linarith, by linarith⟩)).1.2, by positivity,
    fun z hz p hp => ?_⟩
  by_contra! h
  have h1 := abs_le.1 ((le_max_left _ _).trans h)
  exact (hmem p.1 (abs_lt.2 ⟨by linarith [h1.2, hz.1.1], by linarith [h1.1, hz.1.2]⟩)).2
    (mem_image_of_mem _ hp)

/-! ### Solutions on the whole strip -/

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {e : X → W} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {A : ℝ}

theorem IsStripIn.mono {D D' : Set (ℝ × ℝ)} {w : ℝ × ℝ → X} (h : IsStripIn Tα Tβ K J e A D w)
    (hD : IsOpen D') (hDD : D' ⊆ D) : IsStripIn Tα Tβ K J e A D' w :=
  ⟨⟨hD, h.isStripSolution.contMDiffOn.mono (inter_subset_inter_left _ hDD),
    fun z hz => h.isStripSolution.equation z ⟨hDD hz.1, hz.2⟩,
    fun t ht => h.isStripSolution.edge_zero t (hDD ht),
    fun t ht => h.isStripSolution.edge_one t (hDD ht)⟩, h.mem, h.dirichlet_le⟩

namespace IsExactPair

variable (h : IsExactPair Tα Tβ J e θ gα gβ K)

include h

/-- A solution of finite energy is a disc. -/
theorem exists_disc {w : ℝ × ℝ → X} (hw : IsStripIn Tα Tβ K J e A univ w) :
    ∃ x y u, IsDiscBetween Tα Tβ J x y u ∧ (∀ z, u z ∈ K) ∧
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = w z) ∧
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (w z)) (e x) < ε) ∧
      ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (w z)) (e y) < ε := by
  obtain ⟨B, hB0, hB⟩ := exists_taming_le h.contMDiff (h.contDiff_form.of_le (by simp))
    h.tamedPath.1 h.isCompact h.taming_pos
  choose C hC using fun k => h.exists_deriv_bound_of_parts (J' := fun _ => J) (D := fun _ => univ)
    (fun _ => h.tamedPath) tendsto_const_nhds hB0 (fun _ => hB) (fun _ => hw.isStripSolution)
    (fun _ => hw.mem) one_pos k
  obtain ⟨x, hx, y, hy, hbot, htop⟩ := exists_ends_of_mem h.isStripTarget h.isCompact
    (C := C) ⟨hw.isStripSolution, hw.dirichlet_le, fun k z hz => hC k 0 z (subset_univ _) z
      ⟨hz, mem_closedBall_self (by norm_num)⟩⟩ hw.mem
  have hcm := hw.isStripSolution.contMDiffOn
  rw [univ_inter] at hcm
  obtain ⟨u, hu, huw⟩ := exists_whitneyDisk_of_strip h.isClosedEmbedding.isInducing hx.symm hy.symm
    hcm.continuousOn (fun t => hw.isStripSolution.edge_zero t (mem_univ _))
    (fun t => hw.isStripSolution.edge_one t (mem_univ _)) hbot htop
  refine ⟨x, y, u, ⟨hx.symm, hy.symm, hu, isHolomorphicDisk_of_strip h.tamedPath.1.1 huw
    (hcm.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
    fun q hq => hw.isStripSolution.equation q ⟨mem_univ _, hq⟩⟩, fun z => ?_, huw, hbot, htop⟩
  have : T2Space X := h.isClosedEmbedding.isEmbedding.t2Space
  refine StripPath.denseRange_stripPoint.induction_on z (h.isCompact.isClosed.preimage u.continuous)
    fun t => ?_
  rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm, huw _ ⟨t.2.2, mem_univ _⟩]
  exact hw.mem _ ⟨t.2.2, mem_univ _⟩

variable {J' : ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ' : ∀ n, IsTamedPath Tα Tβ (J' n))
  (hlim : Tendsto J' atTop (𝓝 J))

variable {P : Set (ℝ × ℝ)} (hP : P.Finite) (hPS : P ⊆ Icc (0 : ℝ) 1 ×ˢ univ)
  (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) (hPab : ∀ p ∈ P, p.1 ∉ Icc a b)

include hJ' hlim hP hPS hab ha hb hPab in
/-- Translates of a part of strips off finitely many points have a limit. -/
theorem exists_subseq_part [FiniteDimensional ℝ W] {D : ℕ → Set (ℝ × ℝ)}
    (hD : ∀ ρ > 0, ∀ᶠ n in atTop, {z | ∀ p ∈ P, ρ < dist z p} ⊆ D n)
    {v : ℕ → ℝ × ℝ → X} (hv : ∀ n, IsStripIn Tα Tβ K (J' n) e A (D n) (v n)) (τ : ℕ → ℝ) :
    ∃ (ψ : ℕ → ℕ) (w : ℝ × ℝ → X), StrictMono ψ ∧ IsStripIn Tα Tβ K J e A univ w ∧
      (∀ R : ℝ, ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ stripBox (-R) R,
        dist (e (v (ψ k) (partPoint a b (z.1, z.2 + τ (ψ k))))) (e (w (partPoint a b z))) < ε) ∧
      ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Tendsto
        (fun k => fderiv ℝ (fun z => e (v (ψ k) (partPoint a b (z.1, z.2 + τ (ψ k))))) z) atTop
        (𝓝 (fderiv ℝ (fun z => e (w (partPoint a b z))) z)) := by
  obtain ⟨ψ, Z, w, hψ, hZ, hw, hval, hder⟩ := h.exists_subseq_outer hJ' hlim hP hPS hD hv τ
  have hhalf : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      partPoint a b z ∈ (Icc (0 : ℝ) 1 ×ˢ univ) \ Z := fun z hz =>
    ⟨prod_mono (Icc_subset_Icc ha hb) subset_rfl (partPoint_mem hab hz), fun h0 => by
      obtain ⟨p, hp, hpz⟩ := hZ.exists_mem h0
      exact hPab p hp (hpz ▸ (partPoint_mem hab hz).1)⟩
  refine ⟨ψ, w, hψ, hw, fun R ε hε => ?_, fun z hz => ?_⟩
  · have hc : IsCompact (partPoint a b '' stripBox (-R) R) :=
      (isCompact_Icc.prod isCompact_Icc).image (by unfold partPoint; fun_prop)
    have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).1 (hval.mono (by
      rintro _ ⟨z, hz, rfl⟩
      exact hhalf z ⟨hz.1, mem_univ _⟩))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu ε hε] with n hn z hz
    rw [dist_comm]
    exact hn _ (mem_image_of_mem _ hz)
  · have hz' := partPoint_mem_interior hab hz
    have hn : Icc (0 : ℝ) 1 ×ˢ univ ∈ 𝓝 (partPoint a b z) :=
      prod_mem_nhds (Icc_mem_nhds (ha.trans_lt hz'.1.1) (hz'.1.2.trans_le hb)) univ_mem
    have h1 := hder.tendsto_at (hhalf z ⟨Ioo_subset_Icc_self hz.1, hz.2⟩)
    simp only [fderivWithin_of_mem_nhds hn] at h1
    have h2 : ∀ f : ℝ × ℝ → W, fderiv ℝ (fun z => f (partPoint a b z)) z =
        ContinuousLinearMap.precomp W (partMap hab : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
          (fderiv ℝ f (partPoint a b z)) := fun f => fderiv_comp_partPoint hab f z
    rw [h2 (fun z => e (w z))]
    refine (((ContinuousLinearMap.precomp W
      (partMap hab : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))).continuous.tendsto _).comp h1).congr fun n => ?_
    exact (h2 fun z => e (v (ψ n) (z.1, z.2 + τ (ψ n)))).symm

variable {deg : X → ℤ} (hdeg : ∀ x y u, IsDiscBetween Tα Tβ J x y u → (∀ z, u z ∈ K) →
  (∃ z z', u z ≠ u z') → deg y < deg x)

include hdeg hab ha hb

/-- Where a part of a solution is not constant, the degree falls along it. -/
theorem degree_lt_of_part {w : ℝ × ℝ → X} (hw : IsStripIn Tα Tβ K J e A univ w) {x y : X}
    (hbot : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (e (w (partPoint a b z))) (e x) < ε)
    (htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (e (w (partPoint a b z))) (e y) < ε)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hne : w (partPoint a b z) ≠ x) :
    deg y < deg x := by
  have hmem : ∀ {B : Set ℝ} {z : ℝ × ℝ}, z ∈ Icc (0 : ℝ) 1 ×ˢ B →
      partPoint a b z ∈ Icc (0 : ℝ) 1 ×ˢ B := fun hz =>
    prod_mono (Icc_subset_Icc ha hb) subset_rfl (partPoint_mem hab hz)
  obtain ⟨x', y', u, hu, huK, huw, hbot', htop'⟩ := h.exists_disc hw
  obtain rfl : x' = x := h.isClosedEmbedding.injective (eq_of_ends_bot
    (fun ε hε => (hbot' ε hε).imp fun R hR z hz => hR _ (hmem hz)) hbot)
  obtain rfl : y' = y := h.isClosedEmbedding.injective (eq_of_ends_top
    (fun ε hε => (htop' ε hε).imp fun R hR z hz => hR _ (hmem hz)) htop)
  refine hdeg x' y' u hu huK ⟨StripPath.stripPoint ((partPoint a b z).2, ⟨(partPoint a b z).1,
    (hmem hz).1⟩), StripPath.bottomPoint, ?_⟩
  rw [← StripPath.stripArc_apply, StripPath.stripArc_eq_stripForm, hu.isWhitneyDisk.1
    StripPath.bottomPoint rfl]
  exact (huw _ (hmem hz)).trans_ne hne

include hJ' hlim hP hPS hPab

/-- **A part of strips off finitely many points breaks into a chain.** -/
theorem exists_part_chain [FiniteDimensional ℝ W] {D : ℕ → Set (ℝ × ℝ)}
    (hD : ∀ ρ > 0, ∀ᶠ n in atTop, {z | ∀ p ∈ P, ρ < dist z p} ⊆ D n)
    (hDab : ∀ n, Icc a b ×ˢ univ ⊆ D n) {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsStripIn Tα Tβ K (J' n) e A (D n) (v n)) {x y : ℕ → X}
    (hx : ∀ n, x n ∈ Tα ∩ Tβ) (hy : ∀ n, y n ∈ Tα ∩ Tβ)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e (x n)) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e (y n)) < ε) :
    ∃ (ψ : ℕ → ℕ) (m : ℕ) (p : Fin (m + 1) → X) (w : Fin m → ℝ × ℝ → W) (c : ℕ → Fin m → ℝ),
      StrictMono ψ ∧ IsChainLimit (fun n z => e (v (ψ n) (partPoint a b z))) m (e ∘ p) w c ∧
      (∀ i, ContinuousOn (w i) (Icc (0 : ℝ) 1 ×ˢ univ)) ∧ (∀ n, p 0 = x (ψ n)) ∧
      (∀ n, p (Fin.last m) = y (ψ n)) ∧ ∀ i : Fin m, deg (p i.succ) < deg (p i.castSucc) := by
  have he := h.isClosedEmbedding
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  have hmem : ∀ {B : Set ℝ} {z : ℝ × ℝ}, z ∈ Icc (0 : ℝ) 1 ×ˢ B →
      partPoint a b z ∈ Icc (0 : ℝ) 1 ×ˢ B := fun hz =>
    prod_mono (Icc_subset_Icc ha hb) subset_rfl (partPoint_mem hab hz)
  set N : Set (ℝ × ℝ → W) := {g | ∃ w, IsStripIn Tα Tβ K J e A univ w ∧
    g = fun z => e (w (partPoint a b z))} with hN
  have hfin := h.finite_inter.image e
  obtain ⟨ρ, hρ, -, hsep⟩ := exists_separation hfin one_pos
  obtain ⟨c, hc, hhalf⟩ := exists_dirichletIntegral_part_le (W := W) hab ha hb
  have hcA : ∀ {w : ℝ × ℝ → X}, dirichletIntegral (e ∘ w) univ ≤ ENNReal.ofReal A →
      dirichletIntegral (fun z => e (w (partPoint a b z))) univ ≤ ENNReal.ofReal (c * max A 0) :=
    fun {w} hw => by
      rw [ENNReal.ofReal_mul hc]
      exact (hhalf (e ∘ w)).trans (mul_le_mul_right (hw.trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _)
  have hcont : ContinuousOn (partPoint a b) S := by unfold partPoint; fun_prop
  have hNc : ∀ g ∈ N, ContDiffOn ℝ 1 g S := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 := (hw.isStripSolution.contDiffOn_embedding h.contMDiff).of_le
      (WithTop.coe_le_coe.2 le_top : ((1 : ℕ∞) : WithTop ℕ∞) ≤ _)
    exact h1.comp (f := partPoint a b) (by unfold partPoint; fun_prop) fun z hz =>
      ⟨hmem hz, mem_univ _⟩
  have hends : ∀ g ∈ N, ∃ q ∈ e '' (Tα ∩ Tβ), ∃ q' ∈ e '' (Tα ∩ Tβ),
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (g z) q < ε) ∧
        ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (g z) q' < ε := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨a, b, u, hu, -, -, h1, h2⟩ := h.exists_disc hw
    exact ⟨_, mem_image_of_mem e hu.left_mem, _, mem_image_of_mem e hu.right_mem,
      fun ε hε => (h1 ε hε).imp fun R hR z hz => hR _ (hmem hz),
      fun ε hε => (h2 ε hε).imp fun R hR z hz => hR _ (hmem hz)⟩
  have htrap : ∀ g ∈ N, ∀ q ∈ e '' (Tα ∩ Tβ), (∀ z ∈ S, dist (g z) q ≤ ρ) → ∀ z ∈ S, g z = q := by
    intro g hg q hq hball z hz
    obtain ⟨q₁, hq₁, q₂, hq₂, h1, h2⟩ := hends g hg
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    obtain ⟨R, hR⟩ := h1 ρ hρ
    obtain ⟨R', hR'⟩ := h2 ρ hρ
    have h3 := hR (0, -R) ⟨h0, mem_Iic.2 le_rfl⟩
    have h4 := hR' (0, R') ⟨h0, mem_Ici.2 le_rfl⟩
    have h5 := hball (0, -R) ⟨h0, mem_univ _⟩
    have h6 := hball (0, R') ⟨h0, mem_univ _⟩
    obtain rfl := hsep q₁ hq₁ q hq (by linarith [dist_triangle_left q₁ q (g (0, -R))])
    obtain rfl := hsep q₂ hq₂ q₁ hq (by linarith [dist_triangle_left q₂ q₁ (g (0, R'))])
    obtain ⟨w, hw, rfl⟩ := hg
    obtain ⟨x, hx, rfl⟩ := hq
    by_contra hne
    exact lt_irrefl _ (h.degree_lt_of_part hab ha hb hdeg hw h1 h2 hz fun h0 => hne (congrArg e h0))
  obtain ⟨ħ, hħ, hquant⟩ := exists_dirichletIntegral_quantum (A := c * max A 0) hρ hsep hNc
    (fun g τ hg _ => by
      choose w hw hgw using hg
      obtain ⟨ψ, w', hψ, hw', hbox, hder⟩ := h.exists_subseq_part (J' := fun _ => J)
        (fun _ => h.tamedPath) tendsto_const_nhds hP hPS hab ha hb hPab (D := fun _ => univ)
        (fun _ _ => .of_forall fun _ => subset_univ _) hw τ
      simp only [hgw]
      exact ⟨ψ, _, ⟨w', hw', rfl⟩, hψ, hbox, hder⟩)
    (fun g hg _ => hends g hg) fun g hg _ => htrap g hg
  have hfc : ∀ n, ContinuousOn (fun z => e (v n (partPoint a b z))) S := fun n =>
    he.continuous.comp_continuousOn ((hv n).isStripSolution.contMDiffOn.continuousOn.comp hcont
      fun z hz => ⟨hDab n (partPoint_mem hab hz), hmem hz⟩)
  obtain ⟨ψ, m, p, w, t, hψ, hchain, -, hpQ, hp0, hpl, hw⟩ := exists_isChainLimit
    (f := fun n z => e (v n (partPoint a b z))) (N := N) (A := c * max A 0) (by positivity) hħ hρ
    hfin hsep hfc (fun n => hcA (hv n).dirichlet_le) (fun n => mem_image_of_mem e (hx n))
    (fun n => mem_image_of_mem e (hy n))
    (fun n ε hε => (hbot n ε hε).imp fun R hR z hz => hR _ (hmem hz))
    (fun n ε hε => (htop n ε hε).imp fun R hR z hz => hR _ (hmem hz))
    (fun g hg => (hNc g hg).continuousOn)
    (fun φ τ hφ => by
      obtain ⟨ψ, w', hψ, hw', hbox, hder⟩ := h.exists_subseq_part (J' := J' ∘ φ)
        (fun n => hJ' _) (hlim.comp hφ.tendsto_atTop) hP hPS hab ha hb hPab (D := D ∘ φ)
        (fun ρ hρ => hφ.tendsto_atTop.eventually (hD ρ hρ)) (fun n => hv (φ n)) τ
      exact ⟨ψ, _, ⟨w', hw', rfl⟩, hψ, hbox, hder⟩)
    (fun g hg _ => hends g hg) (fun g hg _ => htrap g hg) hquant
  choose p' hp' hpe using hpQ
  obtain rfl : p = e ∘ p' := funext fun j => (hpe j).symm
  refine ⟨ψ, m, p', w, t, hψ, hchain, fun i => (hNc _ (hw i).1).continuousOn,
    fun n => he.injective (hp0 n), fun n => he.injective (hpl n), fun i => ?_⟩
  obtain ⟨w', hw', hwe⟩ := (hw i).1
  obtain ⟨z, hz, hne⟩ := (hw i).2.2
  have h1 := hchain.end_bot i
  have h2 := hchain.end_top i
  rw [hwe] at h1 h2 hne
  exact h.degree_lt_of_part hab ha hb hdeg hw' h1 h2 hz fun h0 => hne (congrArg e h0)

omit hab ha hb hPab

/-- **Strips off finitely many points** converge to a disc, off these points, and the degree falls
along it by no more than along them.  Their translates converge to a second disc, and if these move
away, the degree falls along both discs together by no more than along the strips. -/
theorem exists_outer_limit [FiniteDimensional ℝ W] {D : ℕ → Set (ℝ × ℝ)}
    (hD : ∀ ρ > 0, ∀ᶠ n in atTop, {z | ∀ p ∈ P, ρ < dist z p} ⊆ D n) {v : ℕ → ℝ × ℝ → X}
    (hv : ∀ n, IsStripIn Tα Tβ K (J' n) e A (D n) (v n)) {x y : ℕ → X}
    (hx : ∀ n, x n ∈ Tα ∩ Tβ) (hy : ∀ n, y n ∈ Tα ∩ Tβ)
    (hbot : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e (x n)) < ε)
    (htop : ∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e (y n)) < ε)
    (τ : ℕ → ℝ) :
    ∃ (ψ : ℕ → ℕ) (p q p' q' : X) (u u' : C(closedBall (0 : ℂ) 1, X)) (Z : Set (ℝ × ℝ)),
      StrictMono ψ ∧ IsTranslateLimit P (τ ∘ ψ) Z ∧
      IsDiscBetween Tα Tβ J p q u ∧ (∀ z, u z ∈ K) ∧ IsDiscBetween Tα Tβ J p' q' u' ∧
      (∀ z, u' z ∈ K) ∧ (∀ n, deg p - deg q ≤ deg (x (ψ n)) - deg (y (ψ n))) ∧
      (Tendsto (fun n => |τ (ψ n)|) atTop atTop → ∀ n,
        deg p - deg q + (deg p' - deg q') ≤ deg (x (ψ n)) - deg (y (ψ n))) ∧
      TendstoLocallyUniformlyOn (fun n z => e (v (ψ n) z)) (fun z => e (stripForm u z)) atTop
        ((Icc (0 : ℝ) 1 ×ˢ univ) \ P) ∧
      TendstoLocallyUniformlyOn (fun n => fderivWithin ℝ (fun z => e (v (ψ n) z))
        (Icc (0 : ℝ) 1 ×ˢ univ)) (fderivWithin ℝ (fun z => e (stripForm u z))
          (Icc (0 : ℝ) 1 ×ˢ univ)) atTop ((Icc (0 : ℝ) 1 ×ˢ univ) \ P) ∧
      TendstoLocallyUniformlyOn (fun n z => e (v (ψ n) (z.1, z.2 + τ (ψ n))))
        (fun z => e (stripForm u' z)) atTop ((Icc (0 : ℝ) 1 ×ˢ univ) \ Z) := by
  have hinj := h.isClosedEmbedding.injective
  obtain ⟨a, b, ρ, ha, hab, hb, hρ, hPρ⟩ := exists_part_off hP
  have hPab : ∀ p ∈ P, p.1 ∉ Icc a b := fun p hp h0 => by
    simpa using hρ.trans (hPρ p ⟨h0, mem_univ _⟩ p hp)
  have hmem : ∀ {B : Set ℝ} {z : ℝ × ℝ}, z ∈ Icc (0 : ℝ) 1 ×ˢ B →
      partPoint a b z ∈ Icc (0 : ℝ) 1 ×ˢ B := fun hz =>
    prod_mono (Icc_subset_Icc ha.le hb.le) subset_rfl (partPoint_mem hab hz)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hD ρ hρ)
  have hNs : StrictMono fun n => n + N := strictMono_id.add_const N
  obtain ⟨φ₀, m, p, w, c, hφ₀, hchain, hwc, hp0, hpl, hdec⟩ :=
    h.exists_part_chain (J' := fun n => J' (n + N)) (fun n => hJ' _) (hlim.comp hNs.tendsto_atTop)
      hP hPS hab ha.le hb.le hPab hdeg (D := fun n => D (n + N))
      (fun ρ hρ => hNs.tendsto_atTop.eventually (hD ρ hρ))
      (fun n z hz => hN _ (Nat.le_add_left N n) (hPρ z hz)) (fun n => hv _) (fun n => hx _)
      (fun n => hy _) (fun n => hbot _) fun n => htop _
  set φ : ℕ → ℕ := fun n => φ₀ n + N with hφdef
  have hφ : StrictMono φ := hNs.comp hφ₀
  have hsub := fun {φ : ℕ → ℕ} (hφ : StrictMono φ) => h.exists_subseq_outer (J' := J' ∘ φ)
    (fun n => hJ' _) (hlim.comp hφ.tendsto_atTop) hP hPS (D := D ∘ φ)
    (fun ρ hρ => hφ.tendsto_atTop.eventually (hD ρ hρ)) (fun n => hv (φ n))
  obtain ⟨χ, Z₀, w₀, hχ, hZ₀, hw₀, hval₀, hder₀⟩ := hsub hφ fun _ => 0
  obtain rfl := hZ₀.eq_of_zero.symm
  simp only [add_zero, Prod.mk.eta] at hval₀ hder₀
  obtain ⟨χ', Z, w₁, hχ', hZ, hw₁, hval₁, -⟩ := hsub (hφ.comp hχ) fun n => τ (φ (χ n))
  have hanti : Antitone (deg ∘ p) := Fin.antitone_iff_succ_le.2 fun i => (hdec i).le
  obtain ⟨P', Q, u, hu, huK, huw, hbot₀, htop₀⟩ := h.exists_disc hw₀
  obtain ⟨P'', Q', u', hu', huK', huw', hbot₁, htop₁⟩ := h.exists_disc hw₁
  -- the limits are members of the chain
  have hmem : ∀ {P' Q : X} {w₀ : ℝ × ℝ → X} {Z : Set (ℝ × ℝ)} {σ : ℕ → ℕ} {τ : ℕ → ℝ},
      StrictMono σ → IsTranslateLimit P τ Z →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (w₀ z)) (e P') < ε) →
      (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (w₀ z)) (e Q) < ε) →
      TendstoLocallyUniformlyOn (fun n z => e (v (φ (σ n)) (z.1, z.2 + τ n))) (e ∘ w₀) atTop
        ((Icc (0 : ℝ) 1 ×ˢ univ) \ Z) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ((∃ k a, P' = p k.castSucc ∧ Q = p k.succ ∧
        Tendsto (fun n => c (σ (ψ n)) k - τ (ψ n)) atTop (𝓝 a)) ∨ ∃ j, P' = p j ∧ Q = p j) := by
    intro P' Q w₀ Z σ τ hσ hZ hP' hQ hval
    have hc := (hchain.comp_strictMono hσ).translate τ
    have hpt : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), Tendsto
        (fun n => e (v (φ (σ n)) (partPoint a b (z.1, z.2 + τ n)))) atTop
          (𝓝 (e (w₀ (partPoint a b z)))) := fun z hz => hval.tendsto_at ⟨hmem hz, fun h0 => by
        obtain ⟨p, hp, hpz⟩ := hZ.exists_mem h0
        exact hPab p hp (hpz ▸ (partPoint_mem hab hz).1)⟩
    have h1 : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
        dist (e (w₀ (partPoint a b z))) (e P') < ε :=
      fun ε hε => (hP' ε hε).imp fun R hR z hz => hR _ (hmem hz)
    have h2 : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
        dist (e (w₀ (partPoint a b z))) (e Q) < ε :=
      fun ε hε => (hQ ε hε).imp fun R hR z hz => hR _ (hmem hz)
    obtain ⟨ψ, hψ, ⟨k, a', ha'⟩ | ⟨j, hj⟩⟩ := hc.exists_subseq_tendsto
    · have hlim : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          e (w₀ (partPoint a b z)) = w k (z.1, z.2 - a') := fun z hz =>
        tendsto_nhds_unique ((hpt z hz).comp hψ.tendsto_atTop) (Metric.tendsto_nhds.2 fun ε hε =>
          ((hc.comp_strictMono hψ).eventually_dist_lt k ha' (hwc k) |z.2| hε).mono
            fun n hn => hn z ⟨hz.1, neg_abs_le _, le_abs_self _⟩)
      refine ⟨ψ, hψ, Or.inl ⟨k, a', hinj (eq_of_ends_bot h1 fun ε hε => ?_),
        hinj (eq_of_ends_top h2 fun ε hε => ?_), ha'⟩⟩
      · obtain ⟨R, hR⟩ := hchain.end_bot k ε hε
        refine ⟨R + |a'|, fun z hz => ?_⟩
        rw [hlim z ⟨hz.1, mem_univ _⟩]
        exact hR _ ⟨hz.1, mem_Iic.2 (by linarith [mem_Iic.1 hz.2, neg_abs_le a'])⟩
      · obtain ⟨R, hR⟩ := hchain.end_top k ε hε
        refine ⟨R + |a'|, fun z hz => ?_⟩
        rw [hlim z ⟨hz.1, mem_univ _⟩]
        exact hR _ ⟨hz.1, mem_Ici.2 (by linarith [mem_Ici.1 hz.2, le_abs_self a'])⟩
    · have hlim : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), e (w₀ (partPoint a b z)) = e (p j) :=
        fun z hz => tendsto_nhds_unique ((hpt z hz).comp hψ.tendsto_atTop) (hj z hz)
      exact ⟨ψ, hψ, Or.inr ⟨j, hinj (eq_of_ends_bot h1 fun ε hε => ⟨0, fun z hz => by
        rwa [hlim z ⟨hz.1, mem_univ _⟩, dist_self]⟩), hinj (eq_of_ends_top h2 fun ε hε =>
          ⟨0, fun z hz => by rwa [hlim z ⟨hz.1, mem_univ _⟩, dist_self]⟩)⟩⟩
  obtain ⟨ψ₁, hψ₁, hm₁⟩ := hmem (hχ.comp hχ') hZ hbot₁ htop₁ hval₁
  obtain ⟨ψ₀, hψ₀, hm₀⟩ := hmem (τ := fun _ => 0) ((hχ.comp hχ').comp hψ₁)
    (hZ₀.comp (hχ'.comp hψ₁)) hbot₀ htop₀ (by
      simp only [add_zero, Prod.mk.eta]
      exact hval₀.comp_tendsto (hχ'.comp hψ₁).tendsto_atTop)
  have h0 : ∀ k, deg (p k) ≤ deg (p 0) := fun k => hanti (Fin.zero_le k)
  have h1 : ∀ k, deg (p (Fin.last m)) ≤ deg (p k) := fun k => hanti (Fin.le_last k)
  have htwo : ∀ {i j : Fin m}, i < j → deg (p i.castSucc) - deg (p i.succ) +
      (deg (p j.castSucc) - deg (p j.succ)) ≤ deg (p 0) - deg (p (Fin.last m)) := by
    intro i j hij
    have h2 : deg (p j.castSucc) ≤ deg (p i.succ) := hanti (Fin.succ_le_castSucc_iff.2 hij)
    linarith [h0 i.castSucc, h1 j.succ]
  have hχφ := (hφ.comp hχ).comp hχ'
  refine ⟨φ ∘ χ ∘ χ', P', Q, P'', Q', u, u', Z, hχφ, hZ, hu, huK, hu', huK', fun n => ?_,
    fun hτ n => ?_,
    (hval₀.comp_tendsto hχ'.tendsto_atTop).congr_right fun z hz => congrArg e (huw z hz.1).symm,
    (hder₀.comp_tendsto hχ'.tendsto_atTop).congr_right fun z hz => fderivWithin_congr
      (fun z hz => congrArg e (huw z hz).symm) (congrArg e (huw z hz.1).symm),
    hval₁.congr_right fun z hz => congrArg e (huw' z hz.1).symm⟩
  · simp only [Function.comp_apply]
    rw [← hp0, ← hpl]
    obtain ⟨k, a, rfl, rfl, -⟩ | ⟨j, rfl, rfl⟩ := hm₀
    · exact sub_le_sub (h0 _) (h1 _)
    · exact sub_le_sub (h0 _) (h1 _)
  · simp only [Function.comp_apply]
    rw [← hp0, ← hpl]
    obtain ⟨k, a, rfl, rfl, ha⟩ | ⟨j, rfl, rfl⟩ := hm₀
    · obtain ⟨k', a', rfl, rfl, ha'⟩ | ⟨j', rfl, rfl⟩ := hm₁
      · rcases lt_trichotomy k k' with hk | rfl | hk
        · exact htwo hk
        · refine absurd (hτ.comp (hψ₁.comp hψ₀).tendsto_atTop)
            (not_tendsto_atTop_of_tendsto_nhds (a := |a - a'|) ?_)
          refine ((ha.sub (ha'.comp hψ₀.tendsto_atTop)).abs).congr fun n => ?_
          simp
        · rw [add_comm]
          exact htwo hk
      · rw [sub_self, add_zero]
        exact sub_le_sub (h0 _) (h1 _)
    · rw [sub_self, zero_add]
      obtain ⟨k', a', rfl, rfl, -⟩ | ⟨j', rfl, rfl⟩ := hm₁
      · exact sub_le_sub (h0 _) (h1 _)
      · exact sub_le_sub (h0 _) (h1 _)

end IsExactPair

/-- A closed condition on the values of a disc off finitely many points holds at these points. -/
theorem mem_of_forall_notMem (u : C(closedBall (0 : ℂ) 1, X)) {D : Set ((ℝ × ℝ) × X)}
    (hD : IsClosed D) {P : Set (ℝ × ℝ)} (hP : P.Finite)
    (h : ∀ z ∈ (Icc (0 : ℝ) 1 ×ˢ univ) \ P, (z, stripForm u z) ∈ D) :
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (z, stripForm u z) ∈ D := by
  intro z hz
  have hlim : Tendsto (fun n : ℕ => (z.1, z.2 + 1 / ((n : ℝ) + 1))) atTop (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z.1)).prodMk_nhds ((tendsto_const_nhds (x := z.2)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  refine hD.mem_of_tendsto (hlim.prodMk_nhds ((StripDisc.continuousOn_stripForm u z hz).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n => ⟨hz.1, mem_univ _⟩⟩))) ?_
  filter_upwards [hlim.eventually ((hP.sdiff (t := {z})).isClosed.isOpen_compl.mem_nhds
    fun h => h.2 rfl)] with n hn
  refine h _ ⟨⟨hz.1, mem_univ _⟩, fun hnP => hn ⟨hnP, fun h0 => ?_⟩⟩
  exact (Nat.one_div_pos_of_nat (α := ℝ) (n := n)).ne' (by simpa using congrArg Prod.snd h0)

/-- **Near the two points the strips are near a disc**: on small half annuli they are near the value
of a disc at the point, and short.  If they meet closed subsets on the middle line, so does this
disc, or a second one, and the degree falls along both by no more than along the strip.  Closed
conditions `D` on the values of the strips hold for the disc. -/
theorem IsConfinedPair.exists_annulus_of_tendsto [FiniteDimensional ℝ W]
    (h : IsConfinedPair Tα Tβ J e θ gα gβ K) {deg : X → ℤ} (hdeg : ∀ x y u,
      IsDiscBetween Tα Tβ J x y u → (∃ z z', u z ≠ u z') → deg y < deg x)
    {T : Type*} [TopologicalSpace T] {C : Set (T × X)} (hC : IsClosed C)
    {D : Set ((ℝ × ℝ) × X)} (hD : IsClosed D) (N : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ₀ > 0, ∀ ρ ∈ Ioc 0 ρ₀, ∀ {A : ℝ} {J' : ℕ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r : ℕ → ℝ}
      {a : ℕ → T} {t : T} {v : ℕ → ℝ × ℝ → X} {x y : ℕ → X} {s : ℕ → ℝ},
      (∀ n, IsTamedPath Tα Tβ (J' n)) → Tendsto J' atTop (𝓝 J) → Tendsto r atTop (𝓝 0) →
      Tendsto a atTop (𝓝 t) → (∀ n, IsStripIn Tα Tβ K (J' n) e A (outerPart (r n)) (v n)) →
      (∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, z ∈ outerPart (r n) → (z, v n z) ∈ D) →
      (∀ n, x n ∈ Tα ∩ Tβ) → (∀ n, y n ∈ Tα ∩ Tβ) → (∀ n, deg (x n) - deg (y n) ≤ N) →
      (∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R), dist (e (v n z)) (e (x n)) < ε) →
      (∀ n, ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R, dist (e (v n z)) (e (y n)) < ε) →
      (∀ n, (a n, v n (1 / 2, s n)) ∈ C) →
      ∃ n p q u, IsDiscBetween Tα Tβ J p q u ∧
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, (z, stripForm u z) ∈ D) ∧
        (deg p - deg q ≤ N ∧ (∃ s', (t, stripForm u (1 / 2, s')) ∈ C) ∨ ∃ p' q' u',
          IsDiscBetween Tα Tβ J p' q' u' ∧ deg p - deg q + (deg p' - deg q') ≤ N ∧
            (t, stripForm u' (1 / 2, 0)) ∈ C) ∧
        ∀ b ∈ ({(0, 0), (1, 0)} : Set (ℝ × ℝ)), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
          ρ / 2 ≤ dist z b → dist z b ≤ ρ → dist (e (v n z)) (e (stripForm u b)) ≤ ε ∧
            ρ * ‖fderivWithin ℝ (fun z => e (v n z)) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ ε := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ univ with hS
  obtain ⟨B, hB⟩ := h.exists_deriv_bound
  have hder : ∀ x y u, IsDiscBetween Tα Tβ J x y u → ∀ z ∈ S,
      ‖fderivWithin ℝ (fun z => e (stripForm u z)) S z‖ ≤ |B 1| := fun x y u hu z hz => by
    have h1 := hB x y u hu 1 z hz
    rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_Icc_prod_univ z hz)] at h1
    exact h1.trans (le_abs_self _)
  refine ⟨min (1 / 3) (ε / (2 * (|B 1| + 1))), by positivity, fun ρ hρ A J' r a t v x y s hJ' hlim
    hr ha hv hvD hx hy hN hbot htop hs => ?_⟩
  have hρB : ρ * (|B 1| + 1) ≤ ε / 2 := by
    have := hρ.2.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨ψ, p, q, p', q', u, u', Z, hψ, hZ, hu, -, hu', -, hdeg₁, hdeg₂, hval, hder', hval'⟩ :=
    h.isExactPair.exists_outer_limit hJ' hlim (P := {(0, 0), (1, 0)}) (toFinite _)
      (by rintro _ (rfl | rfl) <;> simp) (fun x y u hu _ => hdeg x y u hu)
      (eventually_subset_outerPart hr) hv hx hy hbot htop s
  have he := h.isClosedEmbedding.isInducing
  -- the point of the middle line
  have hdot : deg p - deg q ≤ N ∧ (∃ s', (t, stripForm u (1 / 2, s')) ∈ C) ∨ ∃ p' q' u',
      IsDiscBetween Tα Tβ J p' q' u' ∧ deg p - deg q + (deg p' - deg q') ≤ N ∧
        (t, stripForm u' (1 / 2, 0)) ∈ C := by
    by_cases hs' : Tendsto (fun n => |s (ψ n)|) atTop atTop
    · refine Or.inr ⟨p', q', u', hu', (hdeg₂ hs' 0).trans (hN _), hC.mem_of_tendsto
        ((ha.comp hψ.tendsto_atTop).prodMk_nhds (he.tendsto_nhds_iff.2
          (hval'.tendsto_at (a := (1 / 2, 0)) ⟨⟨by norm_num, mem_univ _⟩, hZ.eq_empty hs' ▸
            notMem_empty _⟩))) (Eventually.of_forall fun n => by simpa using hs (ψ n))⟩
    · obtain ⟨R, hR⟩ : ∃ R, ∃ᶠ n in atTop, |s (ψ n)| ≤ R := by
        simp only [Filter.tendsto_atTop, not_forall, not_eventually, not_le] at hs'
        exact hs'.imp fun R hR => hR.mono fun n hn => hn.le
      obtain ⟨χ, hχ, hχR⟩ := extraction_of_frequently_atTop hR
      obtain ⟨s', -, κ, hκ, hs'⟩ := (isCompact_Icc (a := -R) (b := R)).tendsto_subseq
        fun n => abs_le.1 (hχR n)
      have hmid : ∀ t : ℝ, ((1 / 2 : ℝ), t) ∈ S \ {(0, 0), (1, 0)} := fun t =>
        ⟨⟨by norm_num, mem_univ _⟩, by
          rintro (h0 | h0)
          · exact absurd (congrArg Prod.fst h0) (by norm_num)
          · exact absurd (congrArg Prod.fst h0) (by norm_num)⟩
      refine Or.inl ⟨(hdeg₁ 0).trans (hN _), s', hC.mem_of_tendsto
        ((ha.comp (hψ.comp (hχ.comp hκ)).tendsto_atTop).prodMk_nhds (he.tendsto_nhds_iff.2
          ((hval.comp_tendsto (hχ.comp hκ).tendsto_atTop).tendsto_comp
            (((h.isClosedEmbedding.continuous.comp_continuousOn
              (StripDisc.continuousOn_stripForm u)).mono sdiff_subset) _ (hmid s')) (hmid s')
            (tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds (x := (1 / 2 : ℝ))).prodMk_nhds hs',
              Eventually.of_forall fun n => hmid _⟩))))
        (Eventually.of_forall fun n => hs _)⟩
  -- the closed condition
  have hoff : ∀ z ∈ S \ {(0, 0), (1, 0)}, (z, stripForm u z) ∈ D := fun z hz => by
    obtain ⟨h0, h1⟩ : z ≠ (0, 0) ∧ z ≠ (1, 0) := by simpa using hz.2
    have hr' := hr.comp hψ.tendsto_atTop
    refine hD.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds
      (he.tendsto_nhds_iff.2 (hval.tendsto_at hz))) ?_
    filter_upwards [hr'.eventually_lt_const (dist_pos.2 h0),
      hr'.eventually_lt_const (dist_pos.2 h1)] with n hn0 hn1
    exact hvD _ z hz.1 fun hz' => hz'.elim (fun h2 => not_lt.2 (mem_closedBall.1 h2) hn0)
      fun h2 => not_lt.2 (mem_closedBall.1 h2) hn1
  have hcond := mem_of_forall_notMem u hD (by simp) hoff
  -- the annuli
  have hann : ∀ b ∈ ({(0, 0), (1, 0)} : Set (ℝ × ℝ)), ∀ᶠ n in atTop, ∀ z ∈ S, ρ / 2 ≤ dist z b →
      dist z b ≤ ρ → dist (e (v (ψ n) z)) (e (stripForm u b)) ≤ ε ∧
        ρ * ‖fderivWithin ℝ (fun z => e (v (ψ n) z)) S z‖ ≤ ε := by
    intro b hb
    have hbS : b ∈ S := by rcases hb with rfl | rfl <;> simp [hS]
    set Z : Set (ℝ × ℝ) := S ∩ (closedBall b ρ ∩ {z | ρ / 2 ≤ dist z b}) with hZ
    have hZc : IsCompact Z := ((isCompact_closedBall b ρ).inter_right (isClosed_le continuous_const
      (continuous_id.dist continuous_const))).inter_left (isClosed_Icc.prod isClosed_univ)
    have hZS : Z ⊆ S \ {(0, 0), (1, 0)} := fun z hz => ⟨hz.1, fun h0 => by
      have h1 : ρ / 2 ≤ dist z b := hz.2.2
      have h2 : dist z b ≤ 1 / 3 := (mem_closedBall.1 hz.2.1).trans (hρ.2.trans (min_le_left _ _))
      rcases h0 with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [Prod.dist_eq] at h1 h2 <;> linarith [hρ.1]⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hZc).1 (hval.mono hZS)) _
        (half_pos hε), Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hZc).1 (hder'.mono hZS)) _
        one_pos] with n h1 h2 z hz hz1 hz2
    have hzZ : z ∈ Z := ⟨hz, hz2, hz1⟩
    have h3 : dist (e (stripForm u z)) (e (stripForm u b)) ≤ |B 1| * dist z b := by
      have h4 := ((h.isStripSolution hu).1.contDiffOn_embedding h.contMDiff).differentiableOn
        (by simp)
      rw [inter_univ] at h4
      have := ((convex_Icc (0 : ℝ) 1).prod convex_univ).norm_image_sub_le_of_norm_fderivWithin_le h4
        (hder p q u hu) hbS hz
      simpa [dist_eq_norm] using this
    have h4 : dist z b * |B 1| ≤ ρ * |B 1| := by gcongr
    refine ⟨?_, ?_⟩
    · linarith [h1 z hzZ, hρ.1,
        dist_triangle_left (e (v (ψ n) z)) (e (stripForm u b)) (e (stripForm u z))]
    · have h4 := norm_le_norm_add_norm_sub' (fderivWithin ℝ (fun z => e (v (ψ n) z)) S z)
        (fderivWithin ℝ (fun z => e (stripForm u z)) S z)
      have h5 := h2 z hzZ
      rw [dist_comm, dist_eq_norm] at h5
      have h6 : ‖fderivWithin ℝ (fun z => e (v (ψ n) z)) S z‖ ≤ |B 1| + 1 := by
        linarith [hder p q u hu z hz]
      have h7 := mul_le_mul_of_nonneg_left h6 hρ.1.le
      linarith
  obtain ⟨n, hn⟩ := ((toFinite _).eventually_all.2 hann).exists
  exact ⟨ψ n, p, q, u, hu, hcond, hdot, hn⟩

end SeidelSmith
