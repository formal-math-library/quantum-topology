/-
The degree of a twisted gauge transformation of a closed three-manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.DegreeInvariance
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.DegreeIntegral
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Volume

/-!
# The degree of a twisted gauge transformation

A twisted gauge transformation of a closed three-manifold with a free action of a finite group is
changed such that it is `-1` only at finitely many points, and then such that it is `1` outside of
small neighbourhoods of these points.  The group permutes the neighbourhoods freely, so the degree
is a multiple of its order.

## Main definitions

* `FurtherProofs.PropertyP.degreeDensity e u`: the integrand of the degree.

## Main results

* `FurtherProofs.PropertyP.gaugeDegree_eq_of_ne_neg`: maps which are nowhere antipodal have the
  same degree.
* `FurtherProofs.PropertyP.exists_gaugeDegree_eq_card_mul`: the degree is a multiple of the order
  of the group.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module Filter InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {u v : M → ℍ[ℝ]}

/-- **Maps to the unit quaternions which are nowhere antipodal have the same degree.** -/
theorem gaugeDegree_eq_of_ne_neg (hu : u ∈ InstantonFloer.Closed.gaugeGroup M)
    (hv : v ∈ InstantonFloer.Closed.gaugeGroup M) (h : ∀ x, v x ≠ -u x) :
    gaugeDegree e u = gaugeDegree e v := by
  let σ := Real.smoothTransition
  let p : ℝ × M → ℍ[ℝ] := fun z => (1 - σ z.1) • u z.2 + σ z.1 • v z.2
  have hσ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun z : ℝ × M => σ z.1 :=
    Real.smoothTransition.contDiff.comp_contMDiff contMDiff_fst
  have hp : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ p :=
    ((contMDiff_const.sub hσ).smul (hu.1.comp contMDiff_snd)).add
      (hσ.smul (hv.1.comp contMDiff_snd))
  have hp0 : ∀ z, p z ≠ 0 := fun z hz => by
    have h1 : (1 - σ z.1) • u z.2 = -(σ z.1 • v z.2) := eq_neg_of_add_eq_zero_left hz
    have h2 := congrArg norm h1
    rw [norm_neg, norm_smul, norm_smul, hu.2, hv.2, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)),
      abs_of_nonneg (Real.smoothTransition.nonneg _)] at h2
    have h3 : σ z.1 = 1 / 2 := by linarith
    rw [h3, ← smul_neg, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at h1
    exact h z.2 (by rw [smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) h1, neg_neg])
  have h1 := gaugeDegree_eq_of_homotopy e (Gs := fun s x => ‖p (s, x)‖⁻¹ • p (s, x))
    (contMDiffOn_univ.1 ((contMDiffOn_normalize hp).mono fun z _ => hp0 z)) (fun s =>
      ⟨(contMDiffOn_univ.1 ((contMDiffOn_normalize hp).mono fun z _ => hp0 z)).comp
        (contMDiff_const.prodMk contMDiff_id), fun x => norm_smul_inv_norm (hp0 _)⟩) 0 1
  have h2 : ∀ x, p (0, x) = u x := fun x => by simp [p, σ]
  have h3 : ∀ x, p (1, x) = v x := fun x => by simp [p, σ]
  simpa only [h2, h3, hu.2, hv.2, inv_one, one_smul] using h1

/-- The pull-back of the volume form of the unit quaternions, on the frame: the integrand of the
degree. -/
def degreeDensity (u : M → ℍ[ℝ]) (x : M) : ℝ :=
  ⟪(u x)⁻¹ * e.deriv 0 u x, ((u x)⁻¹ * e.deriv 1 u x) * ((u x)⁻¹ * e.deriv 2 u x)⟫

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
theorem degreeDensity_congr {x : M} (h : u =ᶠ[𝓝 x] v) :
    degreeDensity e u x = degreeDensity e v x := by
  have h1 : ∀ a, e.deriv a u x = e.deriv a v x := fun a =>
    congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] => L (e.toFun a x)) h.mfderiv_eq
  simp only [degreeDensity, h1, h.eq_of_nhds]

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
theorem degreeDensity_eq_zero {x : M} (h : u =ᶠ[𝓝 x] 1) : degreeDensity e u x = 0 := by
  have h1 : e.deriv 0 1 x = 0 := frameDeriv_fun_const e.toFun 0 (1 : ℍ[ℝ]) x
  rw [degreeDensity_congr e h, degreeDensity, h1, mul_zero, inner_zero_left]

variable {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {e}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The density of the degree of a twisted function is invariant. -/
theorem IsTwist.degreeDensity_smul (ht : IsTwist e.toFun q) (hu : IsTwisted q u)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u) (g : G) (x : M) :
    degreeDensity e u (g • x) = degreeDensity e u x := by
  have h1 : ∀ a, (u (g • x))⁻¹ * e.deriv a u (g • x) =
      ((q g)⁻¹)⁻¹ * ((u x)⁻¹ * e.deriv a u x) * (q g)⁻¹ := fun a => by
    rw [inv_inv]
    exact hu.inv.mul ht.ne_zero (hu.frameDeriv ht (hs.mdifferentiable (by simp)) a) g x
  have h2 : ∀ a b : ℍ[ℝ], ((q g)⁻¹)⁻¹ * a * (q g)⁻¹ * (((q g)⁻¹)⁻¹ * b * (q g)⁻¹) =
      ((q g)⁻¹)⁻¹ * (a * b) * (q g)⁻¹ := fun a b => by
    have := ht.ne_zero g
    simp [mul_assoc, this]
  rw [degreeDensity, h1, h1, h1, h2, inner_conj (by rw [norm_inv, ht.norm_eq_one, inv_one])]
  rfl

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- Normalised twisted functions without zeros are twisted gauge transformations. -/
theorem IsTwist.normalize_mem (ht : IsTwist e.toFun q) {p : M → ℍ[ℝ]}
    (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p) (hpt : IsTwisted q p) (hp0 : ∀ x, p x ≠ 0) :
    (fun x => ‖p x‖⁻¹ • p x) ∈ InstantonFloer.Closed.gaugeGroup M ∧
      IsTwisted q fun x => ‖p x‖⁻¹ • p x :=
  ⟨⟨contMDiffOn_univ.1 ((contMDiffOn_normalize hp).mono fun x _ => hp0 x),
    fun x => norm_smul_inv_norm (hp0 x)⟩, hpt.smul fun g x => by
      rw [hpt g x, norm_mul, norm_mul, norm_inv, ht.norm_eq_one, inv_one, mul_one, one_mul]⟩

/-- **General position**: a twisted gauge transformation is changed such that it is `-1` only at
finitely many points. -/
theorem exists_finite_eq_neg_one [Finite G] (ht : IsTwist e.toFun q)
    (hu : u ∈ InstantonFloer.Closed.gaugeGroup M) (hut : IsTwisted q u) :
    ∃ v ∈ InstantonFloer.Closed.gaugeGroup M, IsTwisted q v ∧ gaugeDegree e u = gaugeDegree e v ∧
      {x | v x = -1}.Finite := by
  have hu0 : ∀ x, u x ≠ 0 := fun x h => by simpa [h] using hu.2 x
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (u x).im := imaginaryPart.contMDiff.comp hu.1
  have hre : Continuous fun x => |(u x).re| := (realPart.continuous.comp hu.1.continuous).abs
  have hS : finrank ℝ (LinearMap.ker realPart.toLinearMap) =
      finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero (f := realPart.toLinearMap) fun h => by
      simpa using DFunLike.congr_fun h 1
    rw [Quaternion.finrank_eq_four] at h1
    rw [finrank_euclideanSpace_fin]
    omega
  -- the points where the imaginary part is small
  have hKO : {x | 1 / 2 ≤ |(u x).re|} ⊆ {x | 1 / 4 < |(u x).re|} := fun x hx =>
    lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2) hx
  obtain ⟨w, hw, hwt, hwS, hwO, hwr⟩ := ht.exists_isRegularAt_of_submodule hS (fun g z hz => by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, realPart_apply] at hz ⊢
      rw [re_mul_comm, ← mul_assoc, inv_mul_cancel₀ (ht.ne_zero g), one_mul, hz])
    (isClosed_le continuous_const hre).isCompact (isOpen_lt continuous_const hre) hKO
    (fun g x hx => by rwa [mem_ofPred_eq, hut.re_smul ht.ne_zero] at hx) hb (hut.im ht.ne_zero)
    fun x hx h0 => by
      have h1 := sq_re_add_sq_norm_im (u x)
      rw [h0, hu.2 x, norm_zero, zero_pow two_ne_zero, add_zero, one_pow, ← sq_abs] at h1
      have h2 : |(u x).re| < 1 / 2 := not_le.1 hx
      nlinarith [abs_nonneg (u x).re]
  have hw0 : ∀ x, (w x).re = 0 := fun x => by
    have h1 : ((u x).im - w x).re = 0 := hwS x
    rwa [Quaternion.re_sub, re_im, zero_sub, neg_eq_zero] at h1
  -- the function with this imaginary part
  let p : M → ℍ[ℝ] := fun x => u x - ((u x).im - w x)
  have hpre : ∀ x, (p x).re = (u x).re := fun x => by simp [p, hw0]
  have hpim : ∀ x, (p x).im = w x := fun x => by simp [p, eq_im (hw0 x)]
  have hpu : ∀ x, (u x).re = 0 → p x = u x := fun x hx => by
    simp only [p, hwO x (by simp [hx]), sub_self, sub_zero]
  have hp0 : ∀ x, p x ≠ 0 := fun x hx => hu0 x (by
    rw [← hpu x (by rw [← hpre, hx, Quaternion.re_zero]), hx])
  obtain ⟨h1, h2⟩ := ht.normalize_mem (hu.1.sub (hb.sub hw)) (hut.sub ((hut.im ht.ne_zero).sub hwt))
    hp0
  refine ⟨_, h1, h2, gaugeDegree_eq_of_ne_neg e hu h1 fun x hx => ?_,
    (finite_setOf_eq_zero hw hwr isCompact_univ fun x hx => (hx (mem_univ x)).elim).subset
      fun x hx => ?_⟩
  · have hx' : ‖p x‖⁻¹ • p x = -u x := hx
    have h3 := congrArg (fun z : ℍ[ℝ] => z.re) hx'
    rw [Quaternion.re_smul, Quaternion.re_neg, hpre, smul_eq_mul] at h3
    have h4 : (u x).re = 0 := by
      have := inv_nonneg.2 (norm_nonneg (p x))
      nlinarith [sq_nonneg (u x).re, mul_nonneg this (sq_nonneg (u x).re)]
    rw [hpu x h4, hu.2, inv_one, one_smul] at hx'
    have := IsAddTorsionFree.of_isTorsionFree ℝ ℍ[ℝ]
    exact hu0 x (self_eq_neg.1 hx')
  · have hx' : ‖p x‖⁻¹ • p x = -1 := hx
    have h3 := congrArg (fun z : ℍ[ℝ] => z.im) hx'
    rw [Quaternion.im_smul, hpim, Quaternion.im_neg, Quaternion.im_one, neg_zero] at h3
    exact (smul_eq_zero.1 h3).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (hp0 x)))

/-- **Concentration**: a twisted gauge transformation is changed such that it is one outside of a
neighbourhood of the points where it is `-1`. -/
theorem exists_eventuallyEq_one (ht : IsTwist e.toFun q)
    (hu : u ∈ InstantonFloer.Closed.gaugeGroup M) (hut : IsTwisted q u) {O : Set M} (hO : IsOpen O)
    (huO : ∀ x, u x = -1 → x ∈ O) :
    ∃ v ∈ InstantonFloer.Closed.gaugeGroup M, IsTwisted q v ∧ gaugeDegree e u = gaugeDegree e v ∧
      ∀ x ∉ O, v =ᶠ[𝓝 x] 1 := by
  have hu0 : ∀ x, u x ≠ 0 := fun x h => by simpa [h] using hu.2 x
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => (u x).re := realPart.contMDiff.comp hu.1
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (u x).im := imaginaryPart.contMDiff.comp hu.1
  -- real values
  have hreal : ∀ x, (u x).im = 0 → u x = 1 ∨ u x = -1 := fun x hx => by
    have h1 := sq_re_add_sq_norm_im (u x)
    rw [hx, hu.2 x, norm_zero, zero_pow two_ne_zero, add_zero, one_pow, sq,
      mul_self_eq_one_iff] at h1
    rw [← Quaternion.re_add_im (u x), hx, add_zero]
    rcases h1 with h1 | h1 <;> simp [h1]
  obtain ⟨c, hc, hcO⟩ := hO.isClosed_compl.isCompact.exists_forall_le'
    (hre.continuous.continuousOn (s := Oᶜ)) (a := -1) fun x hx => by
      have h1 := neg_le_of_abs_le (abs_re_le_norm (u x))
      rw [hu.2 x] at h1
      refine lt_of_le_of_ne h1 fun h2 => hx (huO x ?_)
      have h3 := sq_re_add_sq_norm_im (u x)
      rw [← h2, hu.2 x] at h3
      have h4 : (u x).im = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
      refine (hreal x h4).resolve_left fun h5 => ?_
      rw [h5, Quaternion.re_one] at h2
      norm_num at h2
  set δ : ℝ := min 1 ((c + 1) / 2) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by linarith)
  let β : M → ℝ := fun x => 1 - Real.smoothTransition (((u x).re + 1) / δ)
  have hβ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ β := contMDiff_const.sub
    (Real.smoothTransition.contDiff.comp_contMDiff ((hre.add contMDiff_const).div_const δ))
  have hβ0 : ∀ x, 0 ≤ β x := fun x => sub_nonneg.2 (Real.smoothTransition.le_one _)
  have hβ1 : ∀ x, δ ≤ (u x).re + 1 → β x = 0 := fun x hx => by
    simp only [β, Real.smoothTransition.one_of_one_le ((one_le_div hδ0).2 hx), sub_self]
  let p : M → ℍ[ℝ] := fun x => (1 - 2 * β x) • 1 + β x • (u x).im
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p :=
    ((contMDiff_const.sub (contMDiff_const.mul hβ)).smul contMDiff_const).add (hβ.smul hb)
  have hβG : ∀ (g : G) x, β (g • x) = β x := fun g x => by
    simp only [β, hut.re_smul ht.ne_zero]
  have hpt : IsTwisted q p := (IsTwisted.smul (fun g x => by rw [hβG g x]) fun g x => by
    simp [ht.ne_zero g]).add ((hut.im ht.ne_zero).smul hβG)
  have hpre : ∀ x, (p x).re = 1 - 2 * β x := fun x => by simp [p]
  have hpim : ∀ x, (p x).im = β x • (u x).im := fun x => by simp [p]
  have hpu : ∀ x, (u x).im = 0 → p x = u x := fun x hx => by
    rcases hreal x hx with h | h
    · have h1 : β x = 0 := hβ1 x (by
        have := min_le_left 1 ((c + 1) / 2)
        rw [h, Quaternion.re_one]
        linarith)
      simp [p, h1, h]
    · have h1 : β x = 1 := by simp [β, h]
      simp [p, h1, h]
      norm_num
  have hp0 : ∀ x, p x ≠ 0 := fun x hx => by
    have h1 := hpre x
    have h2 := hpim x
    rw [hx, Quaternion.re_zero] at h1
    rw [hx, Quaternion.im_zero, eq_comm, smul_eq_zero] at h2
    exact hu0 x ((hpu x (h2.resolve_left fun h => by rw [h] at h1; norm_num at h1)).symm.trans hx)
  obtain ⟨h1, h2⟩ := ht.normalize_mem hp hpt hp0
  refine ⟨_, h1, h2, gaugeDegree_eq_of_ne_neg e hu h1 fun x hx => ?_, fun x hx => ?_⟩
  · have hx' : ‖p x‖⁻¹ • p x = -u x := hx
    have h3 := congrArg (fun z : ℍ[ℝ] => z.im) hx'
    simp only [Quaternion.im_smul, Quaternion.im_neg, hpim, smul_smul] at h3
    have h4 : (‖p x‖⁻¹ * β x + 1) • (u x).im = 0 := by
      rw [add_smul, one_smul, h3, neg_add_cancel]
    have h5 : 0 < ‖p x‖⁻¹ * β x + 1 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (hβ0 x)) one_pos
    rw [hpu x ((smul_eq_zero.1 h4).resolve_left h5.ne'), hu.2, inv_one, one_smul] at hx'
    have := IsAddTorsionFree.of_isTorsionFree ℝ ℍ[ℝ]
    exact hu0 x (self_eq_neg.1 hx')
  · have h3 : δ < (u x).re + 1 := by
      have := hcO x hx
      have := min_le_right 1 ((c + 1) / 2)
      linarith
    filter_upwards [(isOpen_lt continuous_const
      (hre.continuous.add continuous_const)).mem_nhds h3] with y hy
    have h4 : β y = 0 := hβ1 y (le_of_lt hy)
    simp [p, h4]

omit [T2Space M] in
/-- The degree of a twisted function which is one outside of disjoint translates of an open set is
the sum of the equal degrees of its parts. -/
theorem IsTwist.gaugeDegree_eq_card_mul [Fintype G] (ht : IsTwist e.toFun q)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u) (hut : IsTwisted q u)
    (hv : v ∈ InstantonFloer.Closed.gaugeGroup M) {V : Set M}
    (hV : ∀ g : G, ∀ x ∈ V, g • x ∈ V → g = 1) (h1 : ∀ x ∈ V, v =ᶠ[𝓝 x] u)
    (h2 : ∀ x ∉ V, v =ᶠ[𝓝 x] 1) (h3 : ∀ x, (∀ g : G, g • x ∉ V) → u =ᶠ[𝓝 x] 1) :
    gaugeDegree e u = Fintype.card G * gaugeDegree e v := by
  have hsum : ∀ x, degreeDensity e u x = ∑ g : G, degreeDensity e v (g • x) := fun x => by
    by_cases h : ∃ g : G, g • x ∈ V
    · obtain ⟨g, hg⟩ := h
      rw [Finset.sum_eq_single g (fun k _ hkg => degreeDensity_eq_zero e (h2 _ fun hk => hkg ?_))
        (by simp), degreeDensity_congr e (h1 _ hg), ht.degreeDensity_smul hut hu]
      exact mul_inv_eq_one.1 (hV (k * g⁻¹) (g • x) hg (by rwa [smul_smul, inv_mul_cancel_right]))
    · rw [degreeDensity_eq_zero e (h3 x (not_exists.1 h)), Finset.sum_eq_zero fun g _ =>
        degreeDensity_eq_zero e (h2 _ fun hg => h ⟨g, hg⟩)]
  have hint : Integrable (degreeDensity e v) (frameVolume e.toFun) := by
    have := isLocallyFiniteMeasure_frameVolume e.isFrame
    refine (Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _))
    have hd : ∀ a, Continuous fun y => (v y)⁻¹ * e.deriv a v y := fun a => by
      simp only [fun y => inv_eq_star_of_mem_gaugeGroup hv y]
      exact (continuous_star.comp hv.1.continuous).mul (e.contMDiff_deriv a hv.1).continuous
    exact (hd 0).inner ((hd 1).mul (hd 2))
  have hdeg : ∀ w, gaugeDegree e w = 1 / (2 * Real.pi ^ 2) *
    ∫ x, degreeDensity e w x ∂frameVolume e.toFun := fun w => rfl
  have hgi : ∀ (f : M → ℝ) (g : G), Integrable f (frameVolume e.toFun) →
    Integrable (fun x => f (g • x)) (frameVolume e.toFun) := fun f g =>
      (ht.measurePreserving g).integrable_comp_of_integrable
  have hg : ∀ g : G, ∫ x, degreeDensity e v (g • x) ∂frameVolume e.toFun =
      ∫ x, degreeDensity e v x ∂frameVolume e.toFun := fun g =>
    (ht.measurePreserving g).integral_comp (ht.homeomorph g).measurableEmbedding _
  rw [hdeg, integral_congr_ae (ae_of_all _ hsum), integral_finsetSum _ fun g _ => hgi _ g hint]
  simp only [hg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hdeg]
  ring

/-- **The degree of a twisted gauge transformation is a multiple of the order of the group.** -/
theorem exists_gaugeDegree_eq_card_mul [Finite G] (ht : IsTwist e.toFun q)
    (hu : u ∈ PropertyP.gaugeGroup (𝓡 3) q) : ∃ k : ℤ, gaugeDegree e u = Nat.card G * k := by
  have := Fintype.ofFinite G
  obtain ⟨u₁, hu₁, hu₁t, hdeg₁, hfin⟩ := exists_finite_eq_neg_one ht ⟨hu.1, hu.2.1⟩
    (isTwisted_of_mem_gaugeGroup ht hu)
  obtain ⟨V, hVo, hVZ, hV⟩ := ht.exists_disjoint_translates_of_finite hfin
  obtain ⟨u₂, hu₂, hu₂t, hdeg₂, hone⟩ := exists_eventuallyEq_one ht hu₁ hu₁t
    (O := ⋃ g : G, (fun x => g • x) ⁻¹' V)
    (isOpen_iUnion fun g => hVo.preimage (ht.contMDiff_smul g).continuous)
    fun x hx => mem_iUnion.2 (hVZ x hx)
  simp only [mem_iUnion, mem_preimage, not_exists] at hone
  -- the part of the map in `V`
  classical
  let u₃ : M → ℍ[ℝ] := fun x => if x ∈ V then u₂ x else 1
  have h1 : ∀ x ∈ V, u₃ =ᶠ[𝓝 x] u₂ := fun x hx => by
    filter_upwards [hVo.mem_nhds hx] with y hy
    exact if_pos hy
  have h2 : ∀ x ∉ V, u₃ =ᶠ[𝓝 x] 1 := fun x hx => by
    by_cases h : ∃ g : G, g • x ∈ V
    · obtain ⟨g, hg⟩ := h
      filter_upwards [(hVo.preimage (ht.contMDiff_smul g).continuous).mem_nhds hg] with y hy
      refine if_neg fun hyV => hx ?_
      have h3 := hV g y hyV hy
      rwa [h3, one_smul] at hg
    · filter_upwards [hone x (not_exists.1 h)] with y hy
      simp only [u₃, hy, Pi.one_apply, ite_self]
  have hu₃ : u₃ ∈ InstantonFloer.Closed.gaugeGroup M := by
    refine ⟨fun x => ?_, fun x => ?_⟩ <;> by_cases hx : x ∈ V
    · exact (hu₂.1 x).congr_of_eventuallyEq (h1 x hx)
    · exact contMDiffAt_const.congr_of_eventuallyEq (h2 x hx)
    · rw [(h1 x hx).eq_of_nhds, hu₂.2]
    · rw [(h2 x hx).eq_of_nhds, Pi.one_apply, norm_one]
  obtain ⟨k, hk⟩ := exists_int_gaugeDegree_eq e hu₃
  exact ⟨k, by rw [hdeg₁, hdeg₂, ht.gaugeDegree_eq_card_mul hu₂.1 hu₂t hu₃ hV h1 h2 hone, hk,
    Nat.card_eq_fintype_card]⟩

end FurtherProofs.PropertyP
