/-
The foam and the Hopf links in the cylinder.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.GaugeAnalysis.WebAtlas.HopfWeb
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SphereFrames
import Canon.Lemmas.FurtherProofs.ConicalBifolds.FoamStrata

/-!
# The singular set of the cobordism of a foam

Over inner times the singular points of the cobordism are those of the foam, in the coordinates of
space, and those of the Hopf links, in the coordinates at infinity.  Off the seams of the foam they
form a smooth surface, with local equations which are real on the band between the circles.

## Main definitions

* `FoamBifolds.cylinderMap`: the two systems of coordinates.
* `FoamBifolds.tubeDepth`: a function which is positive in the marked tube only.

## Main results

* `FoamBifolds.mem_foamSharpSet_iff`: the singular points.
* `FoamBifolds.exists_equation_foamSharpSet`: the local equations.
-/

open scoped ContDiff Topology Manifold
open Set Filter Metric InstantonWeb InstantonWeb.SphereModel GaugeAnalysis.WebAtlas

noncomputable section

namespace FoamBifolds

variable {ρ : ℝ → ℝ} {q : SpaceTime} {p : CylinderSpace}

/-! ### Coordinates -/

/-- Space-time in the cylinder, by the coordinates of space or by those at infinity. -/
def cylinderMap (b : Bool) (q : SpaceTime) : CylinderSpace :=
  (q.1, signedPoint (standardSigns b) q.2)

theorem cylinderMap_true (q : SpaceTime) : cylinderMap true q = (q.1, toSphere q.2) := by
  rw [cylinderMap, signedPoint_true]

theorem cylinderMap_false (q : SpaceTime) : cylinderMap false q = (q.1, fromInfinity q.2) := by
  rw [cylinderMap, signedPoint_false]

theorem injective_cylinderMap (b : Bool) : Function.Injective (cylinderMap b) := fun _ _ h =>
  have h1 := Prod.mk.injEq _ _ _ _ ▸ h
  Prod.ext h1.1 (signedPoint_injective _ h1.2)

theorem isLocalDiffeomorph_cylinderMap (b : Bool) :
    IsLocalDiffeomorph 𝓘(ℝ, SpaceTime) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (cylinderMap b) := fun q => by
  have := fact_four
  refine ⟨⟨⟨cylinderMap b, fun p => (p.1, coords (standardSigns b) p.2), univ,
    {p | (p.2 : EuclideanSpace ℝ (Fin 4)) ∈ half (standardSigns b)},
    fun q _ => signedPoint_mem_half _ q.2, fun _ _ => mem_univ _,
    fun q _ => Prod.ext rfl (coords_signedPoint _ q.2), fun p hp => Prod.ext rfl
      (signedPoint_coords _ hp)⟩, isOpen_univ, (isOpen_half _).preimage (by fun_prop), ?_, ?_⟩,
    mem_univ _, fun _ _ => rfl⟩
  · exact (contDiff_fst.contMDiff.prodMk ((contMDiff_signedPoint _).comp
      contDiff_snd.contMDiff)).contMDiffOn
  · refine contMDiff_fst.contMDiffOn.prodMk_space ?_
    exact (contDiffOn_coords (standardSigns b)).contMDiffOn.comp
      ((contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4))).comp
        contMDiff_snd).contMDiffOn fun p hp => hp

/-! ### The Hopf links -/

/-- An equation of a circle in a plane which contains the first axis. -/
private def circleEquation (ρ : ℝ → ℝ) (j k : Fin 3) (c : ℝ) (q : SpaceTime) : ℂ :=
  Complex.equivRealProdCLM.symm ((q.2 0 + c * ρ q.1) ^ 2 + q.2 j ^ 2 - (ρ q.1 / 4) ^ 2, q.2 k)

private theorem circleEquation_eq_zero {j k : Fin 3} {c : ℝ} : circleEquation ρ j k c q = 0 ↔
    q.2 k = 0 ∧ (q.2 0 + c * ρ q.1) ^ 2 + q.2 j ^ 2 = (ρ q.1 / 4) ^ 2 := by
  rw [circleEquation, EmbeddingLike.map_eq_zero_iff, Prod.mk_eq_zero, sub_eq_zero, and_comm]

private theorem contDiff_circleEquation (hρ : ContDiff ℝ ∞ ρ) (j k : Fin 3) (c : ℝ) :
    ContDiff ℝ ∞ (circleEquation ρ j k c) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ fun q : SpaceTime => q.2 i := by fun_prop
  have h1 : ContDiff ℝ ∞ fun q : SpaceTime => ρ q.1 := hρ.comp contDiff_fst
  refine Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk ?_ (h k))
  exact ((((h 0).add (contDiff_const.mul h1)).pow 2).add ((h j).pow 2)).sub
    ((h1.div_const 4).pow 2)

private theorem surjective_circleEquation (hρ : ContDiff ℝ ∞ ρ) (h0 : 0 < ρ q.1) {j k : Fin 3}
    (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j ≠ k) {c : ℝ} (hq : circleEquation ρ j k c q = 0) :
    Function.Surjective (fderiv ℝ (circleEquation ρ j k c) q) := fun w => by
  obtain ⟨-, h1⟩ := circleEquation_eq_zero.1 hq
  set s := w.re / (2 * (ρ q.1 / 4) ^ 2)
  let v : SpaceTime := (0, (s * (q.2 0 + c * ρ q.1)) • EuclideanSpace.single 0 1 +
    (s * q.2 j) • EuclideanSpace.single j 1 + w.im • EuclideanSpace.single k 1)
  have h2 : HasDerivAt (fun t : ℝ => circleEquation ρ j k c (q + t • v))
      (fderiv ℝ (circleEquation ρ j k c) q v) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (l := circleEquation ρ j k c) (f := fun t => q + t • v) 0
      ?_ ?_
    · simpa using ((contDiff_circleEquation hρ j k c).contDiffAt.differentiableAt
        (by simp)).hasFDerivAt
    · simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
  have h3 (t : ℝ) : circleEquation ρ j k c (q + t • v) =
      Complex.equivRealProdCLM.symm (((1 + t * s) ^ 2 - 1) * (ρ q.1 / 4) ^ 2, t * w.im) := by
    have h4 : (q + t • v).2 k = t * w.im := by
      simp [v, hk, hjk.symm, (circleEquation_eq_zero.1 hq).1]
    have h5 : (q + t • v).2 0 = q.2 0 + t * (s * (q.2 0 + c * ρ q.1)) := by
      simp [v, hj.symm, hk.symm]
    have h6 : (q + t • v).2 j = q.2 j + t * (s * q.2 j) := by
      simp [v, hj, hjk]
    have h7 : (q + t • v).1 = q.1 := by simp [v]
    rw [circleEquation, h4, h5, h6, h7]
    congr 2
    linear_combination (1 + t * s) ^ 2 * h1
  have h4 : HasDerivAt (fun t : ℝ => (((1 + t * s) ^ 2 - 1) * (ρ q.1 / 4) ^ 2, t * w.im))
      (w.re, w.im) 0 := by
    refine HasDerivAt.prodMk ?_ (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const w.im)
    have h5 := (((((hasDerivAt_id (0 : ℝ)).mul_const s).const_add 1).pow 2).sub_const 1).mul_const
      ((ρ q.1 / 4) ^ 2)
    refine h5.congr_deriv ?_
    simp [s]
    field_simp
  refine ⟨v, h2.unique ?_⟩
  rw [funext h3]
  exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4

private theorem mem_hopfLink_iff : q.2 ∈ hopfLink (ρ q.1) ↔
    circleEquation ρ 1 2 (1 / 8) q = 0 ∨ circleEquation ρ 2 1 (-(1 / 8)) q = 0 := by
  have h1 : ρ q.1 / 8 = 1 / 8 * ρ q.1 := by ring
  simp only [circleEquation_eq_zero, hopfLink, mem_union, mem_ofPred_eq, h1, neg_mul,
    sub_eq_add_neg]

/-- The Hopf links of a family have local equations, which are real on the arcs. -/
private theorem exists_equation_hopfLink (hρ : ContDiff ℝ ∞ ρ) (h0 : 0 < ρ q.1)
    (hq : q.2 ∈ hopfLink (ρ q.1)) : ∃ f : SpaceTime → ℂ, (∀ᶠ x : SpaceTime in 𝓝 q,
      ContDiffAt ℝ ∞ f x ∧ (f x = 0 ↔ x.2 ∈ hopfLink (ρ x.1)) ∧
        (x.2 ∈ hopfSegment (ρ x.1) → (f x).im = 0)) ∧ Function.Surjective (fderiv ℝ f q) := by
  have hne : ¬ (circleEquation ρ 1 2 (1 / 8) q = 0 ∧ circleEquation ρ 2 1 (-(1 / 8)) q = 0) := by
    rintro ⟨h1, h2⟩
    rw [circleEquation_eq_zero] at h1 h2
    rw [h2.1] at h1
    rw [h1.1] at h2
    have h3 : q.2 0 = 0 := by
      have h3 : ρ q.1 * q.2 0 = 0 := by linear_combination 2 * h1.2 - 2 * h2.2
      simpa [h0.ne'] using h3
    rw [h3] at h1
    have h4 : ρ q.1 ^ 2 = 0 := by linear_combination -(64 / 3) * h1.2
    exact h0.ne' (by simpa using h4)
  have hc (j k : Fin 3) (c : ℝ) := contDiff_circleEquation hρ j k c
  obtain h | h := mem_hopfLink_iff.1 hq
  · refine ⟨_, ?_, surjective_circleEquation hρ h0 (by decide) (by decide) (by decide) h⟩
    filter_upwards [(hc 2 1 (-(1 / 8))).continuous.continuousAt.eventually_ne
      fun h1 => hne ⟨h, h1⟩] with x hx
    refine ⟨(hc _ _ _).contDiffAt, ?_, fun h1 => ?_⟩
    · rw [mem_hopfLink_iff, or_iff_left hx]
    · simpa [circleEquation] using h1.2.1
  · refine ⟨_, ?_, surjective_circleEquation hρ h0 (by decide) (by decide) (by decide) h⟩
    filter_upwards [(hc 1 2 (1 / 8)).continuous.continuousAt.eventually_ne
      fun h1 => hne ⟨h1, h⟩] with x hx
    refine ⟨(hc _ _ _).contDiffAt, ?_, fun h1 => ?_⟩
    · rw [mem_hopfLink_iff, or_iff_right hx]
    · simpa [circleEquation] using h1.1

/-! ### The marked tube -/

/-- This function is positive in the marked tube and negative off its closure. -/
def tubeDepth (ρ : ℝ → ℝ) (p : CylinderSpace) : ℝ :=
  (1 + ρ p.1 ^ 2) * (p.2 : EuclideanSpace ℝ (Fin 4)) 3 - (1 - ρ p.1 ^ 2)

theorem continuous_tubeDepth (hρ : Continuous ρ) : Continuous (tubeDepth ρ) := by
  have h1 : Continuous fun p : CylinderSpace => ρ p.1 := hρ.comp continuous_fst
  have h2 : Continuous fun p : CylinderSpace => (p.2 : EuclideanSpace ℝ (Fin 4)) 3 := by fun_prop
  exact ((continuous_const.add (h1.pow 2)).mul h2).sub (continuous_const.sub (h1.pow 2))

private theorem tubeDepth_mul {y : Space} (hy : fromInfinity y = p.2) :
    tubeDepth ρ p * (1 + ‖y‖ ^ 2) = 2 * (ρ p.1 ^ 2 - ‖y‖ ^ 2) := by
  have h : (p.2 : EuclideanSpace ℝ (Fin 4)) 3 = (1 - ‖y‖ ^ 2) / (1 + ‖y‖ ^ 2) := hy ▸ rfl
  simp only [tubeDepth, h]
  field_simp
  ring

private theorem exists_fromInfinity (h : 0 ≤ tubeDepth ρ p) : ∃ y, fromInfinity y = p.2 := by
  refine ⟨coords (standardSigns false) p.2, ?_⟩
  rw [← signedPoint_false]
  refine signedPoint_coords _ ?_
  have h1 : -1 < (p.2 : EuclideanSpace ℝ (Fin 4)) 3 := by
    by_contra! h1
    rw [tubeDepth] at h
    nlinarith [sq_nonneg (ρ p.1)]
  simp [half, standardSigns]
  linarith

theorem tubeDepth_pos_iff (h0 : 0 < ρ p.1) : 0 < tubeDepth ρ p ↔ p ∈ markedTube ρ := by
  have h1 (y : Space) (hy : fromInfinity y = p.2) : 0 < tubeDepth ρ p ↔ ‖y‖ < ρ p.1 := by
    rw [← mul_pos_iff_of_pos_right (by positivity : 0 < 1 + ‖y‖ ^ 2), tubeDepth_mul hy,
      ← sq_lt_sq₀ (norm_nonneg y) h0.le]
    simp
  refine ⟨fun h => ?_, fun ⟨y, hy, h⟩ => (h1 y h).2 (mem_ball_zero_iff.1 hy)⟩
  obtain ⟨y, hy⟩ := exists_fromInfinity h.le
  exact ⟨y, mem_ball_zero_iff.2 ((h1 y hy).1 h), hy⟩

theorem tubeDepth_nonneg_iff (h0 : 0 < ρ p.1) :
    0 ≤ tubeDepth ρ p ↔ p.2 ∈ fromInfinity '' closedBall 0 (ρ p.1) := by
  have h1 (y : Space) (hy : fromInfinity y = p.2) : 0 ≤ tubeDepth ρ p ↔ ‖y‖ ≤ ρ p.1 := by
    rw [← mul_nonneg_iff_of_pos_right (by positivity : 0 < 1 + ‖y‖ ^ 2), tubeDepth_mul hy,
      ← sq_le_sq₀ (norm_nonneg y) h0.le]
    simp
  refine ⟨fun h => ?_, fun ⟨y, hy, h⟩ => (h1 y h).2 (mem_closedBall_zero_iff.1 hy)⟩
  obtain ⟨y, hy⟩ := exists_fromInfinity h
  exact ⟨y, mem_closedBall_zero_iff.2 ((h1 y hy).1 h), hy⟩

/-- Local equations are carried along local diffeomorphisms. -/
private theorem exists_equation_of_isLocalDiffeomorphAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {S w : Set M} {c : SpaceTime → M} {q : SpaceTime}
    (hc : IsLocalDiffeomorphAt 𝓘(ℝ, SpaceTime) I ∞ c q) {f : SpaceTime → ℂ}
    (hf : ∀ᶠ x in 𝓝 q, ContDiffAt ℝ ∞ f x ∧ (f x = 0 ↔ c x ∈ S) ∧ (c x ∈ w → (f x).im = 0))
    (hs : Function.Surjective (fderiv ℝ f q)) : ∃ v : M → ℂ, (∀ᶠ x in 𝓝 (c q),
      ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v x ∧ (v x = 0 ↔ x ∈ S) ∧ (x ∈ w → (v x).im = 0)) ∧
        Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) v (c q)) := by
  have h1 : hc.localInverse (c q) = q := hc.localInverse_left_inv hc.localInverse_mem_target
  have h2 := hc.localInverse_isLocalDiffeomorphAt
  have h3 : Tendsto hc.localInverse (𝓝 (c q)) (𝓝 q) := by
    simpa only [ContinuousAt, h1] using h2.contMDiffAt.continuousAt
  refine ⟨f ∘ hc.localInverse, ?_, ?_⟩
  · obtain ⟨Φ, hΦ, e⟩ := id h2
    filter_upwards [h3.eventually hf, hc.localInverse_eventuallyEq_right, Φ.open_source.mem_nhds hΦ]
      with x h4 h5 h6
    have h5 : c (hc.localInverse x) = x := h5
    rw [h5] at h4
    exact ⟨h4.1.contMDiffAt.comp x (IsLocalDiffeomorphAt.contMDiffAt ⟨Φ, h6, e⟩), h4.2⟩
  · rw [mfderiv_comp (I' := 𝓘(ℝ, SpaceTime)) (c q)
      (h1.symm ▸ hf.self_of_nhds.1.contMDiffAt.mdifferentiableAt (by simp))
      (h2.mdifferentiableAt (by simp)), h1, mfderiv_eq_fderiv]
    refine hs.comp ?_
    rw [← h2.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (h2.mfderivToContinuousLinearEquiv (by simp)).surjective

/-! ### The singular set -/

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {r₀ r₁ : ℝ}

/-- Over inner times the singular points are those of the foam, off the closure of the marked tube,
and those of the Hopf links in the tube. -/
theorem mem_foamSharpSet_iff (hρ : IsBallPath F r₀ r₁ ρ) (hp : p.1 ∈ Ioo 0 1) :
    p ∈ foamSharpSet F ρ ↔ tubeDepth ρ p < 0 ∧ (∃ q ∈ F.carrier, cylinderMap true q = p) ∨
      0 < tubeDepth ρ p ∧ ∃ q : SpaceTime, q.2 ∈ hopfLink (ρ q.1) ∧ cylinderMap false q = p := by
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨x, hx | hx | hx, h⟩
    · refine ⟨?_, (p.1, x), hx, Prod.ext rfl (by rw [cylinderMap_true, h])⟩
      rw [← not_le, tubeDepth_nonneg_iff (hρ.2.1 _), ← h]
      exact hρ.2.2.2.2 _ _ hx
    · exact (hx.1.not_gt hp.1).elim
    · exact (hx.1.not_gt hp.2).elim
  · rintro ⟨-, q, hq, rfl⟩
    exact ⟨q.2, .inl hq, by rw [cylinderMap_true]⟩
  · rintro ⟨y, hy, h⟩
    refine ⟨?_, (p.1, y), hy, Prod.ext rfl (by rw [cylinderMap_false, h])⟩
    have h3 := hρ.2.1 p.1
    refine (tubeDepth_pos_iff h3).2 ⟨y, mem_ball_zero_iff.2 ?_, h⟩
    linarith [norm_le_of_mem_hopfWeb h3 hy]
  · rintro ⟨-, q, hq, rfl⟩
    exact ⟨q.2, hq, by rw [cylinderMap_false]⟩

/-- Off the closure of the marked tube the singular set is the foam. -/
theorem cylinderMap_true_mem_iff (hρ : IsBallPath F r₀ r₁ ρ) (hq : q.1 ∈ Ioo 0 1)
    (h : tubeDepth ρ (cylinderMap true q) < 0) :
    cylinderMap true q ∈ foamSharpSet F ρ ↔ q ∈ F.carrier := by
  rw [mem_foamSharpSet_iff hρ hq, or_iff_left fun h1 => h1.1.not_gt h, and_iff_right h]
  exact (injective_cylinderMap true).mem_set_image

/-- In the marked tube the singular set is the Hopf link. -/
theorem cylinderMap_false_mem_iff (hρ : IsBallPath F r₀ r₁ ρ) (hq : q.1 ∈ Ioo 0 1)
    (h : 0 < tubeDepth ρ (cylinderMap false q)) :
    cylinderMap false q ∈ foamSharpSet F ρ ↔ q.2 ∈ hopfLink (ρ q.1) := by
  rw [mem_foamSharpSet_iff hρ hq, or_iff_right fun h1 => h1.1.not_gt h, and_iff_right h]
  exact (injective_cylinderMap false).mem_set_image (s := {q | q.2 ∈ hopfLink (ρ q.1)})

/-- The band between the circles lies in the tube. -/
theorem tubeDepth_pos_of_mem_hopfBand (h0 : 0 < ρ p.1) (h : p ∈ hopfBand ρ) :
    0 < tubeDepth ρ p := by
  obtain ⟨y, hy, h⟩ := h
  refine (tubeDepth_pos_iff h0).2 ⟨y, mem_ball_zero_iff.2 ?_, h⟩
  have h1 : ‖y‖ ^ 2 = y 0 ^ 2 := by simp [norm_sq_space, hy.1, hy.2.1]
  rw [← sq_lt_sq₀ (norm_nonneg y) h0.le, h1, sq_lt_sq, abs_of_pos h0, abs_lt]
  constructor <;> linarith [hy.2.2.1, hy.2.2.2]

/-- **Local equations** of the singular set over inner times, off the seams. -/
theorem exists_equation_foamSharpSet (hρ : IsBallPath F r₀ r₁ ρ) (hp : p ∈ foamSharpSet F ρ)
    (hp1 : p.1 ∈ Ioo 0 1) (hs : p ∉ cylinderMap true '' seams F.carrier) :
    ∃ v : CylinderSpace → ℂ, (∀ᶠ x in 𝓝 p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ v x ∧
      (v x = 0 ↔ x ∈ foamSharpSet F ρ) ∧ (x ∈ hopfBand ρ → (v x).im = 0)) ∧
        Function.Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) v p) := by
  have hd (b : Bool) : Continuous fun q : SpaceTime => tubeDepth ρ (cylinderMap b q) :=
    (continuous_tubeDepth hρ.1.continuous).comp
      (isLocalDiffeomorph_cylinderMap b).contMDiff.continuous
  obtain ⟨h0, q, hq, rfl⟩ | ⟨h0, q, hq, rfl⟩ := (mem_foamSharpSet_iff hρ hp1).1 hp
  · obtain ⟨f, hf, hfs⟩ : IsSurfaceAt F.carrier q := by_contra fun h1 => hs ⟨_, ⟨hq, h1⟩, rfl⟩
    refine exists_equation_of_isLocalDiffeomorphAt (isLocalDiffeomorph_cylinderMap true _)
      (f := f) ?_ hfs
    filter_upwards [hf, (hd true).continuousAt.eventually_lt continuousAt_const h0,
      continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hp1)] with x h2 h3 h4
    refine ⟨h2.1, h2.2.trans (cylinderMap_true_mem_iff hρ h4 h3).symm, fun h5 => ?_⟩
    exact (h3.not_gt (tubeDepth_pos_of_mem_hopfBand (hρ.2.1 _) h5)).elim
  · obtain ⟨f, hf, hfs⟩ := exists_equation_hopfLink hρ.1 (hρ.2.1 _) hq
    refine exists_equation_of_isLocalDiffeomorphAt (isLocalDiffeomorph_cylinderMap false _)
      (f := f) ?_ hfs
    filter_upwards [hf, continuousAt_const.eventually_lt (hd false).continuousAt h0,
      continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hp1)] with x h2 h3 h4
    refine ⟨h2.1, h2.2.1.trans (cylinderMap_false_mem_iff hρ h4 h3).symm, fun h5 => h2.2.2 ?_⟩
    have h5 : (cylinderMap false x).2 ∈ hopfArc (ρ (cylinderMap false x).1) := h5
    rw [hopfArc, cylinderMap_false, ← signedPoint_false] at h5
    exact (signedPoint_injective _).mem_set_image.1 h5

end FoamBifolds
