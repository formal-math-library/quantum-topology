/-
The bands of a configuration of band sites on a link.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Knot.Band.Surgery
import Canon.Published3.Knot.BandSurgery

/-!
# Band sites and oriented bands

A band site on a link of `ℝ³` is a ball that an ambient isotopy places so that the link runs in it
along the two straight strands `x = ± 1` of a plane, in opposite directions.  The part
`y² ≤ 3 / 2` of the strip between the strands is an oriented band, and the surgery of the site
replaces its two edges on the link by arcs near the two others.

* `isOrientedBand_and_disjoint`: the sites of a configuration give disjoint oriented bands.
* `isSurgery_iff`: the surgery at a set of sites is the surgery along their bands which has the
  points of the model.
* `exists_isBandSurgery`: these points are those of a link obtained by surgery along the bands.
-/

noncomputable section

open Set Function Metric Canon
open scoped Manifold ContDiff

namespace Published3.Links.BandConfiguration

/-- The band of the model: the rectangle between the strands with `y² ≤ 3 / 2`. -/
def bandModel (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 - 2 * p.1, √(3 / 2) * (2 * p.2 - 1), 0]

/-- The differential of the band of the model. -/
theorem hasFDerivAt_bandModel (p : ℝ × ℝ) :
    HasFDerivAt bandModel
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (!₂[-2, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (!₂[0, 2 * √(3 / 2), 0] : EuclideanSpace ℝ (Fin 3))) p := by
  refine ((ContinuousLinearMap.hasFDerivAt _).add_const
    (!₂[1, -√(3 / 2), 0] : EuclideanSpace ℝ (Fin 3))).congr_of_eventuallyEq (.of_forall fun q => ?_)
  ext i
  fin_cases i <;> simp [bandModel] <;> ring

/-- The band of the model is smooth. -/
theorem contDiff_bandModel : ContDiff ℝ ∞ bandModel := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i <;> simp [bandModel] <;> fun_prop

/-- The height of the band of the model is positive. -/
theorem sqrt_pos : 0 < √(3 / 2 : ℝ) := Real.sqrt_pos.2 (by norm_num)

/-- The band of the model is injective. -/
theorem bandModel_injective : Injective bandModel := fun p q h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp [bandModel] at h0 h1
  exact Prod.ext h0 h1

/-- The rectangle of the model is the core of a site. -/
theorem image_bandModel : bandModel '' Icc 0 1 = siteCore := by
  have hs : √(3 / 2 : ℝ) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  ext q
  constructor
  · rintro ⟨p, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
    have e1 : (1 - 2 * p.1) ^ 2 ≤ 1 := by nlinarith
    have e2 : (√(3 / 2) * (2 * p.2 - 1)) ^ 2 ≤ 3 / 2 := by rw [mul_pow, hs]; nlinarith
    refine ⟨?_, rfl, e1, e2⟩
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) two_pos.le, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    change (1 - 2 * p.1) ^ 2 + (√(3 / 2) * (2 * p.2 - 1)) ^ 2 + 0 ^ 2 ≤ 2 ^ 2
    linarith
  · rintro ⟨-, h2, h0, h1⟩
    have a0 := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h0)
    have a1 := abs_le.1 (Real.abs_le_sqrt h1)
    have hy : q 1 / √(3 / 2) ∈ Icc (-1 : ℝ) 1 :=
      ⟨(le_div_iff₀ sqrt_pos).2 (by linarith), (div_le_iff₀ sqrt_pos).2 (by linarith)⟩
    refine ⟨((1 - q 0) / 2, (q 1 / √(3 / 2) + 1) / 2), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · show 0 ≤ (1 - q 0) / 2
      linarith
    · show 0 ≤ (q 1 / √(3 / 2) + 1) / 2
      linarith [hy.1]
    · show (1 - q 0) / 2 ≤ 1
      linarith
    · show (q 1 / √(3 / 2) + 1) / 2 ≤ 1
      linarith [hy.2]
    · ext i
      have := sqrt_pos.ne'
      fin_cases i
      · simp [bandModel]
        ring
      · simp [bandModel]
        field_simp
        ring
      · exact h2.symm

/-- The smooth transition has a continuous inverse on the unit interval. -/
theorem exists_smoothTransition_inverse : ∃ g : unitInterval → unitInterval,
    Continuous g ∧ ∀ y, Real.smoothTransition (g y) = y := by
  let f : unitInterval → unitInterval := fun x =>
    ⟨Real.smoothTransition x, Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hf : StrictMono f := fun x y h => smoothTransition_strictMonoOn x.2 y.2 h
  have hs : Surjective f := fun y => by
    obtain ⟨x, hx, e⟩ := intermediate_value_Icc zero_le_one
      (Real.smoothTransition.continuous.continuousOn (s := Icc (0 : ℝ) 1))
      (show (y : ℝ) ∈ Icc _ _ by simp)
    exact ⟨⟨x, hx⟩, Subtype.ext e⟩
  let e := hf.orderIsoOfSurjective f hs
  exact ⟨e.symm, e.symm.continuous, fun y => congrArg Subtype.val (e.apply_symm_apply y)⟩

/-- In the rectangle of the model the caps are two arcs near the edges off the strands. -/
theorem exists_caps : ∃ (c : Path ((0, 0) : ℝ × ℝ) (1, 0)) (d : Path ((0, 1) : ℝ × ℝ) (1, 1)),
    {p ∈ Icc (0 : ℝ × ℝ) 1 | (1 - 2 * p.1) ^ 2 = 1 - 2 * siteCutoff (√(3 / 2) * (2 * p.2 - 1))} =
      range c ∪ range d ∧ Disjoint (range c) (range d) ∧ ∀ u, (c u).1 = u ∧ (d u).1 = u := by
  obtain ⟨g, hg, hgi⟩ := exists_smoothTransition_inverse
  have hmem : ∀ s : unitInterval, 2 * (s : ℝ) * (1 - s) ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨mul_nonneg (by linarith [s.2.1]) (by linarith [s.2.2]),
      by nlinarith [sq_nonneg (2 * (s : ℝ) - 1)]⟩
  let G : unitInterval → ℝ := fun s => √(1 - g ⟨2 * s * (1 - s), hmem s⟩ / 3)
  have hG : Continuous G := by fun_prop
  have hG2 : ∀ s, G s ^ 2 = 1 - g ⟨2 * s * (1 - s), hmem s⟩ / 3 := fun s =>
    Real.sq_sqrt (by linarith [(g ⟨2 * s * (1 - s), hmem s⟩).2.2])
  have hG0 : ∀ s, 0 < G s := fun s =>
    Real.sqrt_pos.2 (by linarith [(g ⟨2 * s * (1 - s), hmem s⟩).2.2])
  have hG1 : ∀ s, G s ≤ 1 := fun s => by
    have := (g ⟨2 * s * (1 - s), hmem s⟩).2.1
    nlinarith [hG2 s, hG0 s]
  have key : ∀ (s : unitInterval) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((1 - 2 * (s : ℝ)) ^ 2 = 1 - 2 * siteCutoff (√(3 / 2) * (2 * t - 1)) ↔
        (2 * t - 1) ^ 2 = G s ^ 2) := by
    intro s t ht
    have hw : siteCutoff (√(3 / 2) * (2 * t - 1)) =
        Real.smoothTransition (3 * (1 - (2 * t - 1) ^ 2)) := by
      rw [siteCutoff, mul_pow, Real.sq_sqrt (by norm_num)]
      congr 1
      ring
    have h0 : 0 ≤ 3 * (1 - (2 * t - 1) ^ 2) := by nlinarith [ht.1, ht.2]
    rw [hw, hG2]
    have hs := hgi ⟨2 * s * (1 - s), hmem s⟩
    constructor
    · intro h
      have h2 : Real.smoothTransition (3 * (1 - (2 * t - 1) ^ 2)) = 2 * s * (1 - s) := by linarith
      have h1 : 3 * (1 - (2 * t - 1) ^ 2) < 1 := by
        by_contra! h1
        rw [Real.smoothTransition.one_of_one_le h1] at h2
        nlinarith [sq_nonneg (2 * (s : ℝ) - 1)]
      have := smoothTransition_strictMonoOn.injOn ⟨h0, h1.le⟩
        (g ⟨2 * s * (1 - s), hmem s⟩).2 (h2.trans hs.symm)
      linarith
    · intro h
      rw [h, show 3 * (1 - (1 - (g ⟨2 * s * (1 - s), hmem s⟩ : ℝ) / 3)) =
        g ⟨2 * s * (1 - s), hmem s⟩ by ring, hs]
      ring
  have hends : ∀ s : unitInterval, (s : ℝ) = 0 ∨ (s : ℝ) = 1 → G s = 1 := by
    intro s hs
    have h0 : siteCutoff (√(3 / 2) * (2 * 1 - 1)) = 0 :=
      siteCutoff_eq_zero (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num)
    have := (key s 1 (right_mem_Icc.2 zero_le_one)).1 (by
      rw [h0]
      rcases hs with h | h <;> rw [h] <;> norm_num)
    nlinarith [hG0 s]
  refine ⟨⟨⟨fun s => (s, (1 - G s) / 2), by fun_prop⟩, ?_, ?_⟩,
    ⟨⟨fun s => (s, (1 + G s) / 2), by fun_prop⟩, ?_, ?_⟩, ?_, ?_, fun u => ⟨rfl, rfl⟩⟩
  · simp [hends 0 (.inl rfl)]
  · simp [hends 1 (.inr rfl)]
  · simp [hends 0 (.inl rfl)]
  · simp [hends 1 (.inr rfl)]
  · ext ⟨s, t⟩
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h⟩
      let u : unitInterval := ⟨s, h1, h3⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((key u t ⟨h2, h4⟩).1 h) with h | h
      · exact .inr ⟨u, Prod.ext rfl (show (1 + G u) / 2 = t by linarith)⟩
      · exact .inl ⟨u, Prod.ext rfl (show (1 - G u) / 2 = t by linarith)⟩
    · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hu
        have ht : (1 - G u) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hG1 u], by linarith [hG0 u]⟩
        exact ⟨⟨⟨u.2.1, ht.1⟩, ⟨u.2.2, ht.2⟩⟩, (key u _ ht).2 (by ring)⟩
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hu
        have ht : (1 + G u) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hG0 u], by linarith [hG1 u]⟩
        exact ⟨⟨⟨u.2.1, ht.1⟩, ⟨u.2.2, ht.2⟩⟩, (key u _ ht).2 (by ring)⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have h : (1 + G v) / 2 = (1 - G u) / 2 := congrArg Prod.snd hv
    linarith [hG0 u, hG0 v]

/-- A surgery at a set of sites runs the way of the link at every common point. -/
theorem exists_deriv_eq_smul {X Y : Link} {ι : Type*} {C : BandConfiguration X ι} {S : Finset ι}
    (h : C.IsSurgery S Y) {k : Fin Y.numComponents} {l : Fin X.numComponents} {s t : ℝ}
    (hst : Y.curve k s = X.curve l t) :
    ∃ r : ℝ, 0 < r ∧ deriv (Y.curve k) s = r • deriv (X.curve l) t := by
  obtain ⟨Y₀, h₀, hin, hout⟩ := C.exists_isSurgery_velocity S
  obtain ⟨e, g, hg⟩ := Link.exists_reparam_of_image_eq_of_direction
      (h.1.trans h₀.1.symm) fun k => by
    obtain ⟨s, hs⟩ := h.exists_notMem_site k
    obtain ⟨j, u, hu⟩ := mem_iUnion.1
      ((h.1.trans h₀.1.symm).subset (mem_iUnion.2 ⟨k, mem_range_self s⟩))
    obtain ⟨l, t, ht⟩ := mem_iUnion.1 ((C.mem_surgeryImage_iff_of_notMem_core fun i hi hc =>
      hs i hi (image_mono (siteCore_subset_ball.trans ball_subset_closedBall) hc)).1
      (h.1 ▸ mem_iUnion.2 ⟨k, mem_range_self s⟩))
    obtain ⟨a, ha, ha'⟩ := h.2 k l s t ht.symm fun i hi => ht ▸ hs i hi
    obtain ⟨b, hb, hb'⟩ := h₀.2 j l u t (hu.trans ht.symm) fun i hi => ht ▸ hs i hi
    exact ⟨s, j, u, hu.symm, a / b, div_pos ha hb,
      by rw [ha', hb', smul_smul, div_mul_cancel₀ _ hb.ne']⟩
  have hY : deriv (Y.curve k) s =
      deriv (g k).toFun s • deriv (Y₀.curve (e k)) ((g k).toFun s) := by
    rw [show Y.curve k = Y₀.curve (e k) ∘ (g k).toFun from funext (hg k)]
    exact (((Y₀.smooth (e k)).differentiable (by simp) _).hasDerivAt.scomp s
      ((g k).differentiable s).hasDerivAt).deriv
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 < r ∧
      deriv (Y₀.curve (e k)) ((g k).toFun s) = r • deriv (X.curve l) t := by
    by_cases ho : ∃ i ∈ S, X.curve l t ∈ C.openSite i
    · obtain ⟨i, hi, p, hp, hpe⟩ := ho
      have hX : (C.place i).toFun 1 p ∈ X.image := hpe ▸ mem_iUnion_of_mem l (mem_range_self t)
      have hYi : (C.place i).toFun 1 p ∈ C.surgeryImage S := by
        rw [hpe, ← hst, ← h.1]
        exact mem_iUnion_of_mem k (mem_range_self s)
      have hp1 := (C.toFun_mem_image_iff (ball_subset_closedBall hp)).1 hX
      have hp2 := (C.toFun_mem_surgeryImage_iff hi (ball_subset_closedBall hp)).1 hYi
      have h0 : siteCutoff (p 1) = 0 := by linarith [hp1.2.2, hp2.2.2]
      have h1 : deriv siteCutoff (p 1) = 0 := IsLocalMin.deriv_eq_zero <| .of_forall fun y => by
        rw [h0]
        exact Real.smoothTransition.nonneg _
      have hf : siteField p = p 0 • EuclideanSpace.single 1 1 := by
        ext j
        fin_cases j <;> simp [siteField, h1]
      obtain ⟨r, hr, e1⟩ := hin i hi p hp (e k) ((g k).toFun s)
        ((hg k s).symm.trans (hst.trans hpe.symm))
      obtain ⟨c, hc, e2⟩ := C.direction i p hp1 l t hpe.symm
      have hc0 : c ≠ 0 := left_ne_zero_of_mul hc.ne'
      refine ⟨r * (c * p 0) / c ^ 2, by positivity, ?_⟩
      rw [e1, e2, hf, map_smul, smul_smul, smul_smul]
      congr 1
      field_simp
    · exact hout _ l _ t ((hg k s).symm.trans hst) fun i hi hX => ho ⟨i, hi, hX⟩
  exact ⟨deriv (g k).toFun s * r, mul_pos ((g k).deriv_pos s) hr, by rw [hY, hr', smul_smul]⟩

variable {n m : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {ι : Type*}

/-- The band of a site. -/
def band (C : BandConfiguration L.toPeriodOne ι) (i : ι) : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  (C.place i).toFun 1 ∘ bandModel

/-- The rectangle of the model lies in the ball of a site. -/
theorem bandModel_mem {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ × ℝ) 1) : bandModel p ∈ siteCore :=
  image_bandModel ▸ mem_image_of_mem _ hp

/-- The differential of the band of a site. -/
theorem fderiv_band (C : BandConfiguration L.toPeriodOne ι) (i : ι) (p v : ℝ × ℝ) :
    fderiv ℝ (band C i) p v = fderiv ℝ ((C.place i).toFun 1) (bandModel p)
      (!₂[-2 * v.1, 2 * √(3 / 2) * v.2, 0] : EuclideanSpace ℝ (Fin 3)) := by
  rw [band, ((((C.place i).smooth_at 1).differentiable (by simp) _).hasFDerivAt.comp p
    (hasFDerivAt_bandModel p)).fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  ext j
  fin_cases j <;> simp [mul_comm]

/-- **The band of a site is an oriented band.** -/
theorem isOrientedBand_band (C : BandConfiguration L.toPeriodOne ι) (i : ι) :
    IsOrientedBand (band C i) L := by
  have hmem : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, band C i p ∈ L.carrier ↔ p.1 = 0 ∨ p.1 = 1 := by
    intro p hp
    rw [← L.image_toPeriodOne]
    refine (C.mem_image_iff i _ (bandModel_mem hp).1).trans ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : (1 - 2 * p.1) ^ 2 = 1 := h.2.2
      have h2 : p.1 * (p.1 - 1) = 0 := by linarith
      exact (mul_eq_zero.1 h2).imp_right sub_eq_zero.1
    · refine ⟨(bandModel_mem hp).1, rfl, ?_⟩
      change (1 - 2 * p.1) ^ 2 = 1
      rcases h with h | h <;> rw [h] <;> norm_num
  refine ⟨(((C.place i).smooth_at 1).comp contDiff_bandModel).contMDiff,
    (((C.place i).injective_at 1).comp bandModel_injective).injOn, fun p _ => ?_, hmem,
    fun p hp k u h => ?_⟩
  · rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero (fderiv ℝ (band C i) p)).2 fun v hv => ?_
    have h := (C.place i).injective_fderiv_end _
      ((fderiv_band C i p v).symm.trans (hv.trans (map_zero _).symm))
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h
    simp at h0 h1
    exact Prod.ext h0 h1
  · have hst : bandModel p ∈ siteStrands := (C.mem_image_iff i _ (bandModel_mem hp).1).1
      (L.image_toPeriodOne ▸ (Knot.Link.mem_carrier.2 ⟨k, u, h⟩))
    have hu : 2 * Real.pi * (u / (2 * Real.pi)) = u := mul_div_cancel₀ u (by positivity)
    obtain ⟨c, hc, hc'⟩ := C.direction i _ hst k (u / (2 * Real.pi)) (by
      rw [L.toPeriodOne_curve, hu, h]
      rfl)
    have hd : (2 * Real.pi) • deriv (L k) u = c • fderiv ℝ ((C.place i).toFun 1) (bandModel p)
        (EuclideanSpace.single 1 1) := by
      rw [← hc', ← hu, ← Knot.Link.deriv_curve_comp_const_mul, hu]
      rfl
    have hb : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (band C i) p ((0, 1) : ℝ × ℝ) =
        (2 * √(3 / 2)) • fderiv ℝ ((C.place i).toFun 1) (bandModel p)
          (EuclideanSpace.single 1 1) := by
      rw [mfderiv_eq_fderiv, ← map_smul]
      refine (fderiv_band C i p (0, 1)).trans (congrArg _ ?_)
      ext j
      fin_cases j <;> simp
    have hpos : 0 < 2 * Real.pi * (2 * √(3 / 2)) := by have := sqrt_pos; positivity
    have hc0 : 0 < c * (1 - 2 * p.1) := hc
    refine ⟨c / (2 * Real.pi * (2 * √(3 / 2))), fun e => ?_, fun e => ?_, ?_⟩
    · exact div_pos (by rw [e] at hc0; linarith) hpos
    · exact div_neg_of_neg_of_pos (by rw [e] at hc0; linarith) hpos
    · have key : ∀ x w : EuclideanSpace ℝ (Fin 3), (2 * Real.pi) • x = c • w →
          x = (c / (2 * Real.pi * (2 * √(3 / 2)))) • (2 * √(3 / 2)) • w := fun x w e => by
        refine smul_right_injective (EuclideanSpace ℝ (Fin 3)) Real.two_pi_pos.ne' (e.trans ?_)
        have := sqrt_pos.ne'
        simp only [smul_smul]
        congr 1
        field_simp
      rw [hb, mfderiv_eq_fderiv]
      exact key _ _ hd

/-- The band of a site covers the placed core. -/
theorem image_band (C : BandConfiguration L.toPeriodOne ι) (i : ι) :
    band C i '' Icc 0 1 = (C.place i).toFun 1 '' siteCore := by
  rw [band, image_comp, image_bandModel]

/-- The velocity of a link after the change of parameter. -/
theorem deriv_toPeriodOne (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (k : Fin m) (s : ℝ) :
    deriv (K.toPeriodOne.curve k) s = (2 * Real.pi) • deriv (K k) (2 * Real.pi * s) :=
  Knot.Link.deriv_curve_comp_const_mul (K k) (2 * Real.pi) s

/-- The velocity of a component of a link of `ℝ³`. -/
theorem mfderiv_apply_one (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (k : Fin m) (u : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K k) u (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = deriv (K k) u := by
  rw [mfderiv_eq_fderiv]
  rfl

/-- **The sites of a configuration are disjoint oriented bands.** -/
theorem isOrientedBand_and_disjoint (C : BandConfiguration L.toPeriodOne ι) :
    (∀ i, IsOrientedBand (band C i) L) ∧
      Pairwise (Disjoint on fun i => band C i '' Icc 0 1) := by
  have h : ∀ i, band C i '' Icc 0 1 ⊆ (C.place i).toFun 1 '' closedBall 0 2 := fun i =>
    (image_band C i).trans_subset
      (image_mono (siteCore_subset_ball.trans ball_subset_closedBall))
  exact ⟨isOrientedBand_band C, fun i j hij => (C.disjoint hij).mono (h i) (h j)⟩

/-- **Surgery at band sites is surgery along their bands.**  A link is the surgery at the sites in
`S` exactly when it consists of the points of the surgery and is obtained by surgery along the
bands of these sites. -/
theorem isSurgery_iff (C : BandConfiguration L.toPeriodOne ι) (S : Finset ι)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) :
    C.IsSurgery S K.toPeriodOne ↔
      K.carrier = C.surgeryImage S ∧ IsBandSurgery (fun i : S => band C i) L K := by
  constructor
  · intro h
    have hK : K.carrier = C.surgeryImage S := K.image_toPeriodOne.symm.trans h.1
    refine ⟨hK, fun i => isOrientedBand_band C i, fun i j hij =>
      (isOrientedBand_and_disjoint C).2 (Subtype.coe_injective.ne hij), ?_, fun i => ?_,
      fun k u l v e => ?_⟩
    · ext x
      refine and_congr_left fun hx => ?_
      rw [hK, ← L.image_toPeriodOne]
      refine C.mem_surgeryImage_iff_of_notMem_core fun i hi hc => hx ?_
      exact mem_iUnion.2 ⟨⟨i, hi⟩, (image_band C i).symm ▸ hc⟩
    · obtain ⟨c, d, e, hcd, h1⟩ := exists_caps
      refine ⟨c, d, Eq.trans ?_ e, hcd, fun u hu => ?_⟩
      · ext p
        refine (and_comm.trans (and_congr_right fun hp => ?_))
        rw [mem_preimage, hK]
        refine (C.toFun_mem_surgeryImage_iff i.2 (bandModel_mem hp).1).trans ⟨fun h => h.2.2,
          fun h => ⟨(bandModel_mem hp).1, rfl, h⟩⟩
      · rw [(h1 u).1, (h1 u).2]
        exact ⟨hu, hu⟩
    · have h2 : ∀ w : ℝ, 2 * Real.pi * (w / (2 * Real.pi)) = w := fun w =>
        mul_div_cancel₀ w (by positivity)
      obtain ⟨r, hr, hd⟩ := exists_deriv_eq_smul h (k := k) (l := l) (s := u / (2 * Real.pi))
        (t := v / (2 * Real.pi)) (by
          rw [K.toPeriodOne_curve, L.toPeriodOne_curve, h2, h2, e])
      have h3 : (2 * Real.pi) • deriv (K k) u = r • (2 * Real.pi) • deriv (L l) v := by
        have h4 := (deriv_toPeriodOne K k _).symm.trans
          (hd.trans (congrArg (r • ·) (deriv_toPeriodOne L l _)))
        rwa [h2, h2] at h4
      exact ⟨r, hr, (mfderiv_apply_one K k u).trans ((smul_right_injective
        (EuclideanSpace ℝ (Fin 3)) Real.two_pi_pos.ne' (h3.trans (smul_comm _ _ _))).trans
          (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => r • x) (mfderiv_apply_one L l v).symm))⟩
  · rintro ⟨hK, -, -, -, -, hd⟩
    refine ⟨K.image_toPeriodOne.trans hK, fun k l s t e _ => ?_⟩
    obtain ⟨r, hr, h⟩ := hd k (2 * Real.pi * s) l (2 * Real.pi * t) e
    have h' : deriv (K k) (2 * Real.pi * s) = r • deriv (L l) (2 * Real.pi * t) :=
      (mfderiv_apply_one K k _).symm.trans
        (h.trans (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => r • x) (mfderiv_apply_one L l _)))
    refine ⟨r, hr, (deriv_toPeriodOne K k s).trans (Eq.trans ?_
      (congrArg (r • ·) (deriv_toPeriodOne L l t).symm))⟩
    rw [h', smul_comm]

/-- **The points of a surgery** are those of a link obtained by surgery along the bands. -/
theorem exists_isBandSurgery (C : BandConfiguration L.toPeriodOne ι) (S : Finset ι) :
    ∃ (m : ℕ) (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      K.carrier = C.surgeryImage S ∧ IsBandSurgery (fun i : S => band C i) L K := by
  obtain ⟨Y, hY⟩ := C.exists_isSurgery S
  have e : (Knot.Link.ofPeriodOne Y (Equiv.refl _)).toPeriodOne = Y := by
    obtain ⟨m, c, h1, h2, h3, h4⟩ := Y
    refine (Canon.Link.mk.injEq ..).mpr ⟨rfl, heq_of_eq (funext fun i => funext fun t => ?_)⟩
    exact congrArg (c i) (inv_mul_cancel_left₀ Real.two_pi_pos.ne' t)
  exact ⟨_, _, (isSurgery_iff C S _).1 (e.symm ▸ hY)⟩

end Published3.Links.BandConfiguration
