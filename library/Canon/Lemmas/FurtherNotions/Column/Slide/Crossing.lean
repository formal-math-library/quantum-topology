/-
The crossing lemma: a strand in crossing position slides over the handle of the dent.
-/
import Canon.Lemmas.FurtherNotions.Column.Slide.Defs
import Canon.Lemmas.FurtherNotions.Column.Slide.StrandChart
import Canon.Lemmas.FurtherNotions.Column.Slide.Sweep
import Canon.Lemmas.Skein.Relative.CocoreSlide.Implant
import Canon.Lemmas.Skein.Relative.CocoreSweep
import Canon.Lemmas.Skein.Relative.IsoDiff

/-!
# The crossing lemma

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold, and let `K` be a relative framed link
of the region with a dent in crossing position with respect to the centre lines of a parametrisation
(`FurtherNotions.Column.IsCrossingPosition`): over a square about the point `c` it is a straight strip
of width `ρ` in the direction `e`, its centre line in the middle.  The cocores over the two points
`c ± (3ρ/4) turn e` beside the strip miss `K`.  This file proves that `K`, pushed off the one cocore
and off the other into the complement `FurtherNotions.Column.outer Φ` of the open cylinder, gives two
relative framed links the second of which is a slide of the first over the handle.

In the chart `FurtherNotions.Column.strandChart` around the strand the link is the straight strip
`Skein.slideStrip 0` and the pillar over the disc of radius `ρ` about `c` is the standard cylinder.
A compactly supported isotopy of `ℝ³` sweeps the straight strip to the strip `Skein.slideStrip 1`
beside the cylinder; implanted in the chart it moves `K` through the cocore on the one side and not
through the cocore on the other side.  The same in the opposite frame gives the strip
`Skein.slideStrip (-1)`. The radial push which carries the thin pillar onto the handle carries the
vertical line over `c` onto the cocore over `0` and both moved links into the complement of the open
cylinder; in the pushed chart the sweep from the one strip to the other crosses this cocore once and
transversely (`Skein.isArcSlide_of_sweep`).

## Main results

* `FurtherNotions.Column.IsColumn.exists_relBandIsotopic_slideStrip_one`: one sideways move of the
  strand.
* `FurtherNotions.Column.IsColumn.exists_isArcSlide_of_isCrossingPosition`: the crossing lemma.
-/

open Set Function Skein Skein.CocorePush

open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherNotions.Column

/-! ### The opposite frame -/

section Frame

variable {W : Type*} {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}
  {c e : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} {τ : EuclideanSpace ℝ (Fin 2) → ℝ}

/-- In the frame `-e` the chart is the chart in the frame `e` after the half turn about the
third coordinate axis. -/
theorem strandChart_neg (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W)
    (c e : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) (τ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    strandChart Φ c (-e) ρ τ p = strandChart Φ c e ρ τ !₂[-p 0, -p 1, p 2] := by
  unfold strandChart
  rw [strandPlane_neg]
  rfl

/-- The image of a set under the chart in the frame `-e` is the image of the turned set under
the chart in the frame `e`. -/
theorem image_strandChart_neg {T T' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ p : EuclideanSpace ℝ (Fin 3), p ∈ T ↔ !₂[-p 0, -p 1, p 2] ∈ T') :
    strandChart Φ c (-e) ρ τ '' T = strandChart Φ c e ρ τ '' T' := by
  have hh : ∀ p : EuclideanSpace ℝ (Fin 3),
      (!₂[-(!₂[-p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 0,
        -(!₂[-p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 1,
        (!₂[-p 0, -p 1, p 2] : EuclideanSpace ℝ (Fin 3)) 2] : EuclideanSpace ℝ (Fin 3)) = p := by
    intro p
    ext k
    fin_cases k <;> simp
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, (h p).1 hp, (strandChart_neg Φ c e ρ τ p).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨!₂[-p 0, -p 1, p 2], (h _).2 ?_, ?_⟩
    · rwa [hh]
    · rw [strandChart_neg, hh]

/-- The charts in the frames `e` and `-e` have the same image of the standard ball. -/
theorem image_strandChart_neg_standardBall :
    strandChart Φ c (-e) ρ τ '' standardBall = strandChart Φ c e ρ τ '' standardBall := by
  refine image_strandChart_neg fun p => ?_
  simp only [mem_standardBall_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_neg]

/-- The slide strip of parameter `ε` in the chart in the frame `-e` is the slide strip of
parameter `-ε` in the chart in the frame `e`. -/
theorem image_strandChart_neg_slideStrip (ε : ℝ) :
    strandChart Φ c (-e) ρ τ '' (slideStrip ε ∩ standardBall) =
      strandChart Φ c e ρ τ '' (slideStrip (-ε) ∩ standardBall) := by
  refine image_strandChart_neg fun p => ?_
  have hpl : plateau (-p 0) = plateau (p 0) := by simp [plateau]
  simp only [mem_inter_iff, mem_standardBall_iff, slideStrip, mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, abs_neg, hpl]
  rw [show -p 1 - -ε * plateau (p 0) = -(p 1 - ε * plateau (p 0)) by ring, abs_neg]

/-- The middle line of the slide strip of parameter `ε` in the chart in the frame `-e` is that of
the slide strip of parameter `-ε` in the chart in the frame `e`. -/
theorem image_strandChart_neg_graph (ε : ℝ) :
    strandChart Φ c (-e) ρ τ '' ({p | p 2 = 0 ∧ p 1 = ε * plateau (p 0)} ∩ standardBall) =
      strandChart Φ c e ρ τ '' ({p | p 2 = 0 ∧ p 1 = -ε * plateau (p 0)} ∩ standardBall) := by
  refine image_strandChart_neg fun p => ?_
  have hpl : plateau (-p 0) = plateau (p 0) := by simp [plateau]
  simp only [mem_inter_iff, mem_standardBall_iff, mem_ofPred_eq, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_neg, hpl,
    neg_mul, neg_inj]

/-- A set which in the chart around a strand is a slide strip beside the pillar, and outside the
chart agrees with a set in crossing position, misses the pillar. -/
theorem disjoint_pillar_of_inter_image_strandChart (hΦ : Injective Φ) (he : ‖e‖ = 1)
    (hρ : 0 < ρ) (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1) {K K' : Set W}
    (hK : ∀ (x y : ℝ) (t : unitInterval), |x| ≤ 6 * ρ → |y| ≤ 6 * ρ →
      (Φ (c + x • e + y • turn e, t) ∈ K ↔
        |y| ≤ ρ / 2 ∧ (t : ℝ) = τ (c + x • e + y • turn e)))
    {ε : ℝ} (hε : |ε| = 1)
    (hin : K' ∩ strandChart Φ c e ρ τ '' standardBall =
      strandChart Φ c e ρ τ '' (slideStrip ε ∩ standardBall))
    (hout : K' \ strandChart Φ c e ρ τ '' standardBall =
      K \ strandChart Φ c e ρ τ '' standardBall) :
    Disjoint K' (pillar Φ c ρ) := by
  rw [disjoint_left]
  intro x hx hxp
  by_cases hxB : x ∈ strandChart Φ c e ρ τ '' standardBall
  · have h1 : x ∈ strandChart Φ c e ρ τ '' (slideStrip ε ∩ standardBall) := hin ▸ ⟨hx, hxB⟩
    obtain ⟨p, hp, rfl⟩ := h1
    exact disjoint_left.1 (disjoint_slideStrip_standardCylinder hε) hp.1
      ((strandChart_mem_pillar_iff hΦ he hρ p).1 hxp)
  · have h1 : x ∈ K \ strandChart Φ c e ρ τ '' standardBall := hout ▸ ⟨hx, hxB⟩
    exact hxB (mem_image_strandChart_of_mem_pillar he hρ hτ1 hK h1.1 hxp)

end Frame

/-! ### The crossing lemma -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W} {c e : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
  {τ : EuclideanSpace ℝ (Fin 2) → ℝ}

namespace IsColumn

/-- The chart around a strand is a local diffeomorphism. -/
theorem isLocalDiffeomorph_strandChart [IsManifold I ∞ W] (hΦ : IsColumn I Φ) (he : ‖e‖ = 1)
    (hρ : ρ ≠ 0) (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞
      (strandChart Φ c e ρ τ) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hΦ.finrank_eq]; norm_num)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro p
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun y => (hΦ.contMDiff_strandChart c e ρ hτ hτ1).contMDiffAt)
    (hΦ.bijective_mfderiv_strandChart he hρ hτ hτ1 p)

/-- **One sideways move.**  A parametrised relative framed link of the region with a dent
which, in the chart around a strand, is the straight flat strip with its centre line in the
middle, and which misses the cocore over the point `c - (3ρ/4) turn e` beside the strip, is joined
in the complement of this cocore to one which in the chart is the strip passing the pillar on the
other side, with its centre line in the middle, and which agrees with it outside the chart. -/
theorem exists_relBandIsotopic_slideStrip_one [T2Space W] [IsManifold I ∞ W]
    (hΦ : IsColumn I Φ)
    (hρ : 0 < ρ) (he : ‖e‖ = 1)
    (hτ : ContDiff ℝ ∞ τ) (hτ1 : ∀ v, τ v ∈ Ioo (3 / 4 : ℝ) 1) {k n m : ℕ}
    {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W}
    (hK : IsRelLinkParam I (dented Φ) ξ b a)
    (hKd : Disjoint (bandSet b ∪ arcSet a) (cocore Φ (c - (3 * ρ / 4) • turn e)))
    (hKχ : (bandSet b ∪ arcSet a) ∩ strandChart Φ c e ρ τ '' standardBall =
      strandChart Φ c e ρ τ '' (slideStrip 0 ∩ standardBall))
    (hCχ : relCoreSet b a ∩ strandChart Φ c e ρ τ '' standardBall =
      strandChart Φ c e ρ τ '' ({p | p 2 = 0 ∧ p 1 = 0} ∩ standardBall)) :
    ∃ (b' : Fin n → ℝ × ℝ → W) (a' : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I (dented Φ) ξ b' a' ∧
      Directed.RelBandIsotopic I (dented Φ \ cocore Φ (c - (3 * ρ / 4) • turn e)) ξ
        (bandSet b ∪ arcSet a) (bandSet b' ∪ arcSet a') ∧
      (bandSet b' ∪ arcSet a') ∩ strandChart Φ c e ρ τ '' standardBall =
        strandChart Φ c e ρ τ '' (slideStrip 1 ∩ standardBall) ∧
      (bandSet b' ∪ arcSet a') \ strandChart Φ c e ρ τ '' standardBall =
        (bandSet b ∪ arcSet a) \ strandChart Φ c e ρ τ '' standardBall ∧
      relCoreSet b' a' ∩ strandChart Φ c e ρ τ '' standardBall =
        strandChart Φ c e ρ τ '' ({p | p 2 = 0 ∧ p 1 = plateau (p 0)} ∩ standardBall) := by
  have hinj : Injective Φ := hΦ.injective
  have hcl := hΦ.isClosed_cocore (c - (3 * ρ / 4) • turn e)
  obtain ⟨S, hS, hS1, hSc, hSmono⟩ := exists_isCompactIsotopy_slideStrip_zero
  have hKN : IsRelLinkParam I
      (dented Φ \ cocore Φ (c - (3 * ρ / 4) • turn e)) ξ b a :=
    (isRelLinkParam_diff_iff hcl).2 ⟨hK, hKd⟩
  have hmove : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ slideStrip 0 ∩ standardBall,
      strandChart Φ c e ρ τ (S s p) ∈
        interior (dented Φ \ cocore Φ (c - (3 * ρ / 4) • turn e)) := by
    intro s hs p hp
    rw [interior_sdiff_of_isClosed hcl]
    refine ⟨hΦ.strandChart_mem_interior_dented _, fun hmem => ?_⟩
    rw [strandChart_mem_cocore_iff hinj] at hmem
    have h1 := inner_strandPlane_sub_turn (c := c) (ρ := ρ) he (S s p)
    have hee : ⟪turn e, turn e⟫ = 1 := by
      rw [inner_turn_turn, real_inner_self_eq_norm_sq, he, one_pow]
    rw [hmem, sub_sub_cancel_left, inner_neg_left, real_inner_smul_left, hee] at h1
    have h2 := hSmono s p
    have h3 : |p 1 - 0 * plateau (p 0)| ≤ 1 / 4 := hp.1.2
    rw [zero_mul, sub_zero] at h3
    have h4 := (abs_le.1 h3).1
    nlinarith
  obtain ⟨b', a', hp', hiso, hin, hout, hc'⟩ := hKN.exists_relBandIsotopic_implant
    (injective_strandChart hinj he hρ.ne')
    (isLocalDiffeomorph_strandChart hΦ he hρ.ne' hτ hτ1) hS hKχ hCχ hmove
  exact ⟨b', a', ((isRelLinkParam_diff_iff hcl).1 hp').1, hiso, by rw [hin, hS1], hout,
    by rw [hc', hSc]⟩

/-- **The crossing lemma.**  A parametrised relative framed link of the region with a dent
in crossing position is isotopic, in the complements of the cocores over the two points beside its
strip, to two relative framed links of the complement of the open cylinder, the second of which
is obtained from the first by a slide over the handle. -/
theorem exists_isArcSlide_of_isCrossingPosition [T2Space W] [IsManifold I ∞ W]
    (hΦ : IsColumn I Φ)
    (o : Manifold.Orientation I W)
    {c e : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ} (hρ : 0 < ρ) (he : ‖e‖ = 1)
    (hcρ : ‖c‖ + 9 * ρ < 1) {k n m : ℕ} {ξ : Fin k → ℝ → W}
    (hξ : IsFramedPoints I (outer Φ) ξ)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (hK : IsRelLinkParam I (dented Φ) ξ b a)
    (hpos : IsCrossingPosition Φ c e ρ (bandSet b ∪ arcSet a) (relCoreSet b a)) :
    ∃ A B : Set W,
      Directed.IsArcSlide o (outer Φ)
        (handle Φ) (attachingCircle Φ) ξ A B ∧
      Relation.EqvGen (Directed.RelBandIsotopic I
        (dented Φ \ cocore Φ (c + (3 * ρ / 4) • turn e)) ξ) (bandSet b ∪ arcSet a) A ∧
      Relation.EqvGen (Directed.RelBandIsotopic I
        (dented Φ \ cocore Φ (c - (3 * ρ / 4) • turn e)) ξ) (bandSet b ∪ arcSet a) B := by
  obtain ⟨τ, hτ, hτ1, hKτ'⟩ := hpos
  have hKτ := fun x y t hx hy => (hKτ' x y t hx hy).1
  have hCτ := fun x y t hx hy => (hKτ' x y t hx hy).2
  set K : Set W := bandSet b ∪ arcSet a with hKdef
  have hinj : Injective Φ := hΦ.injective
  have hne : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hturn : turn (-e) = -turn e := by
    have := turn_smul (-1) e
    rwa [neg_one_smul, neg_one_smul] at this
  have hc' : ‖c‖ + ρ < 1 := by linarith
  have hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) ≤ 5 / 8 := fun i t ht =>
    (height_lt_of_mem_lowCircle hΦ.injective (hc i t ht)).le
  -- the strand in the chart
  have hKχ := inter_image_strandChart hρ hτ1 hKτ
  have hCχ := inter_image_strandChart_centre hρ hτ1 hCτ
  -- the strand misses the cocores over the two points beside it
  have hmiss : ∀ y : ℝ, |y| = 3 * ρ / 4 → Disjoint K (cocore Φ (c + y • turn e)) := by
    intro y hy
    rw [disjoint_left]
    rintro _ hx ⟨⟨q, t⟩, ⟨rfl, -⟩, rfl⟩
    have h := (hKτ 0 y t (by rw [abs_zero]; positivity) (by rw [hy]; linarith)).1
      (by rwa [zero_smul, add_zero])
    rw [hy] at h
    linarith [h.1]
  have hmissP : Disjoint K (cocore Φ (c - (3 * ρ / 4) • turn e)) := by
    have h := hmiss (-(3 * ρ / 4)) (by rw [abs_neg, abs_of_pos (by positivity)])
    rwa [neg_smul, ← sub_eq_add_neg] at h
  have hmissM : Disjoint K (cocore Φ (c + (3 * ρ / 4) • turn e)) :=
    hmiss (3 * ρ / 4) (abs_of_pos (by positivity))
  -- the two points beside the strand lie in the thin disc
  have hq : ∀ y : ℝ, |y| = 3 * ρ / 4 → c + y • turn e ∈ Metric.closedBall c ρ := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      hy, norm_turn, he, mul_one]
    linarith
  have hqP : c - (3 * ρ / 4) • turn e ∈ Metric.closedBall c ρ := by
    have h := hq (-(3 * ρ / 4)) (by rw [abs_neg, abs_of_pos (by positivity)])
    rwa [neg_smul, ← sub_eq_add_neg] at h
  have hqM : c + (3 * ρ / 4) • turn e ∈ Metric.closedBall c ρ :=
    hq (3 * ρ / 4) (abs_of_pos (by positivity))
  -- the strand moved to the side of `turn e`
  obtain ⟨bp, ap, hpP, hisoP, hinP, houtP, -⟩ :=
    exists_relBandIsotopic_slideStrip_one hΦ hρ he hτ hτ1 hK hmissP hKχ hCχ
  -- the strand moved to the opposite side
  have hKχ' : K ∩ strandChart Φ c (-e) ρ τ '' standardBall =
      strandChart Φ c (-e) ρ τ '' (slideStrip 0 ∩ standardBall) := by
    rw [image_strandChart_neg_standardBall, image_strandChart_neg_slideStrip, neg_zero]
    exact hKχ
  have hCχ' : relCoreSet b a ∩ strandChart Φ c (-e) ρ τ '' standardBall =
      strandChart Φ c (-e) ρ τ '' ({p | p 2 = 0 ∧ p 1 = 0} ∩ standardBall) := by
    have h := image_strandChart_neg_graph (Φ := Φ) (c := c) (e := e) (ρ := ρ) (τ := τ) 0
    simp only [zero_mul, neg_zero] at h
    rw [image_strandChart_neg_standardBall, h]
    exact hCχ
  have hmissM' : Disjoint K (cocore Φ (c - (3 * ρ / 4) • turn (-e))) := by
    rwa [hturn, smul_neg, sub_neg_eq_add]
  obtain ⟨bm, am, hpM, hisoM, hinM, houtM, hcoreM⟩ :=
    exists_relBandIsotopic_slideStrip_one hΦ hρ hne hτ hτ1 hK hmissM' hKχ' hCχ'
  rw [hturn, smul_neg, sub_neg_eq_add] at hisoM
  rw [image_strandChart_neg_standardBall, image_strandChart_neg_slideStrip] at hinM
  rw [image_strandChart_neg_standardBall] at houtM
  have hcoreM' : relCoreSet bm am ∩ strandChart Φ c e ρ τ '' standardBall =
      strandChart Φ c e ρ τ '' ({p | p 2 = 0 ∧ p 1 = -plateau (p 0)} ∩ standardBall) := by
    have h := image_strandChart_neg_graph (Φ := Φ) (c := c) (e := e) (ρ := ρ) (τ := τ) 1
    simp only [one_mul, neg_mul] at h
    rw [← h, ← image_strandChart_neg_standardBall]
    exact hcoreM
  set Kp : Set W := bandSet bp ∪ arcSet ap with hKpdef
  set Km : Set W := bandSet bm ∪ arcSet am with hKmdef
  -- the two moved links miss the thin pillar
  have hKp : Directed.IsRelLink I (dented Φ) ξ Kp := ⟨n, m, bp, ap, hpP, hKpdef⟩
  have hKm : Directed.IsRelLink I (dented Φ) ξ Km := ⟨n, m, bm, am, hpM, hKmdef⟩
  have hdP : Disjoint Kp (pillar Φ c ρ) :=
    disjoint_pillar_of_inter_image_strandChart hinj he hρ hτ1 hKτ (abs_one) hinP houtP
  have hdM : Disjoint Km (pillar Φ c ρ) :=
    disjoint_pillar_of_inter_image_strandChart hinj he hρ hτ1 hKτ
      (by rw [abs_neg, abs_one]) hinM houtM
  -- the push of the thin pillar onto the handle
  obtain ⟨hw, hσ, hcw, hrr⟩ := pillar_push_param hρ hc'
  have hσ' : 1 - ρ ∈ Ico (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
  set P := pushMap Φ ((1 - ρ)⁻¹ • c) (1 - ρ)
  have hP : Injective P :=
    LeftInverse.injective (pullMap_pushMap hinj _ hσ')
  set ψ : EuclideanSpace ℝ (Fin 3) → W := P ∘ strandChart Φ c e ρ τ
  have hψ : Injective ψ := hP.comp (injective_strandChart hinj he hρ.ne')
  set lev : EuclideanSpace ℝ (Fin 3) → unitInterval := fun p =>
    strandLevel (strandHeight τ (strandPlane c e ρ p) + p 2)
  have hlev : ∀ p, (lev p : ℝ) ∈ Ioo (3 / 4 : ℝ) 1 := fun p => strandLevel_mem_Ioo _
  have hpush : ∀ p : EuclideanSpace ℝ (Fin 3),
      ψ p = Φ (pushPlane ((1 - ρ)⁻¹ • c) (1 - ρ) (strandPlane c e ρ p), lev p) := fun p => by
    change pushMap Φ _ _ (Φ (strandPlane c e ρ p, lev p)) = _
    rw [pushMap_apply hinj, heightCut_of_ge (hlev p).1.le, mul_one]
  have hψsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ :=
    (contMDiff_pushMap hΦ hw.le hσ').comp (hΦ.contMDiff_strandChart c e ρ hτ hτ1)
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hΦ.finrank_eq]; norm_num)
  have hψloc : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    intro p
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Filter.Eventually.of_forall fun y => hψsm.contMDiffAt) ?_
    refine Fibred.bijective_mfderiv_of_leftInverse
      (g := fun x => strandInv c e ρ τ (invFun Φ (pullMap Φ ((1 - ρ)⁻¹ • c) (1 - ρ) x)))
      (by rw [hΦ.finrank_eq]; simp) (hψsm.mdifferentiableAt (by simp)) ?_ fun q => ?_
    · refine MDifferentiableAt.comp (g := fun x => strandInv c e ρ τ (invFun Φ x)) _ ?_
        ((contMDiff_pullMap hΦ hw.le _).mdifferentiableAt (by simp))
      change MDifferentiableAt _ _ _
        (pullMap Φ _ _ (pushMap Φ _ _ (strandChart Φ c e ρ τ p)))
      rw [pullMap_pushMap hinj _ hσ']
      exact (hΦ.contMDiffAt_strandInv c e ρ hτ hτ1 p).mdifferentiableAt (by simp)
    · simp only [ψ, P, comp_apply, pullMap_pushMap hinj _ hσ', strandInv_strandChart hinj he hρ.ne']
  -- the pushed parametrisation
  have hcirc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ regionBoundary I (dented Φ) :=
    (hΦ.isFramedPoints_dented hξ hc).2.2.2
  have hpA : IsRelLinkParam I (dented Φ) ξ
      (fun i q => P (bm i q)) (fun j q => P (am j q)) := by
    refine hpM.regionPush (isRegionPush_pushMap hΦ hw hσ' hξh isOpen_univ
      (subset_univ _) fun x hx => ?_) hcirc
    by_cases hxp : x ∈ pillar Φ ((1 - ρ) • (1 - ρ)⁻¹ • c) (1 - (1 - ρ))
    · exact Or.inr (pushMap_mem_pillar_of_mem_pillar hinj hw.le hσ' hxp)
    · exact Or.inl (pushMap_mem_outer_of_notMem_pillar hinj hw hσ' hx.1 hxp)
  have hsets : bandSet (fun i q => P (bm i q)) ∪ arcSet (fun j q => P (am j q)) = P '' Km :=
    (image_bandSet_union_arcSet P bm am).symm
  have himg : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      ψ '' S = P '' (strandChart Φ c e ρ τ '' S) := fun S => image_comp _ _ _
  -- the sweep stays in the collar of the handle
  have hψU : ψ '' centredCube (5 / 2) ⊆ collar Φ := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hpush]
    refine mem_image_of_mem Φ ⟨⟨_, mem_ball_zero_iff.2 ?_, rfl⟩,
      lt_trans (by norm_num) (hlev p).1⟩
    have hv : ‖strandPlane c e ρ p‖ < 1 := mem_ball_zero_iff.1
      (strandPlane_mem_ball he hρ hcρ fun i => (hp i).trans (by norm_num))
    have hbd : ‖pushPlane ((1 - ρ)⁻¹ • c) (1 - ρ) (strandPlane c e ρ p) -
        (1 - ρ)⁻¹ • c‖ < 3 := by
      by_contra hne
      rw [not_lt] at hne
      have h2 := pullPlane_pushPlane ((1 - ρ)⁻¹ • c) hσ' (strandPlane c e ρ p)
      rw [pullPlane_of_le_norm_sub _ hne] at h2
      rw [h2] at hne
      linarith [norm_sub_le (strandPlane c e ρ p) ((1 - ρ)⁻¹ • c)]
    linarith [norm_le_norm_add_norm_sub' (pushPlane ((1 - ρ)⁻¹ • c) (1 - ρ)
      (strandPlane c e ρ p)) ((1 - ρ)⁻¹ • c)]
  have harc : Directed.IsArcSlide o (outer Φ)
      (handle Φ) (attachingCircle Φ) ξ
      (P '' Km) (P '' Kp) := by
    refine isArcSlide_of_sweep (η := handleMap Φ) o hΦ.isTwoHandleAttachment
      hΦ.isHandleParam hΦ.isHandleNhd_collar (fun i t ht hmem => ?_) hψU
      (isRelLink_image_pushMap_of_disjoint_pillar hΦ hρ hc' hξ hξh hKm hdM)
      (isRelLink_image_pushMap_of_disjoint_pillar hΦ hρ hc' hξ hξh hKp hdP)
      hψ hψloc ?_ ?_ ?_ hpA hsets.symm ?_ ?_ ?_ ?_
    · have h1 := (hΦ.height_of_mem_closure_collar hmem).2
      linarith [height_lt_of_mem_lowCircle hinj (hc i t ht)]
    · rintro _ ⟨p, -, rfl⟩
      rw [hpush]
      exact hΦ.apply_mem_interior_dented (hlev p).1
    · rintro p hp ⟨z, hz, hzp⟩
      rw [hpush] at hzp
      have h1 : DiscHandle.planeProj z =
          pushPlane ((1 - ρ)⁻¹ • c) (1 - ρ) (strandPlane c e ρ p) :=
        congrArg Prod.fst (hinj hzp)
      have h2 : DiscHandle.planeProj z = 0 := by
        ext j
        fin_cases j
        exacts [hz.1, hz.2.1]
      rw [h2] at h1
      have h3 := pushPlane_eq_smul_sub hw.le hσ' (v := strandPlane c e ρ p)
        (Or.inr (by rw [← h1]; simp))
      rw [← h1, hcw, hrr, eq_comm, smul_eq_zero, sub_eq_zero] at h3
      have h4 := norm_strandPlane_sub (c := c) (ρ := ρ) he p
      rw [h3.resolve_left (inv_ne_zero hρ.ne'), sub_self, norm_zero, zero_pow two_ne_zero] at h4
      have h5 : p 0 * p 0 + p 1 * p 1 = 0 :=
        (mul_eq_zero.1 h4.symm).resolve_left (by positivity)
      exact ⟨by nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)],
        by nlinarith [mul_self_nonneg (p 0), mul_self_nonneg (p 1)]⟩
    · set t : unitInterval := lev 0
      have ht : (t : ℝ) ∈ Ioo (3 / 4 : ℝ) 1 := hlev 0
      have hz : |8 * (t : ℝ) - 7| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      refine ⟨(8 * (t : ℝ) - 7) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
        ⟨by simp, by simp, by simpa using hz⟩, ?_⟩
      have hsp : strandPlane c e ρ (0 : EuclideanSpace ℝ (Fin 3)) = c := by simp [strandPlane]
      rw [hpush, hsp, pushPlane_eq_smul_sub hw.le hσ'
        (Or.inl (by rw [hcw, sub_self, norm_zero]; linarith)), hcw, sub_self, smul_zero]
      refine congrArg Φ (Prod.ext ?_ (Subtype.ext ?_))
      · change DiscHandle.planeProj _ = 0
        ext j
        fin_cases j <;> simp [DiscHandle.planeProj_apply_zero, DiscHandle.planeProj_apply_one]
      · rw [DiscHandle.discHandleMap_snd (by simpa using hz)]
        simp
        ring
    · rw [relCoreSet_comp, himg, himg, ← image_inter hP, hcoreM']
    · rw [himg, himg, ← image_inter hP, hinM]
    · rw [himg, himg, ← image_inter hP, hinP]
    · rw [himg, ← image_sdiff hP, ← image_sdiff hP, houtM, houtP]
  refine ⟨_, _, harc, ?_, ?_⟩
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hisoM) (Relation.EqvGen.rel _ _
      (relBandIsotopic_image_pushMap_of_disjoint_pillar hΦ hρ hc' hξ hc hKm hdM hqM))
  · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ hisoP) (Relation.EqvGen.rel _ _
      (relBandIsotopic_image_pushMap_of_disjoint_pillar hΦ hρ hc' hξ hc hKp hdP hqP))

end IsColumn

end Chart

end FurtherNotions.Column
