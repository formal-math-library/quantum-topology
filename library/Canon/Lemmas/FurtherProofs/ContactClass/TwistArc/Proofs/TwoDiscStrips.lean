/-
Strips across a bordered surface between two discs.
-/
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Lemmas.FurtherProofs.ContactClass.TwistArc.Proofs.DiscStrips

/-!
# Strips between two discs

A half ring about a boundary point of a surface cuts off a half disc.  So one more strip separates
two given discs in a connected surface with boundary.

## Main results

* `FurtherProofs.ContactClass.exists_halfDisc`: half discs about boundary points.
* `FurtherProofs.ContactClass.exists_crossStrips_two_balls`: strips between two discs.
-/

open Set Function Filter Topology Metric AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open FarFloer.Contact FarFloer.Contact.BandedDisc

/-- The half disc of radius two with its straight side. -/
def halfDisc : Set ℂ := {z | 0 ≤ z.re ∧ ‖z‖ < 2}

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
  [IsManifold (𝓡∂ 2) ∞ K]

/-- **A half disc about a boundary point**, off a given closed set. -/
theorem exists_halfDisc {p : K} (hp : p ∈ (𝓡∂ 2).boundary K) {Z : Set K} (hZ : IsClosed Z)
    (hpZ : p ∉ Z) :
    ∃ (κ : ℂ → K) (w : K → ℂ), ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ κ halfDisc ∧ IsOpen (κ '' halfDisc) ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ w (κ '' halfDisc) ∧ (∀ z ∈ halfDisc, w (κ z) = z) ∧
      (∀ z ∈ halfDisc, κ z ∉ Z) ∧
      ∀ z ∈ halfDisc, (κ z ∈ (𝓡∂ 2).boundary K ↔ z.re = 0) := by
  set f := extChartAt (𝓡∂ 2) p with hf
  have h0 : f p 0 = 0 := (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
    (mem_extChartAt_source p)).1 hp
  have hA : f.target ∩ f.symm ⁻¹' Zᶜ ∈ 𝓝[range (𝓡∂ 2)] (f p) :=
    inter_mem (extChartAt_target_mem_nhdsWithin p) (mem_nhdsWithin_of_mem_nhds
      ((continuousAt_extChartAt_symm p).preimage_mem_nhds (hZ.isOpen_compl.mem_nhds
        (by rwa [extChartAt_to_inv]))))
  obtain ⟨r, hr, hrA⟩ := Metric.mem_nhdsWithin_iff.1 hA
  have hr2 : (0 : ℝ) < r / 2 := half_pos hr
  have hre : ∀ z : ℂ, planeCoord z 0 = z.re := fun z => rfl
  have hnorm : ∀ z : ℂ, ‖planeCoord z‖ = ‖z‖ := fun z =>
    Complex.orthonormalBasisOneI.repr.norm_map z
  let a : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => f p + (r / 2) • planeCoord z
  let b : EuclideanSpace ℝ (Fin 2) → ℂ := fun y => planeCoord.symm ((r / 2)⁻¹ • (y - f p))
  have hba : ∀ z, b (a z) = z := fun z => by
    simp only [a, b, add_sub_cancel_left, inv_smul_smul₀ hr2.ne',
      ContinuousLinearEquiv.symm_apply_apply]
  have hab : ∀ y, a (b y) = y := fun y => by
    simp only [a, b, ContinuousLinearEquiv.apply_symm_apply, smul_inv_smul₀ hr2.ne',
      add_sub_cancel]
  have ha0 : ∀ z, a z 0 = r / 2 * z.re := fun z => by
    show f p 0 + r / 2 * planeCoord z 0 = _
    rw [h0, zero_add, hre]
  have han : ∀ z, ‖a z - f p‖ = r / 2 * ‖z‖ := fun z => by
    simp only [a, add_sub_cancel_left, norm_smul, hnorm, Real.norm_of_nonneg hr2.le]
  have hmem : ∀ z, z ∈ halfDisc ↔ a z ∈ ball (f p) r ∩ range (𝓡∂ 2) := fun z => by
    rw [range_modelWithCornersEuclideanHalfSpace, mem_inter_iff, mem_ball_iff_norm, han]
    show 0 ≤ z.re ∧ ‖z‖ < 2 ↔ r / 2 * ‖z‖ < r ∧ 0 ≤ a z 0
    rw [ha0, mul_nonneg_iff_of_pos_left hr2, and_comm]
    refine and_congr_left fun _ => ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have hsrc : ∀ z ∈ halfDisc, a z ∈ f.target ∧ f.symm (a z) ∉ Z := fun z hz => hrA ((hmem z).1 hz)
  have hfa : ∀ z ∈ halfDisc, f (f.symm (a z)) = a z := fun z hz => f.right_inv (hsrc z hz).1
  have himage : (f.symm ∘ a) '' halfDisc = f.source ∩ f ⁻¹' ball (f p) r := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨f.map_target (hsrc z hz).1, by
        show f (f.symm (a z)) ∈ ball (f p) r
        rw [hfa z hz]
        exact ((hmem z).1 hz).1⟩
    · rintro ⟨hq, hqr⟩
      refine ⟨b (f q), (hmem _).2 ?_, ?_⟩
      · rw [hab]
        exact ⟨hqr, extChartAt_target_subset_range p (f.map_source hq)⟩
      · show f.symm (a (b (f q))) = q
        rw [hab, f.left_inv hq]
  have hac : ContDiff ℝ ∞ a := contDiff_const.add (planeCoord.contDiff.const_smul _)
  have hbc : ContDiff ℝ ∞ b := planeCoord.symm.contDiff.comp
    ((contDiff_id.sub contDiff_const).const_smul _)
  refine ⟨f.symm ∘ a, b ∘ f, (contMDiffOn_extChartAt_symm p).comp hac.contMDiff.contMDiffOn
    fun z hz => (hsrc z hz).1, ?_, ?_, fun z hz => ?_, fun z hz => (hsrc z hz).2, fun z hz => ?_⟩
  · rw [himage]
    exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball
  · rw [himage]
    exact hbc.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (x := p)).mono fun q hq => by
      rw [← extChartAt_source (𝓡∂ 2)]
      exact hq.1)
  · show b (f (f.symm (a z))) = z
    rw [hfa z hz, hba]
  · refine (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero
      (f.map_target (hsrc z hz).1)).trans ?_
    show f (f.symm (a z)) 0 = 0 ↔ _
    rw [hfa z hz, ha0, mul_eq_zero, or_iff_right hr2.ne']

omit [IsManifold (𝓡∂ 2) ∞ K] in
/-- One more strip. -/
theorem isCrossStrips_cons {k : ℕ} {S : Fin k → ℝ × ℝ → K} {G : Fin k → K → ℝ × ℝ}
    (h : IsCrossStrips S G) {s : ℝ × ℝ → K} {g : K → ℝ × ℝ}
    (hs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ s stripBox) (ho : IsOpen (s '' stripBox))
    (hg : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ g (s '' stripBox)) (hgs : ∀ p ∈ stripBox, g (s p) = p)
    (hd : ∀ l, Disjoint (s '' stripBox) (S l '' stripBox))
    (hb : ∀ p ∈ stripBox, (s p ∈ (𝓡∂ 2).boundary K ↔ p.1 = 0 ∨ p.1 = 1)) :
    IsCrossStrips (Fin.cons s S : Fin (k + 1) → ℝ × ℝ → K) (Fin.cons g G) := by
  refine ⟨Fin.cases hs h.contMDiffOn_strip, Fin.cases ho h.isOpen_image,
    Fin.cases hg h.contMDiffOn_inv, Fin.cases hgs h.inv_apply, fun l m hlm => ?_,
    Fin.cases hb h.strip_mem_boundary_iff⟩
  induction l using Fin.cases <;> induction m using Fin.cases
  · exact absurd rfl hlm
  · exact hd _
  · exact (hd _).symm
  · exact h.disjoint_image fun e => hlm (congrArg Fin.succ e)

/-- The half ring as a strip across the half disc. -/
def halfRing (q : ℝ × ℝ) : ℂ :=
  Complex.exp ((q.2 / 8 : ℝ) + (Real.pi * (q.1 - 1 / 2) : ℝ) * Complex.I)

/-- The coordinates of the half ring. -/
def halfRingInv (z : ℂ) : ℝ × ℝ := ((Complex.log z).im / Real.pi + 1 / 2, 8 * (Complex.log z).re)

/-- The radius of the half ring. -/
theorem norm_halfRing (q : ℝ × ℝ) : ‖halfRing q‖ = Real.exp (q.2 / 8) := by
  simp [halfRing, Complex.norm_exp]

/-- The distance of the half ring from the straight side. -/
theorem halfRing_re (q : ℝ × ℝ) :
    (halfRing q).re = Real.exp (q.2 / 8) * Real.cos (Real.pi * (q.1 - 1 / 2)) := by
  simp [halfRing, Complex.exp_re]

/-- The coordinates belong to the half ring. -/
theorem halfRingInv_halfRing {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    halfRingInv (halfRing q) = q := by
  have hπ := Real.pi_pos
  have h1 : Complex.log (halfRing q) =
      (q.2 / 8 : ℝ) + (Real.pi * (q.1 - 1 / 2) : ℝ) * Complex.I :=
    Complex.log_exp (by simp; nlinarith [hq.1]) (by simp; nlinarith [hq.2])
  rw [halfRingInv, h1]
  ext <;> simp
  field_simp

/-- The half ring runs through the half disc. -/
theorem halfRing_halfRingInv {z : ℂ} (hz : z ≠ 0) : halfRing (halfRingInv z) = z := by
  have hπ := Real.pi_ne_zero
  rw [halfRing, halfRingInv]
  refine Eq.trans (congrArg Complex.exp ?_) (Complex.exp_log hz)
  apply Complex.ext <;> simp
  field_simp

/-- The half ring lies in the half disc, off the half disc of half the radius. -/
theorem halfRing_mem {q : ℝ × ℝ} (hq : q ∈ stripBox) :
    halfRing q ∈ halfDisc ∧ 1 / 2 < ‖halfRing q‖ := by
  have h1 := Real.add_one_le_exp (q.2 / 8)
  have h2 := Real.add_one_le_exp (-(q.2 / 8))
  have h3 : Real.exp (q.2 / 8) * Real.exp (-(q.2 / 8)) = 1 := by rw [← Real.exp_add]; simp
  have h4 := hq.2.1
  have h5 := hq.2.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [halfRing_re]
    refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le ?_ ?_) <;>
      nlinarith [Real.pi_pos, hq.1.1, hq.1.2]
  · rw [norm_halfRing]
    nlinarith [Real.exp_pos (q.2 / 8)]
  · rw [norm_halfRing]
    linarith

/-- The half ring as a part of the half disc. -/
theorem image_halfRing : halfRing '' stripBox =
    halfDisc ∩ {z | Real.exp (-(1 / 4)) < ‖z‖ ∧ ‖z‖ < Real.exp (1 / 4)} := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(halfRing_mem hq).1, ?_⟩
    show _ < ‖halfRing q‖ ∧ ‖halfRing q‖ < _
    rw [norm_halfRing, Real.exp_lt_exp, Real.exp_lt_exp]
    exact ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  · rintro ⟨⟨h0, -⟩, h1, h2⟩
    have hz : 0 < ‖z‖ := (Real.exp_pos _).trans h1
    rw [← Real.lt_log_iff_exp_lt hz] at h1
    rw [← Real.log_lt_iff_lt_exp hz] at h2
    have h3 := abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h0)
    have hπ := Real.pi_pos
    refine ⟨halfRingInv z, ⟨?_, ?_⟩, halfRing_halfRingInv (norm_pos_iff.1 hz)⟩
    · show (Complex.log z).im / Real.pi + 1 / 2 ∈ Icc (0 : ℝ) 1
      rw [Complex.log_im]
      constructor
      · have : -(1 / 2) ≤ z.arg / Real.pi := by rw [le_div_iff₀ hπ]; linarith [h3.1]
        exact neg_le_iff_add_nonneg.1 this
      · have : z.arg / Real.pi ≤ 1 / 2 := by rw [div_le_iff₀ hπ]; linarith [h3.2]
        exact le_sub_iff_add_le.1 (this.trans (by norm_num))
    · show 8 * (Complex.log z).re ∈ Ioo (-2 : ℝ) 2
      rw [Complex.log_re]
      exact ⟨by linarith, by linarith⟩

/-- The half ring is smooth. -/
theorem contDiff_halfRing : ContDiff ℝ ∞ halfRing :=
  Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ fun q : ℝ × ℝ => q.2 / 8 by fun_prop)).add ((Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.pi * (q.1 - 1 / 2) by fun_prop)).mul contDiff_const))

/-- Its coordinates are smooth. -/
theorem contDiffAt_halfRingInv {z : ℂ} (h0 : 0 ≤ z.re) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ halfRingInv z := by
  have h : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (h0.lt_or_eq.imp id fun h hi =>
    hz (Complex.ext h.symm hi))
  have hl : ContDiffAt ℝ ∞ Complex.log z := (Complex.contDiffAt_log h).restrict_scalars ℝ
  exact (((Complex.imCLM.contDiff.contDiffAt.comp z hl).div_const _).add contDiffAt_const).prodMk
    (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp z hl))

/-- Exactly the ends of the half ring lie on the straight side. -/
theorem halfRing_re_eq_zero_iff {q : ℝ × ℝ} (hq : q.1 ∈ Icc (0 : ℝ) 1) :
    (halfRing q).re = 0 ↔ q.1 = 0 ∨ q.1 = 1 := by
  rw [halfRing_re, mul_eq_zero, or_iff_right (Real.exp_pos _).ne']
  constructor
  · intro h
    by_contra! hn
    have h0 : 0 < q.1 := lt_of_le_of_ne hq.1 hn.1.symm
    have h1 : q.1 < 1 := lt_of_le_of_ne hq.2 hn.2
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' h <;> nlinarith [Real.pi_pos]
  · rintro (h | h) <;> rw [h]
    · rw [show Real.pi * (0 - 1 / 2) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    · rw [show Real.pi * (1 - 1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]

/-- The open half ring is connected. -/
theorem isPreconnected_halfDisc_sdiff :
    IsPreconnected {z : ℂ | 0 < z.re ∧ 1 < ‖z‖ ∧ ‖z‖ < 2} := by
  have h : {z : ℂ | 0 < z.re ∧ 1 < ‖z‖ ∧ ‖z‖ < 2} =
      Complex.exp '' (Ioo 0 (Real.log 2) ×ℂ Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    ext z
    constructor
    · rintro ⟨h0, h1, h2⟩
      have hz : 0 < ‖z‖ := one_pos.trans h1
      refine ⟨Complex.log z, ⟨?_, ?_⟩, Complex.exp_log (norm_pos_iff.1 hz)⟩
      · show (Complex.log z).re ∈ Ioo 0 (Real.log 2)
        rw [Complex.log_re]
        exact ⟨Real.log_pos h1, Real.log_lt_log hz h2⟩
      · show (Complex.log z).im ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
        rw [Complex.log_im]
        exact abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h0))
    · rintro ⟨ζ, ⟨h1, h2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Complex.exp_re]
        exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo h2)
      · rw [Complex.norm_exp]
        exact ⟨Real.one_lt_exp_iff.2 h1.1, (Real.lt_log_iff_exp_lt two_pos).1 h1.2⟩
  rw [h]
  exact (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)).isPreconnected.image _
      Complex.continuous_exp.continuousOn

variable [T2Space K] [CompactSpace K] [ConnectedSpace K] {i i' : EuclideanSpace ℝ (Fin 2) → K}

/-- **Strips that cut off a half disc.**  A compact connected oriented surface with boundary has
strips that cut it into a part that contains a given disc and a half disc. -/
theorem exists_crossStrips_halfDisc (o : Manifold.Orientation (𝓡∂ 2) K)
    (hb : ((𝓡∂ 2).boundary K).Nonempty)
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i) (hinj : Injective i) :
    ∃ (k : ℕ) (S : Fin k → ℝ × ℝ → K) (G : Fin k → K → ℝ × ℝ) (U V O : Set K),
      IsCrossStrips S G ∧ eulerCharacteristic ((𝓡∂ 2).interior K) = 2 - k ∧
      (∀ l, Disjoint (S l '' stripBox) (i '' closedBall 0 1)) ∧
      IsOpen U ∧ IsOpen V ∧ IsPreconnected U ∧ IsPreconnected V ∧ Disjoint U V ∧
      U ∪ V = (𝓡∂ 2).interior K \ ⋃ l, S l '' (Icc 0 1 ×ˢ {0}) ∧ i '' closedBall 0 1 ⊆ U ∧
      IsOpen O ∧ O.Nonempty ∧ O ⊆ V ∧ (∀ l, Disjoint (S l '' stripBox) O) ∧
      (∃ p ∈ closure U ∩ (𝓡∂ 2).boundary K, ∀ l, p ∉ S l '' (Icc 0 1 ×ˢ {0})) ∧
      ∃ p ∈ closure V ∩ (𝓡∂ 2).boundary K, ∀ l, p ∉ S l '' (Icc 0 1 ×ˢ {0}) := by
  obtain ⟨d, e, Q, S, G, h, hdisj, p, hp, hpl⟩ := exists_isBandedModel_ball o hb hi hinj
  set D : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-1) 1
  have hD : D ⊆ stripBox := fun p hp => ⟨hp.1, lt_of_lt_of_le (by norm_num) hp.2.1, hp.2.2.trans_lt
      one_lt_two⟩
  have hDc : IsCompact D := isCompact_Icc.prod isCompact_Icc
  set Z : Set K := (⋃ l, S l '' D) ∪ i '' closedBall 0 1
  have hZ : IsClosed Z := (isClosed_iUnion_of_finite fun l => (hDc.image_of_continuousOn
    ((h.contMDiffOn_strip l).continuousOn.mono hD)).isClosed).union
      ((isCompact_closedBall 0 1).image hi.contMDiff.continuous).isClosed
  have hpZ : p ∉ Z := by
    rintro (hl | ⟨v, -, rfl⟩)
    · obtain ⟨l, hl⟩ := mem_iUnion.1 hl
      exact hpl l hl
    · rw [← ModelWithCorners.compl_interior] at hp
      exact hp (ball_mem_interior hi v)
  obtain ⟨κ, w, hκ, hκo, hw, hwκ, hκZ, hκb⟩ := exists_halfDisc hp hZ hpZ
  have hκi : ∀ z ∈ halfDisc, 0 < z.re → κ z ∈ (𝓡∂ 2).interior K := fun z hz h0 => by
    rw [← ModelWithCorners.compl_boundary, mem_compl_iff, hκb z hz]
    exact h0.ne'
  -- parts of the half disc
  have himg : ∀ B : Set ℂ, κ '' (halfDisc ∩ B) = κ '' halfDisc ∩ w ⁻¹' B := fun B => by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hzB⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, by rwa [mem_preimage, hwκ z hz]⟩
    · rintro ⟨⟨z, hz, rfl⟩, hB⟩
      rw [mem_preimage, hwκ z hz] at hB
      exact ⟨z, ⟨hz, hB⟩, rfl⟩
  have hopen : ∀ B : Set ℂ, IsOpen B → IsOpen (κ '' (halfDisc ∩ B)) := fun B hB => by
    rw [himg]
    exact hw.continuousOn.isOpen_inter_preimage hκo hB
  have hmid : ∀ l, S l '' (Icc 0 1 ×ˢ {0}) ⊆ S l '' D := fun l =>
    image_mono fun p hp => ⟨hp.1, by rw [mem_singleton_iff.1 hp.2]; norm_num⟩
  have hhalf : ∀ l, (fun p : ℝ × ℝ => S l (p.1, p.2 / 2)) '' stripBox ⊆ S l '' D := fun l => by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(q.1, q.2 / 2), ⟨hq.1, (le_div_iff₀ zero_lt_two).2 (le_trans (by norm_num) hq.2.1.le),
        (div_le_one₀ zero_lt_two).2 hq.2.2.le⟩, rfl⟩
  -- the new strip
  have hring : κ ∘ halfRing '' stripBox = κ '' (halfDisc ∩
      {z | Real.exp (-(1 / 4)) < ‖z‖ ∧ ‖z‖ < Real.exp (1 / 4)}) := by
    rw [image_comp, image_halfRing]
  have hringZ : ∀ x ∈ κ ∘ halfRing '' stripBox, x ∉ Z := by
    rw [hring]
    rintro _ ⟨z, hz, rfl⟩
    exact hκZ z hz.1
  have hline : κ ∘ halfRing '' (Icc 0 1 ×ˢ {0}) = κ '' (halfDisc ∩ sphere 0 1) := by
    rw [image_comp]
    refine congrArg _ (Subset.antisymm ?_ ?_)
    · rintro _ ⟨q, ⟨hq, hq0⟩, rfl⟩
      rw [mem_singleton_iff] at hq0
      exact ⟨(halfRing_mem ⟨hq, by rw [hq0]; norm_num⟩).1, by simp [norm_halfRing, hq0]⟩
    · rintro z ⟨hz, hz1⟩
      rw [mem_sphere_zero_iff_norm] at hz1
      obtain ⟨q, hq, rfl⟩ := image_halfRing.ge ⟨hz, by
        show _ < ‖z‖ ∧ ‖z‖ < _
        rw [hz1]
        constructor <;> simp⟩
      rw [norm_halfRing, Real.exp_eq_one_iff] at hz1
      exact ⟨q, ⟨hq.1, by rw [mem_singleton_iff]; linarith⟩, rfl⟩
  have hnew : IsCrossStrips (Fin.cons (κ ∘ halfRing) fun l p => S l (p.1, p.2 / 2) :
      Fin (d + 1) → ℝ × ℝ → K) (Fin.cons (halfRingInv ∘ w) fun l x =>
        ((G l x).1, 2 * (G l x).2)) := by
    refine isCrossStrips_cons (isCrossStrips_half (isCrossStrips_of_isBandedModel h))
      (hκ.comp ?_ fun q hq => (halfRing_mem hq).1) (hring ▸ hopen _ ?_) ?_ (fun q hq => ?_)
      (fun l => disjoint_left.2 fun x hx hxl =>
        hringZ x hx (Or.inl (mem_iUnion.2 ⟨l, hhalf l hxl⟩))) fun q hq => ?_
    · exact contDiff_halfRing.contMDiff.contMDiffOn
    · exact (isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)
    · rw [hring]
      rintro _ ⟨z, ⟨hz, hz1, -⟩, rfl⟩
      refine ContMDiffAt.comp_contMDiffWithinAt _ ?_ ((hw _ ⟨z, hz, rfl⟩).mono
        (image_mono inter_subset_left))
      rw [hwκ z hz]
      exact (contDiffAt_halfRingInv hz.1
        (norm_pos_iff.1 ((Real.exp_pos _).trans hz1))).contMDiffAt
    · show halfRingInv (w (κ (halfRing q))) = q
      rw [hwκ _ (halfRing_mem hq).1, halfRingInv_halfRing hq.1]
    · exact (hκb _ (halfRing_mem hq).1).trans (halfRing_re_eq_zero_iff hq.1)
  have hlines : ∀ x, (x ∈ ⋃ l, (Fin.cons (κ ∘ halfRing) fun l p => S l (p.1, p.2 / 2) :
      Fin (d + 1) → ℝ × ℝ → K) l '' (Icc 0 1 ×ˢ {0})) ↔
      x ∈ κ '' (halfDisc ∩ sphere 0 1) ∨ x ∈ ⋃ l, S l '' (Icc 0 1 ×ˢ {0}) := fun x => by
    rw [mem_iUnion, Fin.exists_fin_succ, ← hline, mem_iUnion]
    simp only [Fin.cons_zero, Fin.cons_succ, image_half_middle]
  -- the half disc inside the half ring
  have hκinj : ∀ z ∈ halfDisc, ∀ B : Set ℂ, κ z ∈ κ '' (halfDisc ∩ B) → z ∈ B := by
    rintro z hz B ⟨z', ⟨hz', hB⟩, e⟩
    rwa [← hwκ z hz, ← e, hwκ z' hz']
  have hκl : ∀ z ∈ halfDisc, κ z ∉ ⋃ l, S l '' (Icc 0 1 ×ˢ {0}) := fun z hz hl => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hl
    exact hκZ z hz (Or.inl (mem_iUnion.2 ⟨l, hmid l hl⟩))
  have hcl : IsClosed (κ '' (halfDisc ∩ closedBall 0 1)) := by
    have e : halfDisc ∩ closedBall 0 1 = {z : ℂ | 0 ≤ z.re} ∩ closedBall 0 1 := by
      ext z
      refine and_congr_left fun hz => and_iff_left ?_
      exact (mem_closedBall_zero_iff.1 hz).trans_lt one_lt_two
    exact ((e ▸ (isCompact_closedBall (0 : ℂ) 1).inter_left
      (isClosed_le continuous_const Complex.continuous_re) :
        IsCompact (halfDisc ∩ closedBall 0 1)).image_of_continuousOn
          (hκ.continuousOn.mono inter_subset_left)).isClosed
  have hpos : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hhd : ∀ r ≤ 2, {z : ℂ | 0 < z.re ∧ ‖z‖ < r} ⊆ halfDisc := fun r hr z hz =>
    ⟨hz.1.le, hz.2.trans_le hr⟩
  have hball : ∀ r, IsOpen {z : ℂ | 0 < z.re ∧ ‖z‖ < r} := fun r =>
    hpos.inter (isOpen_lt continuous_norm continuous_const)
  set Y := (𝓡∂ 2).interior K \ ⋃ l, S l '' (Icc 0 1 ×ˢ {0})
  have hYκ : ∀ z ∈ halfDisc, 0 < z.re → κ z ∈ Y := fun z hz h0 => ⟨hκi z hz h0, hκl z hz⟩
  set U := Y \ κ '' (halfDisc ∩ closedBall 0 1)
  set V := κ '' (halfDisc ∩ {z | 0 < z.re ∧ ‖z‖ < 1})
  have hUc : IsPreconnected U := by
    refine (isPreconnected_interior_sdiff h).diff_of_pieces (N := fun _ : Unit =>
      κ '' (halfDisc ∩ {z | 0 < z.re ∧ ‖z‖ < 2})) hcl (fun _ => hopen _ (hball 2)) (fun _ => ?_)
      (fun j k hjk => absurd (Subsingleton.elim j k) hjk) ?_ fun _ => ?_
    · rintro _ ⟨z, ⟨hz, h0, -⟩, rfl⟩
      exact hYκ z hz h0
    · rintro _ ⟨hx, z, ⟨hz, hz1⟩, rfl⟩
      refine mem_iUnion.2 ⟨(), z, ⟨hz, lt_of_le_of_ne hz.1 fun h0 => ?_, hz.2⟩, rfl⟩
      have := hx.1
      rw [← ModelWithCorners.compl_boundary] at this
      exact this ((hκb z hz).2 h0.symm)
    · have e : κ '' (halfDisc ∩ {z | 0 < z.re ∧ ‖z‖ < 2}) \ κ '' (halfDisc ∩ closedBall 0 1) =
          κ '' {z : ℂ | 0 < z.re ∧ 1 < ‖z‖ ∧ ‖z‖ < 2} := by
        ext x
        constructor
        · rintro ⟨⟨z, ⟨hz, h0, h2⟩, rfl⟩, hn⟩
          exact ⟨z, ⟨h0, not_le.1 fun h1 => hn ⟨z, ⟨hz, mem_closedBall_zero_iff.2 h1⟩, rfl⟩, h2⟩,
            rfl⟩
        · rintro ⟨z, ⟨h0, h1, h2⟩, rfl⟩
          exact ⟨⟨z, ⟨⟨h0.le, h2⟩, h0, h2⟩, rfl⟩, fun hn =>
            h1.not_ge (mem_closedBall_zero_iff.1 (hκinj z ⟨h0.le, h2⟩ _ hn))⟩
      rw [e]
      exact isPreconnected_halfDisc_sdiff.image κ
        (hκ.continuousOn.mono fun z hz => ⟨hz.1.le, hz.2.2⟩)
  -- points of the boundary beside the ends of the half ring
  have hside : ∀ t ∈ Ioo (0 : ℝ) 2, t ≠ 1 → ∀ B : Set ℂ, IsOpen B → (t * Complex.I : ℂ) ∈ B →
      ∀ C, κ '' (B ∩ ball 0 2 ∩ {z | 0 < z.re}) ⊆ C → ∃ p ∈ closure C ∩ (𝓡∂ 2).boundary K,
        ∀ l, p ∉ (Fin.cons (κ ∘ halfRing) fun l p => S l (p.1, p.2 / 2) :
          Fin (d + 1) → ℝ × ℝ → K) l '' (Icc 0 1 ×ˢ {0}) := by
    intro t ht ht1 B hB hBt C hC
    have hn : ‖(t * Complex.I : ℂ)‖ = t := by simp [abs_of_pos ht.1]
    have hm : (t * Complex.I : ℂ) ∈ halfDisc := ⟨by simp, hn.trans_lt ht.2⟩
    refine ⟨κ (t * Complex.I), ⟨closure_mono hC (ContinuousWithinAt.mem_closure_image
      ((hκ.continuousOn _ hm).mono fun z hz => ⟨hz.2.le, mem_ball_zero_iff.1 hz.1.2⟩)
      ((hB.inter isOpen_ball).inter_closure ⟨⟨hBt, mem_ball_zero_iff.2 (hn.trans_lt ht.2)⟩, ?_⟩)),
      (hκb _ hm).2 (by simp)⟩, fun l hl => ?_⟩
    · rw [Complex.closure_setOfPred_lt_re]
      exact hm.1
    · rcases (hlines _).1 (mem_iUnion.2 ⟨l, hl⟩) with hs | hs
      · exact ht1 (hn.symm.trans (mem_sphere_zero_iff_norm.1 (hκinj _ hm _ hs)))
      · exact hκl _ hm hs
  refine ⟨d + 1, _, _, U, V, κ '' (halfDisc ∩ {z | 0 < z.re ∧ ‖z‖ < 1 / 2}), hnew, ?_,
    Fin.cases (disjoint_left.2 fun x hx hxi => hringZ x hx (Or.inr hxi)) fun l =>
      (hdisj l).mono_left (hhalf l), (isOpen_interior_sdiff h).sdiff hcl, hopen _ (hball 1), hUc,
    ?_, ?_, ?_, ?_, hopen _ (hball _), ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.eulerCharacteristic_interior]
    push_cast
    ring
  · refine IsPreconnected.image ?_ κ (hκ.continuousOn.mono inter_subset_left)
    rw [inter_eq_right.2 (hhd 1 (by norm_num))]
    have e : {z : ℂ | 0 < z.re ∧ ‖z‖ < 1} = {z | 0 < z.re} ∩ ball 0 1 := by
      ext z
      rw [mem_inter_iff, mem_ball_zero_iff]
      rfl
    rw [e]
    exact ((convex_halfSpace_re_gt 0).inter (convex_ball 0 1)).isPreconnected
  · refine disjoint_left.2 fun x hx ⟨z, ⟨hz, h0, h1⟩, e⟩ => hx.2 ⟨z, ⟨hz, ?_⟩, e⟩
    exact mem_closedBall_zero_iff.2 h1.le
  · ext x
    rw [Set.mem_sdiff, hlines, not_or]
    constructor
    · rintro (⟨⟨hx, hxl⟩, hxκ⟩ | ⟨z, ⟨hz, h0, h1⟩, rfl⟩)
      · exact ⟨hx, fun hs => hxκ (image_mono (inter_subset_inter_right _ sphere_subset_closedBall)
          hs), hxl⟩
      · exact ⟨hκi z hz h0, fun hs => h1.ne (mem_sphere_zero_iff_norm.1 (hκinj z hz _ hs)),
          hκl z hz⟩
    · rintro ⟨hx, hs, hxl⟩
      refine or_iff_not_imp_left.2 fun hn => ?_
      obtain ⟨z, ⟨hz, hz1⟩, rfl⟩ := not_not.1 fun h' => hn ⟨⟨hx, hxl⟩, h'⟩
      refine ⟨z, ⟨hz, lt_of_le_of_ne hz.1 fun h0 => ?_, lt_of_le_of_ne
        (mem_closedBall_zero_iff.1 hz1) fun h1 => hs ⟨z, ⟨hz, mem_sphere_zero_iff_norm.2 h1⟩,
          rfl⟩⟩, rfl⟩
      rw [← ModelWithCorners.compl_boundary] at hx
      exact hx ((hκb z hz).2 h0.symm)
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨ball_mem_interior hi v, fun hl => ?_⟩, fun ⟨z, hz, e⟩ => hκZ z hz.1
      (Or.inr ⟨v, hv, e.symm⟩)⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hl
    exact disjoint_left.1 (hdisj l) (hmid l hl) ⟨v, hv, rfl⟩
  · exact ⟨κ (1 / 4), 1 / 4, ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, rfl⟩
  · exact image_mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans (by norm_num)⟩
  · refine Fin.cases (disjoint_left.2 ?_) fun l => disjoint_left.2 ?_
    · rintro _ ⟨q, hq, rfl⟩ hO
      exact (halfRing_mem hq).2.not_gt (hκinj _ (halfRing_mem hq).1 _ hO).2
    · rintro _ hx ⟨z, hz, rfl⟩
      exact hκZ z hz.1 (Or.inl (mem_iUnion.2 ⟨l, hhalf l hx⟩))
  · refine hside (3 / 2) (by norm_num) (by norm_num) {z | 1 < ‖z‖}
      (isOpen_lt continuous_const continuous_norm) ?_ U ?_
    · show 1 < ‖_‖
      norm_num
    · rintro _ ⟨z, ⟨⟨h1, h2⟩, h0⟩, rfl⟩
      have hz : z ∈ halfDisc := ⟨h0.le, mem_ball_zero_iff.1 h2⟩
      exact ⟨hYκ z hz h0, fun hn => h1.not_ge (mem_closedBall_zero_iff.1 (hκinj z hz _ hn))⟩
  · refine hside (1 / 2) (by norm_num) (by norm_num) (ball 0 1) isOpen_ball ?_ V ?_
    · rw [mem_ball_zero_iff]
      norm_num
    · rintro _ ⟨z, ⟨⟨h1, h2⟩, h0⟩, rfl⟩
      exact ⟨z, ⟨⟨h0.le, mem_ball_zero_iff.1 h2⟩, h0, mem_ball_zero_iff.1 h1⟩, rfl⟩

/-- Parts of two disjoint sets, taken out of their union. -/
theorem union_sdiff_sdiff {X : Type*} {U V A B : Set X} (h : Disjoint U V) (hA : A ⊆ U)
    (hB : B ⊆ V) : U \ A ∪ V \ B = (U ∪ V) \ (A ∪ B) := by
  rw [union_sdiff_distrib, ← Set.sdiff_sdiff, union_comm A, ← Set.sdiff_sdiff,
    (h.mono sdiff_subset hB).sdiff_eq_left, (h.symm.mono sdiff_subset hA).sdiff_eq_left]

/-- A disc touches the rest of an open set about it. -/
theorem closure_sdiff_ball_inter {X : Type*} [TopologicalSpace X] {W : Set X} (hW : IsOpen W)
    {i : EuclideanSpace ℝ (Fin 2) → X} (hi : IsOpenEmbedding i) (hsub : i '' closedBall 0 1 ⊆ W) :
    (closure (W \ i '' closedBall 0 1) ∩ i '' closedBall 0 1).Nonempty := by
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hvc : v ∈ closedBall 0 1 := mem_closedBall_zero_iff.2 hv.le
  have h1 : v ∈ closure (closedBall 0 1)ᶜ := by
    rw [closure_compl, interior_closedBall _ one_ne_zero, mem_compl_iff, mem_ball_zero_iff, hv]
    exact lt_irrefl 1
  exact ⟨i v, map_mem_closure hi.continuous ((hW.preimage hi.continuous).inter_closure
    ⟨hsub ⟨v, hvc, rfl⟩, h1⟩) fun u hu => ⟨hu.1, fun ⟨u', hu', e⟩ => hu.2 (hi.injective e ▸ hu')⟩,
    v, hvc, rfl⟩

/-- **Strips between two discs.**  A compact connected oriented surface with boundary has strips off
two given discs that cut it into two pieces, one about each disc. -/
theorem exists_crossStrips_two_balls (o : Manifold.Orientation (𝓡∂ 2) K)
    (hb : ((𝓡∂ 2).boundary K).Nonempty)
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i) (hinj : Injective i)
    (hi' : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ i') (hinj' : Injective i')
    (hd : Disjoint (range i) (range i')) :
    ∃ (k : ℕ) (S : Fin k → ℝ × ℝ → K) (G : Fin k → K → ℝ × ℝ) (U V : Set K), IsCrossStrips S G ∧
      eulerCharacteristic ((𝓡∂ 2).interior K) = 2 - k ∧
      (∀ l, Disjoint (S l '' stripBox) (i '' closedBall 0 1)) ∧
      (∀ l, Disjoint (S l '' stripBox) (i' '' closedBall 0 1)) ∧
      IsOpen U ∧ IsOpen V ∧ IsPreconnected U ∧ IsPreconnected V ∧ Disjoint U V ∧
      U ∪ V = (𝓡∂ 2).interior K \
        (i '' closedBall 0 1 ∪ i' '' closedBall 0 1 ∪ ⋃ l, S l '' (Icc 0 1 ×ˢ {0})) ∧
      (closure U ∩ i '' closedBall 0 1).Nonempty ∧ (closure V ∩ i' '' closedBall 0 1).Nonempty ∧
      (∃ p ∈ closure U ∩ (𝓡∂ 2).boundary K, ∀ l, p ∉ S l '' (Icc 0 1 ×ˢ {0})) ∧
      ∃ p ∈ closure V ∩ (𝓡∂ 2).boundary K, ∀ l, p ∉ S l '' (Icc 0 1 ×ˢ {0}) := by
  by_contra hG
  obtain ⟨k, S, G, U, V, O, hS, hχ, hSi, hU, hV, hUc, hVc, hUV, hcov, hiU, hO, ⟨a, haO⟩, hOV, hSO,
    ⟨p, hp, hpl⟩, ⟨q, hq, hql⟩⟩ := exists_crossStrips_halfDisc o hb hi hinj
  have := Manifold.connectedSpace_interior (J := 𝓡∂ 2) (F := K)
  have hK : IsOpen ((𝓡∂ 2).interior K) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  have hemb : IsOpenEmbedding i :=
    .of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj hi.isOpenMap
  have hB : IsClosed (i '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hemb.continuous).isClosed
  have hVK : V ⊆ (𝓡∂ 2).interior K := fun x hx => (hcov.le (Or.inr hx)).1
  -- the second disc moves into the half disc
  obtain ⟨g, ⟨C, hC, hCW, hgC⟩, hg⟩ := exists_diffeomorph_ball_mem (hK.sdiff hB)
    (isPreconnected_sdiff_ball hK (isPreconnected_iff_preconnectedSpace.2 inferInstance) hemb
      (image_subset_iff.2 fun v _ => ball_mem_interior hi v)) (fun x hx => hx.1) hi' hinj'
    (fun v => ⟨ball_mem_interior hi' v, fun ⟨u, _, e⟩ => disjoint_left.1 hd ⟨u, e⟩ ⟨v, rfl⟩⟩) hO
    ⟨a, haO, hVK (hOV haO), fun ha => disjoint_left.1 hUV (hiU ha) (hOV haO)⟩
  have hfix : ∀ x ∉ (𝓡∂ 2).interior K \ i '' closedBall 0 1, g x = x := fun x hx =>
    hgC x fun hxC => hx (hCW hxC)
  have hfi : ∀ x ∈ i '' closedBall 0 1, g x = x := fun x hx => hfix x fun h => h.2 hx
  have hfb : ∀ x ∈ (𝓡∂ 2).boundary K, g x = x := fun x hx => hfix x fun h => by
    rw [← ModelWithCorners.compl_interior] at hx
    exact hx h.1
  set j := g ∘ i'
  have hj : IsOpenEmbedding j := g.toHomeomorph.isOpenEmbedding.comp
    (.of_continuous_injective_isOpenMap hi'.contMDiff.continuous hinj' hi'.isOpenMap)
  have hjO : j '' closedBall 0 1 ⊆ O := image_subset_iff.2 hg
  have hjV := hjO.trans hOV
  have hB' : IsClosed (j '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image hj.continuous).isClosed
  have hpre : ∀ {A : Set K}, IsPreconnected A → IsPreconnected (g ⁻¹' A) := fun {A} hA => by
    rw [← g.symm_image_eq_preimage]
    exact hA.image _ g.symm.continuous.continuousOn
  have hcl : ∀ A : Set K, closure (g ⁻¹' A) = g ⁻¹' closure A := fun A =>
    (g.toHomeomorph.preimage_closure A).symm
  have hmem : ∀ x A l, x ∈ (g.symm ∘ S l) '' A ↔ g x ∈ S l '' A := fun x A l => by
    rw [image_comp, g.symm_image_eq_preimage]
    rfl
  -- boundary points off the discs
  have hbd : ∀ (A B : Set K), IsClosed B → B ⊆ (𝓡∂ 2).interior K →
      (∃ p ∈ closure A ∩ (𝓡∂ 2).boundary K, ∀ l, p ∉ S l '' (Icc 0 1 ×ˢ {0})) →
      ∃ p ∈ closure (g ⁻¹' (A \ B)) ∩ (𝓡∂ 2).boundary K,
        ∀ l, p ∉ (g.symm ∘ S l) '' (Icc 0 1 ×ˢ {0}) := by
    rintro A B hB hBK ⟨p, ⟨hp, hpb⟩, hpl⟩
    refine ⟨p, ⟨?_, hpb⟩, fun l => by rw [hmem, hfb p hpb]; exact hpl l⟩
    rw [hcl, mem_preimage, hfb p hpb, sdiff_eq, inter_comm]
    refine hB.isOpen_compl.inter_closure ⟨fun h => ?_, hp⟩
    rw [← ModelWithCorners.compl_interior] at hpb
    exact hpb (hBK h)
  refine hG ⟨k, _, _, g ⁻¹' (U \ i '' closedBall 0 1), g ⁻¹' (V \ j '' closedBall 0 1),
    isCrossStrips_comp hS g.symm, hχ, fun l => disjoint_left.2 fun x hx hxi => ?_,
    fun l => disjoint_left.2 ?_, (hU.sdiff hB).preimage g.continuous,
    (hV.sdiff hB').preimage g.continuous, hpre (isPreconnected_sdiff_ball hU hUc hemb hiU),
    hpre (isPreconnected_sdiff_ball hV hVc hj hjV),
    (hUV.mono sdiff_subset sdiff_subset).preimage g, ?_, ?_, ?_,
    hbd U _ hB (image_subset_iff.2 fun v _ => ball_mem_interior hi v) ⟨p, hp, hpl⟩,
    hbd V _ hB' (hjV.trans hVK) ⟨q, hq, hql⟩⟩
  · rw [hmem, hfi x hxi] at hx
    exact disjoint_left.1 (hSi l) hx hxi
  · rintro x hx ⟨v, hv, rfl⟩
    exact disjoint_left.1 (hSO l) ((hmem _ _ l).1 hx) (hjO ⟨v, hv, rfl⟩)
  · ext x
    have hxK : x ∈ (𝓡∂ 2).interior K ↔ g x ∈ (𝓡∂ 2).interior K := by
      refine ⟨fun h => by_contra fun hn => hn ?_, fun h => by_contra fun hn => hn ?_⟩
      · have e : g x = x := g.injective (hfix (g x) fun h' => hn h'.1)
        rwa [e]
      · rwa [hfix x fun h' => hn h'.1] at h
    have hxi : x ∈ i '' closedBall 0 1 ↔ g x ∈ i '' closedBall 0 1 := by
      refine ⟨fun h => by rwa [hfi x h], fun h => ?_⟩
      have e : g x = x := g.injective (hfi _ h)
      rwa [e] at h
    have hxj : x ∈ i' '' closedBall 0 1 ↔ g x ∈ j '' closedBall 0 1 := by
      rw [image_comp]
      exact (g.injective.mem_set_image (a := x)).symm
    have hxl : x ∈ ⋃ l, (g.symm ∘ S l) '' (Icc 0 1 ×ˢ {0}) ↔
        g x ∈ ⋃ l, S l '' (Icc 0 1 ×ˢ {0}) := by
      rw [mem_iUnion, mem_iUnion]
      exact exists_congr fun l => hmem x _ l
    rw [← preimage_union, union_sdiff_sdiff hUV hiU hjV, hcov, Set.sdiff_sdiff, union_comm,
      mem_preimage, Set.mem_sdiff, Set.mem_sdiff, mem_union, mem_union, mem_union, mem_union, hxK,
      hxi, hxj, hxl]
  · obtain ⟨y, hy, hyi⟩ := closure_sdiff_ball_inter hU hemb hiU
    exact ⟨y, by rwa [hcl, mem_preimage, hfi y hyi], hyi⟩
  · obtain ⟨_, hy, v, hv, rfl⟩ := closure_sdiff_ball_inter hV hj hjV
    exact ⟨i' v, by rwa [hcl], v, hv, rfl⟩

end FurtherProofs.ContactClass

end
