/-
The links of a slide are drawn upright in a thick region of the plane.
-/
import Canon.Lemmas.Manifold.CutCap
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.FurtherNotions.KirbySlide.SlideTube

/-!
# The standard form of a slide

A slide of framed links in an oriented three-manifold takes place in the product of a plane region
with an interval, and there both components before the slide, and both after it, may be turned into
upright bands over standard plane curves.

## Main results

* `FurtherNotions.KirbySlide.exists_isPiece_thick`: the product in which a slide takes place.
* `FurtherNotions.KirbySlide.IsPiece.exists_preservesAt`: its orientation.
* `FurtherNotions.KirbySlide.exists_slide`: the standard form of a slide.
-/

open Set Function TopologicalSpace Skein Skein.CircleBand FurtherNotions.RelativeHandlebody Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.KirbySlide

variable {w : ℝ}

/-- Estimates for the distances of a point from `0`, `3` and `-3`. -/
theorem norm_le_norm_sub_add_three (z : ℂ) :
    ‖z‖ ≤ ‖z - 3‖ + 3 ∧ ‖z‖ ≤ ‖z + 3‖ + 3 ∧ 6 ≤ ‖z - 3‖ + ‖z + 3‖ := by
  have h1 := norm_add_le (z - 3) 3
  have h2 := norm_sub_le (z + 3) 3
  have h3 := norm_sub_le (z + 3) (z - 3)
  rw [sub_add_cancel, Complex.norm_ofNat] at h1
  rw [add_sub_cancel_right, Complex.norm_ofNat] at h2
  rw [show z + 3 - (z - 3) = 6 by ring, Complex.norm_ofNat] at h3
  exact ⟨h1, h2, by linarith⟩

/-! ### The isotopies -/

/-- Upright bands over two parallels in the tube are isotopic. -/
theorem isIsotopicIn_tube {W : Opens ℂ} (hw : 0 < w) (hw1 : w < 1) {x x' : ℝ}
    (hW : ∀ y ∈ uIcc x x', ∀ s, curvedTube (s, y) ∈ W) :
    IsIsotopicIn (thick W) ((range fun s => curvedTube (s, x)) ×ˢ Icc (-w) w)
      ((range fun s => curvedTube (s, x')) ×ˢ Icc (-w) w) := by
  have h := isIsotopicIn_prod_Icc (W := W) hw hw1
    (c := fun u s => curvedTube (s, (1 - u) * x + u * x'))
    (contDiff_curvedTube.comp (contDiff_snd.prodMk (((contDiff_const.sub contDiff_fst).mul
      contDiff_const).add (contDiff_fst.mul contDiff_const)))) (fun u s => curvedTube_add_one _ _)
    (fun u _ s => ?_) (fun u _ s s' e => (curvedTube_inj e).2) fun u hu s => hW _ ?_ s
  · simpa using h
  · obtain ⟨v, v', hv, -, h⟩ := hasDerivAt_curvedTube s ((1 - u) * x + u * x')
    rw [hv.deriv]
    rintro rfl
    simp at h
  · rw [← segment_eq_uIcc]
    exact ⟨1 - u, u, by linarith [hu.2], hu.1, by ring, rfl⟩

/-- The line `x = 1 / 2` of the tube is the circle of radius `12 / 5` about `3`. -/
theorem range_curvedTube_half :
    (range fun s => curvedTube (s, 1 / 2)) = Metric.sphere 3 (12 / 5) := by
  have h := range_pencil (r := 1 / 2) (R := 12 / 5) (c := 3) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  rw [Complex.ofReal_ofNat] at h
  simp only [curvedTube_half]
  exact (neg_surjective.range_comp fun s => pencil ((1 / 2 : ℝ) * curve s)).trans h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M]

/-- A slide takes place in the product of an open disc with two holes and an interval. -/
theorem exists_isPiece_thick (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3)
    {L L' : FramedLink I M} (h : IsLinkSlide L L') :
    ∃ (P : ℂ × ℝ → M) (C : FramedLink I M) (ε : ℝ), 0 < ε ∧ ε < 1 / 2 ∧
      IsPiece P (thick (wideDisc ε)) C ∧
      (L : Set M) = (C : Set M) ∪ P '' (ring (-3) 1 ×ˢ {0} ∪ ring 3 1 ×ˢ {0}) ∧
      (L' : Set M) = (C : Set M) ∪ P '' (ring 0 6 ×ˢ {0} ∪ ring 3 1 ×ˢ {0}) := by
  obtain ⟨p, C, ε, hε, hε1, hp, hL, hL'⟩ := exists_isPiece h
  let K : Set ℂ := {z | ‖z‖ ≤ 7 + ε / 2 ∧ 1 - ε / 2 ≤ ‖z + 3‖ ∧ 1 - ε / 2 ≤ ‖z - 3‖}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) (7 + ε / 2)).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const (continuous_id.add continuous_const).norm).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)))
    fun z hz => mem_closedBall_zero_iff.2 hz.1
  obtain ⟨P, hP0, hP⟩ := hp.exists_thick (W := wideDisc (ε / 2)) o hE hK
    (fun z hz => ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
    fun z hz => ⟨hz.1.trans_lt (by linarith), (by linarith : 1 - ε < 1 - ε / 2).trans_le hz.2.1,
      (by linarith : 1 - ε < 1 - ε / 2).trans_le hz.2.2⟩
  have himage : ∀ S : Set ℂ, P '' (S ×ˢ {0}) = p '' S := fun S => by
    rw [prod_singleton, image_image]
    exact image_congr fun z _ => hP0 z
  exact ⟨P, C, ε / 2, by positivity, by linarith, hP, by
    rw [hL, ← union_prod, himage], by rw [hL', ← union_prod, himage]⟩

/-- The links of a slide over curves round the two holes. -/
theorem exists_curvedSlide (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3)
    {L L' : FramedLink I M} (h : IsLinkSlide L L') :
    ∃ (P : ℂ × ℝ → M) (C : FramedLink I M), IsPiece P (thick (wideDisc 0)) C ∧
      ∀ w ∈ Ioo (0 : ℝ) 1, ∃ L₀ L₀' : FramedLink I M, L.IsotopicB L₀ ∧ L'.IsotopicB L₀' ∧
        (L₀ : Set M) = (C : Set M) ∪
          P '' ((range curvedStrand ∪ range fun s => curvedTube (s, 0)) ×ˢ Icc (-w) w) ∧
        (L₀' : Set M) = (C : Set M) ∪
          P '' ((range curvedLoop ∪ range fun s => curvedTube (s, 0)) ×ˢ Icc (-w) w) := by
  obtain ⟨P, C, ε, hε, hε1, hP, hL, hL'⟩ := exists_isPiece_thick o hE h
  refine ⟨P, C, hP.mono (thick_mono (wideDisc_mono hε.le)), fun w hw => ?_⟩
  -- rings round one hole
  let R : ℂ → Opens ℂ := fun c => ⟨{z | 1 - ε < ‖z - c‖ ∧ ‖z - c‖ < 5 / 2},
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)⟩
  have hR : R 3 ≤ wideDisc ε ∧ R (-3) ≤ wideDisc ε := by
    constructor <;> rintro z ⟨h1, h2⟩ <;> obtain ⟨h3, h4, h5⟩ := norm_le_norm_sub_add_three z <;>
      [skip; rw [sub_neg_eq_add] at h1 h2] <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  have hring : ∀ c, IsIsotopicIn (thick (R c)) (ring c 1 ×ˢ {0})
      (Metric.sphere c (12 / 5) ×ˢ Icc (-w) w) := fun c => by
    have h := isIsotopicIn_ring_sphere (W := R c) (c := c) (δ := ε) hw.1 hw.2 one_pos one_lt_two hε
      fun z h1 h2 => ⟨h1, by linarith⟩
    rw [ring_eq, one_add_one_eq_two]
    refine IsIsotopicIn.trans h (isIsotopicIn_sphere hw.1 hw.2 (by norm_num) (by norm_num)
      fun z hz => ?_)
    rw [uIcc_of_le (by norm_num)] at hz
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hright : IsIsotopicIn (thick (R 3)) (ring 3 1 ×ˢ {0})
      ((range fun s => curvedTube (s, 0)) ×ˢ Icc (-w) w) := by
    refine (hring 3).trans ?_
    rw [← range_curvedTube_half]
    refine isIsotopicIn_tube hw.1 hw.2 fun y hy s => ?_
    rw [uIcc_of_ge (by norm_num)] at hy
    have h1 := (norm_curvedTube_sub_three (s, y)).2 hy.2
    have h2 := (curvedTube_mem_wideDisc (s, y)).2.2
    exact ⟨by linarith, by linarith⟩
  have hleft := hring (-3)
  rw [← range_curvedStrand] at hleft
  obtain ⟨L₀, hL₀, hLL₀⟩ := hP.exists_isotopicB_union (thick_mono hR.2) (thick_mono hR.1)
    (disjoint_thick (disjoint_left.2 fun z hz hz' => by
      have h1 := (norm_le_norm_sub_add_three z).2.2
      have h2 := hz.2
      have h3 := hz'.2
      rw [sub_neg_eq_add] at h2
      linarith)) hleft hright hL
  -- rings round both holes
  let O : Opens ℂ := ⟨{z | 11 / 2 < ‖z‖ ∧ ‖z‖ < 7 + ε}, (isOpen_lt continuous_const
    continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩
  have hO : O ≤ wideDisc ε := by
    rintro z ⟨h1, h2⟩
    obtain ⟨h3, h4, h5⟩ := norm_le_norm_sub_add_three z
    exact ⟨h2, by linarith, by linarith⟩
  have hout : IsIsotopicIn (thick O) (ring 0 6 ×ˢ {0})
      (Metric.sphere 0 (13 / 2) ×ˢ Icc (-w) w) := by
    have h := isIsotopicIn_ring_sphere (W := O) (c := 0) (ρ₁ := 6) (ρ₂ := 7) (δ := ε) hw.1 hw.2
      (by norm_num) (by norm_num) hε fun z h1 h2 => by
        rw [sub_zero] at h1 h2
        exact ⟨by linarith, h2⟩
    rw [ring_eq, show (6 : ℝ) + 1 = 7 by norm_num]
    convert h using 3
    norm_num
  obtain ⟨L₁, hL₁, hLL₁⟩ := hP.exists_isotopicB_union (thick_mono hO) (thick_mono hR.1)
    (disjoint_thick (disjoint_left.2 fun z hz hz' => by
      have h1 := (norm_le_norm_sub_add_three z).1
      have h2 := hz.1
      have h3 := hz'.2
      linarith)) hout hright hL'
  -- a circle that separates the two components after the slide
  obtain ⟨r, hr, hr'⟩ : ∃ r < (12 / 5 : ℝ), ∀ s, ‖curvedTube (s, 0) - 3‖ < r := by
    have hc : Continuous fun s => ‖curvedTube (s, 0) - 3‖ :=
      ((contDiff_curvedTube.continuous.comp (by fun_prop)).sub continuous_const).norm
    obtain ⟨s₀, -, h0⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ))
      hc.continuousOn
    obtain ⟨r, h1, h2⟩ := exists_between ((norm_curvedTube_sub_three (s₀, 0)).1 one_half_pos)
    refine ⟨r, h2, fun s => lt_of_le_of_lt ?_ h1⟩
    obtain ⟨t, ht, hst⟩ := Periodic.exists_mem_Ico₀ (f := fun s => ‖curvedTube (s, 0) - 3‖)
      (fun s => by simp only [curvedTube_add_one]) one_pos s
    exact hst.trans_le (h0 (Ico_subset_Icc_self ht))
  let O' : Opens ℂ := ⟨{z | ‖z‖ < 7 ∧ 2 < ‖z + 3‖ ∧ max 2 r < ‖z - 3‖},
    (isOpen_lt continuous_norm continuous_const).inter
      ((isOpen_lt continuous_const (continuous_id.add continuous_const).norm).inter
        (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm))⟩
  let R' : Opens ℂ := ⟨{z | 1 < ‖z - 3‖ ∧ ‖z - 3‖ < r},
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)⟩
  have hloop : IsIsotopicIn (thick O') (Metric.sphere 0 (13 / 2) ×ˢ Icc (-w) w)
      (range curvedLoop ×ˢ Icc (-w) w) :=
    (isIsotopicIn_sphere hw.1 hw.2 (by norm_num) (by norm_num : (0 : ℝ) < 27 / 5) fun z hz => by
      rw [uIcc_of_ge (by norm_num), sub_zero] at hz
      obtain ⟨h3, h4, h5⟩ := norm_le_norm_sub_add_three z
      exact ⟨by linarith [hz.2], by linarith [hz.1], max_lt (by linarith [hz.1])
        (by linarith [hz.1])⟩).trans
      (isIsotopicIn_curvedLoop (W := O') hw.1 hw.2 fun z h1 h2 h3 =>
        ⟨by linarith, by linarith, max_lt (by linarith) (by linarith)⟩).symm
  have hO' : O' ≤ wideDisc ε := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2.1],
    by linarith [(le_max_left 2 r).trans_lt hz.2.2]⟩
  have hR' : R' ≤ wideDisc ε := fun z hz => hR.1 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  obtain ⟨L₀', hL₀', hLL₀'⟩ := hP.exists_isotopicB_union (thick_mono hO') (thick_mono hR')
    (disjoint_thick (disjoint_left.2 fun z hz hz' =>
      ((le_max_right 2 r).trans_lt hz.2.2).not_gt hz'.2)) hloop
    (isIsotopicIn_tube hw.1 hw.2 (x := 0) (x' := 0) fun y hy s => by
      rw [uIcc_self, mem_singleton_iff] at hy
      subst hy
      have := (curvedTube_mem_wideDisc (s, 0)).2.2
      exact ⟨by linarith, hr' s⟩) hL₁
  exact ⟨L₀, L₀', hLL₀, hLL₁.trans _ _ _ hLL₀', by rw [hL₀, union_prod], by rw [hL₀', union_prod]⟩

/-! ### The orientation -/

omit [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- A piece over a connected set may be turned round so that it preserves the orientation. -/
theorem IsPiece.exists_preservesAt (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3)
    (v : _root_.Orientation ℝ (ℂ × ℝ) (Fin (finrank ℝ (ℂ × ℝ)))) {P : ℂ × ℝ → M} {W : Opens ℂ}
    {C : FramedLink I M} (hW : IsPreconnected (W : Set ℂ)) (h : IsPiece P (thick W) C) :
    ∃ Q, IsPiece Q (thick W) C ∧
      (∀ z ∈ thick W, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v).PreservesAt o Q z) ∧
      ∀ (S : Set ℂ) (w : ℝ), Q '' (S ×ˢ Icc (-w) w) = P '' (S ×ˢ Icc (-w) w) := by
  have hthick : IsPreconnected (thick W : Set (ℂ × ℝ)) := by
    have h1 := hW.prod (isPreconnected_Ioo (a := (-1 : ℝ)) (b := 1))
    convert h1 using 1
    ext x
    exact mem_thick.trans (and_congr_right fun _ => abs_lt)
  have hat : ∀ z ∈ thick W, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) I 1 P z := fun z hz =>
    (h.contMDiffOn.contMDiffAt ((thick W).isOpen.mem_nhds hz)).of_le (by simp)
  have hfr : finrank ℝ (ℂ × ℝ) = finrank ℝ E := by
    rw [hE, finrank_prod, Complex.finrank_real_complex, finrank_self]
  have hbij : ∀ z ∈ thick W, Bijective (mfderiv 𝓘(ℝ, ℂ × ℝ) I P z) := fun z hz => by
    let D : (ℂ × ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ × ℝ) I P z
    have hD : Injective D := h.injective_mfderiv z hz
    exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (D : (ℂ × ℝ) →ₗ[ℝ] E)) hfr).1 hD⟩
  obtain hemp | ⟨z₀, hz₀⟩ := (thick W : Set (ℂ × ℝ)).eq_empty_or_nonempty
  · exact ⟨P, h, fun z hz => ((eq_empty_iff_forall_notMem.1 hemp) z hz).elim, fun _ _ => rfl⟩
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v) o
    (hbij z₀ hz₀) with h0 | h0
  · exact ⟨P, h, fun z hz => h0.of_isPreconnected hthick hat hbij hz₀ hz, fun _ _ => rfl⟩
  let A : (ℂ × ℝ) →L[ℝ] ℂ × ℝ :=
    (ContinuousLinearMap.id ℝ ℂ).prodMap (-ContinuousLinearMap.id ℝ ℝ)
  have hA : ∀ z : ℂ × ℝ, A z = (z.1, -z.2) := fun z => rfl
  have hinv : ∀ z, A (A z) = z := fun z => by rw [hA, hA, neg_neg]
  have hm : MapsTo A (thick W) (thick W) := fun z hz => by
    obtain ⟨h1, h2⟩ := mem_thick.1 hz
    exact mem_thick.2 ⟨h1, by rwa [hA, abs_neg]⟩
  have hdet : LinearMap.det (A : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) < 0 := by
    have e : (A : (ℂ × ℝ) →ₗ[ℝ] ℂ × ℝ) = LinearMap.prodMap LinearMap.id (-LinearMap.id) := rfl
    rw [e, LinearMap.det_prodMap, LinearMap.det_id, one_mul]
    simp
  refine ⟨P ∘ A, h.comp A.contDiff.contDiffOn (fun z _ => ?_) (LeftInverse.injective hinv).injOn hm,
    fun z hz => ?_, fun S w => ?_⟩
  · rw [A.fderiv]
    exact LeftInverse.injective hinv
  · refine Manifold.Orientation.PreservesAt.comp
      (h0.of_isPreconnected hthick hat hbij hz₀ (hm hz)).of_neg_right
      (Manifold.Orientation.preservesAt_neg_of_det_mfderiv_neg rfl rfl
        (mfderiv_eq_fderiv.trans A.fderiv) hdet) ((hat _ (hm hz)).mdifferentiableAt (by simp))
      A.differentiableAt.mdifferentiableAt
  · rw [image_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨y, ⟨h1, h2, h3⟩, rfl⟩
      exact ⟨h1, neg_le_neg h3, neg_le.1 h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨A z, ⟨h1, neg_le_neg h3, neg_le.1 h2⟩, hinv z⟩

/-! ### The standard form -/

/-- The disc with two holes is connected. -/
theorem isPreconnected_wideDisc : IsPreconnected (wideDisc 0 : Set ℂ) := by
  have hA := Manifold.isPreconnected_norm_sub_mem_Ioo (E := ℂ) (by simp) 0 (a := 5) (b := 7)
    (by norm_num)
  simp only [sub_zero] at hA
  have hAw : {z : ℂ | 5 < ‖z‖ ∧ ‖z‖ < 7} ⊆ wideDisc 0 := fun z hz => by
    obtain ⟨h3, h4, h5⟩ := norm_le_norm_sub_add_three z
    exact ⟨by linarith [hz.2], by linarith [hz.1], by linarith [hz.1]⟩
  refine isPreconnected_of_forall (6 : ℂ) fun z hz => ?_
  obtain ⟨e, he, hez⟩ : ∃ e : ℝ, e ^ 2 = 1 ∧ 0 ≤ e * z.im := by
    rcases le_total 0 z.im with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  let f : ℝ → ℂ := fun t => z + (t * e : ℝ) * Complex.I
  have hf : Continuous f := by fun_prop
  have hn : ∀ c t : ℝ, ‖f t - c‖ ^ 2 = (z.re - c) ^ 2 + z.im ^ 2 + 2 * t * (e * z.im) + t ^ 2 :=
    fun c t => by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [f]
      linear_combination t ^ 2 * he
  have hmono : ∀ (c : ℝ) {t t' : ℝ}, 0 ≤ t → t ≤ t' → ‖f t - c‖ ≤ ‖f t' - c‖ := by
    intro c t t' h0 h
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hn, hn]
    nlinarith
  have h0 : f 0 = z := by simp [f]
  rcases lt_or_ge 5 ‖z‖ with h | h
  · exact ⟨_, hAw, by constructor <;> norm_num, ⟨h, by linarith [hz.1]⟩, hA⟩
  obtain ⟨t, ht, ht'⟩ := intermediate_value_Icc (a := 0) (b := 6) (by norm_num) hf.norm.continuousOn
    (show (6 : ℝ) ∈ Icc ‖f 0‖ ‖f 6‖ from ⟨by rw [h0]; linarith, by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have h1 := hn 0 6
      rw [Complex.ofReal_zero, sub_zero] at h1
      rw [h1]
      nlinarith⟩)
  have hft : f t ∈ {z : ℂ | 5 < ‖z‖ ∧ ‖z‖ < 7} :=
    ⟨lt_of_lt_of_eq (by norm_num) ht'.symm, ht'.trans_lt (by norm_num)⟩
  refine ⟨{z : ℂ | 5 < ‖z‖ ∧ ‖z‖ < 7} ∪ f '' Icc 0 t, union_subset hAw ?_,
    Or.inl (by constructor <;> norm_num), Or.inr ⟨0, left_mem_Icc.2 ht.1, h0⟩,
    hA.union (f t) hft ⟨t, right_mem_Icc.2 ht.1, rfl⟩
      (isPreconnected_Icc.image f hf.continuousOn)⟩
  rintro _ ⟨u, hu, rfl⟩
  have k0 := hmono 0 hu.1 hu.2
  have k1 := hmono 3 le_rfl hu.1
  have k2 := hmono (-3) le_rfl hu.1
  rw [Complex.ofReal_zero, sub_zero, sub_zero] at k0
  rw [h0, Complex.ofReal_ofNat] at k1
  rw [h0, Complex.ofReal_neg, Complex.ofReal_ofNat, sub_neg_eq_add, sub_neg_eq_add] at k2
  exact ⟨by linarith [hft.2], hz.2.1.trans_le k2, hz.2.2.trans_le k1⟩

/-- The region of the plane in which a slide takes place is connected. -/
theorem isPreconnected_slideRegion : IsPreconnected (slideRegion : Set ℂ) := by
  have h := isPreconnected_wideDisc.image boxCoord contDiff_boxCoord.continuous.continuousOn
  convert h using 1
  ext z
  exact ⟨fun hz => ⟨_, hz, boxCoord_boxChart z⟩, fun ⟨y, hy, e⟩ => e ▸ boxCoord_mem hy⟩

/-- **The standard form of a slide.**  In an oriented three-manifold a slide takes place in the
product of a plane region and an interval, embedded with the given orientation.  Up to isotopy the
two links have there the upright bands over two closed curves: the circle `x = 0` of the tube, and
the strand before or after the slide. -/
theorem exists_slide (o : Manifold.Orientation I M) (hE : finrank ℝ E = 3)
    (v : _root_.Orientation ℝ (ℂ × ℝ) (Fin (finrank ℝ (ℂ × ℝ)))) {L L' : FramedLink I M}
    (h : IsLinkSlide L L') :
    ∃ (P : ℂ × ℝ → M) (C : FramedLink I M), IsPiece P (thick slideRegion) C ∧
      (∀ z ∈ thick slideRegion, (Manifold.Orientation.ofModel 𝓘(ℝ, ℂ × ℝ) v).PreservesAt o P z) ∧
      ∀ w ∈ Ioo (0 : ℝ) 1, ∃ L₀ L₀' : FramedLink I M, L.IsotopicB L₀ ∧ L'.IsotopicB L₀' ∧
        (L₀ : Set M) = (C : Set M) ∪
          P '' ((range slideStrand ∪ range fun s => slideTube (s, 0)) ×ˢ Icc (-w) w) ∧
        (L₀' : Set M) = (C : Set M) ∪
          P '' ((range slideLoop ∪ range fun s => slideTube (s, 0)) ×ˢ Icc (-w) w) := by
  obtain ⟨P, C, hP, hw⟩ := exists_curvedSlide o hE h
  have hP' : IsPiece (P ∘ Prod.map boxChart id) (thick slideRegion) C := by
    refine hP.comp (contDiff_boxChart.prodMap contDiff_id).contDiffOn (fun z _ => ?_)
      ((LeftInverse.injective boxCoord_boxChart).prodMap injective_id).injOn fun z hz => ?_
    · have h1 := fderiv_comp z
        ((contDiff_boxCoord.prodMap contDiff_id).differentiable (by simp) (Prod.map boxChart id z))
        ((contDiff_boxChart.prodMap (contDiff_id (E := ℝ))).differentiable (by simp) z)
      rw [Prod.map_comp_map, show boxCoord ∘ boxChart = id from funext boxCoord_boxChart, id_comp,
        Prod.map_id, fderiv_id] at h1
      refine Injective.of_comp (f := fderiv ℝ (Prod.map boxCoord id) (Prod.map boxChart id z)) ?_
      rw [← ContinuousLinearMap.coe_comp, ← h1]
      exact injective_id
    · exact mem_thick.2 (mem_thick.1 hz)
  obtain ⟨Q, hQ, hQo, hQS⟩ := hP'.exists_preservesAt o hE v isPreconnected_slideRegion
  have hS : ∀ (w : ℝ) (S : Set ℂ), Q '' ((boxCoord '' S) ×ˢ Icc (-w) w) = P '' (S ×ˢ Icc (-w) w) :=
    fun w S => by
      rw [hQS, image_comp]
      congr 1
      have h1 := prodMap_image_prod boxChart id (boxCoord '' S) (Icc (-w) w)
      rw [h1, image_id, ← image_comp, show boxChart ∘ boxCoord = id from funext boxChart_boxCoord,
        image_id]
  refine ⟨Q, C, hQ, hQo, fun w h => ?_⟩
  obtain ⟨L₀, L₀', h1, h2, h3, h4⟩ := hw w h
  refine ⟨L₀, L₀', h1, h2, ?_, ?_⟩
  · rw [h3, ← hS, image_union, ← range_comp, ← range_comp]
    rfl
  · rw [h4, ← hS, image_union, ← range_comp, ← range_comp]
    rfl

end FurtherNotions.KirbySlide

end
