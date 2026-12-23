/-
Heights on the two sides of a sum along a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Pasting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TubeSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Sides

/-!
# Heights on a sum along a circle

A sum of a cylinder and a closed four-manifold along a thin tube about a circle is cut at a distance
from the circle.  The smooth heights in this file are negative on the side of the cylinder and
positive on the other side, and between the sides they increase with the distance from the circle.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.exists_height`: a height on a manifold with a flat tube.
* `FurtherProofs.InstantonKnot.CircleSum.exists_heights`: heights on the sum and on its two sides.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A smooth function on three-space which increases with the distance from the origin. -/
theorem exists_radialHeight {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, ‖y‖ ≤ r → g y = -2) ∧
      (∀ y, R ≤ ‖y‖ → g y = 2) ∧ ∀ t, -2 < t → t ≤ 2 → ∃ s, r < s ∧ s ≤ R ∧
        ∀ y, g y < t ↔ ‖y‖ < s := by
  have h0 : 0 < R ^ 2 - r ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hR hr two_ne_zero)
  let φ (u : ℝ) : ℝ := 4 * Real.smoothTransition ((u - r ^ 2) / (R ^ 2 - r ^ 2)) - 2
  have hφ : ContDiff ℝ ∞ φ := (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))).sub contDiff_const
  have hφm : Monotone φ := fun u v h => sub_le_sub_right (mul_le_mul_of_nonneg_left
    (Real.smoothTransition.monotone (by gcongr)) zero_le_four) _
  have h1 {u : ℝ} (hu : u ≤ r ^ 2) : φ u = -2 := by
    have h1 : (u - r ^ 2) / (R ^ 2 - r ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hu) h0.le
    simp [φ, Real.smoothTransition.zero_of_nonpos h1]
  have h2 {u : ℝ} (hu : R ^ 2 ≤ u) : φ u = 2 := by
    have h1 : 1 ≤ (u - r ^ 2) / (R ^ 2 - r ^ 2) := (one_le_div h0).2 (sub_le_sub_right hu _)
    norm_num [φ, Real.smoothTransition.one_of_one_le h1]
  refine ⟨fun y => φ (‖y‖ ^ 2), hφ.comp (contDiff_norm_sq ℝ), fun y hy => h1 (by gcongr),
    fun y hy => h2 (pow_le_pow_left₀ (hr.trans hR.le) hy 2), fun t ht ht' => ?_⟩
  have h3 {u : ℝ} (hu : t ≤ φ u) : r ^ 2 < u := not_le.1 fun h => (ht.trans_le hu).ne (h1 h).symm
  obtain ⟨u, hu, hu'⟩ : ∃ u, IsLeast {u | t ≤ φ u} u := ⟨_, (isClosed_le continuous_const
    hφ.continuous).isLeast_csInf ⟨R ^ 2, ht'.trans_eq (h2 le_rfl).symm⟩
      ⟨r ^ 2, fun u hu => (h3 hu).le⟩⟩
  refine ⟨√u, Real.lt_sqrt_of_sq_lt (h3 hu), (Real.sqrt_le_left (hr.trans hR.le)).2
    (hu' (ht'.trans_eq (h2 le_rfl).symm)), fun y => ?_⟩
  rw [Real.lt_sqrt (norm_nonneg y)]
  exact ⟨fun h => not_le.1 fun h4 => h.not_ge (hu.trans (hφm h4)),
    fun h => not_le.1 fun h4 => h.not_ge (hu' h4)⟩

/-- **A smooth height** which increases with the distance from the axis of a flat tube. -/
theorem FlatTube.exists_height {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {T : MetricFrame I M 4} {ℓ c ρ r R : ℝ} (U : FlatTube T ℓ c (-1) ρ) (hℓ : 0 < ℓ) (hr : 0 ≤ r)
    (hR : r < R) (hρ : R < ρ) :
    ∃ h : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ h ∧ (∀ x ∈ U.core r, h x = -2) ∧
      (∀ x ∉ U.map '' {v | ‖v.2‖ < R}, h x = 2) ∧ 0 ∈ range h ∧
        ∀ t, -2 < t → t ≤ 2 → ∃ s, r < s ∧ s ≤ R ∧ ∀ x, h x < t ↔ x ∈ U.map '' {v | ‖v.2‖ < s} := by
  classical
  obtain ⟨g, hg, hgr, hgR, hgt⟩ := exists_radialHeight hr hR
  have hD {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : ‖v.2‖ < ρ) : v ∈ tubeDomain (-1) ρ :=
    ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv⟩
  let h (x : M) : ℝ := if x ∈ U.core R then g (U.coord x).2 else 2
  have h1 {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : ‖v.2‖ < ρ) : h (U.map v) = g v.2 := by
    by_cases h1 : ‖v.2‖ ≤ R
    · have h2 : U.map v ∈ U.core R := ⟨v, h1, rfl⟩
      exact (if_pos h2).trans (congrArg g (U.coord_map_snd (hD hv)))
    · rw [hgR _ (not_le.1 h1).le]
      exact if_neg fun h2 => h1 ((U.map_mem_core_iff neg_one_lt_zero hρ (hD hv)).1 h2)
  have h2 (x : M) (hx : x ∉ U.map '' {v | ‖v.2‖ < R}) : h x = 2 := by
    by_cases h2 : x ∈ U.core R
    · obtain ⟨v, hv, rfl⟩ := h2
      exact (h1 (lt_of_le_of_lt hv hρ)).trans (hgR _ (not_lt.1 fun h3 => hx ⟨v, h3, rfl⟩))
    · exact if_neg h2
  refine ⟨h, fun x => ?_, ?_, h2, ?_, fun t ht ht' => ?_⟩
  · by_cases hx : x ∈ U.core R
    · obtain ⟨v, hv, rfl⟩ := hx
      have hv' := hD (lt_of_le_of_lt hv hρ)
      refine U.contMDiffAt_of_comp_map hℓ hv' (ContDiffAt.congr_of_eventuallyEq (f := g ∘ Prod.snd)
        (hg.comp contDiff_snd).contDiffAt ?_)
      filter_upwards [(isOpen_tubeDomain _ _).mem_nhds hv'] with w hw using h1 hw.2
    · refine (contMDiffAt_const (c := 2)).congr_of_eventuallyEq ?_
      filter_upwards [(U.isCompact_core hℓ neg_one_lt_zero hρ).isClosed.isOpen_compl.mem_nhds hx]
        with y hy using if_neg hy
  · rintro _ ⟨v, hv, rfl⟩
    exact (h1 ((lt_of_le_of_lt hv hR).trans hρ)).trans (hgr _ hv)
  · obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hg.continuous (c := 0)
      ⟨0, by rw [hgr _ (by simpa using hr)]; norm_num⟩
      ⟨EuclideanSpace.single 0 R, by rw [hgR _ (by simpa using le_abs_self R)]; norm_num⟩
    refine ⟨U.map (0, y), (h1 (v := (0, y)) ((not_le.1 fun h3 => ?_).trans hρ)).trans hy⟩
    linarith [hgR y h3]
  · obtain ⟨s, hs, hsR, hsg⟩ := hgt t ht ht'
    refine ⟨s, hs, hsR, fun x => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨v, hv, rfl⟩ : x ∈ U.map '' {v | ‖v.2‖ < R} :=
        not_not.1 fun h3 => (hx.trans_le ht').ne (h2 x h3)
      exact ⟨v, (hsg _).1 ((h1 (lt_trans hv hρ)).symm.trans_lt hx), rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact (h1 ((lt_of_lt_of_le hv hsR).trans hρ)).trans_lt ((hsg _).2 hv)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : Type*} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [IsManifold (𝓡 4) ∞ L] {T' : MetricFrame (𝓡 4) L 4} {ℓ c ρ r : ℝ} {U : FlatTube T' ℓ c (-1) ρ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Heights on a sum along a circle and on its two sides**, which agree. -/
theorem CircleSum.exists_heights [T2Space M] [CompactSpace L] [T2Space L] [ConnectedSpace Y]
    (S : CircleSum Y L M U.map ℓ) (hℓ : 0 < ℓ) (hc : c ≠ 0) (hρ : S.radius 1 < ρ)
    (ho : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) I ∞ S.outer S.outer.source)
    (hi : ContMDiffOn I (𝓡 4) ∞ S.inner.symm S.inner.target)
    (hr : S.radius 0 ≤ r) (hr' : r < S.radius 1) :
    ∃ (h₁ : M → ℝ) (h₃ : ℝ × Y → ℝ) (h₄ : L → ℝ) (lower : OpenPartialHomeomorph M (ℝ × Y))
      (upper : OpenPartialHomeomorph M L) (s : ℝ),
      (ContMDiff I 𝓘(ℝ) ∞ h₁ ∧ ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ h₃ ∧
        ContMDiff (𝓡 4) 𝓘(ℝ) ∞ h₄) ∧
      (IsLowerPart lower h₁ h₃ ∧ EqOn lower.symm S.outer lower.target) ∧
      (IsLowerPart upper (fun x => -h₁ x) (fun x => -h₄ x) ∧
        EqOn upper.symm S.inner upper.target) ∧
      ({q | h₃ q < 1} ⊆ S.outside (S.radius 1) ∧ {p | -1 ≤ h₄ p} ⊆ (U.core r)ᶜ) ∧
      (IsCompact {q | -(1 / 2) ≤ h₃ q} ∧ (∃ x, |h₁ x| < 1) ∧ IsPreconnected {q | h₃ q < 0} ∧
        ∀ q ∉ tubeBox S.tube (S.size 2), h₃ q = -2) ∧
      s < S.radius 1 ∧ ∀ p, h₄ p < 1 ↔ p ∈ U.map '' {v | ‖v.2‖ < s} := by
  classical
  obtain ⟨a, hra, ha⟩ := exists_between hr'
  obtain ⟨b, hab, hb⟩ := exists_between ha
  have hr0 : 0 < r := S.radius_pos.trans_le hr
  obtain ⟨h₄, hs₄, hlow, hhigh, ⟨p₀, hp₀⟩, hlt⟩ :=
    U.exists_height hℓ (hr0.trans hra).le hab (hb.trans hρ)
  have hhigh' (p : L) (hp : p ∉ U.map '' {v | ‖v.2‖ < S.radius 1}) : h₄ p = 2 :=
    hhigh p fun h => hp (image_mono (fun v hv => lt_trans hv hb) h)
  have hsource {p : L} (hp : -2 < h₄ p) : p ∈ S.inner.source := by
    rw [S.source_inner]
    exact fun h => hp.ne' (hlow p (U.core_mono (hr.trans hra.le) h))
  let h₁ (x : M) : ℝ := if x ∈ S.inner.target then h₄ (S.inner.symm x) else -2
  let h₃ (q : ℝ × Y) : ℝ := if q ∈ S.outer.source then h₁ (S.outer q) else 2
  have e₁ {p : L} (hp : p ∈ S.inner.source) : h₁ (S.inner p) = h₄ p :=
    (if_pos (S.inner.map_source hp)).trans (congrArg h₄ (S.inner.left_inv hp))
  have e₃ {q : ℝ × Y} (hq : q ∈ S.outer.source) : h₃ q = h₁ (S.outer q) := if_pos hq
  have hinner {x : M} (hx : -2 < h₁ x) : x ∈ S.inner.target := not_not.1 fun h => hx.ne' (if_neg h)
  have hout {q : ℝ × Y} (hq : q ∉ S.outside (S.radius 1)) : h₃ q = 2 := by
    by_cases hqs : q ∈ S.outer.source
    · obtain ⟨p, hp, h⟩ := not_not.1 fun h => hq ⟨hqs, h⟩
      rw [e₃ hqs, ← h, e₁ (compl_subset_source_inner (hr.trans_lt hr') hp), hhigh' p hp]
    · exact if_neg hqs
  have hbox {q : ℝ × Y} (hq : q ∉ tubeBox S.tube (S.size 2)) : h₃ q = -2 :=
    (e₃ (mem_source_outer fun h => hq (tubeBox_mono (S.strictMono_size.monotone (Fin.zero_le _))
      h))).trans (if_neg (S.outer_notMem hq))
  have houter {x : M} (hx : h₁ x < 2) : x ∈ S.outer.target := by
    rcases S.exists_eq x with ⟨q, hq, rfl⟩ | ⟨p, hp, rfl⟩
    · exact S.outer.map_source (mem_source_outer fun h => hq (tubeBox_mono
        (S.strictMono_size.monotone (Fin.zero_le _)) h))
    · have h1 : h₄ p = 2 := hhigh' p fun ⟨v, hv, h⟩ => hp ⟨v, (show ‖v.2‖ < _ from hv).le, h⟩
      exact absurd ((e₁ (hsource (by rw [h1]; norm_num))).trans h1) hx.ne
  have ha0 := hr.trans_lt hra
  have hs₁ : ContMDiff I 𝓘(ℝ) ∞ h₁ := fun x => by
    by_cases hx : x ∈ S.inner.target
    · have h1 := (hs₄ _).comp x (hi.contMDiffAt (S.inner.open_target.mem_nhds hx))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [S.inner.open_target.mem_nhds hx] with y hy using if_pos hy
    · have h1 : IsClosed (S.inner '' (U.map '' {v | ‖v.2‖ < a})ᶜ) :=
        ((U.isOpen_image hc (isOpen_lt continuous_snd.norm continuous_const) fun v hv =>
          ⟨neg_one_lt_zero.trans_le (norm_nonneg _), (lt_trans hv ha).trans hρ⟩).isClosed_compl
            |>.isCompact.image_of_continuousOn (S.inner.continuousOn.mono
              (compl_subset_source_inner ha0))).isClosed
      refine (contMDiffAt_const (c := -2)).congr_of_eventuallyEq ?_
      filter_upwards [h1.isOpen_compl.mem_nhds fun ⟨p, hp, h⟩ =>
        hx (h ▸ S.inner.map_source (compl_subset_source_inner ha0 hp))] with y hy
      by_cases hyt : y ∈ S.inner.target
      · refine (if_pos hyt).trans (hlow _ ?_)
        obtain ⟨v, hv, h⟩ : S.inner.symm y ∈ U.map '' {v | ‖v.2‖ < a} :=
          not_not.1 fun h => hy ⟨_, h, S.inner.right_inv hyt⟩
        exact ⟨v, (show ‖v.2‖ < _ from hv).le, h⟩
      · exact if_neg hyt
  have hs₃ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ h₃ := fun q => by
    by_cases hq : q ∈ S.outer.source
    · have h1 := (hs₁ _).comp q (ho.contMDiffAt (S.outer.open_source.mem_nhds hq))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [S.outer.open_source.mem_nhds hq] with y hy using if_pos hy
    · refine (contMDiffAt_const (c := 2)).congr_of_eventuallyEq ?_
      have h1 : q ∈ tubeBox S.tube (S.size 0) := not_not.1 fun h => hq (mem_source_outer h)
      filter_upwards [mem_interior_iff_mem_nhds.1 (S.isTube.tubeBox_subset_interior
        (S.strictMono_size (by decide : (0 : Fin 3) < 1)) h1)] with y hy
        using hout (tubeBox_subset_compl_outside le_rfl hy)
  obtain ⟨s, hs, hsb, hps⟩ := hlt 1 (by norm_num) (by norm_num)
  obtain ⟨s₀, hs₀, hsb₀, hps₀⟩ := hlt 0 (by norm_num) (by norm_num)
  have hout' {q : ℝ × Y} (hq : h₃ q < 2) : q ∈ S.outside (S.radius 1) :=
    not_not.1 fun h => hq.ne (hout h)
  have h1 : {q | h₃ q < 0} = S.outside s₀ := by
    ext q
    refine ⟨fun hq => ?_, fun hq => ?_⟩
    · have hqs := (hout' (lt_trans hq two_pos)).1
      refine ⟨hqs, fun ⟨p, hp, h⟩ => hp ((hps₀ p).1 ?_)⟩
      rw [← e₁ (compl_subset_source_inner (ha0.trans hs₀) hp), h, ← e₃ hqs]
      exact hq
    · refine (e₃ hq.1).trans_lt (not_le.1 fun h => ?_)
      have ht : S.outer q ∈ S.inner.target := hinner (by linarith)
      refine hq.2 ⟨_, fun h1 => h.not_gt ?_, S.inner.right_inv ht⟩
      exact (if_pos ht).trans_lt ((hps₀ _).2 h1)
  refine ⟨h₁, h₃, h₄, S.outer.symm.restrOpen {x | h₁ x < 1} (isOpen_lt hs₁.continuous
    continuous_const), S.inner.symm.restrOpen {x | -h₁ x < 1} (isOpen_lt hs₁.continuous.neg
    continuous_const), s, ⟨hs₁, hs₃, hs₄⟩, ⟨⟨?_, ?_, fun x hx => ?_⟩, fun x _ => rfl⟩,
    ⟨⟨?_, ?_, fun x hx => ?_⟩, fun x _ => rfl⟩, ⟨fun q hq => hout' (lt_trans hq one_lt_two),
      fun p hp h => ?_⟩, ⟨?_, ⟨S.inner p₀, ?_⟩, ?_, fun q hq => hbox hq⟩, hsb.trans_lt hb, hps⟩
  · exact inter_eq_right.2 fun x hx => houter (lt_trans hx one_lt_two)
  · ext q
    refine ⟨fun h => (e₃ h.1).trans_lt h.2, fun h => ?_⟩
    have hq := (hout' (lt_trans h one_lt_two)).1
    exact ⟨hq, (e₃ hq).symm.trans_lt h⟩
  · have hx' := houter (hx.trans one_lt_two)
    exact (e₃ (S.outer.map_target hx')).trans (congrArg h₁ (S.outer.right_inv hx'))
  · exact inter_eq_right.2 fun x (hx : -h₁ x < 1) => hinner (by linarith)
  · ext p
    refine ⟨fun h => (congrArg Neg.neg (e₁ h.1)).symm.trans_lt h.2, fun (h : -h₄ p < 1) => ?_⟩
    have hp := hsource (p := p) (by linarith)
    exact ⟨hp, (congrArg Neg.neg (e₁ hp)).trans_lt h⟩
  · exact congrArg Neg.neg (if_pos (hinner (by linarith))).symm
  · have h2 : -1 ≤ h₄ p := hp
    linarith [hlow p (U.core_mono hra.le h)]
  · refine (S.isTube.isCompact_tubeBox (S.size 2)).of_isClosed_subset (isClosed_le continuous_const
      hs₃.continuous) fun q (hq : -(1 / 2) ≤ h₃ q) => not_not.1 fun h => ?_
    linarith [hbox h]
  · rw [e₁ (hsource (by rw [hp₀]; norm_num)), hp₀, abs_zero]
    exact one_pos
  · rw [h1]
    exact isPreconnected_outside hℓ hc hρ (hr.trans hra.le) hs₀ (hsb₀.trans_lt hb)

end FurtherProofs.InstantonKnot
