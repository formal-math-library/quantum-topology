/-
The strands on a standing 1-handle are moved to other places.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.PlaneIsotopy.AxisScaling
import Canon.Lemmas.FurtherNotions.KirbySteps.BallMotion
import Canon.Lemmas.FurtherNotions.KirbySteps.Push

/-!
# Strands on a 1-handle are moved aside

The strands of a framed link that run through a standing 1-handle may run through it at any places,
in the same order: an isotopy moves them aside, all the way through the handle, and above some
height over the feet nothing is moved.

## Main results

* `FurtherNotions.RelativeHandlebody.exists_isSupportedFamily_lerp`: maps of the line, cut off in a
  space of parameters.
* `FurtherNotions.RelativeHandlebody.exists_respaced`: the isotopy.
-/

open Set Function Manifold Metric Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Increasing maps with parameters -/

section Lerp

variable {θ : ℝ → ℝ} {x w : ℝ}

/-- Between the identity and an increasing map with compact support all maps are bijective. -/
theorem bijective_lerp (hθ : ContDiff ℝ ∞ θ) (hpos : ∀ x, 0 < deriv θ x) {K : Set ℝ}
    (hK : IsCompact K) (hid : ∀ x ∉ K, θ x = x) (hw : w ∈ Icc (0 : ℝ) 1) :
    Bijective fun x => x + w * (θ x - x) := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
  refine ⟨(PlaneIsotopy.strictMono_add_mul_sub hθ hpos hw.1 hw.2).injective,
    PlaneIsotopy.surjective_add_mul_sub hθ (ρ := r) (fun x hx => hid x fun h => ?_) w⟩
  exact (mem_ball_zero_iff.1 (hr h)).not_ge hx

/-- **Maps of the line with parameters.**  An increasing map `θ` of the line with compact support is
used to the extent `v`, which depends on two other coordinates. -/
theorem exists_isSupportedFamily_lerp (hθ : ContDiff ℝ ∞ θ) (hpos : ∀ x, 0 < deriv θ x)
    {K : Set ℝ} (hK : IsCompact K) (hid : ∀ x ∉ K, θ x = x) {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hv1 : ∀ q, v q ∈ Icc (0 : ℝ) 1) {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hv0 : ∀ q ∉ C, v q = 0)
    {O : Set ((ℝ × ℝ) × ℝ)} (hO : ∀ x ∈ K, ∀ q ∈ C, ((x, q.1), q.2) ∈ O) :
    ∃ Φ : ℝ → (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ, IsSupportedFamily O Φ ∧
      ∀ q, Φ 1 q = ((q.1.1 + v (q.1.2, q.2) * (θ q.1.1 - q.1.1), q.1.2), q.2) := by
  let σ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hw : ∀ s q, σ s * v q ∈ Icc (0 : ℝ) 1 := fun s q =>
    ⟨mul_nonneg (hσ s).1 (hv1 q).1, mul_le_one₀ (hσ s).2 (hv1 q).1 (hv1 q).2⟩
  let g : ℝ × (ℝ × ℝ) × ℝ → ℝ := fun p =>
    σ p.1 * v (p.2.1.2, p.2.2) * (θ p.2.1.1 - p.2.1.1)
  have hx : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) × ℝ => p.2.1.1 := contDiff_snd.fst.fst
  have hg : ContDiff ℝ ∞ g :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
      (hv.comp (contDiff_snd.fst.snd.prodMk contDiff_snd.snd))).mul ((hθ.comp hx).sub hx)
  let F : ℝ × (ℝ × ℝ) × ℝ → ℝ × (ℝ × ℝ) × ℝ := fun p => p + (0, (g p, 0), 0)
  have hF : ContDiff ℝ ∞ F := contDiff_id.add
    (contDiff_const.prodMk ((hg.prodMk contDiff_const).prodMk contDiff_const))
  have hFe : ∀ s x y t, F (s, (x, y), t) = (s, (x + σ s * v (y, t) * (θ x - x), y), t) :=
    fun s x y t => by simp [F, g]
  have hb := fun s q => bijective_lerp hθ hpos hK hid (hw s q)
  have hFb : Bijective F := by
    constructor
    · rintro ⟨s, ⟨x, y⟩, t⟩ ⟨s', ⟨x', y'⟩, t'⟩ h
      rw [hFe, hFe] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, ⟨h, rfl⟩, rfl⟩ := h
      rw [(hb _ _).1 h]
    · rintro ⟨s, ⟨u, y⟩, t⟩
      obtain ⟨x, hx⟩ := (hb s (y, t)).2 u
      exact ⟨(s, (x, y), t), (hFe s x y t).trans (by rw [← hx])⟩
  have hFd : ∀ p, Bijective (fderiv ℝ F p) := by
    rintro ⟨s, ⟨x, y⟩, t⟩
    have hgd := (hg.differentiable (by simp) (s, (x, y), t)).hasFDerivAt
    have hd := (hasFDerivAt_id (𝕜 := ℝ) (s, (x, y), t)).add
      ((hasFDerivAt_const (0 : ℝ) (s, (x, y), t)).prodMk
        ((hgd.prodMk (hasFDerivAt_const (0 : ℝ) (s, (x, y), t))).prodMk
          (hasFDerivAt_const (0 : ℝ) (s, (x, y), t))))
    have hline : HasDerivAt (fun x : ℝ => (s, (x, y), t)) (0, (1, 0), 0) x :=
      (hasDerivAt_const x s).prodMk (((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)).prodMk
        (hasDerivAt_const x t))
    have h1 : HasDerivAt (fun x => σ s * v (y, t) * (θ x - x))
        (σ s * v (y, t) * (deriv θ x - 1)) x :=
      (((hθ.differentiable (by simp)) x).hasDerivAt.sub (hasDerivAt_id' x)).const_mul _
    have h0 := hgd.comp_hasDerivAt x hline
    have h2 := h0.unique h1
    have hinj : Injective (fderiv ℝ F (s, (x, y), t)) := by
      rw [show fderiv ℝ F (s, (x, y), t) = _ from hd.fderiv, injective_iff_map_eq_zero]
      rintro ⟨a, ⟨b, c⟩, d⟩ h
      simp at h
      obtain ⟨rfl, ⟨h, rfl⟩, rfl⟩ := h
      rw [show ((0 : ℝ), (b, (0 : ℝ)), (0 : ℝ)) = b • ((0 : ℝ), ((1 : ℝ), (0 : ℝ)), (0 : ℝ)) by
        simp, map_smul, h2, smul_eq_mul] at h
      have h3 := PlaneIsotopy.one_add_mul_sub_one_pos (hw s (y, t)).1 (hw s (y, t)).2 (hpos x)
      have h4 : b * (1 + σ s * v (y, t) * (deriv θ x - 1)) = 0 := by linarith
      rw [(mul_eq_zero.1 h4).resolve_right h3.ne']
      rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ F (s, (x, y), t)).toLinearMap)).1 hinj⟩
  obtain ⟨-, hG⟩ := contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hF.contDiffOn hFb.1.injOn
    fun p _ => hFd p
  rw [image_univ, hFb.2.range_eq, contDiffOn_univ] at hG
  have hGF : ∀ p, invFunOn F univ (F p) = p := fun p =>
    hFb.1 (invFunOn_eq ⟨p, mem_univ _, rfl⟩)
  have hFG : ∀ p, F (invFunOn F univ p) = p := fun p => by
    obtain ⟨q, rfl⟩ := hFb.2 p
    rw [hGF]
  have hF1 : ∀ p, (F p).1 = p.1 := fun p => by simp [F]
  refine ⟨fun s q => (F (s, q)).2, ⟨contDiff_snd.comp hF, fun q => ?_,
    ⟨fun s q => (invFunOn F univ (s, q)).2, contDiff_snd.comp hG, fun s q => ⟨?_, ?_⟩⟩,
    (fun p : ℝ × ℝ × ℝ => ((p.1, p.2.1), p.2.2)) '' K ×ˢ C, (hK.prod hC).image (by fun_prop), ?_,
    fun s q hq => ?_⟩, fun q => ?_⟩
  · simp [F, g, σ]
  · have e : (s, (F (s, q)).2) = F (s, q) := Prod.ext (hF1 _).symm rfl
    show (invFunOn F univ (s, (F (s, q)).2)).2 = q
    rw [e, hGF]
  · have e : (s, (invFunOn F univ (s, q)).2) = invFunOn F univ (s, q) :=
      Prod.ext ((congrArg Prod.fst (hFG (s, q))).symm.trans (hF1 _)) rfl
    show (F (s, (invFunOn F univ (s, q)).2)).2 = q
    rw [e, hFG]
  · rintro _ ⟨p, hp, rfl⟩
    exact hO _ hp.1 _ hp.2
  · obtain ⟨⟨x, y⟩, t⟩ := q
    show (F (s, (x, y), t)).2 = _
    rw [hFe]
    by_cases hxK : x ∈ K
    · rw [hv0 (y, t) fun h => hq ⟨(x, y, t), ⟨hxK, h⟩, rfl⟩]
      simp
    · simp [hid x hxK]
  · obtain ⟨⟨x, y⟩, t⟩ := q
    show (F (1, (x, y), t)).2 = _
    rw [hFe]
    simp [σ]

/-- Places in an open interval are moved to other places in the same order by an increasing map. -/
theorem exists_increasing_places {n : ℕ} {p p' : Fin n → ℝ} {c : ℝ} (hp : StrictMono p)
    (hp' : StrictMono p') (hc : ∀ j, |p j| < c) (hc' : ∀ j, |p' j| < c) :
    ∃ (θ : ℝ → ℝ) (K : Set ℝ), ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧ IsCompact K ∧
      (∀ x ∈ K, |x| < c) ∧ (∀ x ∉ K, θ x = x) ∧ ∀ j, θ (p j) = p' j := by
  let γ : Fin n → ℝ → ℝ := fun j v => (1 - v) * p j + v * p' j
  have hγ : ∀ v ∈ Icc (0 : ℝ) 1, StrictMono (fun j => γ j v) ∧ ∀ j, |γ j v| < c := by
    intro v hv
    have h1 : 0 ≤ 1 - v := sub_nonneg.2 hv.2
    obtain h0 | h0 := hv.1.eq_or_lt
    · subst h0
      simp only [γ, sub_zero, one_mul, zero_mul, add_zero]
      exact ⟨hp, hc⟩
    · refine ⟨fun i j hij => add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (hp hij).le h1)
        (mul_lt_mul_of_pos_left (hp' hij) h0), fun j => ?_⟩
      have h2 := abs_lt.1 (hc j)
      have h3 := abs_lt.1 (hc' j)
      exact abs_lt.2 ⟨by simp only [γ]; nlinarith, by simp only [γ]; nlinarith⟩
  obtain ⟨Θ, τ, hΘ, -, -, hτ1, -, hmove⟩ := KirbySteps.exists_isSupportedFamily_balls
    (O := Ioo (-c) c) isOpen_Ioo (γ := γ) (ρ := 0) (fun j => by fun_prop)
    (fun j v hv => by simpa [← abs_lt] using (hγ v hv).2 j)
    (fun i j hij v hv => by simpa using (hγ v hv).1.injective.ne hij)
  have hd : ∀ x, 0 < deriv (Θ 1) x := fun x => by
    have h := hΘ.det_fderiv_pos 1 x
    rwa [ContinuousLinearMap.det, LinearMap.det_ring, ContinuousLinearMap.coe_coe,
      fderiv_apply_one_eq_deriv] at h
  obtain ⟨-, -, -, K, hK, hKc, hid⟩ := id hΘ
  refine ⟨Θ 1, K, hΘ.contDiff 1, hd, hK, fun x hx => abs_lt.2 (hKc hx), hid 1, fun j => ?_⟩
  have h0 : γ j 0 = p j := by simp [γ]
  rw [hmove j (p j) (by simp [h0]) 1, h0, hτ1]
  simp [γ]

end Lerp

variable {R : Region} {i : ℕ} {Z h k : ℝ}

/-- **The strands on a standing 1-handle may stand over other places.**  The strands over the places
`a j` near the feet, which bend to the places `b j` below the height `k`, become straight. -/
theorem exists_respaced (hφ : standardFoot i Z ∈ R.feet) (hfree : R.IsFreeAbove i Z h) {m : ℕ}
    {a b : Fin m → ℝ} (ha : StrictMono a) (hb : StrictMono b) (ha' : ∀ j, |a j| < 1 / 4)
    (hb' : ∀ j, |b j| < 1 / 4) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσI : ∀ z, σ z ∈ Icc 0 1)
    (hσ0 : ∀ z ≤ 1 / 2, σ z = 0) (hσ1 : ∀ z, k ≤ z → σ z = 1) (hk : k < h) {ε : ℝ}
    (L : FramedLink (𝓡 3) R.Front)
    (hL : ∀ c, R.IsDrawnOver i Z h c L
      {q | |q.1.2| ≤ ε ∧ ∃ j, q.1.1 = a j + σ q.2 * (b j - a j)}) :
    ∃ L' : FramedLink (𝓡 3) R.Front, L.IsotopicB L' ∧
      (∀ c, R.IsDrawnOver i Z h c L' {q | |q.1.2| ≤ ε ∧ ∃ j, q.1.1 = b j}) ∧
      ∀ p, (∀ c, ∀ x : ℝ × ℝ, |x.1| < 1 / 4 → ∀ z ∈ Ioo 0 h, legPoint i Z c x z ≠ p) →
        (p ∈ R.trace L' ↔ p ∈ R.trace L) := by
  have hk2 : 1 / 2 < k := by
    by_contra hle
    exact zero_ne_one ((hσ0 _ le_rfl).symm.trans (hσ1 _ (not_lt.1 hle)))
  have hh : 9 / 20 ≤ h := by linarith
  have hcab := isCable_standardFoot (R := R) (i := i) (Z := Z) (σ := 1) (h := h + 3 / 4) (one_pow 2)
    (by linarith) hφ fun b p h1 h2 h3 => hfree b p h1 (by rwa [one_mul] at h2) (by
      rw [one_mul] at h3
      linarith)
  obtain ⟨θ, K, hθ, hθ', hK, hKc, hid, hθb⟩ := exists_increasing_places hb ha hb' ha'
  obtain ⟨β, hβ, hβI, hβ1, C, hC, -, hβ0⟩ := exists_contDiff_eq_one_near
    (isCompact_Icc (a := -ε) (b := ε)) isOpen_univ (subset_univ _)
  have hβ1 : ∀ y, |y| ≤ ε → β y = 1 := fun y hy =>
    (eventually_nhdsSet_iff_forall.1 hβ1 y (abs_le.1 hy)).self_of_nhds
  -- the extent of the motion along the cable
  let w : ℝ → ℝ := fun t => (1 - σ (t - 3 / 4)) * (1 - σ (-t - 3 / 4))
  have hw : ContDiff ℝ ∞ w := (contDiff_const.sub (hσ.comp (contDiff_id.sub contDiff_const))).mul
    (contDiff_const.sub (hσ.comp (contDiff_neg.sub contDiff_const)))
  have hσ' : ∀ z, 1 - σ z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨sub_nonneg.2 (hσI z).2, sub_le_self _ (hσI z).1⟩
  have hmul : ∀ {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → x * y ∈ Icc (0 : ℝ) 1 :=
    fun hx hy => ⟨mul_nonneg hx.1 hy.1, mul_le_one₀ hx.2 hy.1 hy.2⟩
  have hwneg : ∀ t, w (-t) = w t := fun t => by
    simp only [w, neg_neg]
    exact mul_comm _ _
  have hw0 : ∀ t ∉ Icc (-(k + 3 / 4)) (k + 3 / 4), w t = 0 := fun t ht => by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    obtain ht | ht := ht
    · exact mul_eq_zero_of_right _ (by rw [hσ1 _ (by linarith), sub_self])
    · exact mul_eq_zero_of_left (by rw [hσ1 _ (by linarith), sub_self]) _
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_isSupportedFamily_lerp hθ hθ' hK hid (v := fun q => β q.1 * w q.2)
    (O := {x : ℝ × ℝ | |x.1| < 1 / 4} ×ˢ Ioo (-(h + 3 / 4)) (h + 3 / 4))
    ((hβ.comp contDiff_fst).mul (hw.comp contDiff_snd))
    (fun q => hmul (hβI _) (hmul (hσ' _) (hσ' _))) (hC.prod isCompact_Icc) (fun q hq => by
      rw [mem_prod, not_and_or] at hq
      exact hq.elim (fun hq => mul_eq_zero_of_left (hβ0 _ hq) _) fun hq =>
        mul_eq_zero_of_right _ (hw0 _ hq))
    fun x hx q hq => ⟨hKc x hx, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  obtain ⟨Φ', hΦ', hinv⟩ := hΦ.exists_inverse
  obtain ⟨L', hL', h2, h3⟩ := hcab.exists_isotopicB hΦ' L
  refine ⟨L', hL', fun c x hx z hz hz' => ?_, fun p hp => h3 p fun c hc => ?_⟩
  · obtain ⟨t, rfl⟩ := exists_cableHeight_eq x hz.1
    have ht : -1 < t := neg_one_lt_of_legPoint_mem_outside (q := (x, t)) hφ hz'
    have ht' : t < h + 3 / 4 := (cableHeight_lt_iff hh).1 hz.2
    let y : ℝ × ℝ := (x.1 + β x.2 * w t * (θ x.1 - x.1), x.2)
    have e1 : Φ 1 (Region.cableTurn c (x, t)) = Region.cableTurn c (y, t) := by
      rw [hΦ1]
      cases c
      · rfl
      · simp only [Region.cableTurn, hwneg, y]
    have hy : |y.1| < 1 / 4 := by
      have h4 := (hΦ.mem_iff 1 (Region.cableTurn c (x, t))).2 (hcab.cableTurn_mem c ⟨hx, ht, ht'⟩)
      rw [e1] at h4
      cases c <;> exact h4.1
    have e2 := h2 c c (y, t) ⟨hy, ht, ht'⟩ (x, t) ⟨hx, ht, ht'⟩ (by rw [← e1, (hinv 1 _).1])
    rw [standardFoot_cableRay, standardFoot_cableRay] at e2
    have e3 : σ (cableHeight (y, t)) = 1 - w t := by
      have h4 : w t = 1 - σ (t - 3 / 4) := by
        simp only [w]
        rw [hσ0 (-t - 3 / 4) (by linarith), sub_zero, mul_one]
      rw [h4, sub_sub_cancel]
      rcases le_or_gt (6 / 5) t with h5 | h5
      · rw [cableHeight_of_ge (q := (y, t)) h5]
      · rw [hσ0 (t - 3 / 4) (by linarith), hσ0]
        exact ((cableHeight_lt_iff (a := 9 / 20) le_rfl).2 (by linarith)).le.trans (by norm_num)
    rw [e2, hL c y hy _ ⟨cableHeight_pos ht, (cableHeight_lt_iff (x := y) hh).2 ht'⟩
      (standardFoot_cableRay i Z c (y, t) ▸ hcab.mem_outside c _ ⟨hy, ht, ht'⟩)]
    refine and_congr_right fun h4 => exists_congr fun j => ?_
    have h5 : x.1 + w t * (θ x.1 - x.1) = b j + w t * (θ (b j) - b j) ↔ x.1 = b j :=
      (bijective_lerp hθ hθ' hK hid (hmul (hσ' _) (hσ' _))).1.eq_iff
    rw [← h5, hθb]
    change x.1 + β x.2 * w t * (θ x.1 - x.1) = a j + σ (cableHeight (y, t)) * (b j - a j) ↔ _
    rw [e3, hβ1 x.2 h4, one_mul,
      show a j + (1 - w t) * (b j - a j) = b j + w t * (a j - b j) by ring]
  · obtain ⟨q, hq, rfl⟩ := hc
    exact hp c q.1 hq.1 (cableHeight q) ⟨cableHeight_pos hq.2.1,
      (cableHeight_lt_iff (x := q.1) hh).2 hq.2.2⟩ (standardFoot_cableRay i Z c q).symm

end FurtherNotions.RelativeHandlebody

end
