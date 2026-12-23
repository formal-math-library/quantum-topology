/-
An arc of a Kirby tangle is pulled along a band through disks.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.ReplacedArc
import Canon.Lemmas.Kirby.EmbeddedTangle.Rim
import Canon.Lemmas.Kirby.EmbeddedTangle.PartMoves
import Canon.Lemmas.Tangle.ProductClass

/-!
# Fingers

An arc of a Kirby tangle is pulled along a band.  The band crosses disks of dotted unknots in whole
levels, so the arc goes through the disks one after another.

## Main results

* `Kirby.CubeTangle.isPush_of_graphs`: a push in a rectangle of a flat piece.
* `Kirby.CubeTangle.exists_finger`: **an arc is pulled along a band through disks**.
-/

open Set Function Metric TangleB StatementNotions Filter
open scoped ContDiff Topology

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ}

/-- Flat pieces in other coordinates. -/
theorem IsFlatPiece.comp {p : ℝ × ℝ → ℝ × ℝ × ℝ} {R R' : Set (ℝ × ℝ)} (hp : IsFlatPiece p R)
    {Φ : ℝ × ℝ → ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hR : MapsTo Φ R' R) (hi : InjOn Φ R')
    (hd : ∀ q ∈ R', Injective (fderiv ℝ Φ q)) : IsFlatPiece (p ∘ Φ) R' := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  refine ⟨h1.comp hΦ, h2.comp hi hR, h3.comp hR, fun q hq => ?_⟩
  have h5 : Differentiable ℝ (proj ∘ p) := (h1.fst.prodMk h1.snd.snd).differentiable (by simp)
  rw [← comp_assoc, fderiv_comp q (h5 _) (hΦ.differentiable (by simp) q)]
  exact (h4 _ (hR hq)).comp (hd q hq)

/-- Four points of the line are carried to four others. -/
theorem exists_isIncrDiffeo_apply {a b c d a' b' c' d' : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d)
    (hab' : a' < b') (hbc' : b' < c') (hcd' : c' < d') :
    ∃ φ : ℝ → ℝ, IsIncrDiffeo φ ∧ φ a = a' ∧ φ b = b' ∧ φ c = c' ∧ φ d = d' := by
  have h1 : min a a' - 1 < a := by linarith [min_le_left a a']
  have h2 : min a a' - 1 < a' := by linarith [min_le_right a a']
  obtain ⟨φ, hφ, -, h⟩ := exists_isIncrDiffeo_map_eq [a, b, c, d] [a', b', c', d']
    (min a a' - 1) rfl
    (by simp only [List.pairwise_cons]; simp; grind)
    (by simp only [List.pairwise_cons]; simp; grind)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  exact ⟨φ, hφ, h⟩

/-- **Pushes in a rectangle.** -/
theorem isPush_of_graphs {L M : CubeTangle X Y} {p : ℝ × ℝ → ℝ × ℝ × ℝ} {f g : ℝ → ℝ}
    {u v v' u' e s e' : ℝ} (huv : u < v) (hvv : v < v') (hvu : v' < u') (hes : e < s) (hse : s < e')
    {R : Set (ℝ × ℝ)} (hR : R = Icc u u' ×ˢ Icc e e') (hp : IsFlatPiece p R)
    {Δ : Set (ℝ × ℝ × ℝ)} (hΔ : Δ ∈ L.disks) (hd : M.disks = L.disks)
    (hr : Disjoint L.dotted (p '' R)) (hΔp : p '' R ∩ Δ = p '' {q ∈ R | q.2 = s})
    (hΔ' : ∀ Δ' ∈ L.disks, Δ' ≠ Δ → Disjoint Δ' (p '' R)) (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (hfg : ∀ x ∉ Ioo v v', f x = g x)
    (hfR : ∀ x ∈ Icc u u', f x ∈ Ioo e s ∧ g x ∈ Ioo e e') (hc : {x ∈ Icc u u' | g x = s}.ncard = 2)
    (hA : L.AgreeOutside M p R {q ∈ R | q.2 = f q.1} {q ∈ R | q.2 = g q.1}) : L.IsPush M := by
  obtain ⟨σ, hσ, h1, h2, h3, h4⟩ := exists_isIncrDiffeo_apply (a := -1) (b := -(1 / 2)) (c := 1 / 2)
    (d := 1) (by norm_num) (by norm_num) (by norm_num) huv hvv hvu
  obtain ⟨τ, hτ, h5, h6, h7, -⟩ := exists_isIncrDiffeo_apply (a := -1) (b := 0) (c := 1)
    (d := 2) (by norm_num) (by norm_num) (by norm_num) hes hse (lt_add_one e')
  let Φ : ℝ × ℝ → ℝ × ℝ := fun q => (σ q.1, τ q.2)
  have hΦ : ContDiff ℝ ∞ Φ := (hσ.contDiff.comp contDiff_fst).prodMk (hτ.contDiff.comp contDiff_snd)
  have hΦi : Injective Φ := fun q q' h => Prod.ext (hσ.strictMono.injective (Prod.ext_iff.1 h).1)
    (hτ.strictMono.injective (Prod.ext_iff.1 h).2)
  have hΦs : Surjective Φ := fun q => by
    obtain ⟨x, hx⟩ := hσ.surjective q.1
    obtain ⟨y, hy⟩ := hτ.surjective q.2
    exact ⟨(x, y), Prod.ext hx hy⟩
  have hI : ∀ x, σ x ∈ Icc u u' ↔ x ∈ Icc (-1) 1 := fun x => by
    rw [← h1, ← h4, mem_Icc, mem_Icc, hσ.strictMono.le_iff_le, hσ.strictMono.le_iff_le]
  have hΦR : Φ ⁻¹' R = Icc (-1) 1 := by
    ext ⟨x, y⟩
    rw [hR, mem_preimage, mem_prod, hI, ← h5, ← h7]
    simp only [Φ, mem_Icc, hτ.strictMono.le_iff_le, Prod.le_def]
    simp only [Prod.fst_neg, Prod.fst_one, Prod.snd_neg, Prod.snd_one]
    tauto
  have hpΦ : ∀ S : Set (ℝ × ℝ), (p ∘ Φ) '' (Φ ⁻¹' S) = p '' S := fun S => by
    rw [image_comp, image_preimage_eq _ hΦs]
  have hgr : ∀ {h : ℝ → ℝ}, (∀ x ∈ Icc u u', h x ∈ Ioo e e') →
      graphOver 1 (fun x => Function.invFun τ (h (σ x))) = Φ ⁻¹' {q ∈ R | q.2 = h q.1} := by
    intro h hh
    ext ⟨x, y⟩
    constructor
    · rintro ⟨x', hx', e1⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e1
      have h8 := (hI x').2 hx'
      refine ⟨?_, ?_⟩
      · rw [hR]
        exact ⟨h8, by simpa only [Φ, hτ.apply_invFun] using Ioo_subset_Icc_self (hh _ h8)⟩
      · simp only [Φ, hτ.apply_invFun]
    · rintro ⟨h8, h9⟩
      rw [hR] at h8
      refine ⟨x, (hI x).1 h8.1, Prod.ext rfl ?_⟩
      simp only [Φ] at h9
      simp only
      rw [← h9, hτ.invFun_apply]
  have hτ' : ∀ {y a b : ℝ}, y ∈ Ioo (τ a) (τ b) → Function.invFun τ y ∈ Ioo a b := fun {y a b} hy =>
    ⟨(hτ.invFun_apply a).symm.trans_lt (hτ.invFun.strictMono hy.1),
      (hτ.invFun.strictMono hy.2).trans_eq (hτ.invFun_apply b)⟩
  have hd' : ∀ q, Injective (fderiv ℝ Φ q) := fun q => by
    have h8 : HasFDerivAt Φ ((deriv σ q.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (deriv τ q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
      ((hσ.hasDerivAt q.1).comp_hasFDerivAt q hasFDerivAt_fst).prodMk
        ((hτ.hasDerivAt q.2).comp_hasFDerivAt q hasFDerivAt_snd)
    rw [h8.fderiv]
    intro x y hxy
    exact Prod.ext (mul_left_cancel₀ (hσ.deriv_pos _).ne' (Prod.ext_iff.1 hxy).1)
      (mul_left_cancel₀ (hτ.deriv_pos _).ne' (Prod.ext_iff.1 hxy).2)
  refine ⟨p ∘ Φ, fun x => Function.invFun τ (f (σ x)), fun x => Function.invFun τ (g (σ x)), Δ, hΔ,
    hp.comp hΦ (hΦR ▸ fun q hq => hq) hΦi.injOn fun q _ => hd' q, hd, by rwa [← hΦR, hpΦ], ?_,
    by rwa [← hΦR, hpΦ], hτ.invFun.contDiff.comp (hf.comp hσ.contDiff),
    hτ.invFun.contDiff.comp (hg.comp hσ.contDiff), fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [← hΦR, hpΦ, hΔp, ← hpΦ]
    congr 1
    ext q
    exact and_congr_right'
      ((congrArg (τ q.2 = ·) h6.symm).to_iff.trans hτ.strictMono.injective.eq_iff)
  · simp only
    rw [hfg]
    rintro ⟨h8, h9⟩
    rw [← h2, hσ.strictMono.lt_iff_lt] at h8
    rw [← h3, hσ.strictMono.lt_iff_lt] at h9
    exact hx.not_gt (abs_lt.2 ⟨h8, h9⟩)
  · obtain ⟨h8, h9⟩ := hfR _ ((hI x).2 hx)
    exact ⟨hτ' (by rwa [h5, h6]), hτ' (by rwa [h5, h7])⟩
  · rw [← hc, ← ncard_image_of_injective _ hσ.strictMono.injective]
    congr 1
    ext x
    constructor
    · rintro ⟨x, ⟨h8, h9⟩, rfl⟩
      refine ⟨(hI x).2 h8, ?_⟩
      simp only at h9
      rw [← hτ.apply_invFun (g (σ x)), h9, h6]
    · rintro ⟨h8, h9⟩
      obtain ⟨x, rfl⟩ := hσ.surjective x
      refine ⟨x, ⟨(hI x).1 h8, ?_⟩, rfl⟩
      simp only
      rw [h9, ← h6, hτ.invFun_apply]
  · rw [hgr fun x hx => ⟨(hfR x hx).1.1, (hfR x hx).1.2.trans hse⟩, hgr fun x hx => (hfR x hx).2,
      ← hΦR]
    simpa only [AgreeOutside, hpΦ] using hA

/-- Two disks of a Kirby tangle with a common point are the same. -/
theorem eq_of_mem_disks {K : CubeTangle X Y} {Δ Δ' : Set (ℝ × ℝ × ℝ)} (h : Δ ∈ K.disks)
    (h' : Δ' ∈ K.disks) {q : ℝ × ℝ × ℝ} (hq : q ∈ Δ) (hq' : q ∈ Δ') : Δ = Δ' := by
  obtain ⟨i, rfl⟩ := h
  obtain ⟨j, rfl⟩ := h'
  obtain ⟨w, hw, rfl⟩ := hq
  obtain ⟨w', hw', e⟩ := hq'
  rw [(K.toKirbyTangle.areSpanningDisks.2.1 j i w' hw' w hw e).1]

/-- A curve that crosses the disks transversally meets them in finitely many points. -/
theorem finite_setOf_mem_disks (K : CubeTangle X Y) {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ)
    {I : Set ℝ} (hI : IsCompact I) (h : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ t ∈ I,
      K.toKirbyTangle.disk i w = γ t → deriv γ t ∉ range (fderiv ℝ (K.toKirbyTangle.disk i) w)) :
    {t ∈ I | ∃ Δ ∈ K.disks, γ t ∈ Δ}.Finite := by
  obtain ⟨h1, h2, h3, -⟩ := K.toKirbyTangle.areSpanningDisks
  have key : ∀ i, {t ∈ I | γ t ∈ K.toKirbyTangle.disk i '' closedBall 0 1}.Finite := fun i => by
    by_contra hinf
    obtain ⟨t, ht, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hI fun t ht => ht.1
    have h4 : ∃ᶠ s in 𝓝[≠] t, γ s ∈ K.toKirbyTangle.disk i '' closedBall 0 1 :=
      (accPt_iff_frequently_nhdsNE.1 hacc).mono fun s hs => hs.2
    have h5 : γ t ∈ K.toKirbyTangle.disk i '' closedBall 0 1 := by
      by_contra h6
      exact h4 ((hγ.continuous.continuousAt.eventually_mem (((isCompact_closedBall _ _).image
        (h1 i).continuous).isClosed.isOpen_compl.mem_nhds h6)).filter_mono nhdsWithin_le_nhds)
    obtain ⟨w, hw, e⟩ := h5
    exact h i w hw t ht e (mem_range_fderiv_of_frequently_mem (isCompact_closedBall _ _) (h1 i)
      (fun w' hw' e' => (h2 i i w' hw' w hw e').2) (h3 i w hw).1
      (hγ.differentiable (by simp) t).hasDerivAt e.symm h4)
  refine (finite_iUnion key).subset ?_
  rintro t ⟨ht, _, ⟨i, rfl⟩, h4⟩
  exact mem_iUnion.2 ⟨i, ht, h4⟩

/-- A finger is strictly monotone on both sides. -/
theorem finger_strictMonoOn {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hF' : ∀ y, |y| ∈ Ioo 2 (5 / 2) → y * deriv F y < 0) :
    StrictAntiOn F (Icc 2 (5 / 2)) ∧ StrictMonoOn F (Icc (-(5 / 2)) (-2)) := by
  refine ⟨strictAntiOn_of_deriv_neg (convex_Icc _ _) hF.continuous.continuousOn fun y hy => ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hF.continuous.continuousOn fun y hy => ?_⟩ <;>
    rw [interior_Icc] at hy
  · have h2 := hF' y (by rwa [abs_of_pos (by linarith [hy.1])])
    nlinarith [hy.1]
  · have h2 := hF' y (by
      rw [abs_of_neg (by linarith [hy.2])]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    nlinarith [hy.2]

/-- The values of a finger. -/
theorem finger_mem_Icc {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hF1 : ∀ y, |y| ≤ 2 → F y = -1)
    (hF6 : ∀ y, 5 / 2 ≤ |y| → F y = -6) (hF' : ∀ y, |y| ∈ Ioo 2 (5 / 2) → y * deriv F y < 0)
    (y : ℝ) :
    F y ∈ Icc (-6 : ℝ) (-1) := by
  obtain ⟨h1, h2⟩ := finger_strictMonoOn hF hF'
  obtain hy | hy := le_total |y| 2
  · rw [hF1 y hy]
    norm_num
  obtain hy' | hy' := le_total (5 / 2) |y|
  · rw [hF6 y hy']
    norm_num
  obtain h0 | h0 := le_total 0 y
  · rw [abs_of_nonneg h0] at hy hy'
    have h3 := h1.antitoneOn ⟨hy, hy'⟩ (right_mem_Icc.2 (by norm_num)) hy'
    have h4 := h1.antitoneOn (left_mem_Icc.2 (by norm_num)) ⟨hy, hy'⟩ hy
    rw [hF6 (5 / 2) (by norm_num)] at h3
    rw [hF1 2 (by norm_num)] at h4
    exact ⟨h3, h4⟩
  · rw [abs_of_nonpos h0] at hy hy'
    have hy2 : y ∈ Icc (-(5 / 2)) (-2 : ℝ) := ⟨by linarith, by linarith⟩
    have h3 := h2.monotoneOn (left_mem_Icc.2 (by norm_num)) hy2 hy2.1
    have h4 := h2.monotoneOn hy2 (right_mem_Icc.2 (by norm_num)) hy2.2
    rw [hF6 (-(5 / 2)) (by norm_num)] at h3
    rw [hF1 (-2) (by norm_num)] at h4
    exact ⟨h3, h4⟩

/-- The levels of a finger. -/
theorem exists_levels {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hF1 : ∀ y, |y| ≤ 2 → F y = -1)
    (hF6 : ∀ y, 5 / 2 ≤ |y| → F y = -6) (hF' : ∀ y, |y| ∈ Ioo 2 (5 / 2) → y * deriv F y < 0) {s : ℝ}
    (hs : s ∈ Ioo (-6 : ℝ) (-1)) : ∃ ρ ρ' : ℝ, -(5 / 2) < ρ ∧ ρ < ρ' ∧ ρ' < 5 / 2 ∧
      (∀ y, F y < s ↔ y ∉ Icc ρ ρ') ∧ ∀ y, F y = s ↔ y = ρ ∨ y = ρ' := by
  obtain ⟨h1, h2⟩ := finger_strictMonoOn hF hF'
  have e1 : F 2 = -1 := hF1 2 (by norm_num)
  have e2 : F (5 / 2) = -6 := hF6 _ (by norm_num)
  have e3 : F (-2) = -1 := hF1 _ (by norm_num)
  have e4 : F (-(5 / 2)) = -6 := hF6 _ (by norm_num)
  obtain ⟨ρ', hρ', h3⟩ := intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 5 / 2)
    hF.continuous.continuousOn (show s ∈ Icc (F (5 / 2))
      (F 2) from ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  obtain ⟨ρ, hρ, h4⟩ := intermediate_value_Icc (by norm_num : -(5 / 2) ≤ (-2 : ℝ))
    hF.continuous.continuousOn (show s ∈ Icc (F (-(5 / 2))) (F (-2)) from
      ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  have h5 : ρ' ≠ 5 / 2 := fun h => by rw [h, e2] at h3; linarith [hs.1]
  have h6 : ρ ≠ -(5 / 2) := fun h => by rw [h, e4] at h4; linarith [hs.1]
  -- the sign of the difference
  have key : ∀ y, (F y < s ↔ y ∉ Icc ρ ρ') ∧ (F y = s ↔ y = ρ ∨ y = ρ') := by
    intro y
    obtain hy | hy := le_total |y| 2
    · have h7 := abs_le.1 hy
      have h8 : y ∈ Icc ρ ρ' := ⟨by linarith [hρ.2], by linarith [hρ'.1]⟩
      have h9 := hF1 y hy
      refine ⟨by simp [h8, h9, hs.2.le], iff_of_false (by linarith [hs.2]) ?_⟩
      rintro (rfl | rfl) <;> linarith [hs.2]
    obtain hy' | hy' := le_total (5 / 2) |y|
    · have h7 := hF6 y hy'
      refine ⟨iff_of_true (by linarith [hs.1]) fun h8 => ?_, iff_of_false (by linarith [hs.1]) ?_⟩
      · obtain h9 | h9 := le_abs'.1 hy'
        · exact h6 (le_antisymm (by linarith [h8.1]) hρ.1)
        · exact h5 (le_antisymm hρ'.2 (by linarith [h8.2]))
      · rintro (rfl | rfl) <;> linarith [hs.1]
    obtain h0 | h0 := le_total 0 y
    · rw [abs_of_nonneg h0] at hy hy'
      rw [← h3, h1.lt_iff_gt ⟨hy, hy'⟩ hρ', h1.injOn.eq_iff ⟨hy, hy'⟩ hρ', mem_Icc, not_and_or,
        not_le,
        not_le]
      exact ⟨⟨Or.inr, fun h => h.resolve_left (by linarith [hρ.2])⟩, Or.inr, fun h =>
        h.resolve_left (by linarith [hρ.2])⟩
    · rw [abs_of_nonpos h0] at hy hy'
      have hy2 : y ∈ Icc (-(5 / 2)) (-2 : ℝ) := ⟨by linarith, by linarith⟩
      rw [← h4, h2.lt_iff_lt hy2 hρ, h2.injOn.eq_iff hy2 hρ, mem_Icc, not_and_or, not_le, not_le]
      exact ⟨⟨Or.inl, fun h => h.resolve_right (by linarith [hρ'.1])⟩, Or.inl, fun h =>
        h.resolve_right (by linarith [hρ'.1])⟩
  exact ⟨ρ, ρ', hρ.1.lt_of_ne h6.symm, by linarith [hρ.2, hρ'.1], hρ'.2.lt_of_ne h5,
    fun y => (key y).1, fun y => (key y).2⟩

/-- A smooth function that is the identity up to `c` and takes its other values between `c` and
`e`. -/
theorem exists_cap {c e : ℝ} (h : c < e) : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t ≤ c, κ t = t) ∧
    ∀ t, c ≤ t → κ t ∈ Ico c e := by
  refine ⟨fun t => t - (t - c) * Real.smoothTransition ((t - c) / (e - c)), ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact contDiff_id.sub ((contDiff_id.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  · simp only
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      (by linarith)), mul_zero, sub_zero]
  · have h0 := Real.smoothTransition.nonneg ((t - c) / (e - c))
    have h1 := Real.smoothTransition.le_one ((t - c) / (e - c))
    simp only [mem_Ico]
    refine ⟨by nlinarith, ?_⟩
    obtain h2 | h2 := lt_or_ge t e
    · nlinarith
    · rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))]
      linarith

/-- **Fingers.** An arc of a Kirby tangle is pulled through disks that cross a flat piece. -/
theorem exists_finger_up {K : CubeTangle X Y} {p : ℝ × ℝ → ℝ × ℝ × ℝ} {F : ℝ → ℝ}
    {R : Set (ℝ × ℝ)} (hR : R = Icc (-3) 3 ×ˢ Icc (-7) 0) (hp : IsFlatPiece p R)
    (hr : Disjoint K.dotted (p '' R))
    (hK : K.undotted ∩ p '' R = (fun y => p (y, -6)) '' Icc (-3) 3)
    (hd : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ q ∈ R, K.toKirbyTangle.disk i w = p q →
      q.2 ∈ Ioo (-6 : ℝ) (-5) ∧ fderiv ℝ p q (0, 1) ∉ range (fderiv ℝ (K.toKirbyTangle.disk i) w) ∧
        ∀ y ∈ Icc (-3 : ℝ) 3, p (y, q.2) ∈ K.toKirbyTangle.disk i '' closedBall 0 1)
    (hF : ContDiff ℝ ∞ F) (hF1 : ∀ y, |y| ≤ 2 → F y = -1) (hF6 : ∀ y, 5 / 2 ≤ |y| → F y = -6)
    (hF' : ∀ y, |y| ∈ Ioo 2 (5 / 2) → y * deriv F y < 0) : ∃ M : CubeTangle X Y,
      K.TwoEquivalent M ∧ M.disks = K.disks ∧
        M.undotted = K.undotted \ p '' R ∪ p '' {q ∈ R | q.2 = F q.1} := by
  -- the levels of the disks
  set S : Set ℝ := {t ∈ Icc (-7) 0 | ∃ Δ ∈ K.disks, p (0, t) ∈ Δ} with hS
  have h0 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := by norm_num
  have hSR : ∀ q ∈ R, ∀ Δ ∈ K.disks, p q ∈ Δ → q.2 ∈ S ∧ ∀ y ∈ Icc (-3 : ℝ) 3, p (y, q.2) ∈ Δ := by
    rintro q hq _ ⟨i, rfl⟩ ⟨w, hw, e⟩
    obtain ⟨-, -, h1⟩ := hd i w hw q hq e
    rw [hR] at hq
    exact ⟨⟨hq.2, _, mem_range_self i, h1 0 h0⟩, h1⟩
  have hSI : S ⊆ Ioo (-6) (-5) := by
    rintro t ⟨ht, _, ⟨i, rfl⟩, w, hw, e⟩
    exact (hd i w hw (0, t) (hR ▸ ⟨h0, ht⟩) e).1
  have hSf : S.Finite := by
    refine K.finite_setOf_mem_disks (γ := fun t => p (0, t))
      (hp.1.comp (contDiff_const.prodMk contDiff_id))
      isCompact_Icc fun i w hw t ht e => ?_
    have h1 : HasDerivAt (fun t => p (0, t)) (fderiv ℝ p (0, t) (0, 1)) t :=
      (hp.1.differentiable (by simp) (0, t)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
    rw [h1.deriv]
    exact (hd i w hw (0, t) (hR ▸ ⟨h0, ht⟩) e).2.1
  -- the points of the arcs
  have hlev := fun s hs => exists_levels hF hF1 hF6 hF' (s := s) hs
  have hFI := finger_mem_Icc hF hF1 hF6 hF'
  have hKR : K.undotted \ (fun y => p (y, -6)) '' Icc (-3) 3 = K.undotted \ p '' R := by
    rw [← hK, sdiff_self_inter]
  have harc : ∀ {h : ℝ → ℝ}, (∀ y, h y ∈ Icc (-6) 0) →
      (fun y => p (y, h y)) '' Icc (-3) 3 = p '' {q ∈ R | q.2 = h q.1} := fun {h} hh => by
    rw [hR]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(y, h y), ⟨⟨hy, by linarith [(hh y).1], (hh y).2⟩, rfl⟩, rfl⟩
    · rintro ⟨⟨y, t⟩, ⟨hq, rfl : t = h y⟩, rfl⟩
      exact ⟨y, hq.1, rfl⟩
  have hstrip : ∀ {h : ℝ → ℝ}, (∀ y, h y ∈ Icc (-6) 0) →
    ∀ q ∈ graphStrip (fun _ => -6) h (Icc (-3) 3),
      q ∈ R ∧ q.2 ≤ h q.1 := fun {h} hh q hq => by
    have h1 := hq.2
    simp only [uIcc_of_le (hh q.1).1] at h1
    rw [hR]
    exact ⟨⟨hq.1, by linarith [h1.1], h1.2.trans (hh _).2⟩, h1.2⟩
  have hJ : Icc (-(5 / 2)) (5 / 2) ⊆ Ioo (-3 : ℝ) 3 := Icc_subset_Ioo (by norm_num) (by norm_num)
  have hJ' : ∀ {h : ℝ → ℝ}, (∀ y, 5 / 2 ≤ |y| → h y = -6) → ∀ y ∉ Icc (-(5 / 2)) (5 / 2), -6 =
    h y :=
    fun {h} hh y hy => (hh y (not_lt.1 fun h => hy (abs_le.1 h.le))).symm
  -- the Kirby tangles with a given arc
  have hM : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ y, 5 / 2 ≤ |y| → h y = -6) → (∀ y, h y ∈ Icc (-6) 0) →
      (∀ y, h y ∈ S → deriv h y ≠ 0) → ∃ M : CubeTangle X Y, M.disks = K.disks ∧
        M.undotted = K.undotted \ p '' R ∪ p '' {q ∈ R | q.2 = h q.1} := by
    intro h hh h6 hI hS'
    obtain ⟨M, hMd, hMu⟩ := K.exists_replaced_arc (by norm_num) hp contDiff_const hh
      (fun q hq => (hstrip hI q hq).1) hK isCompact_Icc hJ (hJ' h6) fun i w hw y hy e => by
        have hyI := Ioo_subset_Icc_self (hJ hy)
        have hq : (y, h y) ∈ R := hR ▸ ⟨hyI, by linarith [(hI y).1], (hI y).2⟩
        obtain ⟨-, h1, h2⟩ := hd i w hw _ hq e
        have h3 := hS' y (hSR _ hq _ (mem_range_self i) ⟨w, hw, e⟩).1
        obtain ⟨h4, h5, h6, -⟩ := K.toKirbyTangle.areSpanningDisks
        have h7 := hp.1.differentiable (by simp) (y, h y)
        have h8 : HasDerivAt (fun y => p (y, h y)) (fderiv ℝ p (y, h y) (1, deriv h y)) y :=
          h7.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_id y).prodMk
            (hh.differentiable (by simp) y).hasDerivAt)
        have h9 : HasDerivAt (fun y' => p (y', h y)) (fderiv ℝ p (y, h y) (1, 0)) y :=
          h7.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_id y).prodMk (hasDerivAt_const y (h y)))
        obtain ⟨u, hu⟩ := mem_range_fderiv_of_frequently_mem (isCompact_closedBall (0 : ℂ) 1) (h4 i)
          (fun w' hw' e' => (h5 i i w' hw' w hw e').2) (h6 i w hw).1 h9 e.symm (by
            refine Eventually.frequently (Eventually.filter_mono nhdsWithin_le_nhds ?_)
            filter_upwards [Icc_mem_nhds (hJ hy).1 (hJ hy).2] with y' hy' using h2 y' hy')
        refine ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.1 hw) fun e' => ?_, ?_⟩
        · exact disjoint_left.1 hr (mem_iUnion.2 ⟨i, w, mem_sphere_zero_iff_norm.2 e', rfl⟩)
            (e ▸ mem_image_of_mem p hq)
        · rw [h8.deriv]
          rintro ⟨u', hu'⟩
          refine h1 ⟨(deriv h y)⁻¹ • (u' - u), ?_⟩
          rw [map_smul, map_sub, hu', hu, ← map_sub, inv_smul_eq_iff₀ h3, ← map_smul]
          congr 1
          simp
    exact ⟨M, hMd, by rw [hMu, hKR, harc hI]⟩
  -- the isotopy below the disks
  have hiso : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (∀ y, 5 / 2 ≤ |y| → h y = -6) →
    (∀ y, h y ∈ Icc (-6) 0) →
      (∀ s ∈ S, ∀ y, h y < s) → ∃ M : CubeTangle X Y, K.TwoEquivalent M ∧ M.disks = K.disks ∧
        M.undotted = K.undotted \ p '' R ∪ p '' {q ∈ R | q.2 = h q.1} := by
    intro h hh h6 hI hS'
    obtain ⟨M, hKM, hMd, hMu⟩ := K.exists_isIsotopic_piece (by norm_num) hp contDiff_const hh
      (fun q hq => (hstrip hI q hq).1) hK isClosed_Icc hJ (hJ' h6) fun Δ hΔ q hq h1 => by
        obtain ⟨h2, h3⟩ := hstrip hI q ⟨Ioo_subset_Icc_self (hJ hq.1), hq.2⟩
        exact h3.not_gt (hS' _ (hSR q h2 Δ hΔ h1).1 _)
    exact ⟨M, .rel _ _ (Or.inl hKM), hMd, by rw [hMu, hKR, harc hI]⟩
  -- the arcs that end between `c` and `e`
  have hκF : ∀ {c e : ℝ} {κ : ℝ → ℝ}, -6 < c → c < -1 → c < e → e ≤ 0 → ContDiff ℝ ∞ κ →
      (∀ t ≤ c, κ t = t) → (∀ t ∈ Icc c (-1), κ t ∈ Ico c e) → (∀ s ∈ S, s ∉ Icc c e) →
        (∀ y, 5 / 2 ≤ |y| → κ (F y) = -6) ∧ (∀ y, κ (F y) ∈ Icc (-6) 0) ∧ (∀ y, κ (F y) < e) ∧
          (∀ y, ∀ s < c, κ (F y) = s ↔ F y = s) ∧
            ∀ y, κ (F y) ∈ S → deriv (fun y => κ (F y)) y ≠ 0 := by
    intro c e κ hc6 hc1 hce he hκ hκc hκe hSe
    have h1 : ∀ y, κ (F y) ∈ Icc (-6) 0 ∧ κ (F y) < e := fun y => by
      obtain h | h := le_total (F y) c
      · rw [hκc _ h]
        exact ⟨⟨(hFI y).1, by linarith⟩, by linarith⟩
      · have h1 := hκe _ ⟨h, (hFI y).2⟩
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h1.2⟩
    have h2 : ∀ y, κ (F y) < c → F y < c := fun y h => not_le.1 fun h' =>
      h.not_ge (hκe _ ⟨h', (hFI y).2⟩).1
    refine ⟨fun y hy => ?_, fun y => (h1 y).1, fun y => (h1 y).2, fun y s hs =>
      ⟨fun h => ?_, fun h => ?_⟩,
      fun y hy => ?_⟩
    · rw [hF6 y hy, hκc _ hc6.le]
    · rw [← h, hκc _ (h2 y (h ▸ hs)).le]
    · rw [h, hκc _ hs.le]
    · have h3 : κ (F y) < c := not_le.1 fun h => hSe _ hy ⟨h, (h1 y).2.le⟩
      have h4 := h2 y h3
      have h5 : (fun y => κ (F y)) =ᶠ[𝓝 y] F := by
        filter_upwards [hF.continuous.continuousAt.eventually_lt_const h4] with y' hy' using hκc _
          hy'.le
      rw [h5.deriv_eq]
      have h6 := hSI hy
      rw [hκc _ h4.le] at h6
      intro h7
      have h8 := hF' y ⟨not_le.1 fun h => by linarith [hF1 y h, h6.2],
        not_le.1 fun h => by linarith [hF6 y h, h6.1]⟩
      rw [h7, mul_zero] at h8
      exact h8.false
  have key : ∀ (n : ℕ) (c e : ℝ) (κ : ℝ → ℝ), -6 < c → c < -1 → c < e → e ≤ 0 → ContDiff ℝ ∞ κ →
      (∀ t ≤ c, κ t = t) → (∀ t ∈ Icc c (-1), κ t ∈ Ico c e) → (∀ s ∈ S, s ∉ Icc c e) →
        {s ∈ S | s < c}.ncard = n → ∃ M : CubeTangle X Y, K.TwoEquivalent M ∧ M.disks = K.disks ∧
          M.undotted = K.undotted \ p '' R ∪ p '' {q ∈ R | q.2 = κ (F q.1)} := by
    intro n
    induction n with
    | zero =>
      intro c e κ hc6 hc1 hce he hκ hκc hκe hSe hn
      rw [ncard_eq_zero (hSf.subset (sep_subset _ _))] at hn
      obtain ⟨h1, h2, h3, -, -⟩ := hκF hc6 hc1 hce he hκ hκc hκe hSe
      refine hiso _ (hκ.comp hF) h1 h2 fun s hs y =>
        (h3 y).trans (not_le.1 fun h => hSe s hs ⟨?_, h⟩)
      exact not_lt.1 fun h => hn.subset ⟨hs, h⟩
    | succ n ih =>
      intro c e κ hc6 hc1 hce he hκ hκc hκe hSe hn
      obtain ⟨h1, h2, h3, h4, h5⟩ := hκF hc6 hc1 hce he hκ hκc hκe hSe
      obtain ⟨M, hMd, hMu⟩ := hM _ (hκ.comp hF) h1 h2 h5
      -- the last level
      have hA : {s ∈ S | s < c}.Finite := hSf.subset (sep_subset _ _)
      obtain ⟨s₁, ⟨hs₁, hs₁c⟩, hmax⟩ := exists_max_image _ id hA
        (nonempty_of_ncard_ne_zero (by rw [hn]; exact n.succ_ne_zero))
      -- the level before it
      obtain ⟨e₀, he₀, he₀6, hmax₀⟩ : ∃ e₀ < s₁, -6 ≤ e₀ ∧ ∀ s ∈ S, s < s₁ → s ≤ e₀ := by
        obtain ⟨e₀, h6, h7⟩ := exists_max_image (insert (-6) {s ∈ S | s < s₁}) id
          ((hSf.subset (sep_subset _ _)).insert _) (insert_nonempty _ _)
        refine ⟨e₀, ?_, h7 _ (mem_insert _ _), fun s hs h => h7 s (mem_insert_of_mem _ ⟨hs, h⟩)⟩
        obtain rfl | h8 := h6
        exacts [(hSI hs₁).1, h8.2]
      obtain ⟨δ, hδ, hδ4⟩ : ∃ δ > 0, e₀ + 4 * δ = s₁ := ⟨(s₁ - e₀) / 4, by linarith, by ring⟩
      obtain ⟨κ₁, hκ₁, hκ₁c, hκ₁e⟩ := exists_cap (c := e₀ + 2 * δ) (e := e₀ + 3 * δ) (by linarith)
      have hS₁ : ∀ s ∈ S, s ∉ Icc (e₀ + 2 * δ) (e₀ + 3 * δ) := fun s hs h => by
        linarith [h.1, h.2, hmax₀ s hs (by linarith [h.2])]
      obtain ⟨M₁, hKM₁, hM₁d, hM₁u⟩ := ih (e₀ + 2 * δ) (e₀ + 3 * δ) κ₁ (by linarith) (by linarith)
        (by linarith) (by linarith [(hSI hs₁).2]) hκ₁ hκ₁c (fun t ht => hκ₁e t ht.1) hS₁ (by
          rw [← Nat.add_sub_cancel (n := n) (m := 1), ← hn, ← ncard_sdiff_singleton_of_mem
            (show s₁ ∈ {s ∈ S | s < c} from ⟨hs₁, hs₁c⟩)]
          congr 1
          ext s
          constructor
          · rintro ⟨h6, h7⟩
            exact ⟨⟨h6, by linarith⟩, by rintro rfl; linarith⟩
          · rintro ⟨h6, h7⟩
            exact ⟨h6.1, by linarith [hmax₀ s h6.1 (lt_of_le_of_ne (hmax s h6) h7)]⟩)
      refine ⟨M, .trans _ _ _ hKM₁ (.rel _ _ (Or.inr (Or.inl ?_))), hMd, hMu⟩
      -- the push through the disk at the last level
      obtain ⟨v, v', hv, hvv, hv', hvF, hvF'⟩ := hlev (e₀ + 2 * δ) ⟨by linarith, by linarith⟩
      obtain ⟨u, u', hu, huu, hu', huF, huF'⟩ := hlev (e₀ + 3 / 2 * δ) ⟨by linarith, by linarith⟩
      obtain ⟨ρ, ρ', -, hρ, -, hρF, hρF'⟩ := hlev s₁ ⟨by linarith, by linarith⟩
      have hF₂ : ∀ {y}, e₀ + 3 / 2 * δ < F y → u < y ∧ y < u' := fun {y} hy => by
        have h6 : y ∈ Icc u u' := not_not.1 fun h => ((huF y).2 h).not_gt hy
        have h7 := fun h => hy.ne' ((huF' y).2 h)
        exact ⟨h6.1.lt_of_ne fun h => h7 (Or.inl h.symm), h6.2.lt_of_ne fun h => h7 (Or.inr h)⟩
      have hFv := (hvF' v).2 (Or.inl rfl)
      have hFv' := (hvF' v').2 (Or.inr rfl)
      obtain ⟨Δ, hΔ, hΔs⟩ := hs₁.2
      have huv := (hF₂ (by linarith : _ < F v)).1
      have hvu := (hF₂ (by linarith : _ < F v')).2
      have hR' : Icc u u' ×ˢ Icc (e₀ + δ) e ⊆ R := hR ▸ prod_mono
        (Icc_subset_Icc (by linarith) (by linarith)) (Icc_subset_Icc (by linarith) he)
      have hS' : ∀ s ∈ S, s ∈ Icc (e₀ + δ) e → s = s₁ := fun s hs h => by
        obtain h6 | h6 | h6 := lt_trichotomy s s₁
        · linarith [hmax₀ s hs h6, h.1]
        · exact h6
        · have h7 := not_lt.1 fun h7 => (hmax s ⟨hs, h7⟩).not_gt h6
          exact absurd ⟨h7, h.2⟩ (hSe s hs)
      have hΔ₁ : ∀ q ∈ Icc u u' ×ˢ Icc (e₀ + δ) e, ∀ Δ' ∈ K.disks, p q ∈ Δ' → Δ' = Δ ∧ q.2 = s₁ :=
        fun q hq Δ' hΔ' h => by
          obtain ⟨h6, h7⟩ := hSR q (hR' hq) Δ' hΔ' h
          have h8 := hS' _ h6 hq.2
          exact ⟨eq_of_mem_disks hΔ' hΔ (h8 ▸ h7 0 h0) hΔs, h8⟩
      have hout : ∀ y ∉ Ioo v v', κ₁ (F y) = κ (F y) := fun y hy => by
        have h6 : F y ≤ e₀ + 2 * δ := by
          by_cases h7 : y ∈ Icc v v'
          · refine ((hvF' y).2 ?_).le
            by_contra h8
            rw [not_or] at h8
            exact hy ⟨h7.1.lt_of_ne (Ne.symm h8.1), h7.2.lt_of_ne h8.2⟩
          · exact ((hvF y).2 h7).le
        rw [hκ₁c _ h6, hκc _ (by linarith)]
      have hin : ∀ y ∈ Icc u u', κ₁ (F y) ∈ Ioo (e₀ + δ) s₁ ∧ κ (F y) ∈ Ioo (e₀ + δ) e :=
        fun y hy => by
        have h6 : e₀ + 3 / 2 * δ ≤ F y := not_lt.1 fun h => (huF y).1 h hy
        constructor
        · obtain h7 | h7 := le_total (F y) (e₀ + 2 * δ)
          · rw [hκ₁c _ h7]
            constructor <;> linarith
          · have h8 := hκ₁e _ h7
            constructor <;> linarith [h8.1, h8.2]
        · obtain h7 | h7 := le_total (F y) c
          · rw [hκc _ h7]
            constructor <;> linarith
          · have h8 := hκe _ ⟨h7, (hFI y).2⟩
            constructor <;> linarith [h8.1, h8.2]
      have hcap : ∀ h : ℝ → ℝ, (K.undotted \ p '' R ∪ p '' {q ∈ R | q.2 = h q.1}) ∩
          p '' (Icc u u' ×ˢ Icc (e₀ + δ) e) =
            p '' {q ∈ Icc u u' ×ˢ Icc (e₀ + δ) e | q.2 = h q.1} := fun h => by
        rw [union_inter_distrib_right, (disjoint_sdiff_left.mono_right (image_mono hR')).inter_eq,
          empty_union, ← hp.2.1.image_inter (sep_subset _ _) hR']
        congr 1
        ext q
        exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hR' h.1, h.2⟩, h.1⟩⟩
      have hsame : ∀ q ∉ Icc u u' ×ˢ Icc (e₀ + δ) e, q.2 = κ₁ (F q.1) ↔ q.2 = κ (F q.1) :=
        fun q hq => by
        by_cases h6 : q.1 ∈ Icc u u'
        · obtain ⟨h7, h8⟩ := hin q.1 h6
          exact iff_of_false (fun h => hq ⟨h6, h ▸ ⟨h7.1.le, by linarith [h7.2]⟩⟩)
            fun h => hq ⟨h6, h ▸ Ioo_subset_Icc_self h8⟩
        · rw [hout _ fun h => h6 ⟨huv.le.trans h.1.le, h.2.le.trans hvu.le⟩]
      refine isPush_of_graphs (p := p) (f := fun y => κ₁ (F y)) (g := fun y => κ (F y)) (Δ := Δ)
        huv hvv hvu (by linarith : e₀ + δ < s₁) (hs₁c.trans hce) rfl ?_ (hM₁d ▸ hΔ)
          (hMd.trans hM₁d.symm) ?_ ?_ ?_
        (hκ₁.comp hF) (hκ.comp hF) hout hin ?_ ?_
      · exact ⟨hp.1, hp.2.1.mono hR', hp.2.2.1.mono_left hR', fun q hq => hp.2.2.2 q (hR' hq)⟩
      · rw [dotted_eq, hM₁d, ← dotted_eq]
        exact hr.mono_right (image_mono hR')
      · ext x
        constructor
        · rintro ⟨⟨q, hq, rfl⟩, h6⟩
          exact ⟨q, ⟨hq, (hΔ₁ q hq Δ hΔ h6).2⟩, rfl⟩
        · rintro ⟨q, ⟨hq, h6⟩, rfl⟩
          refine ⟨mem_image_of_mem p hq, ?_⟩
          have h7 := (hSR (0, s₁) (hR ▸ ⟨h0, hs₁.1⟩) Δ hΔ hΔs).2 q.1 (hR ▸ hR' hq : q ∈ _ ×ˢ _).1
          rwa [← h6] at h7
      · rintro Δ' hΔ' hne
        rw [disjoint_right]
        rintro _ ⟨q, hq, rfl⟩ h6
        exact hne (hΔ₁ q hq Δ' (hM₁d ▸ hΔ') h6).1
      · rw [← ncard_pair hρ.ne]
        congr 1
        ext y
        refine (and_congr_right' ((h4 y s₁ hs₁c).trans (hρF' y))).trans
          (and_iff_right_of_imp fun h => Ioo_subset_Icc_self (hF₂ ?_))
        rw [(hρF' y).2 h]
        linarith
      · refine ⟨?_, hM₁u ▸ hcap fun y => κ₁ (F y), hMu ▸ hcap fun y => κ (F y)⟩
        rw [hM₁u, hMu, union_sdiff_distrib, union_sdiff_distrib]
        congr 1
        ext x
        constructor <;> rintro ⟨⟨q, ⟨hq, h6⟩, rfl⟩, h7⟩
        · exact ⟨⟨q, ⟨hq, (hsame q fun h => h7 (mem_image_of_mem p h)).1 h6⟩, rfl⟩, h7⟩
        · exact ⟨⟨q, ⟨hq, (hsame q fun h => h7 (mem_image_of_mem p h)).2 h6⟩, rfl⟩, h7⟩
  refine key _ (-5) 0 id (by norm_num) (by norm_num)
    (by norm_num) le_rfl contDiff_id (fun _ _ => rfl)
    (fun t ht => ⟨ht.1, by simp only [id]; linarith [ht.2]⟩) (fun s hs h => ?_) rfl
  linarith [(hSI hs).2, h.1]

/-- **Fingers.** An arc of a Kirby tangle is pulled along a band through disks. -/
theorem exists_finger {K : CubeTangle X Y} {b : ℝ × ℝ → ℝ × ℝ × ℝ} {f : ℝ → ℝ} {R : Set (ℝ × ℝ)}
    (hR : R = Icc (0, -3) (7, 3)) (hb : IsFlatPiece b R) (hr : Disjoint K.dotted (b '' R))
    (hK : K.undotted ∩ b '' R = b '' {q ∈ R | q.1 = 6})
    (hd : ∀ i, ∀ w ∈ closedBall (0 : ℂ) 1, ∀ q ∈ R, K.toKirbyTangle.disk i w = b q →
      q.1 ∈ Ioo 5 6 ∧ fderiv ℝ b q (1, 0) ∉ range (fderiv ℝ (K.toKirbyTangle.disk i) w) ∧
        ∀ y ∈ Icc (-3 : ℝ) 3, b (q.1, y) ∈ K.toKirbyTangle.disk i '' closedBall 0 1)
    (hf : ContDiff ℝ ∞ f) (hf1 : ∀ y, |y| ≤ 2 → f y = 1) (hf6 : ∀ y, 5 / 2 ≤ |y| → f y = 6)
    (hf' : ∀ y, |y| ∈ Ioo 2 (5 / 2) → 0 < y * deriv f y) : ∃ M : CubeTangle X Y,
      K.TwoEquivalent M ∧ M.disks = K.disks ∧
        M.undotted = K.undotted \ b '' R ∪ b '' {q ∈ R | q.1 = f q.2} := by
  -- a quarter turn of the band
  let σ : ℝ × ℝ → ℝ × ℝ := fun q => (-q.2, q.1)
  have hσ : ContDiff ℝ ∞ σ := contDiff_snd.neg.prodMk contDiff_fst
  have hσR : ∀ q, σ q ∈ R ↔ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-7 : ℝ) 0 := fun q => by
    rw [hR]
    simp only [σ, mem_Icc, mem_prod, Prod.le_def]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hσd : ∀ q v, fderiv ℝ σ q v = (-v.2, v.1) := fun q v => by
    have h : HasFDerivAt σ ((-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (.fst ℝ ℝ ℝ)) q :=
      hasFDerivAt_snd.neg.prodMk hasFDerivAt_fst
    rw [h.fderiv]
    rfl
  have him : ∀ P : ℝ × ℝ → Prop, (b ∘ σ) '' {q ∈ Icc (-3) 3 ×ˢ Icc (-7) 0 | P (σ q)} =
      b '' {q ∈ R | P q} := fun P => by
    rw [image_comp]
    congr 1
    ext q
    constructor
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      exact ⟨(hσR q).2 h1, h2⟩
    · rintro ⟨h1, h2⟩
      have h3 : σ (q.2, -q.1) = q := by simp [σ]
      exact ⟨(q.2, -q.1), ⟨(hσR _).1 (by rwa [h3]), by rwa [h3]⟩, h3⟩
  have him' : (b ∘ σ) '' (Icc (-3) 3 ×ˢ Icc (-7) 0) = b '' R := by
    simpa only [sep_true] using him fun _ => True
  refine (exists_finger_up (K := K) (p := b ∘ σ) (F := fun y => -f y) rfl
    (hb.comp hσ (fun q hq => (hσR q).2 hq) ?_ ?_) (him' ▸ hr) ?_ ?_ hf.neg (fun y hy => ?_)
      (fun y hy => ?_) fun y hy => ?_).imp fun M hM => ⟨hM.1, hM.2.1, ?_⟩
  · rintro q - q' - h
    exact Prod.ext (Prod.ext_iff.1 h).2 (neg_injective (Prod.ext_iff.1 h).1)
  · rintro q - v v' h
    rw [hσd, hσd] at h
    exact Prod.ext (Prod.ext_iff.1 h).2 (neg_injective (Prod.ext_iff.1 h).1)
  · rw [him', hK, ← him fun q => q.1 = 6]
    ext x
    constructor
    · rintro ⟨⟨y, t⟩, ⟨⟨hy, -⟩, h⟩, rfl⟩
      exact ⟨y, hy, by simp only [σ, comp_apply] at h ⊢; rw [h, neg_neg]⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(y, -6), ⟨⟨hy, by norm_num⟩, neg_neg _⟩, rfl⟩
  · intro i w hw q hq e
    obtain ⟨h1, h2, h3⟩ := hd i w hw (σ q) ((hσR q).2 hq) e
    refine ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, ?_, h3⟩
    rw [fderiv_comp q (hb.1.differentiable (by simp) _) (hσ.differentiable (by simp) q)]
    rintro ⟨u, hu⟩
    refine h2 ⟨-u, ?_⟩
    rw [map_neg, hu, ContinuousLinearMap.comp_apply, hσd, ← map_neg]
    simp
  · rw [hf1 y hy]
  · rw [hf6 y hy]
  · have h1 := hf' y hy
    rw [deriv.fun_neg]
    linarith
  · rw [hM.2.2, him', ← him fun q => q.1 = f q.2]
    simp only [σ, neg_eq_iff_eq_neg]

end Kirby.CubeTangle

end
