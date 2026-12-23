/-
The two halves of a join of cylinders over orbifolds.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.PlaneOrientation
import Canon.Lemmas.FurtherProofs.Excision.Proofs.SquareLift
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Given
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Half

/-!
# The two halves of a join

The part of a join at negative times is the standard cobordism from `Y` to the closed orbifold `Y'`
that arises from `Y` by cutting and gluing crosswise.  The part at positive times is the standard
cobordism back.

## Main definition

* `FurtherProofs.Orbifold.Join.IsClock τ`: a change of the time onto the negative times.

## Main results

* `FurtherProofs.Orbifold.Join.exists_isClock`: a clock which is given from some time on.
* `FurtherProofs.Orbifold.Join.IsJoin.exists_early`: negative times.
* `FurtherProofs.Orbifold.Join.IsJoin.exists_late`: positive times.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter
open FurtherProofs.InstantonKnot.Join (fold im_fold analyticAt_fold)
open FarTopology.Excision

noncomputable section

namespace FurtherProofs.Orbifold.Join

/-- The function `τ` maps the line onto the negative times.  It is increasing, and a translation
near zero. -/
structure IsClock (τ : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ τ
  deriv_pos (s : ℝ) : 0 < deriv τ s
  range_eq : range τ = Iio 0
  eventually_eq : ∀ᶠ s in 𝓝 0, τ s = s - 1

/-- **A clock** which is a translation at negative times and is given from the time `r` on. -/
theorem exists_isClock {r : ℝ} (hr : 1 ≤ r) : ∃ τ, IsClock τ ∧ (∀ s ≤ 0, τ s = s - 1) ∧
    ∀ s, r ≤ s → τ s = -(2 + s - r)⁻¹ := by
  obtain ⟨τ, hτ, hd, hτr, h0, h1⟩ := exists_halfClock
  obtain ⟨Φ, -, hΦ, h2, h3, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := 1 / 4) (b := r)
    (α₀ := 1) (β₀ := 0) (α₁ := 1) (β₁ := 1 - r) (by linarith) one_pos one_pos (by linarith)
  have h4 (s : ℝ) (hs : s ≤ 1 / 4) : τ (Φ s) = s - 1 := by
    rw [h2 s hs, one_mul, add_zero, h0 s hs]
  refine ⟨τ ∘ Φ, ⟨hτ.comp Φ.contDiff, fun s => ?_, ?_, ?_⟩, fun s hs => h4 s (by linarith),
    fun s hs => ?_⟩
  · rw [deriv_comp _ (hτ.differentiable (by simp) _) (Φ.contDiff.differentiable (by simp) _)]
    exact mul_pos (hd _) (hΦ s)
  · exact (Φ.surjective.range_comp τ).trans hτr
  · filter_upwards [eventually_le_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with s hs using h4 s hs
  · rw [Function.comp_apply, h3 s hs, h1 _ (by linarith)]
    ring_nf

/-- The map `L` of the plane lifts the change `τ` of the time to the double coverings. -/
private structure IsPlaneLift (τ : ℝ → ℝ) (L : ℂ → ℂ) : Prop where
  injective : Function.Injective L
  isLocalDiffeomorph : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L
  det_pos (w : ℂ) : 0 < (fderiv ℝ L w).det
  ne_zero (w : ℂ) : L w ≠ 0
  mem_range (w : ℂ) : w ≠ 0 → (fold w).im ∈ range τ → w ∈ range L
  fold_apply (w : ℂ) : fold (L w) = ⟨(square w).re, τ (square w).im⟩

/-- Complex conjugation of the plane below a join. -/
private theorem fold_conj (w : ℂ) : fold (conj w) = conj (fold w) := by
  rw [fold, fold, map_div₀, map_sub, map_inv₀, Complex.conj_ofNat]

/-- The determinant is positive if the time is changed by a translation near one point. -/
private theorem det_fderiv_pos {τ : ℝ → ℝ} {L : ℂ → ℂ}
    (hL : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L) {w₀ : ℂ} (h0 : w₀ ≠ 0) (h1 : L w₀ ≠ 0)
    (h : ∀ w, fold (L w) = ⟨(square w).re, τ (square w).im⟩) {c : ℝ}
    (hc : ∀ᶠ s in 𝓝 (square w₀).im, τ s = s + c) (w : ℂ) : 0 < (fderiv ℝ L w).det := by
  refine Manifold.det_fderiv_pos hL (w₀ := w₀) (F := fold) (G := fun w => square w + c * Complex.I)
    (analyticAt_fold h1).differentiableAt.hasDerivAt
    ((((hasDerivAt_id w₀).pow 2).const_mul (-Complex.I)).add_const _) (by simpa) ?_ w
  have h2 : Continuous fun w => (square w).im := by
    unfold square
    fun_prop
  filter_upwards [h2.continuousAt.eventually hc] with w hw
  refine (h w).trans ?_
  rw [hw]
  apply Complex.ext <;> simp

/-- A point over zero. -/
private theorem square_one_add_I : 1 + Complex.I ≠ 0 ∧ (square (1 + Complex.I)).im = 0 := by
  refine ⟨fun h => one_ne_zero (α := ℝ) ?_, ?_⟩
  · simpa using congrArg Complex.re h
  · rw [im_square]
    simp

/-- The plane is stretched onto the half plane of negative times. -/
private theorem exists_lift {τ : ℝ → ℝ} (h : IsClock τ) : ∃ L : ℂ → ℂ, IsPlaneLift τ L ∧
    (∀ w, 0 < w.re → 1 < ‖L w‖) ∧ ∀ w, w.re < 0 → ‖L w‖ < 1 := by
  obtain ⟨L, hL, hLr, hL'⟩ := exists_squareLift h.contDiff h.deriv_pos h.range_eq h.eventually_eq
  let c (w : ℂ) : ℂ := Complex.I * conj w
  have hc (w : ℂ) : c (c w) = w := by
    simp only [c, map_mul, Complex.conj_conj, Complex.conj_I, ← mul_assoc, mul_neg,
      Complex.I_mul_I, neg_neg, one_mul]
  have hn (w : ℂ) : ‖c w‖ = ‖w‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj]
  have hi (w : ℂ) : (c w).im = w.re := by simp [c]
  have hcd : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c := isLocalDiffeomorph_mul_conj Complex.I_ne_zero
  have h2 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun w => c (L (c w)) := fun w =>
    (hcd w).comp _ _ ((hL' _).2.1.comp _ _ (hcd _))
  have h3 (w : ℂ) : c (L (c w)) ≠ 0 := fun h => by
    have h4 : (L (c w)).re < 0 := hLr.le ⟨_, rfl⟩
    rw [← hi, h] at h4
    exact h4.false
  have h4 (w : ℂ) : fold (c (L (c w))) = ⟨(square w).re, τ (square w).im⟩ := by
    have h5 : c w ^ 2 = -conj (w ^ 2) := by
      rw [mul_pow, Complex.I_sq, map_pow, neg_one_mul]
    rw [fold_I_mul, doublePlane_conj, (hL' _).1, h5, square]
    generalize w ^ 2 = w'
    apply Complex.ext <;> simp
  refine ⟨fun w => c (L (c w)), ⟨?_, h2, ?_, h3, ?_, h4⟩, fun w hw => ?_, fun w hw => ?_⟩
  · exact (Function.LeftInverse.injective hc).comp
      (hL.comp (Function.LeftInverse.injective hc))
  · refine det_fderiv_pos h2 square_one_add_I.1 (h3 _) h4 (c := -1) ?_
    rw [square_one_add_I.2]
    exact h.eventually_eq
  · intro w _ hw
    have h5 : fold w = c (TorusExcision.doublePlane (c w)) := by
      nth_rw 1 [← hc w]
      exact (fold_I_mul _).trans (congrArg _ (doublePlane_conj _))
    have h6 : (fold w).im < 0 := h.range_eq.le hw
    rw [h5, hi] at h6
    obtain ⟨w', h5⟩ := hLr.ge (re_doublePlane_neg_iff.1 h6)
    exact ⟨c w', (congrArg c ((congrArg L (hc w')).trans h5)).trans (hc w)⟩
  · exact (hn _).symm ▸ (hL' _).2.2.1 ((hi w).symm ▸ hw)
  · exact (hn _).symm ▸ (hL' _).2.2.2 ((hi w).symm ▸ hw)

/-- **The double covering of the plane is stretched** onto that of the half plane of negative
times. -/
theorem IsClock.exists_planeLift {τ : ℝ → ℝ} (h : IsClock τ) : ∃ L : ℂ → ℂ, Function.Injective L ∧
    (∀ w, L w ≠ 0 ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L w ∧ 0 < (fderiv ℝ L w).det) ∧
    (∀ w, w ≠ 0 → (fold w).im < 0 → w ∈ range L) ∧
    (∀ w, fold (L w) = ⟨(square w).re, τ (square w).im⟩) ∧ (∀ w, 0 < w.re → 1 < ‖L w‖) ∧
      ∀ w, w.re < 0 → ‖L w‖ < 1 := by
  obtain ⟨L, hL, h2, h3⟩ := exists_lift h
  exact ⟨L, hL.injective, fun w => ⟨hL.ne_zero w, hL.isLocalDiffeomorph w, hL.det_pos w⟩,
    fun w hw hw' => hL.mem_range w hw (h.range_eq.ge hw'), hL.fold_apply, h2, h3⟩

/-- A clock, read backwards. -/
theorem IsClock.neg {τ : ℝ → ℝ} (h : IsClock τ) : ContDiff ℝ ∞ (fun s => -τ (-s)) ∧
    (∀ s, 0 < deriv (fun s => -τ (-s)) s) ∧ range (fun s => -τ (-s)) = Ioi 0 := by
  refine ⟨(h.contDiff.comp contDiff_neg).neg, fun s => ?_, ?_⟩
  · rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
    exact h.deriv_pos _
  · ext x
    constructor
    · rintro ⟨s, rfl⟩
      exact neg_pos.2 (show τ (-s) < 0 from h.range_eq.le ⟨-s, rfl⟩)
    · intro hx
      obtain ⟨s, hs⟩ := h.range_eq.ge (neg_neg_iff_pos.2 hx : -x < 0)
      exact ⟨-s, by simp [hs]⟩

/-- The plane is stretched onto the half plane of positive times. -/
private theorem exists_lift_pos {τ : ℝ → ℝ} (hτ : IsClock τ) :
    ∃ L : ℂ → ℂ, IsPlaneLift (fun s => -τ (-s)) L ∧ (∀ w, w.im < 0 → 1 < ‖L w‖) ∧
      ∀ w, 0 < w.im → ‖L w‖ < 1 := by
  obtain ⟨L, h, h2, h3⟩ := exists_lift hτ
  let c (w : ℂ) : ℂ := -Complex.I * conj w
  have hc (w : ℂ) : c (c w) = w := by
    simp only [c, map_mul, Complex.conj_conj, Complex.conj_I, ← mul_assoc, neg_mul, map_neg,
      Complex.I_mul_I, neg_neg, one_mul]
  have hi (w : ℂ) : (c w).re = -w.im := by simp [c]
  have h4 : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun w => conj (L (c w)) := fun w =>
    (isLocalDiffeomorph_mul_conj (neg_ne_zero.2 Complex.I_ne_zero) w).comp _ _
      ((h.isLocalDiffeomorph _).comp _ _ (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph _))
  have h5 (w : ℂ) : conj (L (c w)) ≠ 0 := (map_ne_zero _).2 (h.ne_zero _)
  have h6 (w : ℂ) : fold (conj (L (c w))) = ⟨(square w).re, -τ (-(square w).im)⟩ := by
    have h7 : square (c w) = conj (square w) := by
      simp [square, c, mul_pow]
    rw [fold_conj, h.fold_apply, h7]
    apply Complex.ext <;> simp
  refine ⟨fun w => conj (L (c w)), ⟨?_, h4, ?_, h5, ?_, h6⟩, fun w hw => ?_, fun w hw => ?_⟩
  · exact (starRingEnd ℂ).injective.comp (h.injective.comp (Function.LeftInverse.injective hc))
  · refine det_fderiv_pos (τ := fun s => -τ (-s)) h4 square_one_add_I.1 (h5 _) h6 (c := 1) ?_
    rw [square_one_add_I.2]
    filter_upwards [(continuous_neg.tendsto' 0 0 neg_zero).eventually hτ.eventually_eq] with s hs
    rw [hs]
    ring
  · rintro w hw ⟨s, hs⟩
    obtain ⟨z, hz⟩ := h.mem_range (conj w) ((map_ne_zero _).2 hw) ⟨-s, by
      rw [fold_conj, Complex.conj_im, ← hs, neg_neg]⟩
    refine ⟨c z, ?_⟩
    beta_reduce
    rw [hc, hz, Complex.conj_conj]
  · rw [RCLike.norm_conj]
    exact h2 _ (by rw [hi]; linarith)
  · rw [RCLike.norm_conj]
    exact h3 _ (by rw [hi]; linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y Y' : Type*} [TopologicalSpace Y]
  [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y'] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type*} [TopologicalSpace S]
  [Nonempty S] [OrbifoldSpace I' S] {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  [FiniteDimensional ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I₄ N] {Z : Type*} [TopologicalSpace Z]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod I) Z] {n : ℕ} {T : MetricFrame I Y (n + 1)}
  {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n} {TN : MetricFrame I₄ N (n + 2)}
  {TZ : MetricFrame (𝓘(ℝ, ℝ).prod I) Z (n + 2)} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'} {i : OpenPartialHomeomorph (ℝ × Y) Z}
  {r : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ} {k : OpenPartialHomeomorph (ℝ × ℝ × S) N}
  {τ : ℝ → ℝ}

/-- **The half at negative times** is the standard cobordism, by any clock `τ`. -/
theorem IsJoin.exists_early (h : IsJoin u i r t) (hu : IsPair u) (hi : T.cylinder.IsPositive TZ i)
    (hr : TS.cylinder.cylinder.IsPositive TZ r) {j : OpenPartialHomeomorph (ℝ × Y) N}
    (hN : IsCobordism u j k) (hj : T.cylinder.IsPositive TN j)
    (hk : TS.cylinder.cylinder.IsPositive TN k) (hτ : IsClock τ) :
    ∃ e : OpenPartialHomeomorph N Z, e.source = univ ∧ e.target = {z | t z < 0} ∧
      TN.IsPositive TZ e ∧ (∀ q ∈ j.source, e (j q) = i (τ q.1, q.2)) ∧
        ∃ L : ℂ → ℂ, (∀ w, L w ≠ 0 ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L w ∧
          0 < (fderiv ℝ L w).det) ∧ ∀ p, e (k p) = r (planeMap L p) := by
  obtain ⟨L, hL, h2, h3⟩ := exists_lift hτ
  obtain ⟨e, he, het, heT, hej, hek⟩ := h.exists_half hu hi hr hN hu hj hk hτ.contDiff hτ.deriv_pos
    (bijOn_id _) (fun y _ => ⟨.refl Y, mem_univ y, .rfl,
      (MetricBundle.trivial T ℝ).isIdentification_refl.toIsIdentification.isPositive⟩) hL.injective
    (fun w => ⟨hL.isLocalDiffeomorph w, hL.det_pos w⟩) hL.ne_zero hL.mem_range hL.fold_apply
    fun w s hw => by
      have h4 : 0 < w.re ↔ 1 < ‖L w‖ := by
        refine ⟨h2 w, fun h4 => (lt_or_gt_of_ne fun h5 => hw ?_).resolve_left
          fun h5 => (h3 w h5).not_gt h4⟩
        rw [re_square, h5, zero_mul, mul_zero]
      simp only [h4, id]
  refine ⟨e, he, ?_, heT, hej, L,
    fun w => ⟨hL.ne_zero w, hL.isLocalDiffeomorph w, hL.det_pos w⟩, hek⟩
  rw [het, hτ.range_eq]
  rfl

/-- **The half at positive times** is the standard cobordism back, by any clock `τ`. -/
theorem IsJoin.exists_late (h : IsJoin u i r t) (hi : T.cylinder.IsPositive TZ i)
    (hr : TS.cylinder.cylinder.IsPositive TZ r) (hΨ : IsFrameCrossing TS T T' u v Ψ)
    {j : OpenPartialHomeomorph (ℝ × Y') N} (hN : IsCobordism v j k)
    (hj : T'.cylinder.IsPositive TN j) (hk : TS.cylinder.cylinder.IsPositive TN k)
    (hτ : IsClock τ) :
    ∃ e : OpenPartialHomeomorph N Z, e.source = univ ∧ e.target = {z | 0 < t z} ∧
      TN.IsPositive TZ e ∧ (∀ q ∈ j.source, e (j q) = i (-τ (-q.1), Ψ.symm q.2)) ∧
        ∃ L : ℂ → ℂ, (∀ w, L w ≠ 0 ∧ IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ L w ∧
          0 < (fderiv ℝ L w).det) ∧ ∀ p, e (k p) = r (planeMap L p) := by
  obtain ⟨L, hL, h2, h3⟩ := exists_lift_pos hτ
  have h4 (b : Bool) (s : S) : Ψ.symm (v b (0, s)) = u b (0, s) :=
    Ψ.symm_apply_eq.2 (hΨ.apply_of_nonpos b 0 s le_rfl).symm
  have h5 (y : Y') : (∀ b s, u b (0, s) ≠ Ψ.symm y) ↔ ∀ b s, v b (0, s) ≠ y := by
    simp only [← h4, Ψ.symm.injective.ne_iff]
  obtain ⟨e, he, het, heT, hej, hek⟩ := h.exists_half hΨ.isPair hi hr hN hΨ.isPair' hj hk
    hτ.neg.1 hτ.neg.2.1 (Ψ.symm.bijOn fun y => h5 y) (fun y hy => by
      obtain ⟨a, ha, h6, h7⟩ := hΨ.exists_isPositive (Ψ.symm y) ((h5 y).2 hy)
      have h8 : a (Ψ.symm y) = y := h6.eq_of_nhds.trans (Ψ.apply_symm_apply y)
      have h9 := a.tendsto_symm ha
      have h10 := a.map_source ha
      rw [h8] at h9 h10
      refine ⟨a.symm, h10, ?_, h7.symm⟩
      filter_upwards [h9.eventually h6, a.open_target.mem_nhds h10] with z hz hz'
      rw [a.right_inv hz'] at hz
      exact (Ψ.symm_apply_eq.2 hz).symm) hL.injective
    (fun w => ⟨hL.isLocalDiffeomorph w, hL.det_pos w⟩) hL.ne_zero hL.mem_range hL.fold_apply
    fun w s hw => by
      rw [re_square, mul_ne_zero_iff_left two_ne_zero, mul_ne_zero_iff] at hw
      rw [Ψ.symm_apply_eq, re_square]
      rcases hw.1.lt_or_gt with h6 | h6 <;> rcases hw.2.lt_or_gt with h7 | h7
      · rw [hΨ.apply_of_pos _ _ _ (by nlinarith), decide_eq_true (h2 w h7),
          decide_eq_false h6.not_gt, Bool.not_true]
      · rw [hΨ.apply_of_nonpos _ _ _ (by nlinarith), decide_eq_false (h3 w h7).not_gt,
          decide_eq_false h6.not_gt]
      · rw [hΨ.apply_of_nonpos _ _ _ (by nlinarith), decide_eq_true (h2 w h7), decide_eq_true h6]
      · rw [hΨ.apply_of_pos _ _ _ (by nlinarith), decide_eq_false (h3 w h7).not_gt,
          decide_eq_true h6, Bool.not_false]
  refine ⟨e, he, ?_, heT, hej, L,
    fun w => ⟨hL.ne_zero w, hL.isLocalDiffeomorph w, hL.det_pos w⟩, hek⟩
  rw [het, hτ.neg.2.2]
  rfl

end FurtherProofs.Orbifold.Join
