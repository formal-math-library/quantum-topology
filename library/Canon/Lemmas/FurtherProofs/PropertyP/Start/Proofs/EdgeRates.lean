/-
Fields that cross the edge of a side where its sign tells, and the outer field on a thin cut.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.KnotStart
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Edge
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.EdgeFlow
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.OuterField
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.PropertyP.Edge.Proofs.Crossing

/-!
# Fields across the edge of a side

A field crosses the edge of the side `0 ≤ h` along the sign `s` when it leaves where `s` is
positive, enters where `s` is negative and touches the side from outside where `s` vanishes, all
to first order.  This depends only on the side and on the signs of `s` on its edge.  The outer field
of a surface exterior crosses the edge of every thin cut along the surface.

## Main definitions and results

* `FurtherProofs.PropertyP.eventually_crossesEdge`
-/

noncomputable section

open Set Filter Function Topology Metric
open Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

/-- On the unit circle near one the imaginary part outweighs any fixed multiple of the squared
distance from one. -/
private theorem gauge_mul_lt {ε a h r i M : ℝ} (hε : 0 < ε) (hh : 3 / 4 ≤ h) (he : a * h = ε)
    (ha : a = 2 - 2 * r) (hn : r * r + i * i = 1) (hεM : 3 * ε * (M ^ 2 + 1) ≤ 1) :
    a * M < h * |i| := by
  have ha0 : 0 < a := pos_of_mul_pos_left (he ▸ hε) (by linarith)
  have ha1 : a ≤ 4 / 3 * ε := by nlinarith
  have hi : i * i = a * (1 - a / 4) := by rw [ha]; linear_combination hn
  have hε3 : ε ≤ 1 / 3 := by nlinarith [sq_nonneg M]
  have hM : a * M ^ 2 ≤ 4 / 9 := by nlinarith [sq_nonneg M]
  have key : (a * M) ^ 2 < (h * |i|) ^ 2 := by
    rw [mul_pow h, sq_abs]
    have h1 : (a * M) ^ 2 ≤ a * (4 / 9) := by nlinarith
    have h2 : a * (8 / 9) ≤ i ^ 2 := by nlinarith
    have h3 : 9 / 16 ≤ h ^ 2 := by nlinarith
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) key

variable {K : Canon.Knot} {F : SeifertSurface K.1}
  {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {φ : SphereThree → ℂ}
  {V : SphereThree → EuclideanSpace ℝ (Fin 3)}

/-- The squared distance from one on the unit circle. -/
private theorem cutGauge_eq {x : SphereThree} (hx : ‖φ x‖ = 1) :
    (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 ∧ Piece.cutGauge φ x = 2 - 2 * (φ x).re := by
  have h : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hx, one_pow]
  refine ⟨h, ?_⟩
  rw [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im]
  linear_combination h

/-- The rates at which a field that turns the angle at unit speed moves the height and the sign of
a cut. -/
private theorem rate_cut (hX : IsSurfaceExterior F τ E φ) (ε : ℝ) {x : SphereThree}
    (hx : 0 ≤ E.height x) (hV : turnRate V φ x = 1) :
    rateAlong V (E.cutHeight φ ε) x =
        2 * (φ x).im * E.height x + Piece.cutGauge φ x * rateAlong V E.height x ∧
      rateAlong V (E.cutSign φ) x =
        4 * (φ x).im - (rateAlong V E.height x * (φ x).im + E.height x * (φ x).re) := by
  obtain ⟨hr, hi⟩ :=
    rateAlong_re_im_of_norm_eq_one hX.isSheet.contMDiff (eventually_norm_eq_one hX hx) V
  rw [hV, one_mul] at hr hi
  have hga := (Piece.contMDiff_cutGauge hX.isSheet.contMDiff).mdifferentiableAt (by simp) (x := x)
  have hhd := E.isCompactSide.contMDiff.mdifferentiableAt (by simp) (x := x)
  have hid : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
    (Complex.imCLM.contDiff.contMDiff.comp hX.isSheet.contMDiff).mdifferentiableAt (n := ∞)
      (by simp)
  have hg : rateAlong V (Piece.cutGauge φ) x = 2 * (φ x).im := by
    have he : Piece.cutGauge φ =ᶠ[𝓝 x] fun y => (fun t : ℝ => 2 - 2 * t) ((φ y).re) := by
      filter_upwards [eventually_norm_eq_one hX hx] with y hy using (cutGauge_eq hy).2
    rw [rateAlong, he.mfderiv_eq]
    show rateAlong V (fun y => (fun t : ℝ => 2 - 2 * t) ((φ y).re)) x = _
    rw [rateAlong_real_comp V (u := fun y => (φ y).re) (f := fun t : ℝ => 2 - 2 * t) (by fun_prop)
      ((Complex.reCLM.contDiff.contMDiff.comp
        hX.isSheet.contMDiff).mdifferentiableAt (n := ∞) (by simp)), hr,
      deriv_const_sub, deriv_const_mul_field, deriv_id'']
    ring
  constructor
  · rw [show E.cutHeight φ ε = fun y => Piece.cutGauge φ y * E.height y + -ε from rfl,
      rateAlong_add V (u := fun y => Piece.cutGauge φ y * E.height y) (hga.mul hhd)
        mdifferentiableAt_const, rateAlong_mul V hga hhd, rateAlong_const, hg]
    ring
  · rw [show E.cutSign φ = fun y => 2 * Piece.cutGauge φ y +
        (-1 : ℝ) * (E.height y * (φ y).im) from funext fun y => by
          rw [Piece.cutSign, hX.sign_eq]; ring,
      rateAlong_add V (u := fun y => 2 * Piece.cutGauge φ y)
        (v := fun y => (-1 : ℝ) * (E.height y * (φ y).im)) (mdifferentiableAt_const.mul hga)
        (mdifferentiableAt_const.mul (hhd.mul hid)),
      rateAlong_mul V mdifferentiableAt_const hga,
      rateAlong_mul V (v := fun y => E.height y * (φ y).im) mdifferentiableAt_const (hhd.mul hid),
      rateAlong_mul V hhd hid, rateAlong_const, rateAlong_const, hg, hi]
    ring

/-- **The outer field on a thin cut.** Every thin cut of a surface exterior along the surface is
crossed by the outer field where the sign of the cut tells, and off its open side the field turns
the angle at unit speed. -/
theorem eventually_crossesEdge (hX : IsSurfaceExterior F τ E φ) {δ : ℝ} (hδ : 0 < δ)
    (hVs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) SphereThree))
    (hV : ∀ x, 0 ≤ E.height x →
      (E.height x ≤ 3 / 4 ∨ 1 - δ ≤ (φ x).re → turnRate V φ x = 1) ∧
      (E.height x ≤ 3 / 4 → rateAlong V E.height x = -4)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), CrossesEdge V (E.cutHeight φ ε) (E.cutSign φ) ∧
      ∀ x, 0 ≤ E.height x → E.cutHeight φ ε x ≤ 0 → turnRate V φ x = 1 := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_univ.image
    (contMDiff_rateAlong E.isCompactSide.contMDiff hVs).continuous.abs).bddAbove
  set M := max M₀ 2
  have hM : ∀ x, |rateAlong V E.height x| ≤ M := fun x =>
    (hM₀ (mem_image_of_mem _ (mem_univ x))).trans (le_max_left _ _)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min δ (1 / (3 * (M ^ 2 + 1))) by positivity)]
    with ε ⟨hε, hεlt⟩
  have hεδ : ε < δ := hεlt.trans_le (min_le_left _ _)
  have hεM : 3 * ε * (M ^ 2 + 1) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (hεlt.le.trans (min_le_right _ _))
    linarith
  have hturn : ∀ x, 0 ≤ E.height x → E.cutHeight φ ε x ≤ 0 → turnRate V φ x = 1 :=
    fun x hx hc => by
      refine (hV x hx).1 ?_
      by_contra hne
      obtain ⟨h1, h2⟩ := not_or.1 hne
      rw [not_le] at h1 h2
      rw [Piece.cutHeight, (cutGauge_eq (hX.isSheet.norm_eq_one x hx)).2] at hc
      nlinarith
  refine ⟨?_, hturn⟩
  set a := Piece.cutGauge φ
  have hcs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (E.cutSign φ) :=
    Piece.contMDiff_cutSign hX.isSheet.contMDiff
  have hch : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (E.cutHeight φ ε) :=
    Piece.contMDiff_cutHeight hX.isSheet.contMDiff ε
  have hsign : ∀ x, E.cutSign φ x = 2 * a x - E.height x * (φ x).im := fun x => by
    rw [Piece.cutSign, hX.sign_eq, mul_comm]
  -- the data of a point of the edge
  have hedge : ∀ x, E.cutHeight φ ε x = 0 → 0 < E.height x ∧ 0 < a x ∧ a x * E.height x = ε :=
    fun x hx => by
      have he : a x * E.height x = ε := sub_eq_zero.1 hx
      have ha0 : 0 ≤ a x := Complex.normSq_nonneg _
      have h : 0 < a x * E.height x := he ▸ hε
      exact ⟨pos_of_mul_pos_right h ha0, ha0.lt_of_ne fun e => by simp [← e] at h, he⟩
  have hhigh : ∀ x, E.cutHeight φ ε x = 0 → 3 / 4 ≤ E.height x →
      a x * M < E.height x * |(φ x).im| := fun x hx h34 => by
    obtain ⟨hn, ha⟩ := cutGauge_eq (hX.isSheet.norm_eq_one x (hedge x hx).1.le)
    exact gauge_mul_lt hε h34 (hedge x hx).2.2 ha hn hεM
  have hlow : ∀ x, E.cutHeight φ ε x = 0 → E.cutSign φ x = 0 → E.height x < 3 / 4 :=
    fun x hx hs => not_le.1 fun h34 => by
      have h1 := hhigh x hx h34
      obtain ⟨h0, ha, -⟩ := hedge x hx
      have h2 : |E.height x * (φ x).im| = |2 * a x| := by
        rw [show E.height x * (φ x).im = 2 * a x by rw [hsign] at hs; linarith]
      rw [abs_mul, abs_of_pos h0, abs_of_pos (show 0 < 2 * a x by linarith)] at h2
      rw [h2] at h1
      nlinarith [le_max_right M₀ 2]
  let κ : SphereThree → ℝ := fun x => max 0 (3 / 4 - E.height x) + |E.cutHeight φ ε x|
  have hκ0 : ∀ x, 0 ≤ κ x := fun x => add_nonneg (le_max_left _ _) (abs_nonneg _)
  have hden : ∀ x, E.cutSign φ x ^ 2 + κ x ≠ 0 := fun x hx => by
    have h1 : E.cutSign φ x = 0 :=
      pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [hκ0 x]) (sq_nonneg _))
    have h2 : κ x = 0 := by simpa [h1] using hx
    have h3 := abs_nonneg (E.cutHeight φ ε x)
    have h4 := le_max_left 0 (3 / 4 - E.height x)
    have h5 := le_max_right 0 (3 / 4 - E.height x)
    have h6 : E.cutHeight φ ε x = 0 := abs_eq_zero.1 (by simp only [κ] at h2; linarith)
    linarith [hlow x h6 h1, show max 0 (3 / 4 - E.height x) = 0 by simp only [κ] at h2; linarith]
  have hκc : Continuous κ :=
    (continuous_const.max (continuous_const.sub E.isCompactSide.contMDiff.continuous)).add
      hch.continuous.abs
  let c : SphereThree → ℝ := fun x =>
    (-(rateAlong V (E.cutHeight φ ε) x * E.cutSign φ x) + 2 * κ x) / (E.cutSign φ x ^ 2 + κ x)
  have hc : Continuous c := (((contMDiff_rateAlong hch hVs).continuous.mul
    hcs.continuous).neg.add (continuous_const.mul hκc)).div ((hcs.continuous.pow 2).add hκc) hden
  refine ⟨⟨c, hc, fun x hx => ?_⟩, fun x hx hs => ?_⟩
  · obtain ⟨h0, ha, -⟩ := hedge x hx
    have hrate := (rate_cut hX ε h0.le (hturn x h0.le hx.le)).1
    simp only [c]
    rcases lt_or_ge (E.height x) (3 / 4) with h34 | h34
    · rw [show rateAlong V (E.cutHeight φ ε) x = -(2 * E.cutSign φ x) by
        rw [hrate, (hV x h0.le).2 h34.le, hsign]; ring]
      rw [show -(-(2 * E.cutSign φ x) * E.cutSign φ x) + 2 * κ x =
        2 * (E.cutSign φ x ^ 2 + κ x) by ring, mul_div_assoc, div_self (hden x), mul_one]
      exact ⟨two_pos, rfl⟩
    · have hκ : κ x = 0 := by simp [κ, hx, h34]
      have hi := hhigh x hx h34
      have hM2 : 2 * a x ≤ a x * M := by nlinarith [le_max_right M₀ 2]
      obtain ⟨h1, h2⟩ := abs_le.1 (hM x)
      have h3 : a x * rateAlong V E.height x ≤ a x * M := mul_le_mul_of_nonneg_left h2 ha.le
      have h4 : -(a x * M) ≤ a x * rateAlong V E.height x := by nlinarith
      have hneg : rateAlong V (E.cutHeight φ ε) x * E.cutSign φ x < 0 := by
        rw [hrate, hsign]
        rcases le_or_gt 0 (φ x).im with h5 | h5
        · rw [abs_of_nonneg h5] at hi
          exact mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith)
        · rw [abs_of_neg h5] at hi
          exact mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
      have hs0 : E.cutSign φ x ≠ 0 := fun e => by simp [e] at hneg
      rw [hκ, mul_zero, add_zero, add_zero]
      exact ⟨div_pos (neg_pos.2 hneg) (by positivity), by field_simp⟩
  · obtain ⟨h0, ha, -⟩ := hedge x hx
    obtain ⟨hn, hgauge⟩ := cutGauge_eq (hX.isSheet.norm_eq_one x h0.le)
    replace hgauge : a x = 2 - 2 * (φ x).re := hgauge
    rw [(rate_cut hX ε h0.le (hturn x h0.le hx.le)).2, (hV x h0.le).2 (hlow x hx hs).le]
    rw [hsign] at hs
    refine pos_of_mul_pos_right (a := a x) ?_ ha.le
    have hr : (φ x).re < 1 := by linarith
    have hr' : -1 ≤ (φ x).re := by nlinarith [mul_self_nonneg (φ x).im]
    rw [show a x * (4 * (φ x).im - (-4 * (φ x).im + E.height x * (φ x).re)) =
        E.height x * ((1 - (φ x).re) * (4 + 2 * (φ x).re)) by
      linear_combination 4 * (φ x).im * hs + 4 * E.height x * hn -
        E.height x * (φ x).re * hgauge]
    exact mul_pos h0 (mul_pos (by linarith) (by linarith))

/-- **The first piece with its field.** The exterior of a knot cut along a surface of least genus
is, for every small width, a taut piece with connected edge, one suture and nothing to fill.  One
smooth field crosses all their edges where the signs tell, and turns the angle at unit speed in
the rest of the exterior. -/
theorem exists_firstPiece (hX : IsSurfaceExterior F τ E φ) {g : ℕ} (hg : K.1.HasSeifertGenus g)
    (hF : F.HasGenus g) :
    ∃ V : SphereThree → EuclideanSpace ℝ (Fin 3),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) SphereThree)) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ P : Piece SphereThree, P.IsTaut ∧ IsConnected P.edge ∧
        P.sutures.Nonempty ∧ P.filled = ∅ ∧ P.height = E.cutHeight φ ε ∧
        CrossesEdge V P.height P.sign ∧
        ∀ x, 0 ≤ E.height x → P.height x ≤ 0 → turnRate V φ x = 1 := by
  obtain ⟨V, δ, hδ, hVs, hV⟩ := exists_outerField hX
  refine ⟨V, hVs, ?_⟩
  filter_upwards [hX.eventually_exists_taut_unfilled hg hF, eventually_crossesEdge hX hδ hVs hV,
    self_mem_nhdsWithin] with ε ⟨P, hadm, hh, hsign, _, htaut, hcon, hne, hfill⟩ ⟨hc, hturn⟩ hε
  refine ⟨P, htaut, hcon, hne, hfill, hh, ?_, hh ▸ hturn⟩
  rw [← hh] at hc
  exact hc.congr_sign P.isCompactSide (fun x hx => ⟨(hsign x hx).1.symm, (hsign x hx).2.symm⟩)
    (Piece.contMDiff_cutSign hX.isSheet.contMDiff) P.contMDiff_sign
    (hh ▸ (hadm.2 ε ⟨hε, le_rfl⟩).2)
    fun x hx hx' => P.transverse x hx (by rw [hx', abs_zero]; exact zero_le_one)

end FurtherProofs.PropertyP

end
