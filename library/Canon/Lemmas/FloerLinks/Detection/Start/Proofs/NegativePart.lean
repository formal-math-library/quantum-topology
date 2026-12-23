/-
Lemmas only: the thick surface is a product relative to either signed part of its edge.
-/
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.BandPush
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.TubePush
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# The thick surface relative to the signed parts of its edge

For small widths the inclusion of either signed part of the edge in the thick surface about any
tubes has a homotopy inverse on the other side, and each of its points is joined in it to a fixed
point of the inverse.  So in every component of the thick surface either part is path connected
and carries the loops: this is what makes the inner regions exact.

## Main results

* `FloerLinks.Detection.exists_loop_lift`
* `FloerLinks.Detection.eventually_partRetraction`
* `FloerLinks.Detection.eventually_part_of_isTubeAngle`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FloerLinks.Detection

/-- A loop is in the image of a map of loops that the track of the point conjugates to the
identity. -/
private theorem exists_eq_of_conj {X : Type*} [TopologicalSpace X] {x x' : X} (hx : x' = x)
    (E : Path.Homotopic.Quotient x x')
    (M : Path.Homotopic.Quotient x x → Path.Homotopic.Quotient x' x')
    (hM : ∀ P, P.trans E = E.trans (M P)) (P : Path.Homotopic.Quotient x x) :
    ∃ P', P = (M P').cast hx.symm hx.symm := by
  subst hx
  refine ⟨(E.trans P).trans E.symm, ?_⟩
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]
  have h1 := congrArg (E.symm.trans) (hM ((E.trans P).trans E.symm))
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h1
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] at h1 ⊢
  exact h1

/-- If a map has a homotopy inverse on the other side which fixes a point of its domain, the loops
at the image of the point come from loops at the point. -/
theorem exists_loop_lift {X N : Type*} [TopologicalSpace X] [TopologicalSpace N] {f : C(N, X)}
    {g : C(X, N)} (h : (ContinuousMap.id X).Homotopic (f.comp g)) {o : N} (ho : g (f o) = o)
    (p : Path (f o) (f o)) : ∃ q : Path o o, p.Homotopic (q.map f.continuous) := by
  obtain ⟨F⟩ := h
  have hx : (f.comp g) (f o) = f o := congrArg f ho
  obtain ⟨P', hP'⟩ := exists_eq_of_conj hx (Path.Homotopic.Quotient.mk (F.evalAt (f o)))
    (fun P => P.map (f.comp g))
    (fun P => by
      obtain ⟨P, rfl⟩ := Path.Homotopic.Quotient.mk_surjective P
      have := Path.Homotopic.map_trans_evalAt F P
      rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans] at this
      exact this) (Path.Homotopic.Quotient.mk p)
  obtain ⟨p', rfl⟩ := Path.Homotopic.Quotient.mk_surjective P'
  exact ⟨(p'.map g.continuous).cast ho.symm ho.symm,
    Path.Homotopic.Quotient.eq.1 (hP'.trans rfl)⟩

variable {Z : Type*} [TopologicalSpace Z] {T : Z × ℂ → SphereThree} {E : Piece SphereThree}
  {φ : SphereThree → ℂ} {ε : ℝ}

/-- The point of the edge in a disc of the tube at height `h`, above the axis of the first
coordinate or below it. -/
def branch (u : Bool) (ε h : ℝ) : ℂ :=
  ((√(1 + h) : ℝ) : ℂ) *
    ⟨1 - ε / h / 2, (bif u then 1 else -1) * √(ε / h * (1 - ε / h / 4))⟩

/-- At their lowest height the upper and the lower branch meet. -/
theorem branch_quarter (hε : ε ≠ 0) : branch true ε (ε / 4) = branch false ε (ε / 4) := by
  simp [branch, div_div_cancel₀ hε]

/-- Where the branch is defined it lies in the edge at the height `h`. -/
theorem branch_mem (hX : IsTubeAngle E φ T) (hσ : ∀ x, E.sign x = 2) (z : Z) (u : Bool) {h : ℝ}
    (hε : 0 < ε) (h0 : 0 < h) (h3 : h < 3) (hG : ε / h ≤ 4) :
    E.height (T (z, branch u ε h)) = h ∧
      E.cutHeight φ ε (T (z, branch u ε h)) = 0 ∧
        E.cutSign φ (T (z, branch u ε h)) =
          ε / h * 2 - (bif u then 1 else -1) * (h * √(ε / h * (1 - ε / h / 4))) := by
  set G := ε / h
  have hG0 : 0 < G := div_pos hε h0
  have hnn : 0 ≤ G * (1 - G / 4) := mul_nonneg hG0.le (by linarith)
  set s : ℝ := bif u then 1 else -1
  have hs : s * s = 1 := by cases u <;> simp [s]
  set v : ℂ := ⟨1 - G / 2, s * √(G * (1 - G / 4))⟩ with hv_def
  have hv : ‖v‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [hv_def, mul_mul_mul_comm s, hs, Real.mul_self_sqrt hnn]
    ring
  have hsq : √(1 + h) ^ 2 = 1 + h := Real.sq_sqrt (by linarith)
  have hw : ‖branch u ε h‖ = √(1 + h) := by
    rw [show branch u ε h = ((√(1 + h) : ℝ) : ℂ) * v from rfl, norm_mul, hv, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have h1 : 1 < √(1 + h) := by nlinarith [Real.sqrt_nonneg (1 + h)]
  have h2 : √(1 + h) < 2 := by nlinarith [Real.sqrt_nonneg (1 + h)]
  have hφ : φ (T (z, branch u ε h)) = v := by
    rw [hX.angle_tube z _ (by linarith) (by linarith), hw]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast (zero_lt_one.trans h1).ne')
  have hh : E.height (T (z, branch u ε h)) = h := by
    rw [hX.height_tube z _ (by linarith), hw, hsq]
    ring
  have hgauge : Piece.cutGauge φ (T (z, branch u ε h)) = G := by
    rw [Piece.cutGauge, hφ, Complex.normSq_apply]
    simp only [hv_def, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero,
      mul_mul_mul_comm s, hs, Real.mul_self_sqrt hnn]
    ring
  refine ⟨hh, ?_, ?_⟩
  · rw [Piece.cutHeight, hgauge, hh, div_mul_cancel₀ _ h0.ne', sub_self]
  · rw [Piece.cutSign, hgauge, hσ, hh, hφ]
    show G * 2 - h * (s * _) = _
    ring

/-- A point of the edge in the tube is on one of the branches. -/
theorem exists_eq_branch (hX : IsTubeAngle E φ T) (hε : 0 < ε) (z : Z) {w : ℂ} (hw : ‖w‖ < 2)
    (hx : E.cutHeight φ ε (T (z, w)) = 0) :
    ∃ u h, 0 < h ∧ h < 3 ∧ ε / h ≤ 4 ∧ w = branch u ε h := by
  set x := T (z, w)
  set h := E.height x
  have hh : h = ‖w‖ ^ 2 - 1 := hX.height_tube z w hw
  set G := Piece.cutGauge φ x
  have hGh : G * h = ε := sub_eq_zero.1 hx
  have h0 : 0 < h := pos_of_mul_pos_right (hGh.symm ▸ hε) (Complex.normSq_nonneg _)
  have hw1 : 1 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hGe : G = ε / h := eq_div_of_mul_eq h0.ne' hGh
  set v := φ x with hv_def
  have hangle : v = w / (‖w‖ : ℂ) := hX.angle_tube z w (by linarith) hw
  have hv1 : ‖v‖ = 1 := by
    rw [hangle, norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]
  have hn : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv1, one_pow]
  have hGre : G = 2 - 2 * v.re := by
    show Complex.normSq (v - 1) = _
    rw [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linear_combination hn
  have him2 : v.im * v.im = G * (1 - G / 4) := by rw [hGre]; linear_combination hn
  have hG4 : G ≤ 4 := by nlinarith [abs_le.1 ((Complex.abs_re_le_norm v).trans hv1.le)]
  refine ⟨decide (0 ≤ v.im), h, h0, by nlinarith, hGe ▸ hG4, ?_⟩
  have hr : √(1 + h) = ‖w‖ := by
    rw [show 1 + h = ‖w‖ ^ 2 by linarith, Real.sqrt_sq (norm_nonneg w)]
  have him : (bif decide (0 ≤ v.im) then 1 else -1) * √(G * (1 - G / 4)) = v.im := by
    rw [← him2, Real.sqrt_mul_self_eq_abs]
    rcases le_or_gt 0 v.im with h' | h'
    · simp [h', abs_of_nonneg h']
    · simp [not_le.2 h', abs_of_neg h']
  rw [branch, ← hGe, hr, show (⟨1 - G / 2, _⟩ : ℂ) = v from
    Complex.ext (show 1 - G / 2 = v.re by linarith) him,
    hangle, mul_div_cancel₀ _ (by exact_mod_cast (zero_lt_one.trans hw1).ne')]

/-- A branch between two heights is a path in any set that holds its points. -/
theorem joinedIn_branch (hX : IsTubeAngle E φ T) {R : Set SphereThree} (z : Z) (u : Bool)
    {h h' : ℝ} (h0 : 0 < h) (h0' : 0 < h')
    (hmem : ∀ k ∈ uIcc h h', T (z, branch u ε k) ∈ R) :
    JoinedIn R (T (z, branch u ε h)) (T (z, branch u ε h')) := by
  have hne : ∀ k ∈ uIcc h h', k ≠ 0 := fun k hk => ((lt_min h0 h0').trans_le hk.1).ne'
  have hcont : ContinuousOn (fun k => T (z, branch u ε k)) (uIcc h h') := by
    refine hX.isOpenEmbedding.continuous.comp_continuousOn (continuousOn_const.prodMk ?_)
    have hdiv : ContinuousOn (fun k => ε / k) (uIcc h h') :=
      continuousOn_const.div continuousOn_id hne
    refine ContinuousOn.mul (by fun_prop) ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      ((continuousOn_const.sub (hdiv.div_const 2)).prodMk
        (continuousOn_const.mul (hdiv.mul (continuousOn_const.sub (hdiv.div_const 4))).sqrt))
  exact (((convex_uIcc h h').isPathConnected nonempty_uIcc).image' hcont).joinedIn _
    ⟨h, left_mem_uIcc, rfl⟩ _ ⟨h', right_mem_uIcc, rfl⟩ |>.mono (image_subset_iff.2 hmem)

/-- On the branch the product of the height and the sine grows with the height. -/
theorem branch_mono {h h' : ℝ} (hε : 0 < ε) (h0 : 0 < h) (hh : h ≤ h') (hG : ε / h ≤ 4) :
    ε / h' ≤ 4 ∧ h * √(ε / h * (1 - ε / h / 4)) * (ε / h' * 2) ≤
      h' * √(ε / h' * (1 - ε / h' / 4)) * (ε / h * 2) := by
  have h0' : 0 < h' := h0.trans_le hh
  have hd : ε / h' ≤ ε / h := div_le_div_of_nonneg_left hε.le h0 hh
  refine ⟨hd.trans hG, (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_⟩
  rw [mul_pow, mul_pow h, mul_pow _ (ε / h * 2), mul_pow h',
    Real.sq_sqrt (mul_nonneg (div_pos hε h0).le (by linarith)),
    Real.sq_sqrt (mul_nonneg (div_pos hε h0').le (by linarith))]
  have key : h ^ 3 * (1 - ε / h / 4) ≤ h' ^ 3 * (1 - ε / h' / 4) :=
    mul_le_mul (pow_le_pow_left₀ h0.le hh 3) (by linarith) (by linarith) (by positivity)
  have e1 : h ^ 2 * (ε / h * (1 - ε / h / 4)) * (ε / h' * 2) ^ 2 =
      4 * (ε ^ 3 / (h ^ 2 * h' ^ 2)) * (h ^ 3 * (1 - ε / h / 4)) := by field_simp; ring
  have e2 : h' ^ 2 * (ε / h' * (1 - ε / h' / 4)) * (ε / h * 2) ^ 2 =
      4 * (ε ^ 3 / (h ^ 2 * h' ^ 2)) * (h' ^ 3 * (1 - ε / h' / 4)) := by field_simp; ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- In a disc of the tube each point of a signed part of the edge below a small height is joined
in the part to a point at that height. -/
theorem joinedIn_part_branch (hX : IsTubeAngle E φ T) (hσ : ∀ x, E.sign x = 2) (z : Z) (b u : Bool)
    {h d : ℝ} (hε : 0 < ε) (h0 : 0 < h) (hd : h ≤ d) (hd3 : d < 3) (hG : ε / h ≤ 4)
    (hs : 0 ≤ (bif b then 1 else -1) * E.cutSign φ (T (z, branch u ε h))) :
    JoinedIn {x | E.cutHeight φ ε x = 0 ∧ 0 ≤ (bif b then 1 else -1) * E.cutSign φ x}
      (T (z, branch u ε h)) (T (z, branch (!b) ε d)) := by
  set f : ℝ → ℝ := fun k => k * √(ε / k * (1 - ε / k / 4))
  rw [(branch_mem hX hσ z u hε h0 (by linarith) hG).2.2] at hs
  have hf : ∀ k, 0 < k → 0 ≤ f k := fun k hk => mul_nonneg hk.le (Real.sqrt_nonneg _)
  have hpos : ∀ k, 0 < k → 0 < ε / k * 2 := fun k hk => mul_pos (div_pos hε hk) two_pos
  have hmem : ∀ (v : Bool) k, 0 < k → k < 3 → ε / k ≤ 4 →
      0 ≤ (bif b then 1 else -1) * (ε / k * 2 - (bif v then 1 else -1) * f k) →
      T (z, branch v ε k) ∈
        {x | E.cutHeight φ ε x = 0 ∧ 0 ≤ (bif b then 1 else -1) * E.cutSign φ x} :=
    fun v k hk hk3 hkG hk' => by
      obtain ⟨-, h1, h2⟩ := branch_mem hX hσ z v hε hk hk3 hkG
      exact ⟨h1, h2.symm ▸ hk'⟩
  cases b
  · -- the negative part is on the upper branch, from its height on
    cases u
    · simp only [cond_false] at hs
      nlinarith [hpos h h0, hf h h0]
    refine joinedIn_branch hX z true h0 (h0.trans_le hd) fun k hk => ?_
    rw [uIcc_of_le hd] at hk
    obtain ⟨hkG, hmono⟩ := branch_mono hε h0 hk.1 hG
    refine hmem true k (h0.trans_le hk.1) (by linarith [hk.2]) hkG ?_
    simp only [cond_false, cond_true] at hs ⊢
    have h1 : ε / h * 2 ≤ h * √(ε / h * (1 - ε / h / 4)) := by linarith
    nlinarith [hmono, mul_le_mul_of_nonneg_right h1 (hpos k (h0.trans_le hk.1)).le, hpos h h0]
  · -- the positive part goes down the upper branch and up the lower one
    have hlow : ∀ k, ε / 4 ≤ k → 0 < k ∧ ε / k ≤ 4 := fun k hk =>
      have hk0 : 0 < k := by linarith
      ⟨hk0, by rw [div_le_iff₀ hk0]; linarith⟩
    have hh4 : ε / 4 ≤ h := by rw [div_le_iff₀ h0] at hG; linarith
    have hbottom : ∀ k, ε / 4 ≤ k → k ≤ d →
        JoinedIn {x | E.cutHeight φ ε x = 0 ∧ 0 ≤ (bif true then 1 else -1) * E.cutSign φ x}
          (T (z, branch false ε k)) (T (z, branch false ε d)) := fun k hk hkd =>
      joinedIn_branch hX z false (hlow k hk).1 ((hlow k hk).1.trans_le hkd) fun l hl => by
        rw [uIcc_of_le hkd] at hl
        obtain ⟨hl0, hlG⟩ := hlow l (hk.trans hl.1)
        refine hmem false l hl0 (by linarith [hl.2]) hlG ?_
        simp only [cond_false, cond_true]
        linarith [hpos l hl0, hf l hl0]
    cases u
    · exact hbottom h hh4 hd
    refine JoinedIn.trans (y := T (z, branch true ε (ε / 4))) ?_ ?_
    · refine joinedIn_branch hX z true h0 (by linarith) fun l hl => ?_
      rw [uIcc_of_ge hh4] at hl
      obtain ⟨hl0, hlG⟩ := hlow l hl.1
      obtain ⟨-, hmono⟩ := branch_mono hε hl0 hl.2 hlG
      refine hmem true l hl0 (by linarith [hl.2]) hlG ?_
      simp only [cond_true] at hs ⊢
      have h1 : h * √(ε / h * (1 - ε / h / 4)) ≤ ε / h * 2 := by linarith
      nlinarith [hmono, mul_le_mul_of_nonneg_right h1 (hpos l hl0).le, hpos h h0]
    · rw [branch_quarter hε.ne']
      exact hbottom _ le_rfl (by linarith)

/-- **The retraction onto a signed part.**  For small widths the thick surface about tubes
retracts up to homotopy onto the part of its edge of either sign, and each point of that part is
joined in it to a point that the retraction fixes and takes from the sheet. -/
theorem eventually_partRetraction [CompactSpace Z] (hX : IsTubeAngle E φ T)
    (hσ : ∀ x, E.sign x = 2) (hφ : E.IsSheet φ) (b : Bool) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∃ (f : C({x | E.cutHeight φ ε x = 0 ∧ 0 ≤ (bif b then 1 else -1) * E.cutSign φ x},
          {x | E.cutHeight φ ε x ≤ 0}))
        (g : C({x | E.cutHeight φ ε x ≤ 0},
          {x | E.cutHeight φ ε x = 0 ∧ 0 ≤ (bif b then 1 else -1) * E.cutSign φ x})),
        (∀ y, (f y).1 = y.1) ∧ (ContinuousMap.id _).Homotopic (f.comp g) ∧
          ∀ y, ∃ y', Joined y y' ∧ g (f y') = y' ∧
            ∃ x, x.1 ∈ E.sheet φ ∧ g x = y' := by
  classical
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨B⟩ := C.nonempty_bounds hφ
  obtain ⟨c₀, hc₀, hthin⟩ := B.exists_isThin
  set c := min (min c₀ (C.depth / 6)) (1 / 4)
  have hc : 0 < c := lt_min (lt_min hc₀ (by linarith [C.depth_pos])) (by norm_num)
  have hcd : 6 * c ≤ C.depth := by
    have : c ≤ C.depth / 6 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hc4 : c ≤ 1 / 4 := min_le_right _ _
  obtain ⟨ε₀, hε₀, hthin⟩ := hthin c ⟨hc, (min_le_left _ _).trans (min_le_left _ _)⟩
  set r₀ := √(1 + c)
  set r₁ := √(1 + 2 * c)
  have hr₁ : 0 < r₁ := Real.sqrt_pos.2 (by linarith)
  have hr : r₀ < r₁ := Real.sqrt_lt_sqrt (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min ε₀ (4 * c * (r₁ - r₀) / r₁)
    from lt_min hε₀ (div_pos (mul_pos (by linarith) (by linarith)) hr₁))] with ε hε
  obtain ⟨hε0, hεlt⟩ := hε
  simp only [lt_min_iff] at hεlt
  obtain ⟨hlt₀, hlt₁⟩ := hεlt
  have hB := hthin ε ⟨hε0, hlt₀.le⟩
  set V := {x | E.cutHeight φ ε x ≤ 0}
  set R := {x | E.cutHeight φ ε x = 0 ∧ 0 ≤ (bif b then 1 else -1) * E.cutSign φ x}
  obtain ⟨Φ, hΦ, hΦh, hΦid⟩ := exists_thickPush_of_isTubeAngle hX hc (by linarith) hε0
    (((lt_div_iff₀ hr₁).1 hlt₁).le)
  obtain ⟨gb, ib, hib, hgi, hhom, hfoot⟩ := exists_bandPush hB hφ (!b)
    (p := fun x => 0 ≤ (bif b then 1 else -1) * E.cutSign φ x) fun x hx hh => by
      have hh' : c / 2 ≤ E.height x := by linarith
      rcases mul_neg_iff.1 (hB.cutSign_mul_im_neg hφ hx hh') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        cases b <;> simp [h1.le, h2.le, h1.not_ge, h2.not_ge]
  let f : C(R, V) := ⟨fun y => ⟨y.1, y.2.1.le⟩, continuous_subtype_val.subtype_mk _⟩
  let inW : C({x | E.cutHeight φ ε x ≤ 0 ∧ c ≤ E.height x}, V) :=
    ⟨fun y => ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  let toW : C(V, {x | E.cutHeight φ ε x ≤ 0 ∧ c ≤ E.height x}) :=
    ⟨fun x => ⟨(Φ x).1, (Φ x).2, hΦh x⟩, (continuous_subtype_val.comp Φ.continuous).subtype_mk _⟩
  let inR : C({x | E.cutHeight φ ε x = 0 ∧ c ≤ E.height x ∧
      0 ≤ (bif b then 1 else -1) * E.cutSign φ x}, R) :=
    ⟨fun y => ⟨y.1, y.2.1, y.2.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  let g : C(V, R) := inR.comp (gb.comp toW)
  have hid : (ContinuousMap.id V).Homotopic (f.comp g) := by
    refine hΦ.trans ?_
    have h := (ContinuousMap.Homotopic.refl inW).comp (hhom.comp (ContinuousMap.Homotopic.refl toW))
    have e₁ : inW.comp ((ContinuousMap.id _).comp toW) = Φ :=
      ContinuousMap.ext fun x => Subtype.ext rfl
    have e₂ : inW.comp ((ib.comp gb).comp toW) = f.comp g :=
      ContinuousMap.ext fun x => Subtype.ext (hib _)
    rwa [e₁, e₂] at h
  -- above three times the small height the map fixes the negative part
  have hfix : ∀ y : R, 3 * c ≤ E.height y.1 → g (f y) = y := fun y hy => by
    let y' : {x | E.cutHeight φ ε x = 0 ∧ c ≤ E.height x ∧
        0 ≤ (bif b then 1 else -1) * E.cutSign φ x} :=
      ⟨y.1, y.2.1, by linarith, y.2.2⟩
    have h1 : toW (f y) = ib y' := Subtype.ext <| by
      show (Φ (f y)).1 = _
      rw [hΦid (f y) hy, hib]
      rfl
    show inR (gb (toW (f y))) = y
    rw [h1, hgi]
    rfl
  -- a high point is the image of its foot
  have hhigh : ∀ y : R, 3 * c ≤ E.height y.1 → ∃ x : V, x.1 ∈ E.sheet φ ∧ g x = y := fun y hy => by
    obtain ⟨l, t, hl, hlt, hgl⟩ := hfoot ⟨y.1, y.2.1, by linarith, y.2.2⟩
    have hl3 : 3 * c ≤ E.height l.1 :=
      ((CutCollar.Bounds.IsThin.le_height_sheetBand_iff (C := C) (a := 3 * c) (by linarith)
          l t).1).1
        (by rw [hlt]; exact hy)
    refine ⟨⟨l.1, hl.1⟩, l.2.1, ?_⟩
    have h1 : toW ⟨l.1, hl.1⟩ = ⟨l.1, hl⟩ := Subtype.ext <| by
      show (Φ ⟨l.1, hl.1⟩).1 = l.1
      rw [hΦid ⟨l.1, hl.1⟩ hl3]
    show inR (gb (toW ⟨l.1, hl.1⟩)) = y
    rw [h1, hgl]
    rfl
  refine ⟨f, g, fun _ => rfl, hid, fun y => ?_⟩
  by_cases hy : 3 * c ≤ E.height y.1
  · exact ⟨y, Joined.refl y, hfix y hy, hhigh y hy⟩
  · have hlt : E.height y.1 < 3 * c := not_le.1 hy
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, hyw⟩ := not_not.1 fun h =>
      (hX.one_le_height y.1 h).not_gt (by linarith)
    rw [mem_ball_zero_iff] at hw
    obtain ⟨u, h, h0, h3, hG, hwb⟩ := exists_eq_branch hX hε0 z hw (hyw ▸ y.2.1)
    subst hwb
    have hh : E.height y.1 = h := by
      rw [← hyw]; exact (branch_mem hX hσ z u hε0 h0 h3 hG).1
    have hj := joinedIn_part_branch hX hσ z b u hε0 h0 (d := 3 * c) (by linarith) (by linarith) hG
      (hyw ▸ y.2.2)
    have hy3 : 3 * c ≤ E.height (T (z, branch (!b) ε (3 * c))) :=
      (branch_mem hX hσ z (!b) hε0 (by linarith) (by linarith)
        ((branch_mono hε0 h0 (by linarith : h ≤ 3 * c) hG).1)).1.ge
    refine ⟨⟨_, hj.target_mem⟩, ?_, hfix _ hy3, hhigh _ hy3⟩
    exact (show (⟨_, hj.source_mem⟩ : R) = y from Subtype.ext hyw) ▸ hj.joined_subtype

/-- For small widths either signed part meets every component of the thick surface in one path
connected set, which carries the loops of the component. -/
theorem eventually_part_of_isTubeAngle [CompactSpace Z] (hX : IsTubeAngle E φ T)
    (hσ : ∀ x, E.sign x = 2) (hφ : E.IsSheet φ) (b : Bool) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a ∈ {x | E.cutHeight φ ε x ≤ 0},
      ∃ A : Set SphereThree,
        A ⊆ {x | E.cutHeight φ ε x = 0 ∧ 0 ≤ (bif b then 1 else -1) * E.cutSign φ x} ∧
        IsPathConnected A ∧
        (∀ x, E.cutHeight φ ε x = 0 → 0 ≤ (bif b then 1 else -1) * E.cutSign φ x →
          JoinedIn {x | E.cutHeight φ ε x ≤ 0} a x → x ∈ A) ∧
        (∀ x ∈ A, JoinedIn {x | E.cutHeight φ ε x ≤ 0} a x) ∧
        ∃ o ∈ A, ∀ p : Path o o, range p ⊆ {x | E.cutHeight φ ε x ≤ 0} →
          ∃ q : Path o o, range q ⊆ A ∧
            ∃ F : Path.Homotopy p q, range F ⊆ {x | E.cutHeight φ ε x ≤ 0} := by
  filter_upwards [eventually_partRetraction hX hσ hφ b] with ε hret
  set V := {x | E.cutHeight φ ε x ≤ 0}
  set R := {x | E.cutHeight φ ε x = 0 ∧ 0 ≤ (bif b then 1 else -1) * E.cutSign φ x}
  obtain ⟨f, g, hf, hid, hjoin⟩ := hret
  intro a ha
  have hback : ∀ x : V, Joined x (f (g x)) := fun x => by
    obtain ⟨H⟩ := hid
    exact ⟨H.evalAt x⟩
  -- a point of the negative part is joined in it to what the retraction makes of it
  have hgf : ∀ y : R, Joined y (g (f y)) := fun y => by
    obtain ⟨y', hy, hy', -⟩ := hjoin y
    have h := hy.map (g.continuous.comp f.continuous)
    simp only [comp_apply, hy'] at h
    exact hy.trans h.symm
  obtain ⟨o, hoj, hfo, -⟩ := hjoin (g ⟨a, ha⟩)
  have hao : Joined (⟨a, ha⟩ : V) (f o) := (hback _).trans (hoj.map f.continuous)
  let A : Set SphereThree := Subtype.val '' pathComponent o
  have hA : ∀ x (hx : x ∈ R), JoinedIn V a x → x ∈ A := fun x hx hj => by
    have h : Joined (⟨a, ha⟩ : V) (f ⟨x, hx⟩) :=
      (show f ⟨x, hx⟩ = ⟨x, hj.target_mem⟩ from Subtype.ext (hf _)) ▸ hj.joined_subtype
    exact ⟨⟨x, hx⟩, hoj.symm.trans ((h.map g.continuous).trans (hgf _).symm), rfl⟩
  refine ⟨A, ?_, isPathConnected_pathComponent.image continuous_subtype_val,
    fun x h h' hj => hA x ⟨h, h'⟩ hj, ?_, o.1, ⟨o, Joined.refl o, rfl⟩, fun p hp => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact x.2
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨γ⟩ := hao.trans ((show Joined o x from hx).map f.continuous)
    exact ⟨(γ.map continuous_subtype_val).cast rfl (hf x).symm, fun t => (γ t).2⟩
  -- the loops
  let p' : Path (f o) (f o) :=
    { toFun := fun t => ⟨p t, hp ⟨t, rfl⟩⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext (p.source.trans (hf o).symm)
      target' := Subtype.ext (p.target.trans (hf o).symm) }
  obtain ⟨q, ⟨F⟩⟩ := exists_loop_lift hid hfo p'
  refine ⟨q.map continuous_subtype_val, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨q t, ⟨(q.truncateOfLE t.2.1).cast (by simp) (by simp)⟩, rfl⟩
  · refine ⟨{ toFun := fun tx => (F tx).1
              continuous_toFun := continuous_subtype_val.comp F.continuous
              map_zero_left := fun t => congrArg Subtype.val (F.apply_zero t)
              map_one_left := fun t => (congrArg Subtype.val (F.apply_one t)).trans (hf _)
              prop' := fun t x hx => (congrArg Subtype.val (F.eq_fst t hx)).trans rfl }, ?_⟩
    rintro _ ⟨tx, rfl⟩
    exact (F tx).2

end FloerLinks.Detection

end
