/-
A column beside the binding of an open book comes from a bend.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.TubeBend
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BendOff
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.SmoothTurn
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.ColumnModel

/-!
# A column beside the binding

The turn of the pages sweeps a column over a disc in the page of angle `π / 2`, through the upper
half of an open book.  Near every point of the binding there is a disc for which the lower half with
the column comes from the lower half by one bend and an isotopy near the point.

## Main definitions

* `FurtherProofs.ContactClass.columnSide L π H G`: the lower half with the column over the disc.

## Main results

* `FurtherProofs.ContactClass.IsSmoothTurn.exists_isBendOff_binding`: the bend.
-/

open Set Function Metric Filter Canon.BirthModel Bridge.HeegaardStable HandleCalculus
open OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

/-- The sine of the height of the column over a point of the unit disc, at least `1` where the
square of the norm is at most `1 / 2`, and zero off the unit disc. -/
def columnHeight (z : ℂ) : ℝ := columnSine ((2 * ‖z‖ ^ 2 - 1) / 16)

/-- The column stands over the open unit disc only. -/
theorem norm_lt_one_of_cos_lt {z : ℂ} {s : ℝ} (hs : |s| ≤ Real.pi / 2)
    (hz : Real.cos s < columnHeight z) : ‖z‖ < 1 := by
  by_contra! h1
  rw [columnHeight, columnSine_of_ge (by nlinarith)] at hz
  exact hz.not_ge (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.1 hs).1 (abs_le.1 hs).2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

/-- The lower half of an open book with the column that the turn `H` sweeps over the disc `G` in the
page of angle `π / 2`. -/
def columnSide (L : Knot.Link (𝓡 3) M n) (π : M → ℂ) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (G : ℂ → M) :
    Set M :=
  {x | x ∉ (⋃ i, range (L i)) ∧ (π x).im < 0} ∪
    {x | ∃ z s, |s| ≤ Real.pi / 2 ∧ Real.cos s < columnHeight z ∧ H s (G z) = x}

/-- The line of the axis and the plane across it as coordinates of space. -/
private def axisCoord : Space ≃ₗ[ℝ] ℝ × ℂ where
  toFun q := (q 1, ⟨q 0, q 2⟩)
  invFun p := !₂[p.2.re, p.1, p.2.im]
  map_add' p q := rfl
  map_smul' c q := Prod.ext rfl (Complex.ext (by simp) (by simp))
  left_inv q := by
    ext i
    fin_cases i <;> rfl
  right_inv p := rfl

/-- Space is turned about the axis. -/
private def axisTurn (s : ℝ) (q : Space) : Space :=
  !₂[q 0 * Real.cos s - q 2 * Real.sin s, q 1, q 0 * Real.sin s + q 2 * Real.cos s]

/-- The diffeomorphism of the product of a line and a plane onto a box, along the rays of the
plane. -/
private def boxMap (t₀ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    PartialDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (ℝ × ℂ) ∞ where
  toPartialEquiv := ((univBall t₀ a).prod (univBall (0 : ℂ) b)).toPartialEquiv
  open_source := ((univBall t₀ a).prod (univBall (0 : ℂ) b)).open_source
  open_target := ((univBall t₀ a).prod (univBall (0 : ℂ) b)).open_target
  contMDiffOn_toFun := ((contDiff_univBall.comp contDiff_fst).prodMk
    (contDiff_univBall.comp contDiff_snd)).contMDiff.contMDiffOn
  contMDiffOn_invFun := by
    have h : ((univBall t₀ a).prod (univBall (0 : ℂ) b)).toPartialEquiv.target =
        ball t₀ a ×ˢ ball (0 : ℂ) b :=
      congrArg₂ (· ×ˢ ·) (univBall_target t₀ ha) (univBall_target (0 : ℂ) hb)
    rw [h]
    exact ((contDiffOn_univBall_symm.comp contDiffOn_fst fun p hp => hp.1).prodMk
      (contDiffOn_univBall_symm.comp contDiffOn_snd fun p hp => hp.2)).contMDiffOn

private theorem univBall_zero_apply {b : ℝ} (hb : 0 < b) (z : ℂ) :
    univBall (0 : ℂ) b z = ((b * (√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) : ℂ) * z := by
  rw [univBall, dif_pos hb]
  show b • (univUnitBall z : ℂ) + 0 = _
  rw [univUnitBall_apply, add_zero, smul_smul, Complex.real_smul]

/-- The disc of the model in the half-plane from the axis. -/
private def discPoint (z : ℂ) : Space := !₂[0, z.im / √8, √(1 + z.re / √8)]

/-- The coordinate of the disc of the model. -/
private def discCoord (q : Space) : ℂ := ⟨√8 * (q 2 ^ 2 - 1), √8 * q 1⟩

private theorem sqrt_eight : 0 < √(8 : ℝ) ∧ √(8 : ℝ) ^ 2 = 8 :=
  ⟨by positivity, Real.sq_sqrt (by norm_num)⟩

private theorem discPoint_pos {z : ℂ} (hz : ‖z‖ < 2) : 0 < 1 + z.re / √8 := by
  obtain ⟨h1, h2⟩ := sqrt_eight
  have h3 := (abs_le.1 (Complex.abs_re_le_norm z)).1
  have h4 : -√8 < z.re := by nlinarith
  have h5 : -1 < z.re / √8 := by rwa [lt_div_iff₀ h1, neg_one_mul]
  linarith

private theorem discCoord_discPoint {z : ℂ} (hz : ‖z‖ < 2) : discCoord (discPoint z) = z := by
  have h8 := sqrt_eight.1.ne'
  apply Complex.ext <;>
    simp [discCoord, discPoint, Real.sq_sqrt (discPoint_pos hz).le, mul_div_cancel₀ _ h8]

private theorem contDiffAt_discPoint {z : ℂ} (hz : ‖z‖ < 2) : ContDiffAt ℝ ∞ discPoint z := by
  refine contDiffAt_piLp' 2 fun j => ?_
  fin_cases j
  · exact contDiffAt_const
  · exact (Complex.imCLM.contDiff.contDiffAt (x := z)).div_const _
  · exact (contDiffAt_const.add ((Complex.reCLM.contDiff.contDiffAt (x := z)).div_const _)).sqrt
      (discPoint_pos hz).ne'

private theorem injective_fderiv_discPoint {z : ℂ} (hz : ‖z‖ < 2) :
    Injective (fderiv ℝ discPoint z) := by
  have h1 : ContDiff ℝ ∞ discCoord := by
    have h2 : ContDiff ℝ ∞ fun q : Space => (√8 * (q 2 ^ 2 - 1), √8 * q 1) := by fun_prop
    exact Complex.equivRealProdCLM.symm.contDiff.comp h2
  have h2 : (fderiv ℝ discCoord (discPoint z)).comp (fderiv ℝ discPoint z) = .id ℝ ℂ := by
    rw [← fderiv_comp z (h1.differentiable (by simp) _)
      ((contDiffAt_discPoint hz).differentiableAt (by simp))]
    have h3 : discCoord ∘ discPoint =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
      exact discCoord_discPoint (mem_ball_zero_iff.1 hw)
    rw [h3.fderiv_eq, fderiv_id]
  exact LeftInverse.injective (g := fderiv ℝ discCoord (discPoint z)) fun v => congr($h2 v)

/-- The column in the coordinates of the disc. -/
private theorem column_axisTurn {z : ℂ} (hz : ‖z‖ < 2) (s : ℝ) :
    axisColumn (axisTurn s (discPoint z)) = √(1 + z.re / √8) * (Real.cos s - columnHeight z) := by
  obtain ⟨h1, h2⟩ := sqrt_eight
  have h3 := discPoint_pos hz
  have h4 := Real.sq_sqrt h3.le
  have h5 : (√(1 + z.re / √8) * Real.cos s) ^ 2 + (√(1 + z.re / √8) * Real.sin s) ^ 2 =
      1 + z.re / √8 := by
    linear_combination h4 + √(1 + z.re / √8) ^ 2 * Real.sin_sq_add_cos_sq s
  have h6 : columnGap (axisTurn s (discPoint z)) = (2 * ‖z‖ ^ 2 - 1) / 16 := by
    have h7 := Complex.sq_norm z
    rw [Complex.normSq_apply] at h7
    simp [columnGap, axisTurn, discPoint]
    rw [h5, h7]
    field_simp
    rw [h2]
    ring
  rw [axisColumn, h6]
  simp [axisTurn, discPoint]
  rw [h5, columnHeight]
  ring

variable [IsManifold (𝓡 3) ∞ M]

/-- Coordinates near a point of the binding, in which the pages are the half-planes from an axis. -/
private theorem exists_bindingCoord (h : IsSmoothTurn π T H) (i : Fin n) (t₀ : ℝ) {O : Set M}
    (hO : IsOpen O) (h0 : T i (t₀, 0) ∈ O) :
    ∃ Φ : Space → M, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ ∧ Injective Φ ∧ range Φ ⊆ O ∧
      Φ 0 = T i (t₀, 0) ∧
      (∀ q, Φ q ∈ (⋃ i, range (L i)) ↔ q 0 = 0 ∧ q 2 = 0) ∧
      (∀ q, ¬(q 0 = 0 ∧ q 2 = 0) → ∃ k : ℝ, 0 < k ∧ π (Φ q) = k * ⟨q 0, q 2⟩) ∧
      ∀ s q, H s (Φ q) = Φ (axisTurn s q) := by
  -- a small box about the point
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 (hO.preimage (T.contMDiff_self i).continuous) _ h0
  obtain ⟨a, ha, har, ha1⟩ : ∃ a > 0, a ≤ r ∧ a ≤ 1 := ⟨min r 1, by positivity, by simp, by simp⟩
  have hbox : ∀ q : ℝ × ℂ, boxMap t₀ ha ha q ∈ ball t₀ a ×ˢ ball (0 : ℂ) a := fun q =>
    ⟨(univBall_target t₀ ha).le ((univBall t₀ a).map_source (by simp)),
      (univBall_target (0 : ℂ) ha).le ((univBall (0 : ℂ) a).map_source (by simp))⟩
  let Φ : Space → M := fun q => T i (boxMap t₀ ha ha (axisCoord q))
  obtain ⟨k, hk, hkn, hΦ⟩ : ∃ k : ℂ → ℝ, (∀ z, 0 < k z) ∧ (∀ z z', ‖z‖ = ‖z'‖ → k z = k z') ∧
      ∀ q : Space, Φ q = T i (univBall t₀ a (q 1), (k ⟨q 0, q 2⟩ : ℂ) * ⟨q 0, q 2⟩) :=
    ⟨fun z => a * (√(1 + ‖z‖ ^ 2))⁻¹, fun z => by positivity, fun z z' e => by simp only [e],
      fun q => congrArg (fun w => T i (univBall t₀ a (q 1), w)) (univBall_zero_apply ha _)⟩
  have hk1 : ∀ q : Space, ‖(k ⟨q 0, q 2⟩ : ℂ) * ⟨q 0, q 2⟩‖ ≤ 1 := fun q => by
    have h1 := mem_ball_zero_iff.1 (hbox (axisCoord q)).2
    have h2 : (boxMap t₀ ha ha (axisCoord q)).2 = (k ⟨q 0, q 2⟩ : ℂ) * ⟨q 0, q 2⟩ :=
      (T.injective (hΦ q)).2.1
    rw [← h2]
    exact h1.le.trans ha1
  have hz : ∀ q : Space, (⟨q 0, q 2⟩ : ℂ) = 0 ↔ q 0 = 0 ∧ q 2 = 0 := fun q => by
    rw [Complex.ext_iff]
    rfl
  refine ⟨Φ, fun q => ?_, fun q q' e => ?_, ?_, ?_, fun q => ?_, fun q hq => ?_, fun s q => ?_⟩
  · have h1 := axisCoord.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph q
    have h2 := (boxMap t₀ ha ha).isLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (x := axisCoord q) (by simp [boxMap])
    exact (h1.comp 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) h2).comp (𝓡 3) M (T.isLocalDiffeomorphAt_self i _)
  · have h1 := T.injOn_Ioo_prod_univ i (a := t₀ - a) (b := t₀ + a)
      (by linarith [Real.pi_gt_three]) ⟨Real.ball_eq_Ioo t₀ a ▸ (hbox _).1, trivial⟩
      ⟨Real.ball_eq_Ioo t₀ a ▸ (hbox _).1, trivial⟩ e
    exact axisCoord.injective ((boxMap t₀ ha ha).injOn (by simp [boxMap]) (by simp [boxMap]) h1)
  · rintro _ ⟨q, rfl⟩
    refine hrO ?_
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(hbox _).1.trans_le har, (hbox _).2.trans_le har⟩
  · rw [hΦ]
    have h1 : (⟨(0 : Space) 0, (0 : Space) 2⟩ : ℂ) = 0 := rfl
    rw [h1, mul_zero]
    exact congrArg (fun t => T i (t, 0)) (univBall_apply_zero _ _)
  · rw [hΦ, ← hz, ← mul_eq_zero_iff_left (Complex.ofReal_ne_zero.2 (hk ⟨q 0, q 2⟩).ne')]
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · obtain ⟨j, s, e⟩ := mem_iUnion.1 hm
      rw [← T.core] at e
      exact (T.injective e).2.1.symm
    · rw [hm, T.core]
      exact mem_iUnion.2 ⟨i, mem_range_self _⟩
  · have h1 := mul_ne_zero (Complex.ofReal_ne_zero.2 (hk ⟨q 0, q 2⟩).ne') (mt (hz q).1 hq)
    refine ⟨k ⟨q 0, q 2⟩ / ‖(k ⟨q 0, q 2⟩ : ℂ) * ⟨q 0, q 2⟩‖, div_pos (hk _) (norm_pos_iff.2 h1),
      ?_⟩
    rw [hΦ, h.angle_tube i _ _ h1]
    push_cast
    ring
  · have h1 : (⟨axisTurn s q 0, axisTurn s q 2⟩ : ℂ) = Circle.exp s * ⟨q 0, q 2⟩ := by
      apply Complex.ext <;>
        simp [axisTurn, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
    rw [hΦ, h.rotation i _ (hk1 q), hΦ, h1, hkn (Circle.exp s * ⟨q 0, q 2⟩) ⟨q 0, q 2⟩ (by simp)]
    congr 2
    ring

/-- **A column beside the binding comes from a bend.**  Near each point of the binding the page of
angle `π / 2` is connected, and there is a disc in it for which the lower half with the column over
the disc comes from the lower half by a bend and an isotopy near the point. -/
theorem IsSmoothTurn.exists_isBendOff_binding [T2Space M] (h : IsSmoothTurn π T H) (i : Fin n)
    (t₀ : ℝ) {O : Set M} (hO : IsOpen O) (h0 : T i (t₀, 0) ∈ O) :
    ∃ (S : Set M) (f : ℂ → M), IsPreconnected S ∧
      (∀ᶠ x in 𝓝 (T i (t₀, 0)), x ∉ (⋃ i, range (L i)) → π x = Complex.I → x ∈ S) ∧
      (∀ x ∈ S, x ∈ O ∧ x ∉ (⋃ i, range (L i)) ∧ π x = Complex.I) ∧
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f (ball 0 2) ∧
      (∀ z ∈ ball (0 : ℂ) 2, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) ∧ InjOn f (ball 0 2) ∧
      (∀ z ∈ ball (0 : ℂ) 2, f z ∈ S) ∧
      ∃ (V : Set M) (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M),
        IsBendOff Oᶜ {x | x ∉ (⋃ i, range (L i)) ∧ (π x).im < 0} V ∧
        Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ (∀ t, ∀ x ∉ O, ψ t x = x) ∧
        ψ 1 '' V = columnSide L π H f := by
  obtain ⟨Φ, hΦ, hΦi, hΦO, hΦ0, hΦL, hΦπ, hΦH⟩ := exists_bindingCoord h i t₀ hO h0
  obtain ⟨R, ψ, χ, hψ, hχ, hψ0, hl, hr, hout, hsign⟩ := exists_isotopy_height_column
  set U : Set M := {x | x ∉ (⋃ i, range (L i)) ∧ (π x).im < 0}
  let f : ℂ → M := fun z => Φ (discPoint z)
  have hU : ∀ q, Φ q ∈ U ↔ q 2 < 0 := fun q => by
    by_cases hq : q 0 = 0 ∧ q 2 = 0
    · exact iff_of_false (fun hm => hm.1 ((hΦL q).2 hq)) hq.2.not_lt
    · obtain ⟨k, hk, e⟩ := hΦπ q hq
      refine (and_iff_right (mt (hΦL q).1 hq)).trans ?_
      rw [e, Complex.im_ofReal_mul]
      exact smul_neg_iff_of_pos_left hk
  -- the column in the coordinates
  have hmem : ∀ q, Φ q ∈ columnSide L π H f ↔ axisColumn q < 0 := fun q => by
    constructor
    · rintro (hm | ⟨z, s, hs, hz, e⟩)
      · have h1 := (hU q).1 hm
        have h2 := mul_nonneg (Real.sqrt_nonneg (q 2 ^ 2 + q 0 ^ 2))
          (columnSine_nonneg (columnGap q))
        rw [axisColumn]
        linarith
      · have h1 := (norm_lt_one_of_cos_lt hs hz).trans one_lt_two
        rw [← hΦi ((hΦH s (discPoint z)).symm.trans e), column_axisTurn h1]
        exact mul_neg_of_pos_of_neg (Real.sqrt_pos.2 (discPoint_pos h1)) (sub_neg.2 hz)
    · intro hq
      by_cases hq2 : q 2 < 0
      · exact .inl ((hU q).2 hq2)
      obtain ⟨h8, h8'⟩ := sqrt_eight
      have hr0 : 0 < √(q 2 ^ 2 + q 0 ^ 2) := by
        refine (Real.sqrt_nonneg _).lt_of_ne fun e => ?_
        rw [axisColumn, ← e, zero_mul, sub_zero] at hq
        exact hq2 hq
      set r := √(q 2 ^ 2 + q 0 ^ 2) with hrdef
      have hr2 : r ^ 2 = q 2 ^ 2 + q 0 ^ 2 := Real.sq_sqrt (by positivity)
      have h1 : -(q 0 / r) ∈ Icc (-1 : ℝ) 1 := by
        have h2 : |q 0 / r| ≤ 1 := by
          rw [abs_div, abs_of_pos hr0, div_le_one hr0]
          exact abs_le_of_sq_le_sq (by nlinarith) hr0.le
        exact ⟨by linarith [(abs_le.1 h2).2], by linarith [(abs_le.1 h2).1]⟩
      obtain ⟨s, hs1, hs, hc⟩ : ∃ s, |s| ≤ Real.pi / 2 ∧ Real.sin s = -(q 0 / r) ∧
          Real.cos s = q 2 / r := by
        refine ⟨_, abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩,
          Real.sin_arcsin h1.1 h1.2, ?_⟩
        rw [Real.cos_arcsin, Real.sqrt_eq_iff_mul_self_eq (by nlinarith [h1.1, h1.2])
          (div_nonneg (not_lt.1 hq2) hr0.le)]
        field_simp
        linarith
      set z : ℂ := ⟨√8 * (r ^ 2 - 1), √8 * q 1⟩ with hz
      have hzn : columnHeight z = columnSine (columnGap q) := by
        have h7 := Complex.sq_norm z
        rw [Complex.normSq_apply] at h7
        rw [columnHeight, h7, columnGap, ← hr2]
        congr 1
        simp only [hz]
        linear_combination ((r ^ 2 - 1) ^ 2 + q 1 ^ 2) / 8 * h8'
      refine .inr ⟨z, s, hs1, ?_, ?_⟩
      · rw [hzn, hc, div_lt_iff₀ hr0]
        rw [axisColumn, ← hrdef] at hq
        linarith
      · refine (hΦH _ _).trans (congrArg Φ ?_)
        have h3 : √(1 + z.re / √8) = r := by
          simp only [hz]
          rw [mul_div_cancel_left₀ _ h8.ne', add_sub_cancel, Real.sqrt_sq hr0.le]
        ext j
        fin_cases j
        · simp [axisTurn, discPoint, h3, hs]
          field_simp
        · simp [axisTurn, discPoint, hz]
        · simp [axisTurn, discPoint, h3, hc]
          field_simp
  have hoff : ∀ x ∉ range Φ, x ∈ columnSide L π H f ↔ x ∈ U := fun x hx => by
    refine ⟨fun hm => hm.resolve_right ?_, .inl⟩
    rintro ⟨z, s, -, -, rfl⟩
    exact hx ⟨_, (hΦH s _).symm⟩
  -- the chart
  have hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Φ ∘ modelCoord) := fun p =>
    ((Diffeomorph.mk modelCoord.toEquiv contDiff_modelCoord.contMDiff
      contDiff_modelCoord_symm.contMDiff).isLocalDiffeomorph p).comp (𝓡 3) M (hΦ _)
  obtain ⟨e, he, het, hes, hsymm⟩ := Bridge.Stable.exists_chart_of_isLocalDiffeomorph hφ
    (hΦi.comp modelCoord.injective)
  have hrange : range (Φ ∘ modelCoord) = range Φ := modelCoord.surjective.range_comp Φ
  rw [hrange] at hes
  have hex : ∀ x ∈ e.source, Φ (modelCoord (e x)) = x := fun x hx =>
    (hsymm _).symm.trans (e.left_inv hx)
  let V : Set M := {x | (x ∈ e.source ∧ height 1 (-1) 0 (e x) < 0) ∨ (x ∉ e.source ∧ x ∈ U)}
  -- the isotopy
  have hopen : Topology.IsOpenEmbedding (Φ ∘ modelCoord) := .of_continuous_injective_isOpenMap
    hφ.contMDiff.continuous (hΦi.comp modelCoord.injective) hφ.isLocalHomeomorph.isOpenMap
  obtain ⟨Ψ, hΨ, hΨφ, hΨ0, hΨC⟩ := Manifold.exists_diffeomorph_family_extend (P := ℝ) hopen
    hφ.contMDiff (fun p => ((hφ p).mfderivToContinuousLinearEquiv (by simp)).bijective) (g := ψ)
    (by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hψ.contMDiff)
    (fun t => ⟨LeftInverse.injective (hl t), RightInverse.surjective (hr t)⟩)
    (fun t p => Manifold.bijective_mfderiv_of_leftInverse
      (((hψ.comp (contDiff_prodMk_right t)).contMDiff).mdifferentiable (by simp) p)
      (((hχ.comp (contDiff_prodMk_right t)).contMDiff).mdifferentiable (by simp) (ψ t p))
      (.of_forall (hl t)) rfl)
    (isCompact_closedBall (0 : Space) R) fun t p hp =>
      hout t p (by simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 hp)).le)
  have hΨe : ∀ t, ∀ x ∉ e.source, Ψ t x = x := fun t x hx =>
    hΨC t x fun hm => hx (hes ▸ hrange.le (image_subset_range _ _ hm))
  -- the page
  have hpage : ∀ q : Space, q 0 = 0 → 0 < q 2 →
      Φ q ∉ (⋃ i, range (L i)) ∧ π (Φ q) = Complex.I := fun q hq0 hq2 => by
    have hL : Φ q ∉ (⋃ i, range (L i)) := fun hm => hq2.ne' ((hΦL _).1 hm).2
    obtain ⟨k, hk, e⟩ := hΦπ _ (mt (hΦL _).2 hL)
    have h1 := (h.angle _ hL).2.1
    have h2 : (⟨q 0, q 2⟩ : ℂ) = (q 2 : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [hq0]
    rw [e, h2, ← mul_assoc, ← Complex.ofReal_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg (mul_pos hk hq2).le] at h1
    refine ⟨hL, ?_⟩
    rw [e, h2, ← mul_assoc, ← Complex.ofReal_mul, h1]
    simp
  have hdisc : ∀ z ∈ ball (0 : ℂ) 2, discPoint z ∈ {q : Space | q 0 = 0 ∧ 0 < q 2} := fun z hz =>
    ⟨rfl, Real.sqrt_pos.2 (discPoint_pos (mem_ball_zero_iff.1 hz))⟩
  refine ⟨Φ '' {q | q 0 = 0 ∧ 0 < q 2}, f, ?_, ?_, ?_, fun z hz => ?_, fun z hz => ?_,
    fun z hz z' hz' e => ?_, fun z hz => mem_image_of_mem Φ (hdisc z hz), V, Ψ,
    ⟨e, he, ?_, het ▸ subset_univ _, fun x hx => ⟨?_, by simp [V, hx]⟩,
      fun x hx => by simp [V, hx]⟩,
    ⟨hΨ, Diffeomorph.ext (hΨ0 0 (funext hψ0)), _, (isCompact_closedBall _ _).image hopen.continuous,
      hΨC⟩, fun t x hx => hΨe t x fun hm => hx (hΦO (hes ▸ hm)), ?_⟩
  · refine IsPreconnected.image ?_ _ hΦ.contMDiff.continuous.continuousOn
    exact ((convex_hyperplane (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).isLinear 0).inter
      (convex_halfSpace_gt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).isLinear 0)).isPreconnected
  · filter_upwards [hΦ.isLocalHomeomorph.isOpenMap.isOpen_range.mem_nhds ⟨0, hΦ0⟩] with x hx hxL hxπ
    obtain ⟨q, rfl⟩ := hx
    obtain ⟨k, hk, e⟩ := hΦπ _ (mt (hΦL _).2 hxL)
    have h1 := congrArg Complex.re (e.symm.trans hxπ)
    have h2 := congrArg Complex.im (e.symm.trans hxπ)
    rw [Complex.re_ofReal_mul] at h1
    rw [Complex.im_ofReal_mul] at h2
    exact ⟨q, ⟨(mul_eq_zero.1 h1).resolve_left hk.ne', pos_of_mul_pos_right (h2 ▸ one_pos) hk.le⟩,
      rfl⟩
  · rintro _ ⟨q, ⟨hq0, hq2⟩, rfl⟩
    exact ⟨hΦO (mem_range_self q), hpage q hq0 hq2⟩
  · exact ((hΦ.contMDiff _).comp z
      (contDiffAt_discPoint (mem_ball_zero_iff.1 hz)).contMDiffAt).contMDiffWithinAt
  · have hz := mem_ball_zero_iff.1 hz
    rw [show f = Φ ∘ discPoint from rfl, mfderiv_comp z (hΦ.contMDiff.mdifferentiable (by simp) _)
      ((contDiffAt_discPoint hz).contMDiffAt.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact ((hΦ _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (injective_fderiv_discPoint hz)
  · rw [← discCoord_discPoint (mem_ball_zero_iff.1 hz), hΦi e,
      discCoord_discPoint (mem_ball_zero_iff.1 hz')]
  · rw [hes]
    exact disjoint_compl_right_iff_subset.2 hΦO
  · have h1 := hU (modelCoord (e x))
    rw [hex x hx, (modelCoord_apply _).2.2] at h1
    exact h1.trans (smul_neg_iff_of_pos_left scale_pos)
  · have hpre : V = Ψ 1 ⁻¹' columnSide L π H f := Set.ext fun y => by
      by_cases hy : y ∈ e.source
      · have h1 := hΨφ 1 (e y)
        rw [comp_apply, comp_apply, hex y hy] at h1
        rw [mem_preimage, h1, hmem, (hsign _).1]
        simp [V, hy]
      · rw [mem_preimage, hΨe 1 y hy, hoff y (hes ▸ hy)]
        simp [V, hy]
    rw [hpre]
    exact image_preimage_eq _ (Ψ 1).surjective

end FurtherProofs.ContactClass

end
