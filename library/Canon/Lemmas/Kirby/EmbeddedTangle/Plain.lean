/-
Kirby tangles in the cube without dotted unknots, and vertical strands with a disk.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.Beside
import Canon.Lemmas.Kirby.EmbeddedTangle.DrawnStrands
import Canon.Lemmas.FurtherNotions.KirbySteps.DrawnStack
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Standard
import Canon.Lemmas.Tangle.CurveLevels

/-!
# The simplest Kirby tangles in the cube

Every undotted tangle draws a Kirby tangle in the cube without dotted unknots, with any ends.

## Main results

* `Kirby.CubeTangle.exists_isPlain_of_draws`: a framed tangle is rescaled to the cube.
* `Kirby.CubeTangle.exists_isPlain`: undotted tangles with given ends.
* `Kirby.CubeTangle.exists_isPlain_strands`: vertical strands.
* `Kirby.CubeTangle.exists_disks_eq_flatDisk`: undotted strands with one flat round disk.
* `Kirby.CubeTangle.exists_isRow`: vertical strands with a flat round disk.
-/

open CategoryTheory Function Metric Set TangleB StatementNotions FurtherNotions.KirbyHandles
open scoped ContDiff

noncomputable section

namespace Kirby.CubeTangle

variable {a c : ℕ} {X Y : Finset ℝ} {A B : Undotted} {T : A ⟶ B} {S : FramedTangleB a c}

/-- **A framed tangle in any box** is rescaled to a Kirby tangle in the cube. -/
theorem exists_isPlain_of_draws (h : Undotted.Draws T S) (hS : S.IsBlackboard)
    (hv : S.toTangleB.HasVerticalEnds) : ∃ (X Y : Finset ℝ) (K : CubeTangle X Y), K.IsPlain T ∧
      K.undotted = (fun p => (p.1 / S.width, p.2.1, p.2.2 / S.height)) '' S.carrier := by
  have hf := FramedTangleB.isIncrDiffeo_const_mul (div_pos one_pos S.width_pos)
  have hg := FramedTangleB.isIncrDiffeo_const_mul (div_pos one_pos S.height_pos)
  have hR := S.isRescaling_rescale hf hg (mul_zero _) (mul_zero _)
  have hc := (S.toTangleB.isRescalingVia_rescale hf hg (mul_zero _) (mul_zero _)).carrier_eq
  set R := S.rescale _ _ hf hg (mul_zero _) (mul_zero _)
  have hΔ : AreSpanningDisks R.toTangleB (fun i : Fin 0 => i.elim0) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨_, _, ⟨.ofDisks R _ (hR.isBlackboard hS) hΔ, div_mul_cancel₀ _ S.width_pos.ne',
    div_mul_cancel₀ _ S.height_pos.ne', rfl, rfl, hv.rescale hf hg (mul_zero _) (mul_zero _)⟩,
    ⟨range_eq_empty (ι := Fin 0) _, h.of_freeEndIsotopic hR.isotopic.freeEndIsotopic⟩, ?_⟩
  refine hc.trans (image_congr fun p _ => ?_)
  simp only [one_div_mul_eq_div]

/-- **Every undotted tangle draws a Kirby tangle in the cube with any given ends.** -/
theorem exists_isPlain (T : A ⟶ B) (hX : X.card = A.rank) (hY : Y.card = B.rank)
    (hX' : ∀ x ∈ X, x ∈ Ioo (0 : ℝ) 1) (hY' : ∀ y ∈ Y, y ∈ Ioo (0 : ℝ) 1) :
    ∃ K : CubeTangle X Y, K.IsPlain T := by
  obtain ⟨a, c, S, hS⟩ := Undotted.exists_draws_of T
  obtain ⟨p, q, D, K₀, -, hv, hK⟩ := exists_draws_freeEndIsotopic S
  obtain ⟨X₀, Y₀, K₁, ⟨hd, hT⟩, -⟩ :=
    exists_isPlain_of_draws (hS.of_freeEndIsotopic hK.symm) K₀.isBlackboard hv
  set R := K₁.toKirbyTangle.toFramedTangleB
  have hX₀ : X₀.card = X.card := by
    rw [← K₁.source_eq, K₁.toKirbyTangle.card_source, hT.length_botWord, hX]
  have hY₀ : Y₀.card = Y.card := by
    rw [← K₁.target_eq, K₁.toKirbyTangle.card_target, hT.length_topWord, hY]
  have hw : R.width = 1 := K₁.width_eq
  have hh : R.height = 1 := K₁.height_eq
  obtain ⟨f, hf, hf0, hf1, hfX⟩ := exists_isIncrDiffeo_image
    (fun x hx => K₁.fst_mem_Ioo ((K₁.mem_source_iff x).1 hx)) hX' hX₀
  obtain ⟨g, hg, hg0, hg1, hgY⟩ := exists_isIncrDiffeo_image
    (fun x hx => K₁.fst_mem_Ioo ((K₁.mem_target_iff x).1 hx)) hY' hY₀
  let χ : ℝ × ℝ → ℝ := fun p =>
    (1 - Curve.smoothStep p.2) * f p.1 + Curve.smoothStep p.2 * g p.1
  have hχ : IsXShear χ R.width := hw ▸ isXShear_lerp hf hg hf0 hf1 hg0 hg1
    Curve.smoothStep_contDiff fun z => ⟨Curve.smoothStep_nonneg z, Curve.smoothStep_le_one z⟩
  have hχ0 : ∀ x, ∀ z ≤ 1 / 3, χ (x, z) = f x := fun x z hz => by
    simp [χ, Curve.smoothStep_of_le hz]
  have hχ1 : ∀ x z, 2 / 3 ≤ z → χ (x, z) = g x := fun x z hz => by
    simp [χ, Curve.smoothStep_of_ge hz]
  have hc : (R.toTangleB.xShear χ hχ).carrier = xShearMap χ '' R.carrier := by
    rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, orientedCarrier_xShear,
      image_image, image_image]
  -- the ends
  have he : ∀ {φ : ℝ → ℝ} {Z Z' : Finset ℝ} {z : ℝ}, IsIncrDiffeo φ → Z.image φ = Z' →
      (∀ x, χ (x, z) = φ x) → (∀ x, x ∈ Z ↔ (x, 0, z) ∈ R.carrier) →
        ∀ x, (x, 0, z) ∈ (R.toTangleB.xShear χ hχ).carrier ↔ x ∈ Z' := by
    intro φ Z Z' z hφ hZ hχz hR x
    have hZ : ∀ x, φ x ∈ Z' ↔ x ∈ Z := fun x =>
      hZ ▸ hφ.strictMono.injective.mem_finset_image
    rw [hc]
    constructor
    · rintro ⟨⟨x₀, y₀, z₀⟩, h, e⟩
      obtain ⟨e₁, rfl, rfl⟩ : χ (x₀, z₀) = x ∧ y₀ = 0 ∧ z₀ = z := by simpa [xShearMap] using e
      rw [← e₁, hχz, hZ, hR]
      exact h
    · intro h
      obtain ⟨x₀, rfl⟩ := hφ.surjective x
      exact ⟨(x₀, 0, z), (hR x₀).1 ((hZ x₀).1 h), by simp [xShearMap, hχz]⟩
  have hb : (R.xShear χ hχ).IsBlackboard :=
    ⟨fun i t ht => by
      rw [FramedTangleB.xShear_arcFrame, K₁.toKirbyTangle.isBlackboard.1 i t ht,
        xShearVec_zero_neg_one_zero],
    fun j t => by
      rw [FramedTangleB.xShear_circleFrame, K₁.toKirbyTangle.isBlackboard.2 j t,
        xShearVec_zero_neg_one_zero]⟩
  have hΔ : AreSpanningDisks (R.xShear χ hχ).toTangleB (fun i : Fin 0 => i.elim0) :=
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨⟨.ofDisks (R.xShear χ hχ) _ hb hΔ, hw, hh, ?_, ?_, K₁.hasVerticalEnds.xShear hχ
    (δ := 1 / 3) (by norm_num) (fun x z hz => ?_) fun x z hz => ?_⟩,
    range_eq_empty (ι := Fin 0) _, hT.of_freeEndIsotopic (R.freeEndIsotopic_xShear hχ)⟩
  · ext x
    rw [KirbyTangle.mem_source_iff]
    exact he hf hfX (fun x => hχ0 x 0 (by norm_num)) K₁.mem_source_iff x
  · ext x
    rw [KirbyTangle.mem_target_iff]
    change (x, 0, R.height) ∈ _ ↔ _
    rw [hh]
    exact he hg hgY (fun x => hχ1 x 1 (by norm_num)) K₁.mem_target_iff x
  · rw [hχ0 x z hz, hχ0 x 0 (by norm_num)]
  · rw [hχ1 x z (by linarith [hh.symm.trans_le (sub_le_iff_le_add.1 hz)]),
      hχ1 x _ (by linarith [show R.height = 1 from hh])]

/-- **Vertical strands.** -/
theorem exists_isPlain_strands (hX : ∀ e ∈ X, e ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : X.card = n) :
    ∃ K : CubeTangle X X, K.IsPlain (𝟙 (Undotted.bundle n)) ∧
      K.undotted = {p | p.1 ∈ X ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1} := by
  obtain ⟨a, c, S, hS, hw, hh, hv, -, hf⟩ :=
    Undotted.exists_draws_lines (Undotted.bundle n) one_pos one_pos hX hn
  obtain ⟨X', Y', K, hK, hu⟩ := exists_isPlain_of_draws hS
    (FramedTangleB.isBlackboard_iff_forall_mem_framing.2 fun q hq => (hf.subset hq).2.2.2) hv
  have hc : K.undotted = {p | p.1 ∈ X ∧ p.2.1 = 0 ∧ p.2.2 ∈ Icc 0 1} := by
    have h1 : K.undotted = S.carrier := by
      rw [hu, hw, hh]
      simp
    ext p
    rw [h1, FurtherNotions.RelativeHandlebody.mem_carrier_iff_exists_framing, hf]
    exact ⟨fun ⟨_, h2, h3, h4, _⟩ => ⟨h2, h3, h4⟩, fun ⟨h2, h3, h4⟩ => ⟨_, h2, h3, h4, rfl⟩⟩
  obtain rfl : X' = X := by
    ext x
    rw [K.mem_source_iff, hc]
    simp
  obtain rfl : Y' = X' := by
    ext x
    rw [K.mem_target_iff, hc]
    simp
  exact ⟨K, hK, hc⟩

/-- **One flat round disk** with the undotted strands of a Kirby tangle, at a height at which these
are vertical. -/
theorem exists_disks_eq_flatDisk (P : CubeTangle X Y) {x r z : ℝ} (hr : 0 < r ∧ r < 1)
    (hx : 0 < x - r ∧ x + r < 1) (hz : z ∈ Ioo (0 : ℝ) 1) (hv : P.toKirbyTangle.IsVerticalAt z)
    (hPr : ∀ p ∈ P.undotted, p.2.2 = z → |p.1 - x| ≠ r) :
    ∃ K : CubeTangle X Y, K.undotted = P.undotted ∧ K.disks = {flatDisk x r z} ∧
      K.dotted = {p | (p.1 - x) ^ 2 + p.2.1 ^ 2 = r ^ 2 ∧ p.2.2 = z} := by
  set S := P.toKirbyTangle.toFramedTangleB with hS
  let L : ℂ →L[ℝ] ℝ × ℝ × ℝ := (r • Complex.reCLM).prod ((r • Complex.imCLM).prod 0)
  let Δ : Fin 1 → ℂ → ℝ × ℝ × ℝ := fun _ w => (x, 0, z) + L w
  have hΔw : ∀ i w, Δ i w = (x + r * w.re, r * w.im, z) := fun i w => by simp [Δ, L]
  have hd : ∀ i w, fderiv ℝ (Δ i) w = L := fun i w =>
    ((L.hasFDerivAt (x := w)).const_add ((x, 0, z) : ℝ × ℝ × ℝ)).fderiv
  have hre : ∀ {w w' : ℂ}, r * w.re = r * w'.re → r * w.im = r * w'.im → w = w' :=
    fun h h' => Complex.ext (mul_left_cancel₀ hr.1.ne' h) (mul_left_cancel₀ hr.1.ne' h')
  have hΔ : AreSpanningDisks S.toTangleB Δ := by
    refine ⟨fun i => contDiff_const.add L.contDiff,
      fun i j w _ w' _ e => ⟨Subsingleton.elim _ _, ?_⟩, fun i w hw => ⟨?_, ?_⟩,
      fun i w hw v hv' => ?_⟩
    · rw [hΔw i, hΔw j] at e
      simp only [Prod.mk.injEq, add_right_inj, and_true] at e
      exact hre e.1 e.2
    · rw [hd i]
      intro w w' e
      exact hre (congrArg Prod.fst e) (congrArg (fun p => p.2.1) e)
    · have h1 : ∀ t : ℝ, |t| ≤ ‖w‖ → |r * t| ≤ r := fun t ht => by
        rw [abs_mul, abs_of_pos hr.1]
        exact mul_le_of_le_one_right hr.1.le (ht.trans (by simpa using hw))
      have h2 := abs_le.1 (h1 _ (Complex.abs_re_le_norm w))
      have h3 := abs_le.1 (h1 _ (Complex.abs_im_le_norm w))
      rw [hΔw i, hS, P.width_eq, P.height_eq]
      exact ⟨by linarith [h2.1, hx.1], (by linarith [h2.2, hx.2] : x + r * w.re < 1),
        by linarith [h3.1, hr.2], by linarith [h3.2, hr.2], hz.1, hz.2⟩
    · have hne := S.snd_ne_zero_of_mem_orientedCarrier hv'
      obtain ⟨u, hu, k, hk, rfl⟩ := S.exists_mem_jets_of_mem_orientedCarrier hv'
      obtain ⟨δ, hδ, hv⟩ := hv
      obtain ⟨h1, h2, h3⟩ := hv _ hu (by rw [hΔw i, sub_self, abs_zero]; exact hδ)
      have h4 := hPr _ (S.carrier_eq_image_jets ▸ mem_image_of_mem _ hu) (by rw [hΔw i])
      rw [hΔw i] at h1 h4
      have h5 : w.im = 0 := (mul_eq_zero.1 h1).resolve_left hr.1.ne'
      refine ⟨lt_of_le_of_ne (by simpa using hw) fun h => h4 ?_, ?_⟩
      · rw [add_sub_cancel_left, abs_mul, (Complex.abs_re_eq_norm.2 h5).trans h, mul_one,
          abs_of_pos hr.1]
      · rw [hd i]
        rintro ⟨w', e⟩
        refine hne (Prod.ext ?_ (Prod.ext ?_ (congrArg (fun p => p.2.2) e).symm))
        · exact (mul_eq_zero.1 h2).resolve_left hk.ne'
        · exact (mul_eq_zero.1 h3).resolve_left hk.ne'
  refine ⟨⟨.ofDisks S Δ P.toKirbyTangle.isBlackboard hΔ, P.width_eq, P.height_eq, ?_, ?_,
    P.hasVerticalEnds⟩, rfl, ?_⟩
  · ext u
    rw [KirbyTangle.mem_source_iff]
    exact (P.mem_source_iff u).symm
  · ext u
    rw [KirbyTangle.mem_target_iff]
    change (u, 0, P.toKirbyTangle.height) ∈ _ ↔ _
    rw [P.height_eq]
    exact (P.mem_target_iff u).symm
  have key : ∀ (S : Set ℂ) (R : ℝ → Prop), (∀ w, w ∈ S ↔ R (r ^ 2 * ‖w‖ ^ 2)) →
      Δ 0 '' S = {p | R ((p.1 - x) ^ 2 + p.2.1 ^ 2) ∧ p.2.2 = z} := fun S R h => by
    have hn : ∀ w : ℂ, r ^ 2 * ‖w‖ ^ 2 = (r * w.re) ^ 2 + (r * w.im) ^ 2 := fun w => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    ext ⟨u, v, z'⟩
    constructor
    · rintro ⟨w, hw, e⟩
      rw [hΔw 0] at e
      obtain ⟨rfl, rfl, rfl⟩ : x + r * w.re = u ∧ r * w.im = v ∧ z = z' := by simpa using e
      have h1 := (h w).1 hw
      rw [hn] at h1
      exact ⟨by simpa using h1, rfl⟩
    · rintro ⟨h1, rfl⟩
      refine ⟨⟨(u - x) / r, v / r⟩, (h _).2 ?_, ?_⟩
      · rwa [hn, mul_div_cancel₀ _ hr.1.ne', mul_div_cancel₀ _ hr.1.ne']
      · rw [hΔw 0, mul_div_cancel₀ _ hr.1.ne', mul_div_cancel₀ _ hr.1.ne', add_sub_cancel]
  have hr2 : 0 < r ^ 2 := pow_pos hr.1 2
  constructor
  · refine (range_unique (ι := Fin 1)).trans (congrArg _ (key _ (· ≤ r ^ 2) fun w => ?_))
    rw [mem_closedBall_zero_iff, mul_le_iff_le_one_right hr2, sq_le_one_iff₀ (norm_nonneg w)]
  · refine (ciSup_unique (ι := Fin 1)).trans (key _ (· = r ^ 2) fun w => ?_)
    rw [mem_sphere_zero_iff_norm, mul_eq_left₀ hr2.ne',
      pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero]

/-- **Vertical strands with a flat round disk.** -/
theorem exists_isRow (hX : ∀ e ∈ X, e ∈ Ioo (0 : ℝ) 1) {x r z : ℝ} (hr : 0 < r ∧ r < 1)
    (hx : 0 < x - r ∧ x + r < 1) (hz : z ∈ Ioo (0 : ℝ) 1) (hXr : ∀ e ∈ X, |e - x| ≠ r) :
    ∃ K : CubeTangle X X, K.IsRow x r z := by
  obtain ⟨V, -, hV⟩ := exists_isPlain_strands hX rfl
  have hv : V.toKirbyTangle.IsVerticalAt z := by
    refine V.toKirbyTangle.isVerticalAt_of_lines hz.1 hz.2 fun q hq _ _ => ?_
    obtain ⟨h1, h2, -⟩ := hV.subset hq
    exact ⟨h2, fun z h3 h4 _ _ => hV.superset ⟨h1, rfl, h3.le, h4.le⟩⟩
  obtain ⟨K, hK, hd, -⟩ :=
    V.exists_disks_eq_flatDisk hr hx hz hv fun p hp _ => hXr _ (hV.subset hp).1
  exact ⟨K, hK.trans hV, hd⟩

end Kirby.CubeTangle

end
