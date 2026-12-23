/-
The crossings of a path that ends at a drawn rim with a pushed closed curve.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.PlanarCrossing
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.CycleCrossing

/-!
# Crossings with a pushed closed curve

A path runs into an open drawn set from a point at infinity of the drawing and leaves it at the rim
of a disc that is not drawn.  Three pushed paths in the set, the first two against the third, close
up.  Then the sum of the crossing counts of the path with the first two less that with the third is
the number of turns of the drawn closed curve about the centre of the disc.

## Main definitions

* `FloerTheory.AbsoluteGrading.closedTurns`: the turns of a closed curve of three pieces.

## Main results

* `FloerTheory.AbsoluteGrading.closedTurns_eq_of_segment`: their invariance.
* `FloerTheory.AbsoluteGrading.closedTurns_eq_zero`: they vanish far away.
* `FloerTheory.AbsoluteGrading.crossCount_closing`: the crossing counts.
-/

noncomputable section

open Set Filter FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment HeegaardFloer
open scoped Manifold ContDiff Topology Real

namespace FloerTheory.AbsoluteGrading

/-- The increment about `w` along `g₁` and `g₂` less that along `g₃`. -/
def closedTurns (g₁ g₂ g₃ : ℝ → ℂ) (w : ℂ) : ℂ :=
  increment (fun x => g₁ x - w) 0 1 + increment (fun x => g₂ x - w) 0 1 -
    increment (fun x => g₃ x - w) 0 1

/-- Three continuous pieces of a closed curve. -/
structure IsClosedCurve {X : Type*} [TopologicalSpace X] (g₁ g₂ g₃ : ℝ → X) : Prop where
  /-- The first piece. -/
  continuousOn_fst : ContinuousOn g₁ (Icc 0 1)
  /-- The second piece. -/
  continuousOn_snd : ContinuousOn g₂ (Icc 0 1)
  /-- The third piece. -/
  continuousOn_third : ContinuousOn g₃ (Icc 0 1)
  /-- The first and the third start at one point. -/
  start_eq : g₁ 0 = g₃ 0
  /-- The second follows the first. -/
  middle_eq : g₂ 0 = g₁ 1
  /-- The second and the third end at one point. -/
  end_eq : g₂ 1 = g₃ 1

variable {g₁ g₂ g₃ : ℝ → ℂ} {w w' : ℂ}

/-- **Two points joined by a segment off the curve** see the same turns. -/
theorem closedTurns_eq_of_segment (h : IsClosedCurve g₁ g₂ g₃)
    (hoff : ∀ x ∈ Icc (0 : ℝ) 1, g₁ x ∉ segment ℝ w w' ∧ g₂ x ∉ segment ℝ w w' ∧
      g₃ x ∉ segment ℝ w w') :
    closedTurns g₁ g₂ g₃ w = closedTurns g₁ g₂ g₃ w' := by
  set E : ℂ → ℂ := fun v => increment (fun t : ℝ => v - (w + (t : ℂ) * (w' - w))) 0 1
  have key : ∀ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) →
      (∀ x ∈ Icc (0 : ℝ) 1, g x ∉ segment ℝ w w') →
      increment (fun x => g x - w) 0 1 + E (g 1) - increment (fun x => g x - w') 0 1 - E (g 0) =
        0 := fun g hg hgs => by
    have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    have e := rectIncrement_eq_zero (F := fun z : ℝ × ℝ => g z.1 - (w + (z.2 : ℂ) * (w' - w)))
      (a := 0) (b := 1) (c := 0) (d := 1) ?_ fun z hz e => hgs z.1 (hI ▸ hz.1) ?_
    · simpa [rectIncrement, E] using e
    · exact (hg.comp continuous_fst.continuousOn fun z hz => hI ▸ hz.1).sub
        (Continuous.continuousOn (by fun_prop))
    · rw [segment_eq_image']
      refine ⟨z.2, hI ▸ hz.2, ?_⟩
      simpa [Complex.real_smul] using (sub_eq_zero.1 e).symm
  have e₁ := key g₁ h.continuousOn_fst fun x hx => (hoff x hx).1
  have e₂ := key g₂ h.continuousOn_snd fun x hx => (hoff x hx).2.1
  have e₃ := key g₃ h.continuousOn_third fun x hx => (hoff x hx).2.2
  rw [h.start_eq] at e₁
  rw [h.middle_eq, h.end_eq] at e₂
  simp only [closedTurns]
  linear_combination e₁ + e₂ - e₃

/-- **Far from the curve** there are no turns. -/
theorem closedTurns_eq_zero (h : IsClosedCurve g₁ g₂ g₃)
    (hfar : ∀ x ∈ Icc (0 : ℝ) 1, ‖g₁ x‖ < ‖w‖ ∧ ‖g₂ x‖ < ‖w‖ ∧ ‖g₃ x‖ < ‖w‖) :
    closedTurns g₁ g₂ g₃ w = 0 := by
  have key : ∀ g : ℝ → ℂ, ContinuousOn g (Icc 0 1) → (∀ x ∈ Icc (0 : ℝ) 1, ‖g x‖ < ‖w‖) →
      increment (fun x => g x - w) 0 1 =
        Complex.log (1 - g 1 / w) - Complex.log (1 - g 0 / w) := fun g hg hgw => by
    have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
    have hw : w ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hgw 0 ⟨le_rfl, zero_le_one⟩))
    have hpos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < (1 - g x / w).re := fun x hx => by
      have h1 : ‖g x / w‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.2 hw)]
        exact hgw x hx
      have := (le_abs_self _).trans (Complex.abs_re_le_norm (g x / w))
      simp only [Complex.sub_re, Complex.one_re]
      exact sub_pos.2 (this.trans_lt h1)
    rw [increment_eq (L := fun x => Complex.log (1 - g x / w) + Complex.log (-w))
      (hI ▸ (((continuousOn_const.sub (hg.div_const w)).clog fun x hx =>
        Or.inl (hpos x hx)).add continuousOn_const))
      fun x hx => by
        rw [hI] at hx
        rw [Complex.exp_add, Complex.exp_log fun e => by simpa [e] using hpos x hx,
          Complex.exp_log (neg_ne_zero.2 hw)]
        field_simp
        exact neg_sub _ _]
    exact add_sub_add_right_eq_sub _ _ _
  simp only [closedTurns]
  rw [key g₁ h.continuousOn_fst fun x hx => (hfar x hx).1,
    key g₂ h.continuousOn_snd fun x hx => (hfar x hx).2.1,
    key g₃ h.continuousOn_third fun x hx => (hfar x hx).2.2, h.start_eq, h.middle_eq, h.end_eq]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Ψ : S → ℂ} {O : Set S} {f : S → S} {X₁ X₂ X₃ Y : ℝ → S}

/-- The path on the unit interval, held outside it. -/
private def clamped (γ : ℝ → S) (a b : ℝ) : ℝ → S := fun x => γ (max a (min b x))

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
private theorem continuous_clamped {γ : ℝ → S} (hγ : Continuous γ) (a b : ℝ) :
    Continuous (clamped γ a b) := hγ.comp (by fun_prop)

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
private theorem clamped_eqOn (γ : ℝ → S) {a b : ℝ} (hab : a ≤ b) :
    EqOn γ (clamped γ a b) (uIcc a b) := fun x hx => by
  rw [uIcc_of_le hab] at hx
  simp [clamped, hx.1, hx.2]

private theorem clamped_mem {a b : ℝ} (hab : a ≤ b) (x : ℝ) : max a (min b x) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- The count of one piece, read in the drawing on the middle of the path. -/
private theorem crossCount_middle (hO : IsOpen O) (hΨ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ O)
    (hΨo : IsOrientationPreservingOn Ψ O) (hinj : InjOn Ψ O) {X : ℝ → S} (hY : Continuous Y)
    (hf : Continuous f) (hX : Continuous X) (hXO : ∀ x ∈ Icc (0 : ℝ) 1, f (X x) ∈ O) {c e : ℝ}
    (h0c : 0 ≤ c) (hce : c ≤ e) (he1 : e ≤ 1) (hYO : ∀ t ∈ Icc c e, Y t ∈ O)
    (hoff : ∀ t ∈ Icc 0 c ∪ Icc e 1, ∀ x ∈ Icc (0 : ℝ) 1, Y t ≠ f (X x))
    (h : EndsApart Y (f ∘ X) 0 1 0 1) :
    (crossCount f Y X : ℂ) * (2 * π * Complex.I) =
      rectIncrement (fun z => Ψ (f (X z.2)) - Ψ (Y z.1)) c e 0 1 := by
  set G := clamped (f ∘ X) 0 1
  set Y' := clamped Y 0 1
  have hG : Continuous G := continuous_clamped (hf.comp hX) 0 1
  have hY' : Continuous Y' := continuous_clamped hY 0 1
  obtain ⟨a₁, a₂⟩ := endsApart_iff.1 h
  have eY : ∀ t ∈ Icc (0 : ℝ) 1, Y' t = Y t := fun t ht => by simp [Y', clamped, ht.1, ht.2]
  have eG : ∀ t ∈ Icc (0 : ℝ) 1, G t = f (X t) := fun t ht => by simp [G, clamped, ht.1, ht.2]
  have hc1 : c ∈ Icc (0 : ℝ) 1 := ⟨h0c, hce.trans he1⟩
  have he0 : e ∈ Icc (0 : ℝ) 1 := ⟨h0c.trans hce, he1⟩
  have hends : ∀ x, Y' x ≠ G 0 ∧ Y' x ≠ G 1 := fun x => by
    rw [eG 0 ⟨le_rfl, zero_le_one⟩, eG 1 ⟨zero_le_one, le_rfl⟩]
    exact a₁ _ (clamped_mem zero_le_one x)
  have hout : ∀ t ∈ Icc (0 : ℝ) c ∪ Icc e 1, ∀ u, Y' t ≠ G u := fun t ht u => by
    rw [eY t (ht.elim (fun h => ⟨h.1, h.2.trans hc1.2⟩) fun h => ⟨he0.1.trans h.1, h.2⟩)]
    exact hoff t ht _ (clamped_mem zero_le_one u)
  rw [crossCount_mul hf hY hX h,
    pairIncrement_congr hY hY' (hf.comp hX) hG (clamped_eqOn Y zero_le_one)
      (clamped_eqOn _ zero_le_one) fun z hz => by
        rw [eY _ (uIcc_of_le (zero_le_one (α := ℝ)) ▸ (rectEdges_subset hz).1),
          eG _ (uIcc_of_le (zero_le_one (α := ℝ)) ▸ (rectEdges_subset hz).2)]
        exact h z hz,
    ← pairIncrement_split_fst (m := c) hY' hG hends (by
      rintro x (rfl | rfl | rfl)
      exacts [hout _ (Or.inl ⟨le_rfl, h0c⟩), hout _ (Or.inl ⟨h0c, le_rfl⟩),
        hout _ (Or.inr ⟨he1, le_rfl⟩)]),
    ← pairIncrement_split_fst (a := c) (m := e) hY' hG hends (by
      rintro x (rfl | rfl | rfl)
      exacts [hout _ (Or.inl ⟨h0c, le_rfl⟩), hout _ (Or.inr ⟨le_rfl, he1⟩),
        hout _ (Or.inr ⟨he1, le_rfl⟩)]),
    pairIncrement_eq_zero hY' hG (a := 0) (b := c) (fun z hz =>
      hout _ (Or.inl (uIcc_of_le h0c ▸ hz.1)) _),
    pairIncrement_eq_zero hY' hG (a := e) (b := 1) (fun z hz =>
      hout _ (Or.inr (uIcc_of_le he1 ▸ hz.1)) _), zero_add, add_zero]
  set Y'' := clamped Y c e
  have hY'' : Continuous Y'' := continuous_clamped hY c e
  have e''' : EqOn Y Y'' (uIcc c e) := clamped_eqOn Y hce
  have e'' : EqOn Y' Y'' (uIcc c e) := fun x hx => by
    rw [← e''' hx]
    rw [uIcc_of_le hce] at hx
    exact eY x ⟨h0c.trans hx.1, hx.2.trans he1⟩
  have hap : EndsApart Y'' G c e 0 1 := fun z hz => by
    rw [← e'' (rectEdges_subset hz).1]
    rcases hz with ⟨-, ht | ht⟩ | ⟨hx | hx, -⟩
    · rw [ht]; exact (hends _).1
    · rw [show z.2 = 1 from ht]; exact (hends _).2
    · rw [hx]; exact hout _ (Or.inl ⟨h0c, le_rfl⟩) _
    · rw [show z.1 = e from hx]; exact hout _ (Or.inr ⟨le_rfl, he1⟩) _
  rw [pairIncrement_congr hY' hY'' hG hG e'' (eqOn_refl G _) hap,
    pairIncrement_drawn hO hΨ hΨo hinj hY'' hG (fun x => hYO _ (clamped_mem hce x))
      (fun t => hXO _ (clamped_mem zero_le_one t)) hap]
  refine rectIncrement_congr fun z hz => ?_
  have h1 := (rectEdges_subset hz).1
  rw [← e''' h1, eG _ (uIcc_of_le (zero_le_one (α := ℝ)) ▸ (rectEdges_subset hz).2)]

/-- **The counts with a pushed closed curve** are the turns of its drawing about the centre of the
disc at whose rim the path ends. -/
theorem crossCount_closing (hO : IsOpen O) (hΨ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Ψ O)
    (hΨo : IsOrientationPreservingOn Ψ O) (hinj : InjOn Ψ O) (hf : Continuous f)
    (hX₁ : Continuous X₁) (hX₂ : Continuous X₂) (hX₃ : Continuous X₃)
    (hclose : IsClosedCurve (f ∘ X₁) (f ∘ X₂) (f ∘ X₃))
    (hXO : ∀ x ∈ Icc (0 : ℝ) 1, f (X₁ x) ∈ O ∧ f (X₂ x) ∈ O ∧ f (X₃ x) ∈ O)
    (hY : Continuous Y) (hYO : ∀ t ∈ Ioo (0 : ℝ) 1, Y t ∈ O) (hY₀ : Y 0 ∉ O) (hY₁ : Y 1 ∉ O)
    (h₁ : EndsApart Y (f ∘ X₁) 0 1 0 1) (h₂ : EndsApart Y (f ∘ X₂) 0 1 0 1)
    (h₃ : EndsApart Y (f ∘ X₃) 0 1 0 1)
    (hfar : Tendsto (fun t => ‖Ψ (Y t)‖) (𝓝[>] 0) atTop) {p : ℂ} {r : ℝ}
    (hrim : Tendsto (fun t => ‖Ψ (Y t) - p‖) (𝓝[<] 1) (𝓝 r))
    (hout : ∀ x ∈ O, r < ‖Ψ x - p‖) :
    ((crossCount f Y X₁ + crossCount f Y X₂ - crossCount f Y X₃ : ℤ) : ℂ) *
        (2 * π * Complex.I) =
      closedTurns (Ψ ∘ f ∘ X₁) (Ψ ∘ f ∘ X₂) (Ψ ∘ f ∘ X₃) p := by
  set M : Set S := (f ∘ X₁) '' Icc 0 1 ∪ ((f ∘ X₂) '' Icc 0 1 ∪ (f ∘ X₃) '' Icc 0 1)
  have hM : IsCompact M := (isCompact_Icc.image (hf.comp hX₁)).union
    ((isCompact_Icc.image (hf.comp hX₂)).union (isCompact_Icc.image (hf.comp hX₃)))
  have hMO : M ⊆ O := by
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    exacts [(hXO x hx).1, (hXO x hx).2.1, (hXO x hx).2.2]
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, f (X₁ x) ∈ M ∧ f (X₂ x) ∈ M ∧ f (X₃ x) ∈ M := fun x hx =>
    ⟨Or.inl ⟨x, hx, rfl⟩, Or.inr (Or.inl ⟨x, hx, rfl⟩), Or.inr (Or.inr ⟨x, hx, rfl⟩)⟩
  have hN : M.Nonempty := ⟨_, (hmem 0 ⟨le_rfl, zero_le_one⟩).1⟩
  have hcM : ContinuousOn Ψ M := hΨ.continuousOn.mono hMO
  obtain ⟨x₀, hx₀, hmax⟩ := hM.exists_isMaxOn hN hcM.norm
  obtain ⟨x₁, hx₁, hmin⟩ := hM.exists_isMinOn hN
    ((hcM.sub continuousOn_const).norm (f := fun x => Ψ x - p))
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), Y t ∉ M :=
    hY.continuousAt.eventually_mem (hM.isClosed.isOpen_compl.mem_nhds fun h => hY₀ (hMO h))
  have hlarge : ∀ᶠ t in 𝓝 (1 : ℝ), Y t ∉ M :=
    hY.continuousAt.eventually_mem (hM.isClosed.isOpen_compl.mem_nhds fun h => hY₁ (hMO h))
  obtain ⟨d₀, hd₀, hball₀⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨d₁, hd₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hlarge
  obtain ⟨c, hcfar, hc0, hcd⟩ : ∃ c, ‖Ψ x₀‖ < ‖Ψ (Y c)‖ ∧ 0 < c ∧ c < min d₀ (1 / 2) :=
    ((hfar.eventually_gt_atTop ‖Ψ x₀‖).and
      (Ioo_mem_nhdsGT (lt_min hd₀ (half_pos one_pos)))).exists
  obtain ⟨e, herim, hed, he1⟩ :
      ∃ e, ‖Ψ (Y e) - p‖ < ‖Ψ x₁ - p‖ ∧ max (1 - d₁) (1 / 2) < e ∧ e < 1 :=
    ((hrim.eventually_lt_const (hout _ (hMO hx₁))).and (Ioo_mem_nhdsLT
      (max_lt (sub_lt_self _ hd₁ : 1 - d₁ < 1) (by norm_num : (1 / 2 : ℝ) < 1)))).exists
  rw [lt_min_iff] at hcd
  rw [max_lt_iff] at hed
  have hce : c ≤ e := hcd.2.le.trans hed.2.le
  have hYce : ∀ t ∈ Icc c e, Y t ∈ O := fun t ht => hYO t ⟨hc0.trans_le ht.1, ht.2.trans_lt he1⟩
  have hoff : ∀ t ∈ Icc 0 c ∪ Icc e 1, Y t ∉ M := by
    rintro t (ht | ht)
    · exact hball₀ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hcd.1])
    · exact hball₁ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, hed.1])
  have mid : ∀ X : ℝ → S, Continuous X → (∀ x ∈ Icc (0 : ℝ) 1, f (X x) ∈ M) →
      EndsApart Y (f ∘ X) 0 1 0 1 → (crossCount f Y X : ℂ) * (2 * π * Complex.I) =
        rectIncrement (fun z => Ψ (f (X z.2)) - Ψ (Y z.1)) c e 0 1 := fun X hX hXM hap =>
    crossCount_middle hO hΨ hΨo hinj hY hf hX (fun x hx => hMO (hXM x hx)) hc0.le hce he1.le hYce
      (fun t ht x hx h => hoff t ht (h ▸ hXM x hx)) hap
  have hcl : IsClosedCurve (Ψ ∘ f ∘ X₁) (Ψ ∘ f ∘ X₂) (Ψ ∘ f ∘ X₃) :=
    ⟨hcM.comp hclose.continuousOn_fst fun x hx => (hmem x hx).1,
      hcM.comp hclose.continuousOn_snd fun x hx => (hmem x hx).2.1,
      hcM.comp hclose.continuousOn_third fun x hx => (hmem x hx).2.2,
      congrArg Ψ hclose.start_eq, congrArg Ψ hclose.middle_eq, congrArg Ψ hclose.end_eq⟩
  have hfar0 : closedTurns (Ψ ∘ f ∘ X₁) (Ψ ∘ f ∘ X₂) (Ψ ∘ f ∘ X₃) (Ψ (Y c)) = 0 :=
    closedTurns_eq_zero hcl fun x hx =>
      ⟨(hmax (hmem x hx).1).trans_lt hcfar, (hmax (hmem x hx).2.1).trans_lt hcfar,
        (hmax (hmem x hx).2.2).trans_lt hcfar⟩
  have hseg : ∀ y ∈ M, Ψ y ∉ segment ℝ (Ψ (Y e)) p := fun y hy hs => by
    have h1 : ‖Ψ x₁ - p‖ ≤ ‖Ψ y - p‖ := hmin hy
    have h2 := (convex_ball p ‖Ψ x₁ - p‖).segment_subset (mem_ball_iff_norm.2 herim)
      (Metric.mem_ball_self ((norm_nonneg _).trans_lt herim)) hs
    exact absurd (mem_ball_iff_norm.1 h2) (not_lt.2 h1)
  have hrim0 : closedTurns (Ψ ∘ f ∘ X₁) (Ψ ∘ f ∘ X₂) (Ψ ∘ f ∘ X₃) (Ψ (Y e)) =
      closedTurns (Ψ ∘ f ∘ X₁) (Ψ ∘ f ∘ X₂) (Ψ ∘ f ∘ X₃) p :=
    closedTurns_eq_of_segment hcl fun x hx =>
      ⟨hseg _ (hmem x hx).1, hseg _ (hmem x hx).2.1, hseg _ (hmem x hx).2.2⟩
  have s₁ : f (X₁ 0) = f (X₃ 0) := hclose.start_eq
  have s₂ : f (X₂ 0) = f (X₁ 1) := hclose.middle_eq
  have s₃ : f (X₂ 1) = f (X₃ 1) := hclose.end_eq
  push_cast
  rw [sub_mul, add_mul, mid X₁ hX₁ (fun x hx => (hmem x hx).1) h₁,
    mid X₂ hX₂ (fun x hx => (hmem x hx).2.1) h₂, mid X₃ hX₃ (fun x hx => (hmem x hx).2.2) h₃]
  simp only [closedTurns, Function.comp_apply] at hfar0 hrim0 ⊢
  simp only [rectIncrement, s₁, s₂, s₃]
  linear_combination hrim0 - hfar0

end FloerTheory.AbsoluteGrading

end
