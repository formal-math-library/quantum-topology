/-
Basic properties of link homotopy of string links over the disc.
-/
import Canon.Knot.DiscStringLink
import Mathlib.Topology.Order.ProjIcc

/-!
# Link homotopy of string links over the disc

Link homotopy is reflexive on string links, symmetric and transitive, contains isotopy, and
respects stacking and the deletion of strings.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DiscStringLink

variable {n m : ℕ} {p : Fin n ↪ openDisc}

theorem curve_zero (γ : DiscStringLink p) (i : Fin n) : γ.curve i 0 = (centres p i, 0) := by
  exact Prod.ext (congrArg Subtype.val (γ.strand_of_nonpos i le_rfl)) (γ.height_of_nonpos i le_rfl)

theorem curve_one (γ : DiscStringLink p) (i : Fin n) : γ.curve i 1 = (centres p i, 1) := by
  exact Prod.ext (congrArg Subtype.val (γ.strand_of_one_le i le_rfl)) (γ.height_of_one_le i le_rfl)

theorem continuous_curve (γ : DiscStringLink p) (i : Fin n) : Continuous (γ.curve i) :=
  (continuous_subtype_val.comp (γ.contMDiff_strand i).continuous).prodMk
    (γ.contDiff_height i).continuous

theorem curve_mem_cylinder (γ : DiscStringLink p) (i : Fin n) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : γ.curve i s ∈ cylinder := by
  refine ⟨Metric.ball_subset_closedBall (γ.strand i s).2, ?_, γ.height_le_one i hs.2⟩
  show 0 ≤ γ.height i s
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, γ.height_of_nonpos i le_rfl]
  · exact (γ.height_pos i h).le

theorem curve_ne (γ : DiscStringLink p) {i j : Fin n} (hij : i ≠ j) (s s' : ℝ) :
    γ.curve i s ≠ γ.curve j s' := fun h =>
  hij (γ.eq_of_eq (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h)).1

namespace LinkHomotopic

variable {q : Fin n → ℂ} {σ σ' σ'' : Fin n → ℝ → ℂ × ℝ}

theorem symm (h : LinkHomotopic q σ σ') : LinkHomotopic q σ' σ := by
  obtain ⟨H, hc, hm, he, hs, hd⟩ := h
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun i w => H i (1 - w.1, w.2), fun i => (hc i).comp (by fun_prop) fun w hw =>
    ⟨h1 _ hw.1, hw.2⟩, fun i t ht => hm i _ (h1 t ht), fun i t ht => he i _ (h1 t ht),
    fun i s hs' => ?_, fun t ht => hd _ (h1 t ht)⟩
  simp only [sub_zero, sub_self]
  exact (hs i s hs').symm

theorem trans (h : LinkHomotopic q σ σ') (h' : LinkHomotopic q σ' σ'') :
    LinkHomotopic q σ σ'' := by
  obtain ⟨H, hc, hm, he, hs, hd⟩ := h
  obtain ⟨G, hc', hm', he', hs', hd'⟩ := h'
  let K : Fin n → ℝ × ℝ → ℂ × ℝ := fun i w =>
    if w.1 ≤ 1 / 2 then H i (2 * w.1, w.2) else G i (2 * w.1 - 1, w.2)
  have m1 : ∀ t ∈ Icc (0 : ℝ) 1, t ≤ 1 / 2 → 2 * t ∈ Icc (0 : ℝ) 1 := fun t ht h =>
    ⟨by linarith [ht.1], by linarith⟩
  have m2 : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ t → 2 * t - 1 ∈ Icc (0 : ℝ) 1 := fun t ht h =>
    ⟨by linarith, by linarith [ht.2]⟩
  refine ⟨K, fun i => ?_, fun i t ht s hs'' => ?_, fun i t ht => ?_, fun i s hs'' => ?_,
    fun t ht i j hij s hs₁ s' hs₂ => ?_⟩
  · have hA : IsClosed {w : ℝ × ℝ | w.1 ≤ 1 / 2} := isClosed_le continuous_fst continuous_const
    refine ContinuousOn.if (fun w hw => ?_) ?_ ?_
    · have hw' : w.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hw.2
      rw [hw']
      norm_num
      rw [(hs i _ hw.1.2).2, (hs' i _ hw.1.2).1]
    · refine (hc i).comp (by fun_prop) fun w hw => ?_
      rw [hA.closure_eq] at hw
      exact ⟨m1 _ hw.1.1 hw.2, hw.1.2⟩
    · refine (hc' i).comp (by fun_prop) fun w hw => ?_
      have h2 : w ∈ {u : ℝ × ℝ | 1 / 2 ≤ u.1} :=
        closure_lt_subset_le continuous_const continuous_fst
          (closure_mono (t := {u : ℝ × ℝ | 1 / 2 < u.1}) (fun u hu => not_le.1 hu) hw.2)
      exact ⟨m2 _ hw.1.1 h2, hw.1.2⟩
  · dsimp only [K]
    split_ifs with h
    · exact hm i _ (m1 t ht h) s hs''
    · exact hm' i _ (m2 t ht (not_le.1 h).le) s hs''
  · dsimp only [K]
    split_ifs with h
    · exact he i _ (m1 t ht h)
    · exact he' i _ (m2 t ht (not_le.1 h).le)
  · dsimp only [K]
    norm_num
    exact ⟨(hs i s hs'').1, (hs' i s hs'').2⟩
  · dsimp only [K]
    split_ifs with h
    · exact hd _ (m1 t ht h) i j hij s hs₁ s' hs₂
    · exact hd' _ (m2 t ht (not_le.1 h).le) i j hij s hs₁ s' hs₂

/-- A link homotopy between families of paths whose interior points lie strictly between the two
faces can be replaced by one with this property at every time. -/
theorem exists_strict (h : LinkHomotopic q σ σ')
    (hσ : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, (σ i s).2 ∈ Ioo (0 : ℝ) 1)
    (hσ' : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, (σ' i s).2 ∈ Ioo (0 : ℝ) 1) :
    ∃ H : Fin n → ℝ × ℝ → ℂ × ℝ,
      (∀ i, ContinuousOn (H i) (Icc 0 1 ×ˢ Icc 0 1)) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, H i (t, s) ∈ cylinder) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, H i (t, 0) = (q i, 0) ∧ H i (t, 1) = (q i, 1)) ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, H i (0, s) = σ i s ∧ H i (1, s) = σ' i s) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, i ≠ j →
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, H i (t, s) ≠ H j (t, s')) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, (H i (t, s)).2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨F, hc, hm, he, hs, hd⟩ := h
  -- at the time `t` the homotopy is squeezed between the levels `a t` and `1 - a t`
  let a : ℝ → ℝ := fun t => t * (1 - t) / 2
  have ha0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ a t := fun t ht => by
    have := mul_nonneg ht.1 (sub_nonneg.2 ht.2); simp only [a]; linarith
  have ha1 : ∀ t : ℝ, 2 * a t < 1 := fun t => by
    simp only [a]; nlinarith [sq_nonneg (t - 1 / 2)]
  let c : ℝ × ℝ → ℝ := fun w =>
    (projIcc (0 : ℝ) 1 zero_le_one ((w.2 - a w.1) / (1 - 2 * a w.1)) : ℝ)
  have hcc : Continuous c := by
    have : Continuous fun w : ℝ × ℝ => (w.2 - a w.1) / (1 - 2 * a w.1) :=
      Continuous.div (by fun_prop) (by fun_prop) fun w => by have := ha1 w.1; linarith
    fun_prop
  have hcm : ∀ w, c w ∈ Icc (0 : ℝ) 1 := fun w => (projIcc (0 : ℝ) 1 _ _).2
  let H : Fin n → ℝ × ℝ → ℂ × ℝ := fun i w =>
    ((F i (w.1, c w)).1, a w.1 + (1 - 2 * a w.1) * (F i (w.1, c w)).2
      + min (w.2 - a w.1) 0 + max (w.2 - (1 - a w.1)) 0)
  -- the three ranges of the parameter
  have low : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, s ≤ a t → H i (t, s) = (q i, s) := by
    intro i t ht s hst
    have e : c (t, s) = 0 := congrArg Subtype.val (projIcc_of_le_left zero_le_one
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [ha1 t])))
    have := ha1 t
    simp only [H, e, (he i t ht).1, mul_zero]
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    exact Prod.ext rfl (by simp)
  have high : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, 1 - a t ≤ s → H i (t, s) = (q i, s) := by
    intro i t ht s hst
    have h2 := ha1 t
    have e : c (t, s) = 1 := congrArg Subtype.val (projIcc_of_right_le zero_le_one
      (by rw [le_div_iff₀ (by linarith)]; linarith))
    simp only [H, e, (he i t ht).2, mul_one]
    rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    exact Prod.ext rfl (by simp; ring)
  have mid : ∀ i, ∀ t, ∀ s, a t ≤ s → s ≤ 1 - a t →
      H i (t, s) = ((F i (t, c (t, s))).1, a t + (1 - 2 * a t) * (F i (t, c (t, s))).2) := by
    intro i t s h1 h2
    simp only [H]
    rw [min_eq_right (by linarith), max_eq_right (by linarith), add_zero, add_zero]
  have midmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, a t ≤ s → s ≤ 1 - a t →
      (H i (t, s)).2 ∈ Icc (a t) (1 - a t) := by
    intro i t ht s h1 h2
    rw [mid i t s h1 h2]
    have h3 := (hm i t ht _ (hcm (t, s))).2
    have := ha1 t
    constructor <;> dsimp only <;> nlinarith [h3.1, h3.2]
  refine ⟨H, fun i => ?_, fun i t ht s hs' => ?_, fun i t ht => ⟨low i t ht 0 (ha0 t ht),
    high i t ht 1 (by linarith [ha0 t ht])⟩, fun i s hs' => ?_,
    fun t ht i j hij s hs₁ s' hs₂ he' => ?_, fun i t ht s hs' => ?_⟩
  · have hF : ContinuousOn (fun w : ℝ × ℝ => F i (w.1, c w)) (Icc 0 1 ×ˢ Icc 0 1) :=
      (hc i).comp (by fun_prop) fun w hw => ⟨hw.1, hcm w⟩
    exact hF.fst.prodMk ((((by fun_prop : Continuous fun w : ℝ × ℝ => a w.1).continuousOn.add
      ((by fun_prop : Continuous fun w : ℝ × ℝ => 1 - 2 * a w.1).continuousOn.mul hF.snd)).add
      (by fun_prop : Continuous fun w : ℝ × ℝ => min (w.2 - a w.1) 0).continuousOn).add
      (by fun_prop : Continuous fun w : ℝ × ℝ => max (w.2 - (1 - a w.1)) 0).continuousOn)
  · refine ⟨(hm i t ht _ (hcm _)).1, ?_⟩
    rcases le_total s (a t) with h | h
    · rw [low i t ht s h]; exact hs'
    rcases le_total (1 - a t) s with h' | h'
    · rw [high i t ht s h']; exact hs'
    obtain ⟨k1, k2⟩ := midmem i t ht s h h'
    exact ⟨(ha0 t ht).trans k1, by linarith [ha0 t ht]⟩
  · have e0 : ∀ t, a t = 0 → H i (t, s) = F i (t, s) := fun t h0 => by
      rw [mid i t s (by rw [h0]; exact hs'.1) (by rw [h0]; linarith [hs'.2])]
      have e : c (t, s) = s := by
        simp only [c, h0, mul_zero, sub_zero, div_one]
        exact congrArg Subtype.val (projIcc_of_mem zero_le_one hs')
      rw [e, h0]
      simp
    rw [e0 0 (by simp [a]), e0 1 (by simp [a])]
    exact hs i s hs'
  · have key : ∀ i j, i ≠ j → ∀ s s', s < a t → H i (t, s) ≠ H j (t, s') := by
      intro i j hij s s' h hh
      rw [low i t ht s h.le] at hh
      rcases le_or_gt s' (a t) with h1 | h1
      · rw [low j t ht s' h1] at hh
        refine hd t ht i j hij 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩ ?_
        have e1 : q i = q j := congrArg Prod.fst hh
        rw [(he i t ht).1, (he j t ht).1, e1]
      rcases le_or_gt s' (1 - a t) with h2 | h2
      · have := (midmem j t ht s' h1.le h2).1
        have e := congrArg Prod.snd hh
        dsimp only at e
        linarith
      · rw [high j t ht s' h2.le] at hh
        have e := congrArg Prod.snd hh
        dsimp only at e
        linarith [ha1 t]
    have key' : ∀ i j, i ≠ j → ∀ s s', 1 - a t < s → H i (t, s) ≠ H j (t, s') := by
      intro i j hij s s' h hh
      rw [high i t ht s h.le] at hh
      rcases le_or_gt (1 - a t) s' with h1 | h1
      · rw [high j t ht s' h1] at hh
        refine hd t ht i j hij 1 ⟨zero_le_one, le_rfl⟩ 1 ⟨zero_le_one, le_rfl⟩ ?_
        have e1 : q i = q j := congrArg Prod.fst hh
        rw [(he i t ht).2, (he j t ht).2, e1]
      rcases le_or_gt (a t) s' with h2 | h2
      · have := (midmem j t ht s' h2 h1.le).2
        have e := congrArg Prod.snd hh
        dsimp only at e
        linarith
      · rw [low j t ht s' h2.le] at hh
        have e := congrArg Prod.snd hh
        dsimp only at e
        linarith [ha1 t]
    rcases lt_or_ge s (a t) with h1 | h1
    · exact key i j hij s s' h1 he'
    rcases lt_or_ge s' (a t) with h2 | h2
    · exact key j i (Ne.symm hij) s' s h2 he'.symm
    rcases lt_or_ge (1 - a t) s with h3 | h3
    · exact key' i j hij s s' h3 he'
    rcases lt_or_ge (1 - a t) s' with h4 | h4
    · exact key' j i (Ne.symm hij) s' s h4 he'.symm
    rw [mid i t s h1 h3, mid j t s' h2 h4] at he'
    obtain ⟨e1, e2⟩ := Prod.mk.inj he'
    exact hd t ht i j hij _ (hcm _) _ (hcm _) (Prod.ext e1
      (mul_left_cancel₀ (by linarith [ha1 t] : (1 - 2 * a t) ≠ 0) (add_left_cancel e2)))
  · rcases lt_or_ge s (a t) with h | h
    · rw [low i t ht s h.le]; exact hs'
    rcases lt_or_ge (1 - a t) s with h' | h'
    · rw [high i t ht s h'.le]; exact hs'
    rcases (ha0 t ht).eq_or_lt with h0 | h0
    · have ht' : t = 0 ∨ t = 1 := by
        rcases mul_eq_zero.1 (show t * (1 - t) = 0 by simp only [a] at h0; linarith) with e | e
        · exact Or.inl e
        · exact Or.inr (by linarith)
      have e : c (t, s) = s := by
        simp only [c, ← h0, mul_zero, sub_zero, div_one]
        exact congrArg Subtype.val (projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs'))
      rw [mid i t s h h', e, ← h0]
      rcases ht' with rfl | rfl
      · simpa [(hs i s (Ioo_subset_Icc_self hs')).1] using hσ i s hs'
      · simpa [(hs i s (Ioo_subset_Icc_self hs')).2] using hσ' i s hs'
    · obtain ⟨k1, k2⟩ := midmem i t ht s h h'
      exact ⟨h0.trans_le k1, by linarith⟩

end LinkHomotopic

theorem linkHomotopic_refl (γ : DiscStringLink p) :
    LinkHomotopic (centres p) γ.curve γ.curve :=
  ⟨fun i w => γ.curve i w.2, fun i => ((γ.continuous_curve i).comp continuous_snd).continuousOn,
    fun i _ _ _ hs => γ.curve_mem_cylinder i hs, fun i _ _ => ⟨γ.curve_zero i, γ.curve_one i⟩,
    fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ hij s _ s' _ => γ.curve_ne hij s s'⟩

/-- Isotopic string links are link-homotopic. -/
theorem linkHomotopic_of_isotopic {γ γ' : DiscStringLink p}
    (h : Clasper.VerticalStringLink.Isotopic γ γ') :
    LinkHomotopic (centres p) γ.curve γ'.curve := by
  obtain ⟨Γ, ⟨-, hs, hh⟩, rfl, rfl⟩ := h
  exact ⟨fun i w => curve (Γ w.1) i w.2,
    fun i => ((continuous_subtype_val.comp (hs i).continuous).prodMk
      (hh i).continuous).continuousOn,
    fun i t _ _ hs' => curve_mem_cylinder (Γ t) i hs',
    fun i t _ => ⟨curve_zero (Γ t) i, curve_one (Γ t) i⟩, fun _ _ _ => ⟨rfl, rfl⟩,
    fun t _ _ _ hij s _ s' _ => curve_ne (Γ t) hij s s'⟩

theorem curve_stack (γ γ' : DiscStringLink p) (i : Fin n) (s : ℝ) :
    (γ.stack γ').curve i s = if s ≤ 1 / 2 then ((γ.curve i (2 * s)).1, (γ.curve i (2 * s)).2 / 2)
      else ((γ'.curve i (2 * s - 1)).1, 1 / 2 + (γ'.curve i (2 * s - 1)).2 / 2) := by
  unfold stack curve
  rw [Clasper.VerticalStringLink.stack_strand, Clasper.VerticalStringLink.stack_height]
  split_ifs
  · rw [Clasper.VerticalStringLink.rescale_strand, Clasper.VerticalStringLink.rescale_height,
      show (s - 0) / (1 / 2) = 2 * s by ring]
    exact Prod.ext rfl (by simp; ring)
  · rw [Clasper.VerticalStringLink.rescale_strand, Clasper.VerticalStringLink.rescale_height,
      show (s - 1 / 2) / (1 - 1 / 2) = 2 * s - 1 by ring]
    exact Prod.ext rfl (by simp; ring)

/-- Stacking respects link homotopy. -/
theorem linkHomotopic_stack {γ₁ γ₂ δ₁ δ₂ : DiscStringLink p}
    (h : LinkHomotopic (centres p) γ₁.curve γ₂.curve)
    (h' : LinkHomotopic (centres p) δ₁.curve δ₂.curve) :
    LinkHomotopic (centres p) (γ₁.stack δ₁).curve (γ₂.stack δ₂).curve := by
  have hh : ∀ γ : DiscStringLink p, ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, (γ.curve i s).2 ∈ Ioo (0 : ℝ) 1 :=
    fun γ i s hs => γ.height_mem_Ioo i hs.1 hs.2
  obtain ⟨F, hc, hm, he, hs, hd, hFi⟩ := h.exists_strict (hh γ₁) (hh γ₂)
  obtain ⟨G, hc', hm', he', hs', hd', hGi⟩ := h'.exists_strict (hh δ₁) (hh δ₂)
  let K : Fin n → ℝ × ℝ → ℂ × ℝ := fun i w =>
    if w.2 ≤ 1 / 2 then ((F i (w.1, 2 * w.2)).1, (F i (w.1, 2 * w.2)).2 / 2)
    else ((G i (w.1, 2 * w.2 - 1)).1, 1 / 2 + (G i (w.1, 2 * w.2 - 1)).2 / 2)
  have m1 : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → 2 * s ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith [hs.1], by linarith⟩
  have m2 : ∀ s ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ s → 2 * s - 1 ∈ Icc (0 : ℝ) 1 := fun s hs h =>
    ⟨by linarith, by linarith [hs.2]⟩
  refine ⟨K, fun i => ?_, fun i t ht s hs'' => ?_, fun i t ht => ?_, fun i s hs'' => ?_,
    fun t ht i j hij s hs₁ s' hs₂ he₁ => ?_⟩
  · have hA : IsClosed {w : ℝ × ℝ | w.2 ≤ 1 / 2} := isClosed_le continuous_snd continuous_const
    refine ContinuousOn.if (fun w hw => ?_) ?_ ?_
    · have hw' : w.2 = 1 / 2 := frontier_le_subset_eq continuous_snd continuous_const hw.2
      rw [hw', show 2 * (1 / 2 : ℝ) = 1 by norm_num, sub_self, (he i _ hw.1.1).2,
        (he' i _ hw.1.1).1]
      exact Prod.ext rfl (by simp)
    · have hF := (hc i).comp (g := F i) (f := fun w : ℝ × ℝ => (w.1, 2 * w.2)) (by fun_prop)
        (s := Icc 0 1 ×ˢ Icc 0 1 ∩ closure {w | w.2 ≤ 1 / 2}) fun w hw => by
          rw [hA.closure_eq] at hw
          exact ⟨hw.1.1, m1 _ hw.1.2 hw.2⟩
      exact hF.fst.prodMk (hF.snd.div_const 2)
    · have hG := (hc' i).comp (g := G i) (f := fun w : ℝ × ℝ => (w.1, 2 * w.2 - 1)) (by fun_prop)
        (s := Icc 0 1 ×ˢ Icc 0 1 ∩ closure {w | ¬ w.2 ≤ 1 / 2}) fun w hw => by
          have h2 : w ∈ {u : ℝ × ℝ | 1 / 2 ≤ u.2} :=
            closure_lt_subset_le continuous_const continuous_snd
              (closure_mono (t := {u : ℝ × ℝ | 1 / 2 < u.2}) (fun u hu => not_le.1 hu) hw.2)
          exact ⟨hw.1.1, m2 _ hw.1.2 h2⟩
      exact hG.fst.prodMk (continuousOn_const.add (hG.snd.div_const 2))
  · dsimp only [K]
    split_ifs with h
    · obtain ⟨k1, k2, k3⟩ := hm i t ht _ (m1 s hs'' h)
      exact ⟨k1, by dsimp only; linarith, by dsimp only; linarith⟩
    · obtain ⟨k1, k2, k3⟩ := hm' i t ht _ (m2 s hs'' (not_le.1 h).le)
      exact ⟨k1, by dsimp only; linarith, by dsimp only; linarith⟩
  · dsimp only [K]
    norm_num [(he i t ht).1, (he' i t ht).2]
  · dsimp only [K]
    rw [curve_stack, curve_stack]
    split_ifs with h
    · rw [(hs i _ (m1 s hs'' h)).1, (hs i _ (m1 s hs'' h)).2]
      exact ⟨rfl, rfl⟩
    · rw [(hs' i _ (m2 s hs'' (not_le.1 h).le)).1, (hs' i _ (m2 s hs'' (not_le.1 h).le)).2]
      exact ⟨rfl, rfl⟩
  · have cross : ∀ i j, i ≠ j → ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 →
        ¬ s' ≤ 1 / 2 → K i (t, s) ≠ K j (t, s') := by
      intro i j _ s hs₁ s' hs₂ h h' e
      simp only [K, if_pos h, if_neg h'] at e
      have e2 := congrArg Prod.snd e
      dsimp only at e2
      have g1 := (hm i t ht _ (m1 s hs₁ h)).2
      rcases eq_or_lt_of_le (m2 s' hs₂ (not_le.1 h').le).2 with g2 | g2
      · rw [g2, (he' j t ht).2] at e2
        linarith [g1.2]
      · have := (hGi j t ht _ ⟨by linarith [not_le.1 h'], g2⟩).1
        linarith [g1.2]
    by_cases h : s ≤ 1 / 2 <;> by_cases h₂ : s' ≤ 1 / 2
    · simp only [K, if_pos h, if_pos h₂] at he₁
      obtain ⟨e1, e2⟩ := Prod.mk.inj he₁
      exact hd t ht i j hij _ (m1 s hs₁ h) _ (m1 s' hs₂ h₂) (Prod.ext e1 (by linarith))
    · exact cross i j hij s hs₁ s' hs₂ h h₂ he₁
    · exact cross j i (Ne.symm hij) s' hs₂ s hs₁ h₂ h he₁.symm
    · simp only [K, if_neg h, if_neg h₂] at he₁
      obtain ⟨e1, e2⟩ := Prod.mk.inj he₁
      exact hd' t ht i j hij _ (m2 s hs₁ (not_le.1 h).le) _ (m2 s' hs₂ (not_le.1 h₂).le)
        (Prod.ext e1 (by linarith))

/-- The strings of a sublink are those of the string link. -/
theorem curve_sublink (f : Fin m ↪ Fin n) (γ : DiscStringLink p) (i : Fin m) :
    (γ.sublink f).curve i = γ.curve (f i) := rfl

/-- Deleting strings respects link homotopy. -/
theorem linkHomotopic_sublink (f : Fin m ↪ Fin n) {γ γ' : DiscStringLink p}
    (h : LinkHomotopic (centres p) γ.curve γ'.curve) :
    LinkHomotopic (centres (f.trans p)) (γ.sublink f).curve (γ'.sublink f).curve := by
  obtain ⟨H, hc, hm, he, hs, hd⟩ := h
  exact ⟨fun i => H (f i), fun _ => hc _, fun _ => hm _, fun _ => he _, fun _ => hs _,
    fun t ht i j hij => hd t ht _ _ fun e => hij (f.injective e)⟩

end DiscStringLink

end
