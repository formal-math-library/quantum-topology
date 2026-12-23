/-
Sliding the points of a diagram along its segments.
-/
import Canon.Lemmas.FloerLinks.SameLink.Coordinates
import Canon.Lemmas.FloerLinks.SameLink.Joined
import Canon.Lemmas.FloerLinks.SameLink.Refinement
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeArcs

/-!
# Stretches

A homeomorphism of the plane that fixes the starts of the segments of a diagram and carries each
segment onto itself slides the points along the segments.  A continuous family of homeomorphisms
slides them there linearly in time: over an interval between neighbouring fixed points the slide
fades linearly away from the segment, scaled towards the middle, so that it lives in a thin
diamond that misses all other segments.  Drawings carried into the diagram are joined by this
family to the drawings with stretched placement.

## Main results

* `FloerLinks.SameLink.exists_stretch_family`: the family.
* `FloerLinks.SameLink.isJoined_of_stretch`: the joined drawings.
-/

open Set Filter Topology AffineMap GlFoam FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

/-- A bounded function at a scaled argument, times the scale, is continuous where the scale
vanishes too. -/
theorem continuous_mul_scaled {Z : Type*} [TopologicalSpace Z] {c x : Z → ℝ} (hc : Continuous c)
    (hx : Continuous x) {d : ℝ → ℝ} (hd : Continuous d) {B : ℝ} (hB : ∀ u, |d u| ≤ B) (m : ℝ) :
    Continuous fun z => c z * d (m + (x z - m) / c z) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne (c z) 0 with h | h
  · have hlim : Tendsto (fun z' => |c z'| * B) (𝓝 z) (𝓝 0) := by
      simpa [h, Pi.mul_def] using (hc.abs.mul (continuous_const (y := B))).tendsto z
    show Tendsto (fun z' => c z' * d (m + (x z' - m) / c z')) (𝓝 z)
      (𝓝 (c z * d (m + (x z - m) / c z)))
    rw [h, zero_mul]
    refine squeeze_zero_norm (fun z' => ?_) hlim
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)
  · exact (hc.continuousAt).mul (hd.continuousAt.comp
      (continuousAt_const.add (((hx.continuousAt).sub continuousAt_const).div hc.continuousAt h)))

/-- A continuous function that vanishes off an interval is bounded. -/
theorem exists_bound_of_eq_zero {d : ℝ → ℝ} {a b : ℝ} (hd : Continuous d)
    (h0 : ∀ u ∉ Ioo a b, d u = 0) : ∃ B, ∀ u, |d u| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max B 0, fun u => ?_⟩
  by_cases hu : u ∈ Ioo a b
  · exact (Real.norm_eq_abs _ ▸ hB u (Ioo_subset_Icc_self hu)).trans (le_max_left _ _)
  · rw [h0 u hu, abs_zero]
    exact le_max_right _ _

/-- A segment that meets an interval of the axis at most at its ends stays out of thin diamonds
over it. -/
theorem eventually_mul_min_le {x₀ x₁ y₀ y₁ a b : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, y₀ + s * y₁ = 0 → x₀ + s * x₁ ∉ Ioo a b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s * x₁ ∈ Ioo a b →
      ε * min (x₀ + s * x₁ - a) (b - (x₀ + s * x₁)) ≤ |y₀ + s * y₁| := by
  suffices hε : ∃ ε₀ > 0, ∀ s ∈ Icc (0 : ℝ) 1, x₀ + s * x₁ ∈ Ioo a b →
      ε₀ * min (x₀ + s * x₁ - a) (b - (x₀ + s * x₁)) ≤ |y₀ + s * y₁| by
    obtain ⟨ε₀, hε₀, hle⟩ := hε
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε' s hs hin
    exact (mul_le_mul_of_nonneg_right hε'.2.le
      (le_min (sub_nonneg.2 hin.1.le) (sub_nonneg.2 hin.2.le))).trans (hle s hs hin)
  rcases eq_or_ne y₁ 0 with hy | hy
  · rcases eq_or_ne y₀ 0 with hy₀ | hy₀
    · exact ⟨1, one_pos, fun s hs hin => absurd hin (h s hs (by simp [hy, hy₀]))⟩
    · rcases le_or_gt b a with hab | hab
      · exact ⟨1, one_pos, fun s _ hin => absurd (hin.1.trans hin.2) (not_lt.2 hab)⟩
      refine ⟨|y₀| / (b - a), div_pos (abs_pos.2 hy₀) (sub_pos.2 hab), fun s _ hin => ?_⟩
      rw [hy, mul_zero, add_zero]
      refine le_trans (mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (by linarith [hin.2] : _ ≤ b - a))
        (div_pos (abs_pos.2 hy₀) (sub_pos.2 hab)).le) ?_
      rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne']
  set s₀ := -y₀ / y₁ with hs₀
  have hy' : ∀ s, |y₀ + s * y₁| = |s - s₀| * |y₁| := fun s => by
    rw [← abs_mul, hs₀]
    congr 1
    field_simp
    ring
  by_cases hin₀ : x₀ + s₀ * x₁ ∈ Ioo a b
  · have hout : s₀ ∉ Icc (0 : ℝ) 1 := fun hs => h s₀ hs (by rw [hs₀]; field_simp; ring) hin₀
    have hab : a < b := hin₀.1.trans hin₀.2
    obtain ⟨δ, hδ, hdist⟩ : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, δ ≤ |s - s₀| := by
      rcases lt_or_ge s₀ 0 with hneg | hpos
      · exact ⟨-s₀, by linarith, fun s hs => le_abs.2 (Or.inl (by linarith [hs.1]))⟩
      · have h1 : 1 < s₀ := not_le.1 fun h1 => hout ⟨hpos, h1⟩
        exact ⟨s₀ - 1, by linarith, fun s hs => le_abs.2 (Or.inr (by linarith [hs.2]))⟩
    refine ⟨δ * |y₁| / (b - a), div_pos (mul_pos hδ (abs_pos.2 hy)) (sub_pos.2 hab),
      fun s hs hin => ?_⟩
    rw [hy']
    refine le_trans (mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans (by linarith [hin.2] : _ ≤ b - a))
      (div_pos (mul_pos hδ (abs_pos.2 hy)) (sub_pos.2 hab)).le) ?_
    rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne']
    exact mul_le_mul_of_nonneg_right (hdist s hs) (abs_nonneg _)
  · refine ⟨|y₁| / (|x₁| + 1), div_pos (abs_pos.2 hy) (by positivity), fun s _ hin => ?_⟩
    have hmin : min (x₀ + s * x₁ - a) (b - (x₀ + s * x₁)) ≤ |s - s₀| * |x₁| := by
      rw [← abs_mul, sub_mul]
      rcases not_and_or.1 hin₀ with h' | h'
      · exact (min_le_left _ _).trans (le_abs.2 (Or.inl (by linarith [not_lt.1 h'])))
      · exact (min_le_right _ _).trans (le_abs.2 (Or.inr (by linarith [not_lt.1 h'])))
    rw [hy', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hmin (abs_nonneg y₁)
    nlinarith [abs_nonneg (s - s₀), abs_nonneg y₁, abs_nonneg x₁]

/-- A clamped time lies in the unit interval. -/
theorem clamp_mem (t : ℝ) : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- An increasing map of an interval that fixes its ends slides the points of a line there, by a
family of homeomorphisms that fix what is outside a thin diamond over the interval. -/
theorem exists_line_stretch (A : ℝ × ℝ) {v w : ℝ × ℝ} (hvw : det2 v w ≠ 0) {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) (hm : StrictMonoOn g (Icc a b)) (hga : g a = a)
    (hgb : g b = b) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (Continuous fun p : ℝ × (ℝ × ℝ) => P p.1 p.2) ∧
      (∀ z, P 0 z = z) ∧
      (∀ t, ∀ x ∈ Icc a b, P t (A + x • v) = A + (x + max 0 (min 1 t) * (g x - x)) • v) ∧
      (∀ t, ∀ x ∉ Ioo a b, P t (A + x • v) = A + x • v) ∧
      ∀ t x y, ¬(x ∈ Ioo a b ∧ |y| < ε * min (x - a) (b - x)) →
        P t (A + x • v + y • w) = A + x • v + y • w := by
  set cl : ℝ → ℝ := fun u => max a (min b u) with hcl
  have hclmem : ∀ u, cl u ∈ Icc a b := fun u => ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  set d : ℝ → ℝ := fun u => g (cl u) - cl u with hd
  have hdc : Continuous d := (hg.comp_continuous hclc hclmem).sub hclc
  have hd0 : ∀ u ∉ Ioo a b, d u = 0 := fun u hu => by
    rcases not_and_or.1 hu with h | h
    · simp [hd, hcl, min_eq_right ((not_lt.1 h).trans hab), max_eq_left (not_lt.1 h), hga]
    · simp [hd, hcl, min_eq_left (not_lt.1 h), max_eq_right hab, hgb]
  have hdin : ∀ u ∈ Icc a b, d u = g u - u := fun u hu => by
    simp [hd, hcl, min_eq_right hu.2, max_eq_right hu.1]
  let hh : ℝ → ℝ → ℝ := fun τ u => u + τ * d u
  have hmono : ∀ τ ∈ Icc (0 : ℝ) 1, StrictMono (hh τ) := by
    intro τ hτ u u' huu
    have h1 : cl u ≤ cl u' := max_le_max le_rfl (min_le_min le_rfl huu.le)
    have h2 : u - cl u ≤ u' - cl u' := by
      simp only [hcl, max_def, min_def]
      split_ifs <;> linarith
    have h3 : g (cl u) + (u - cl u) < g (cl u') + (u' - cl u') := by
      rcases h1.eq_or_lt with h | h
      · rw [h]; linarith
      · linarith [hm (hclmem u) (hclmem u') h]
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · simpa [hh] using huu
    · have := mul_lt_mul_of_pos_left h3 hτ0
      have := mul_le_mul_of_nonneg_left huu.le (sub_nonneg.2 hτ.2)
      simp only [hh, hd]
      linarith
  have hhc : ∀ τ, Continuous (hh τ) := fun τ => continuous_id.add (continuous_const.mul hdc)
  have hsurj : ∀ τ, Function.Surjective (hh τ) := fun τ y => by
    by_cases hy : y ∈ Ioo a b
    · obtain ⟨u, -, hu⟩ := intermediate_value_Icc hab (hhc τ).continuousOn
        (show y ∈ Icc (hh τ a) (hh τ b) by
          simp only [hh, hd0 a (fun h => lt_irrefl _ h.1), hd0 b (fun h => lt_irrefl _ h.2)]
          simpa using ⟨hy.1.le, hy.2.le⟩)
      exact ⟨u, hu⟩
    · exact ⟨y, by simp [hh, hd0 y hy]⟩
  let iso : ∀ τ : Icc (0 : ℝ) 1, ℝ ≃o ℝ := fun τ =>
    StrictMono.orderIsoOfSurjective (hh τ) (hmono τ τ.2) (hsurj τ)
  let X : ℝ × ℝ → ℝ := fun z => det2 (z - A) w / det2 v w
  let Y : ℝ × ℝ → ℝ := fun z => det2 v (z - A) / det2 v w
  have hXc : Continuous X := by simp only [X, det2]; fun_prop
  have hYc : Continuous Y := by simp only [Y, det2]; fun_prop
  have hXY : ∀ x y, X (A + x • v + y • w) = x ∧ Y (A + x • v + y • w) = y := fun x y => by
    constructor <;> simp only [X, Y, div_eq_iff hvw] <;> simp [det2] <;> ring
  have hshift : ∀ z r, X (z + r • v) = X z + r ∧ Y (z + r • v) = Y z := fun z r => by
    have e := eq_smul_add_smul hvw (z - A)
    have e' : z + r • v = A + (X z + r) • v + Y z • w := by
      linear_combination (norm := module) e
    rw [e']
    exact hXY _ _
  set m := (a + b) / 2 with hmdef
  let c : ℝ × ℝ → ℝ := fun z => max 0 (1 - |Y z| / (ε * ((b - a) / 2)))
  have hcc : Continuous c := continuous_const.max (continuous_const.sub (hYc.abs.div_const _))
  let push : (ℝ → ℝ) → ℝ × ℝ → ℝ × ℝ := fun δ z =>
    z + (c z * δ (m + (X z - m) / c z)) • v
  have hpush : ∀ {δ δ' : ℝ → ℝ}, (∀ u, δ u + δ' (u + δ u) = 0) →
      ∀ z, push δ' (push δ z) = z := by
    intro δ δ' hδ z
    obtain ⟨hX', hY'⟩ := hshift z (c z * δ (m + (X z - m) / c z))
    have hc' : c (push δ z) = c z := by simp only [c, push, hY']
    show push δ z + (c (push δ z) * δ' (m + (X (push δ z) - m) / c (push δ z))) • v = z
    rw [hc', show X (push δ z) = X z + c z * δ (m + (X z - m) / c z) from hX']
    rcases eq_or_ne (c z) 0 with h | h
    · simp [push, h]
    · have hu : m + (X z + c z * δ (m + (X z - m) / c z) - m) / c z =
          m + (X z - m) / c z + δ (m + (X z - m) / c z) := by
        field_simp
        ring
      rw [hu]
      have := hδ (m + (X z - m) / c z)
      show z + _ • v + _ • v = z
      rw [add_assoc, ← add_smul, ← mul_add, this, mul_zero, zero_smul, add_zero]
  have hcont : ∀ δ : ℝ → ℝ, Continuous δ → (∀ u ∉ Ioo a b, δ u = 0) → Continuous (push δ) := by
    intro δ hδ hδ0
    obtain ⟨B, hB⟩ := exists_bound_of_eq_zero hδ hδ0
    exact continuous_id.add ((continuous_mul_scaled hcc hXc hδ hB m).smul continuous_const)
  have hfix : ∀ (τ : Icc (0 : ℝ) 1) u, u ∉ Ioo a b → (iso τ).symm u - u = 0 := fun τ u hu => by
    rw [sub_eq_zero]
    exact (iso τ).symm_apply_eq.2 (show u = hh τ u by simp [hh, hd0 u hu])
  let P : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun t =>
    { toFun := push fun u => max 0 (min 1 t) * d u
      invFun := push fun u => (iso ⟨_, clamp_mem t⟩).symm u - u
      left_inv := hpush (δ := fun u => max 0 (min 1 t) * d u)
        (δ' := fun u => (iso ⟨_, clamp_mem t⟩).symm u - u) fun u => by
        show max 0 (min 1 t) * d u +
          ((iso ⟨_, clamp_mem t⟩).symm (iso ⟨_, clamp_mem t⟩ u) - (u + max 0 (min 1 t) * d u)) = 0
        rw [OrderIso.symm_apply_apply]
        ring
      right_inv := hpush (δ := fun u => (iso ⟨_, clamp_mem t⟩).symm u - u)
        (δ' := fun u => max 0 (min 1 t) * d u) fun u => by
        have h := (iso ⟨_, clamp_mem t⟩).apply_symm_apply u
        change hh (max 0 (min 1 t)) ((iso ⟨_, clamp_mem t⟩).symm u) = u at h
        simp only [hh] at h
        show (iso ⟨_, clamp_mem t⟩).symm u - u + max 0 (min 1 t) *
          d (u + ((iso ⟨_, clamp_mem t⟩).symm u - u)) = 0
        rw [add_sub_cancel]
        linarith
      continuous_toFun := hcont _ (continuous_const.mul hdc) fun u hu => by simp [hd0 u hu]
      continuous_invFun := hcont _ ((OrderIso.continuous _).sub continuous_id) fun u hu =>
        hfix _ u hu }
  have hP : ∀ t z, P t z =
      z + (c z * (max 0 (min 1 t) * d (m + (X z - m) / c z))) • v := fun t z => rfl
  have hline : ∀ x, c (A + x • v) = 1 ∧ X (A + x • v) = x := fun x => by
    have h := hXY x 0
    rw [zero_smul, add_zero] at h
    exact ⟨by simp [c, h.2], h.1⟩
  have hPline : ∀ t x, P t (A + x • v) = A + (x + max 0 (min 1 t) * d x) • v := fun t x => by
    rw [hP, (hline x).1, (hline x).2, one_mul, div_one, add_sub_cancel, add_assoc, ← add_smul]
  refine ⟨P, ?_, fun z => ?_, fun t x hx => ?_, fun t x hx => ?_, fun t x y hxy => ?_⟩
  · obtain ⟨B, hB⟩ := exists_bound_of_eq_zero hdc hd0
    have hcom := continuous_mul_scaled hcc hXc hdc hB m
    have heq : (fun p : ℝ × (ℝ × ℝ) => P p.1 p.2) = fun p : ℝ × (ℝ × ℝ) =>
        p.2 + (max 0 (min 1 p.1) * (c p.2 * d (m + (X p.2 - m) / c p.2))) • v :=
      funext fun p => by rw [hP, mul_left_comm]
    rw [heq]
    exact continuous_snd.add (((continuous_const.max (continuous_const.min continuous_fst)).mul
      (hcom.comp continuous_snd)).smul continuous_const)
  · simp [hP]
  · rw [hPline, hdin x hx]
  · rw [hPline, hd0 x hx, mul_zero, add_zero]
  · obtain ⟨hX, hY⟩ := hXY x y
    rw [hP, hX]
    set γ := c (A + x • v + y • w) with hγ
    suffices h : γ * d (m + (x - m) / γ) = 0 by rw [mul_left_comm, h, mul_zero, zero_smul, add_zero]
    by_contra hne
    obtain ⟨hγ0, hdne⟩ := mul_ne_zero_iff.1 hne
    have hu : m + (x - m) / γ ∈ Ioo a b := not_not.1 fun hu => hdne (hd0 _ hu)
    have hγpos : 0 < γ := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hγ0)
    have hγle : γ = 1 - |y| / (ε * ((b - a) / 2)) := by
      rw [hγ]
      simp only [c, hY]
      refine max_eq_right (le_of_lt (not_le.1 fun h => hγ0 ?_))
      rw [hγ]
      simp only [c, hY]
      exact max_eq_left h
    have hr : 0 < (b - a) / 2 := by linarith [hu.1.trans hu.2]
    have hab' : |x - m| < γ * ((b - a) / 2) := by
      have hxm : |(x - m) / γ| < (b - a) / 2 :=
        abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [abs_div, abs_of_pos hγpos, div_lt_iff₀ hγpos, mul_comm] at hxm
      exact hxm
    have hy : |y| = ε * ((b - a) / 2) * (1 - γ) := by
      rw [hγle, sub_sub_cancel, mul_div_cancel₀ _ (mul_pos hε hr).ne']
    have hγ1 : γ ≤ 1 := by
      rw [hγle]
      linarith [div_nonneg (abs_nonneg y) (mul_pos hε hr).le]
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hab'
    have hγr : γ * ((b - a) / 2) ≤ (b - a) / 2 := mul_le_of_le_one_left hr.le hγ1
    refine hxy ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [hy, mul_assoc]
    refine mul_lt_mul_of_pos_left (lt_min ?_ ?_) hε <;> linarith

variable {D : DrawnDiagram}

/-- An interior parameter of a segment at another segment is that of its one crossing. -/
theorem interior_param_unique {e f f' : Fin D.numEdges} {x x' s s' : ℝ} (hf : f ≠ e)
    (hf' : f' ≠ e) (hx : x ∈ Ioo (0 : ℝ) 1) (hx' : x' ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (he : point D f s = point D e x)
    (he' : point D f' s' = point D e x') : x' = x := by
  have key : ∀ {f : Fin D.numEdges} {x s : ℝ}, f ≠ e → x ∈ Ioo (0 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 →
      point D f s = point D e x → ∃ z : Fin D.numCrossings ⊕ Fin D.numCrossings,
        Sum.elim D.overEdge D.underEdge z = e ∧
          x = Sum.elim (overParam D) (underParam D) z := by
    intro f x s hf hx hs he
    rcases point_eq_cases (Ne.symm hf) (Ioo_subset_Icc_self hx) hs he.symm with
      ⟨h | h, -⟩ | ⟨c, ⟨e₁, -, h₁, -⟩ | ⟨e₁, -, h₁, -⟩⟩
    exacts [absurd h hx.1.ne', absurd h hx.2.ne, ⟨.inl c, e₁.symm, h₁⟩, ⟨.inr c, e₁.symm, h₁⟩]
  obtain ⟨z, hz, rfl⟩ := key hf hx hs he
  obtain ⟨z', hz', rfl⟩ := key hf' hx' hs' he'
  rw [D.crossing_injective (hz.trans hz'.symm)]

/-- The crossing of a segment is fixed by maps that keep the segments and fix their ends. -/
theorem exists_fixed_param {G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hG : ∀ e, G (D.tail e) = D.tail e ∧
      G '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e))
    (e : Fin D.numEdges) :
    ∃ q ∈ Icc (0 : ℝ) 1, G (point D e q) = point D e q ∧
      ∀ f ≠ e, ∀ x ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, point D f s = point D e x → x = q := by
  have hhead : ∀ e, G (D.head e) = D.head e := fun e => by
    rw [← D.tail_succEdge e]
    exact (hG _).1
  by_cases h : ∃ f ≠ e, ∃ x ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, point D f s = point D e x
  · obtain ⟨f, hf, x, hx, s, hs, he⟩ := h
    refine ⟨x, Ioo_subset_Icc_self hx, ?_,
      fun f' hf' x' hx' s' hs' he' => interior_param_unique hf hf' hx hx' hs hs' he he'⟩
    obtain ⟨r, hr, hGr⟩ := mem_segment_iff.1
      ((hG e).2 ▸ mem_image_of_mem G (mem_segment_iff.2 ⟨x, Ioo_subset_Icc_self hx, rfl⟩))
    obtain ⟨r', hr', hGr'⟩ := mem_segment_iff.1
      ((hG f).2 ▸ mem_image_of_mem G (mem_segment_iff.2 ⟨s, hs, rfl⟩))
    have hr0 : r ≠ 0 := fun h => by
      rw [h, point_zero, ← (hG e).1] at hGr
      exact hx.1.ne (point_injective e ((point_zero e).trans (G.injective hGr)))
    have hr1 : r ≠ 1 := fun h => by
      rw [h, point_one, ← hhead e] at hGr
      exact hx.2.ne' (point_injective e ((point_one e).trans (G.injective hGr)))
    have := interior_param_unique hf hf hx ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0),
      lt_of_le_of_ne hr.2 hr1⟩ hs hr' he (by rw [hGr, hGr', he])
    rw [← hGr, this]
  · exact ⟨1, right_mem_Icc.2 zero_le_one, by rw [point_one, hhead],
      fun f hf x hx s hs he => absurd ⟨f, hf, x, hx, s, hs, he⟩ h⟩

/-- The parameter of the image of a point of a segment that is carried onto itself. -/
theorem exists_segment_param {G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hG : ∀ e, G (D.tail e) = D.tail e ∧
      G '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e))
    (e : Fin D.numEdges) :
    ∃ g : ℝ → ℝ, Continuous g ∧ StrictMonoOn g (Icc 0 1) ∧ g 0 = 0 ∧ g 1 = 1 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, G (point D e x) = point D e (g x) := by
  set v := D.head e - D.tail e with hv
  have hne : det2 v (-v.2, v.1) ≠ 0 := by
    have h : v ≠ 0 := sub_ne_zero.2 (D.tail_ne_head e).symm
    simp only [det2]
    intro h'
    exact h (Prod.ext (mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]))
      (mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2])))
  let g : ℝ → ℝ := fun x => det2 (G (point D e x) - D.tail e) (-v.2, v.1) / det2 v (-v.2, v.1)
  have hgc : Continuous g := by
    have hp : Continuous fun x => G (point D e x) :=
      G.continuous.comp (AffineMap.lineMap_continuous)
    have hX : Continuous fun z : ℝ × ℝ =>
        det2 (z - D.tail e) (-v.2, v.1) / det2 v (-v.2, v.1) := by
      simp only [det2]
      fun_prop
    exact hX.comp hp
  have hg : ∀ x ∈ Icc (0 : ℝ) 1, G (point D e x) = point D e (g x) := fun x hx => by
    obtain ⟨r, -, hr⟩ := mem_segment_iff.1
      ((hG e).2 ▸ mem_image_of_mem G (mem_segment_iff.2 ⟨x, hx, rfl⟩))
    have : g x = r := by
      simp only [g]
      rw [← hr, point_eq, add_sub_cancel_left, div_eq_iff hne, ← hv]
      simp [det2]
      ring
    rw [this, hr]
  have h0 : g 0 = 0 := point_injective e <| by
    rw [← hg 0 (left_mem_Icc.2 zero_le_one), point_zero, (hG e).1]
  have h1 : g 1 = 1 := point_injective e <| by
    rw [← hg 1 (right_mem_Icc.2 zero_le_one), point_one, ← D.tail_succEdge e, (hG _).1]
  refine ⟨g, hgc, ?_, h0, h1, hg⟩
  refine hgc.continuousOn.strictMonoOn_of_injOn_Icc zero_le_one (by rw [h0, h1]; exact zero_le_one)
    fun x hx y hy h => ?_
  exact point_injective e (G.injective (by rw [hg x hx, hg y hy, h]))

/-- A family that slides the points of one segment and fixes those of all others. -/
theorem exists_segment_stretch {G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hG : ∀ e, G (D.tail e) = D.tail e ∧
      G '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e))
    (e : Fin D.numEdges) {g : ℝ → ℝ} (hgc : Continuous g) (hgm : StrictMonoOn g (Icc 0 1))
    (hg0 : g 0 = 0) (hg1 : g 1 = 1)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, G (point D e x) = point D e (g x)) :
    ∃ P : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (Continuous fun p : ℝ × (ℝ × ℝ) => P p.1 p.2) ∧
      (∀ z, P 0 z = z) ∧
      (∀ t, ∀ x ∈ Icc (0 : ℝ) 1,
        P t (point D e x) = point D e (x + max 0 (min 1 t) * (g x - x))) ∧
      ∀ t, ∀ f ≠ e, ∀ s ∈ Icc (0 : ℝ) 1, P t (point D f s) = point D f s := by
  obtain ⟨q, hq, hGq, huniq⟩ := exists_fixed_param hG e
  have hgq : g q = q := point_injective e ((hg q hq).symm.trans hGq)
  set v := D.head e - D.tail e with hv
  set w : ℝ × ℝ := (-v.2, v.1) with hw
  have hvw : det2 v w ≠ 0 := by
    have h : v ≠ 0 := sub_ne_zero.2 (D.tail_ne_head e).symm
    simp only [det2, hw]
    intro h'
    exact h (Prod.ext (mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2]))
      (mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg v.1, mul_self_nonneg v.2])))
  let X : ℝ × ℝ → ℝ := fun z => det2 (z - D.tail e) w / det2 v w
  let Y : ℝ × ℝ → ℝ := fun z => det2 v (z - D.tail e) / det2 v w
  have haff : ∀ (f : Fin D.numEdges) (s : ℝ),
      point D f s = D.tail e + (X (D.tail f) + s * (X (D.head f) - X (D.tail f))) • v +
        (Y (D.tail f) + s * (Y (D.head f) - Y (D.tail f))) • w := by
    intro f s
    have e₁ := eq_smul_add_smul hvw (D.tail f - D.tail e)
    have e₂ := eq_smul_add_smul hvw (D.head f - D.tail e)
    rw [point_eq]
    linear_combination (norm := module) e₁ + s • (e₂ - e₁)
  have hev : ∀ a b, (a = 0 ∧ b = q) ∨ (a = q ∧ b = 1) → ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ f ≠ e, ∀ s ∈ Icc (0 : ℝ) 1,
        X (D.tail f) + s * (X (D.head f) - X (D.tail f)) ∈ Ioo a b →
        ε * min (X (D.tail f) + s * (X (D.head f) - X (D.tail f)) - a)
          (b - (X (D.tail f) + s * (X (D.head f) - X (D.tail f)))) ≤
          |Y (D.tail f) + s * (Y (D.head f) - Y (D.tail f))| := by
    intro a b hab
    refine eventually_all.2 fun f => ?_
    by_cases hf : f = e
    · exact Eventually.of_forall fun _ h => absurd hf h
    have hmiss : ∀ s ∈ Icc (0 : ℝ) 1,
        Y (D.tail f) + s * (Y (D.head f) - Y (D.tail f)) = 0 →
          X (D.tail f) + s * (X (D.head f) - X (D.tail f)) ∉ Ioo a b := fun s hs hy hx => by
      have hpt := haff f s
      rw [hy, zero_smul, add_zero] at hpt
      have hx01 : X (D.tail f) + s * (X (D.head f) - X (D.tail f)) ∈ Ioo (0 : ℝ) 1 := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hx.1, hx.2.trans_le hq.2⟩, ⟨hq.1.trans_lt hx.1, hx.2⟩]
      have h := huniq f hf _ hx01 s hs (hpt.trans (point_eq e _).symm)
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hx.1, hx.2]
    filter_upwards [eventually_mul_min_le hmiss] with ε hε _ using hε
  obtain ⟨ε, hε, hε₁, hε₂⟩ := (eventually_mem_nhdsWithin.and
    ((hev 0 q (Or.inl ⟨rfl, rfl⟩)).and (hev q 1 (Or.inr ⟨rfl, rfl⟩)))).exists
  obtain ⟨P₁, hc₁, hz₁, hin₁, hout₁, hoff₁⟩ := exists_line_stretch (D.tail e) hvw hq.1
    hgc.continuousOn (hgm.mono (Icc_subset_Icc le_rfl hq.2)) hg0 hgq hε
  obtain ⟨P₂, hc₂, hz₂, hin₂, hout₂, hoff₂⟩ := exists_line_stretch (D.tail e) hvw hq.2
    hgc.continuousOn (hgm.mono (Icc_subset_Icc hq.1 le_rfl)) hgq hg1 hε
  refine ⟨fun t => (P₁ t).trans (P₂ t), hc₂.comp (continuous_fst.prodMk hc₁), fun z => ?_,
    fun t x hx => ?_, fun t f hf s hs => ?_⟩
  · simp [hz₁, hz₂]
  · have hv' : ∀ r, point D e r = D.tail e + r • v := fun r => point_eq e r
    rw [hv', hv', Homeomorph.trans_apply]
    obtain ⟨hτ0, hτ1⟩ := clamp_mem t
    rcases le_or_gt x q with h | h
    · rw [hin₁ t x ⟨hx.1, h⟩, hout₂]
      intro hlt
      have hgle : g x ≤ q := hgq ▸ hgm.monotoneOn hx hq h
      nlinarith [hlt.1]
    · rw [hout₁ t x fun hlt => h.not_gt hlt.2, hin₂ t x ⟨h.le, hx.2⟩]
  · rw [haff, Homeomorph.trans_apply, hoff₁, hoff₂] <;> rintro ⟨hin, hlt⟩
    · exact (hε₂ f hf s hs hin).not_gt hlt
    · exact (hε₁ f hf s hs hin).not_gt hlt

/-- **The stretch family.**  A homeomorphism that fixes the starts of all segments and carries
each segment onto itself is, on the diagram, the end of a family that slides the points along the
segments. -/
theorem exists_stretch_family {D : DrawnDiagram} (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hG : ∀ e, G (D.tail e) = D.tail e ∧
      G '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e)) :
    ∃ Gt : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (Continuous fun p : ℝ × (ℝ × ℝ) => Gt p.1 p.2) ∧
      (∀ x, Gt 0 x = x) ∧ EqOn (Gt 1) G (diagramSupport D) ∧
      ∀ t e, ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧ φ 0 = 0 ∧
        φ 1 = 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1, Gt t (point D e s) = point D e (φ s) := by
  choose g hgc hgm hg0 hg1 hg using exists_segment_param hG
  have hrange : ∀ t e, ∀ x ∈ Icc (0 : ℝ) 1,
      x + max 0 (min 1 t) * (g e x - x) ∈ Icc (0 : ℝ) 1 := fun t e x hx => by
    have h := (convex_Icc (0 : ℝ) 1).lineMap_mem hx
      (show g e x ∈ Icc (0 : ℝ) 1 from ⟨hg0 e ▸ (hgm e).monotoneOn (left_mem_Icc.2 zero_le_one)
        hx hx.1, hg1 e ▸ (hgm e).monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2⟩) (clamp_mem t)
    rwa [lineMap_apply_module', smul_eq_mul, add_comm] at h
  suffices key : ∀ K : Finset (Fin D.numEdges), ∃ Gt : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      (Continuous fun p : ℝ × (ℝ × ℝ) => Gt p.1 p.2) ∧ (∀ x, Gt 0 x = x) ∧
      ∀ t e, ∀ x ∈ Icc (0 : ℝ) 1, Gt t (point D e x) =
        point D e (if e ∈ K then x + max 0 (min 1 t) * (g e x - x) else x) by
    obtain ⟨Gt, hc, h0, hval⟩ := key Finset.univ
    refine ⟨Gt, hc, h0, fun z hz => ?_, fun t e => ⟨fun x => x + max 0 (min 1 t) * (g e x - x),
      (continuous_id.add (continuous_const.mul ((hgc e).sub continuous_id))).continuousOn,
      fun x hx y hy hxy => ?_, by simp [hg0], by simp [hg1],
      fun x hx => (hval t e x hx).trans (by simp)⟩⟩
    · obtain ⟨e, he⟩ := mem_iUnion.1 hz
      obtain ⟨x, hx, rfl⟩ := mem_segment_iff.1 he
      rw [hval 1 e x hx, hg e x hx]
      simp
    · obtain ⟨h0', h1'⟩ := clamp_mem t
      rcases h0'.eq_or_lt with h | h
      · simp [← h, hxy]
      · have := mul_lt_mul_of_pos_left (hgm e hx hy hxy) h
        have := mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 h1')
        simp only
        linarith
  intro K
  induction K using Finset.induction_on with
  | empty => exact ⟨fun _ => Homeomorph.refl _, continuous_snd, fun _ => rfl, fun _ _ _ _ => rfl⟩
  | insert f K hf ih =>
    obtain ⟨Gt, hc, h0, hval⟩ := ih
    obtain ⟨P, hPc, hP0, hPin, hPoff⟩ :=
      exists_segment_stretch hG f (hgc f) (hgm f) (hg0 f) (hg1 f) (hg f)
    refine ⟨fun t => (Gt t).trans (P t), hPc.comp (continuous_fst.prodMk hc),
      fun x => by simp [h0, hP0], fun t e x hx => ?_⟩
    rw [Homeomorph.trans_apply, hval t e x hx]
    rcases eq_or_ne e f with rfl | hne
    · rw [if_neg hf, if_pos (Finset.mem_insert_self _ _), hPin t x hx]
    · simp only [Finset.mem_insert, hne, false_or]
      split_ifs
      · exact hPoff t e hne _ (hrange t e x hx)
      · exact hPoff t e hne x hx

variable {E : DrawnDiagram} {n : ℕ}
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {N : ℕ}

/-- **Stretched drawings are joined.**  If a diagram is carried into a drawing by its placement,
it is joined to itself with the placement after a stretch of the diagram of the drawing. -/
theorem isJoined_of_stretch {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {p : Fin E.numEdges → Fin D.numEdges}
    {φ : Fin E.numEdges → ℝ → ℝ} {σ : Fin D.numCrossings ≃ Fin E.numCrossings}
    (hc : IsCarriedInto D E h h p φ σ) (hd : Draws D L h) (G : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hG : ∀ e, G (D.tail e) = D.tail e ∧
      G '' segment ℝ (D.tail e) (D.head e) = segment ℝ (D.tail e) (D.head e))
    {hu : E.IsUncoloured} {ha : CrossingsApart E} {hE : Draws E L h}
    {hE' : Draws E L (G.trans h)} :
    Drawing.IsJoined N ⟨E, h, hu, ha, hE⟩ (⟨E, G.trans h, hu, ha, hE'⟩ : Drawing L) := by
  obtain ⟨Gt, hGc, hG0, hG1, hGφ⟩ := exists_stretch_family G hG
  have hpt : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1, point E e s = point D (p e) (φ e s) := fun e s hs =>
    h.injective (hc.apply_eq e s hs)
  refine Drawing.isJoined_of_family (fun t => (Gt t).trans h) (h.continuous.comp hGc)
    (fun t _ => ?_) (fun z _ => by simp [hG0]) fun z hz => ?_
  · choose ψ hψc hψm hψ0 hψ1 hψ using hGφ t
    have hψI : ∀ a, MapsTo (ψ a) (Icc (0 : ℝ) 1) (Icc 0 1) := fun a s hs =>
      ⟨hψ0 a ▸ (hψm a).monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
        hψ1 a ▸ (hψm a).monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩
    obtain ⟨⟨θ, hθ⟩, -⟩ := id hd
    refine IsCarriedInto.draws (D := D) (E := E) (h := h) (k := (Gt t).trans h) (p := p)
      (φ := fun e => ψ (p e) ∘ φ e) (σ := σ)
      ⟨fun e => (hψc _).comp (hc.continuous e) (hc.mapsTo e),
        fun e => (hψm _).comp (hc.strictMono e) (hc.mapsTo e),
        fun e => (hψI _).comp (hc.mapsTo e), fun e s hs => ?_, fun e e' he => ?_,
        fun a s hs => ?_, hc.over, hc.under⟩ ⟨⟨fun r => (Gt (t * r)).trans (θ.toFun r), ?_, ?_⟩,
        fun x => ?_⟩ hd
    · show h (Gt t (point E e s)) = h (point D (p e) (ψ (p e) (φ e s)))
      rw [hpt e s hs, hψ _ _ (hc.mapsTo e hs)]
    · rcases hc.fits e e' he with ⟨hp, hφ⟩ | ⟨hp, h1, h0⟩
      · exact Or.inl ⟨hp, by simp [hp, hφ]⟩
      · exact Or.inr ⟨hp, by simp [h1, hψ1], by simp [h0, hψ0]⟩
    · obtain ⟨s', hs', hs''⟩ := intermediate_value_Icc zero_le_one (hψc a)
        ⟨(hψ0 a).trans_le hs.1, hs.2.trans (hψ1 a).ge⟩
      obtain ⟨e, r, hr, rfl, hφ⟩ := hc.covers a s' hs'
      exact ⟨e, r, hr, rfl, by simp [hφ, hs'']⟩
    · show Continuous fun q : ℝ × (ℝ × ℝ) => θ.toFun q.1 (Gt (t * q.1) q.2)
      exact θ.2.1.comp (continuous_fst.prodMk
        (hGc.comp ((continuous_const.mul continuous_fst).prodMk continuous_snd)))
    · intro x
      show θ.toFun 0 (Gt (t * 0) x) = x
      rw [mul_zero, hG0]
      exact θ.2.2 x
    · show θ.toFun 1 (Gt (t * 1) x) = h (Gt t x)
      rw [mul_one, hθ]
  · obtain ⟨e, he⟩ := mem_iUnion.1 hz
    obtain ⟨s, hs, rfl⟩ := mem_segment_iff.1 he
    rw [hpt e s hs]
    exact congrArg h (hG1 (mem_iUnion.2 ⟨p e, mem_segment_iff.2 ⟨_, hc.mapsTo e hs, rfl⟩⟩))

end FloerLinks.SameLink
