/-
A bound of the forms of the pairs of edges of the picture of a Morse string link.
-/
import Canon.Lemmas.Kontsevich.Milnor.StringPicture
import Canon.Lemmas.Kontsevich.Invariance.FormBound

/-!
# A bound of the forms of a string picture

In the picture of a Morse string link the form of a pair of edges, the coefficient of `dt` in
`d log (z_e - z_f)`, is bounded by a constant times the weights of the two edges, plus a
constant over the distance to the critical level if the two edges meet at a critical point.
The weight of an edge is the sum of the inverse square roots of the distances to the two ends
of its interval of heights.

The proof is local, as for knots (`Canon.Lemmas.Kontsevich.Invariance.FormBound`).  Every end of
every edge has a chart that presents the position as a smooth function of the square root of
the distance to the end: the chart of a critical point, or the chart of an end of a string at
a face of the box.  So the slope of an edge is bounded by its weight and the position has a
limit at each end: a critical point, or the end point of the string.  The limits of two edges
at a common level differ, unless the two edges meet at a critical point, where the distance of
the two edges is at least a multiple of the square root; for this the end points of different
strings have to be different.

## Main definitions and results

* `StringPicture.tipWeight`: the inverse distance to the critical level of two edges that meet
  at a critical point, and zero for other pairs.
* `StringPicture.IsMorseLike.exists_form_bound`: the bound.
* `StringPicture.IsMorseLike.exists_hasFormBound`: the bound in the form
  `StringPicture.HasFormBound`.
* `StringPicture.IsMorseLike.continuousOn_form`: the form of a pair of different edges is
  continuous on their common heights.
-/

open scoped ContDiff Topology

open Set Filter

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance

/-! ### Charts in the square root of the distance to a level, in one variable -/

/-- A function that a smooth chart presents in the square root of the distance to a level
tends to the value of the chart at zero, from the side of the chart, and its slope is at most
a constant over this square root near the level. -/
theorem tendsto_and_deriv_le_of_chart {ζ ψ : ℝ → ℂ} {E s δ : ℝ} (hs : s = 1 ∨ s = -1)
    (hψ : ContDiff ℝ ∞ ψ) (hδ : 0 < δ)
    (hζ : ∀ v ∈ Ioo (0 : ℝ) δ, ζ (E + s * v ^ 2) = ψ v) :
    Tendsto ζ (𝓝[{t | 0 < s * (t - E)}] E) (𝓝 (ψ 0)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in 𝓝 E, 0 < s * (t - E) → ‖deriv ζ t‖ ≤ D * (√|t - E|)⁻¹ := by
  have hι : Continuous fun t : ℝ => ((0 : ℝ), t) := by fun_prop
  have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => ψ q.2) ((univ : Set ℝ) ×ˢ (univ : Set ℝ)) :=
    (hψ.comp contDiff_snd).contDiffOn
  have hE : ContinuousOn (fun _ : ℝ => E) univ := continuousOn_const
  constructor
  · have h1 := tendsto_of_chart (Λ := univ) (E := fun _ => E) (ζ := fun _ => ζ)
      (φ := fun _ => ψ) (u₀ := 0) isOpen_univ hE hs hφ hδ (fun u _ v hv => hζ v hv) (mem_univ _)
    have h2 : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝[{t | 0 < s * (t - E)}] E)
        (𝓝[{y : ℝ × ℝ | 0 < s * (y.2 - E)}] ((0 : ℝ), E)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hι.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun t ht => ht)
    exact h1.comp h2
  · obtain ⟨D, hD, hev⟩ := exists_deriv_le_of_chart (Λ := univ) (E := fun _ => E)
      (ζ := fun _ => ζ) (φ := fun _ => ψ) (u₀ := 0) isOpen_univ hE hs hφ hδ
      (fun u _ v hv => hζ v hv) (mem_univ _)
    exact ⟨D, hD, hι.continuousAt.eventually hev⟩

/-- Two functions that one smooth chart with nonzero velocity presents in the two square roots
of the distance to a level are apart by at least a constant times the square root, near the
level. -/
theorem exists_le_norm_sub_of_chart_const {ζ₁ ζ₂ g : ℝ → ℂ} {E s δ : ℝ} (hs : s = 1 ∨ s = -1)
    (hg : ContDiff ℝ ∞ g) (hδ : 0 < δ)
    (hζ : ∀ v ∈ Ioo (0 : ℝ) δ, ζ₁ (E + s * v ^ 2) = g (-v) ∧ ζ₂ (E + s * v ^ 2) = g v)
    (hd : deriv g 0 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 E, 0 < s * (t - E) → c * √|t - E| ≤ ‖ζ₁ t - ζ₂ t‖ := by
  have hι : Continuous fun t : ℝ => ((0 : ℝ), t) := by fun_prop
  have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => g q.2) ((univ : Set ℝ) ×ˢ (univ : Set ℝ)) :=
    (hg.comp contDiff_snd).contDiffOn
  obtain ⟨c, hc, hev⟩ := exists_le_norm_sub_of_chart (Λ := univ) (E := fun _ => E)
    (g := fun _ => g) (ζ₁ := fun _ => ζ₁) (ζ₂ := fun _ => ζ₂) (u₀ := 0) isOpen_univ
    continuousOn_const hs hφ hδ (fun u _ v hv => hζ v hv) (mem_univ _) hd
  exact ⟨c, hc, hι.continuousAt.eventually hev⟩

namespace StringPicture

variable {m : ℕ} {M : StringPicture m} {h : ℝ} {p : Fin m → ℂ}

/-! ### The edges of a string -/

/-- The edge after an edge that is followed by another edge on its string has the next
number. -/
theorem IsTip.val_next {e : Fin M.c} (he : M.IsTip e) : (M.next e : ℕ) = (e : ℕ) + 1 := by
  obtain ⟨hlt, -⟩ := he
  unfold next
  rw [dif_pos hlt]

/-- The edge after an edge is another edge. -/
theorem IsTip.next_ne {e : Fin M.c} (he : M.IsTip e) : M.next e ≠ e := by
  intro hne
  have h1 := he.val_next
  rw [hne] at h1
  omega

/-- The edge after an edge lies on the same string. -/
theorem IsTip.strand_next {e : Fin M.c} (he : M.IsTip e) : M.strand (M.next e) = M.strand e := by
  obtain ⟨hlt, hs⟩ := he
  unfold next
  rw [dif_pos hlt]
  exact hs

/-- An edge that is not the first edge of its string comes after an edge of its string. -/
theorem exists_isTip_of_not_isFirst {e : Fin M.c} (he : ¬ M.IsFirst e) :
    ∃ q, M.IsTip q ∧ M.next q = e := by
  unfold IsFirst at he
  push Not at he
  obtain ⟨q, hq, hs⟩ := he
  have hlt : (q : ℕ) + 1 < M.c := hq ▸ e.2
  have hqe : (⟨(q : ℕ) + 1, hlt⟩ : Fin M.c) = e := Fin.ext hq
  refine ⟨q, ⟨hlt, ?_⟩, ?_⟩
  · rw [hqe]
    exact hs.symm
  · unfold next
    rw [dif_pos hlt, hqe]

/-- The height at the distance `v ^ 2` from a critical point is its level plus or minus
`v ^ 2`. -/
theorem tipHeight_eq (M : StringPicture m) (q : Fin M.c) (v : ℝ) :
    M.tipHeight q v = M.tipLevel q + (if M.up q then (-1 : ℝ) else 1) * v ^ 2 := by
  unfold tipHeight tipLevel Picture.tipHeight Picture.tipLevel
  split_ifs <;> ring

/-- An ascending edge is followed by another edge on its string. -/
theorem IsMorseLike.isTip_of_up (hM : M.IsMorseLike h p) {e : Fin M.c} (hup : M.up e = true) :
    M.IsTip e := by
  by_contra hne
  have h1 := (hM.last e hne).1
  rw [hup] at h1
  exact Bool.noConfusion h1

/-- The level of a critical point is the upper end of each of its two edges at a maximum and
the lower end at a minimum. -/
theorem IsMorseLike.tipLevel_eq (hM : M.IsMorseLike h p) {q e : Fin M.c} (hq : M.IsTip q)
    (he : e = q ∨ e = M.next q) : M.tipLevel q = if M.up q then M.hi e else M.lo e := by
  rcases he with rfl | rfl
  · rfl
  · unfold tipLevel Picture.tipLevel
    cases hup : M.up q
    · simp only [Bool.false_eq_true, if_false]
      exact (hM.lo_next q hq hup).symm
    · simp only [if_true]
      exact (hM.hi_next q hq hup).symm

/-- The heights of an edge are on the side of its critical points on which the charts live. -/
theorem IsMorseLike.tip_side (hM : M.IsMorseLike h p) {q e : Fin M.c} (hq : M.IsTip q)
    (he : e = q ∨ e = M.next q) {t : ℝ} (ht : M.Alive e t) :
    0 < (if M.up q then (-1 : ℝ) else 1) * (t - M.tipLevel q) := by
  rw [hM.tipLevel_eq hq he]
  have h1 : M.lo e < t := ht.1
  have h2 : t < M.hi e := ht.2
  cases hup : M.up q
  · simp only [Bool.false_eq_true, if_false]
    linarith
  · simp only [if_true]
    linarith

/-- The level of a critical point is not a height of its two edges. -/
theorem IsMorseLike.not_alive_tipLevel (hM : M.IsMorseLike h p) {q e : Fin M.c} (hq : M.IsTip q)
    (he : e = q ∨ e = M.next q) : ¬ M.Alive e (M.tipLevel q) := by
  intro ha
  have h1 := hM.tip_side hq he ha
  rw [sub_self, mul_zero] at h1
  exact lt_irrefl _ h1

/-- Different first edges lie on different strings. -/
theorem IsMorseLike.strand_ne_of_isFirst (hM : M.IsMorseLike h p) {e f : Fin M.c}
    (he : M.IsFirst e) (hf : M.IsFirst f) (hef : e ≠ f) : M.strand e ≠ M.strand f := by
  intro hs
  wlog hlt : e < f generalizing e f
  · exact this hf he hef.symm hs.symm (lt_of_le_of_ne (not_lt.1 hlt) hef.symm)
  have hpos : 0 < (f : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hg : (f : ℕ) - 1 < M.c := lt_of_le_of_lt (Nat.sub_le _ _) f.2
  refine hf ⟨(f : ℕ) - 1, hg⟩ (by simp only; omega) ?_
  have h1 : M.strand e ≤ M.strand ⟨(f : ℕ) - 1, hg⟩ :=
    hM.strand_mono (Fin.le_def.2 (by simp only; omega))
  have h2 : M.strand ⟨(f : ℕ) - 1, hg⟩ ≤ M.strand f :=
    hM.strand_mono (Fin.le_def.2 (by simp only; omega))
  exact le_antisymm h2 (hs ▸ h1)

/-- Different last edges lie on different strings. -/
theorem IsMorseLike.strand_ne_of_not_isTip (hM : M.IsMorseLike h p) {e f : Fin M.c}
    (he : ¬ M.IsTip e) (hf : ¬ M.IsTip f) (hef : e ≠ f) : M.strand e ≠ M.strand f := by
  intro hs
  wlog hlt : e < f generalizing e f
  · exact this hf he hef.symm hs.symm (lt_of_le_of_ne (not_lt.1 hlt) hef.symm)
  have hg : (e : ℕ) + 1 < M.c := lt_of_le_of_lt (Nat.succ_le_of_lt hlt) f.2
  refine he ⟨hg, ?_⟩
  have h1 : M.strand e ≤ M.strand ⟨(e : ℕ) + 1, hg⟩ :=
    hM.strand_mono (Fin.le_def.2 (by simp only; omega))
  have h2 : M.strand ⟨(e : ℕ) + 1, hg⟩ ≤ M.strand f :=
    hM.strand_mono (Fin.le_def.2 (Nat.succ_le_of_lt hlt))
  exact le_antisymm (hs ▸ h2) h1

/-- The weight of an edge is not negative. -/
theorem edgeWeight_nonneg (M : StringPicture m) (e : Fin M.c) (t : ℝ) : 0 ≤ M.edgeWeight e t :=
  add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- The inverse square root of the distance to an end of the interval of heights of an edge
is at most the weight of the edge. -/
theorem inv_sqrt_le_edgeWeight (M : StringPicture m) {e : Fin M.c} {t E : ℝ}
    (ht : M.Alive e t) (hE : E = M.lo e ∨ E = M.hi e) : (√|t - E|)⁻¹ ≤ M.edgeWeight e t := by
  have h1 : M.lo e < t := ht.1
  have h2 : t < M.hi e := ht.2
  change _ ≤ (√(t - M.lo e))⁻¹ + (√(M.hi e - t))⁻¹
  rcases hE with rfl | rfl
  · rw [abs_of_pos (by linarith)]
    exact le_add_of_nonneg_right (inv_nonneg.2 (Real.sqrt_nonneg _))
  · rw [abs_of_neg (by linarith), neg_sub]
    exact le_add_of_nonneg_left (inv_nonneg.2 (Real.sqrt_nonneg _))

/-! ### The ends of an edge -/

/-- At an end of its interval of heights at which a smooth chart presents the position of an
edge in the square root of the distance to the end, the edge tends to the value of the chart at
zero, and its slope is at most a constant times its weight. -/
theorem exists_end_data (M : StringPicture m) (e : Fin M.c) {ψ : ℝ → ℂ} {E s δ : ℝ}
    (hE : (s = 1 ∧ E = M.lo e) ∨ (s = -1 ∧ E = M.hi e)) (hψ : ContDiff ℝ ∞ ψ) (hδ : 0 < δ)
    (hch : ∀ v ∈ Ioo (0 : ℝ) δ, M.pos e (E + s * v ^ 2) = ψ v) :
    Tendsto (M.pos e) (𝓝[{t | M.Alive e t}] E) (𝓝 (ψ 0)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in 𝓝 E, M.Alive e t →
        ‖deriv (M.pos e) t‖ ≤ D * M.edgeWeight e t := by
  have hs : s = 1 ∨ s = -1 := hE.imp And.left And.left
  have hside : ∀ t, M.Alive e t → 0 < s * (t - E) := by
    intro t ht
    have h1 : M.lo e < t := ht.1
    have h2 : t < M.hi e := ht.2
    rcases hE with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  obtain ⟨hlim, D, hD, hev⟩ := tendsto_and_deriv_le_of_chart hs hψ hδ hch
  refine ⟨hlim.mono_left (nhdsWithin_mono _ hside), D, hD, ?_⟩
  filter_upwards [hev] with t ht hta
  exact (ht (hside t hta)).trans (mul_le_mul_of_nonneg_left
    (M.inv_sqrt_le_edgeWeight hta (hE.imp And.right And.right)) hD)

/-- Near a point inside its heights an edge is continuous and its slope is at most a constant
times its weight. -/
theorem IsMorseLike.exists_interior_data (hM : M.IsMorseLike h p) (e : Fin M.c) {t₀ : ℝ}
    (ha : M.Alive e t₀) :
    Tendsto (M.pos e) (𝓝 t₀) (𝓝 (M.pos e t₀)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ t in 𝓝 t₀, M.Alive e t →
        ‖deriv (M.pos e) t‖ ≤ D * M.edgeWeight e t := by
  have hmem : Ioo (M.lo e) (M.hi e) ∈ 𝓝 t₀ := isOpen_Ioo.mem_nhds ha
  refine ⟨((hM.smooth e).continuousOn.continuousAt hmem).tendsto, ?_⟩
  have hdc : ContinuousAt (deriv (M.pos e)) t₀ :=
    ((hM.smooth e).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt hmem
  have h1 : ∀ᶠ t in 𝓝 t₀, ‖deriv (M.pos e) t‖ < ‖deriv (M.pos e) t₀‖ + 1 :=
    hdc.norm.tendsto.eventually_lt_const (lt_add_one _)
  have h2 : ∀ᶠ t in 𝓝 t₀, t - M.lo e < t₀ - M.lo e + 1 :=
    ((continuous_id.sub continuous_const).tendsto t₀).eventually_lt_const (lt_add_one _)
  have hlo : M.lo e < t₀ := ha.1
  have hR : 0 < t₀ - M.lo e + 1 := by linarith
  refine ⟨(‖deriv (M.pos e) t₀‖ + 1) * √(t₀ - M.lo e + 1), by positivity, ?_⟩
  filter_upwards [h1, h2] with t ht1 ht2 hta
  have hlo' : M.lo e < t := hta.1
  change _ ≤ _ * ((√(t - M.lo e))⁻¹ + (√(M.hi e - t))⁻¹)
  have h3 : (√(t₀ - M.lo e + 1))⁻¹ ≤ (√(t - M.lo e))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.2 (by linarith)) (Real.sqrt_le_sqrt ht2.le)
  have h4 : 0 ≤ (√(M.hi e - t))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
  have h5 : √(t₀ - M.lo e + 1) * (√(t₀ - M.lo e + 1))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.2 hR).ne'
  calc ‖deriv (M.pos e) t‖ ≤ ‖deriv (M.pos e) t₀‖ + 1 := ht1.le
    _ = (‖deriv (M.pos e) t₀‖ + 1) * √(t₀ - M.lo e + 1) * (√(t₀ - M.lo e + 1))⁻¹ := by
      rw [mul_assoc, h5, mul_one]
    _ ≤ (‖deriv (M.pos e) t₀‖ + 1) * √(t₀ - M.lo e + 1) *
        ((√(t - M.lo e))⁻¹ + (√(M.hi e - t))⁻¹) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Near a point of the closed interval of its heights an edge has a limit, and its slope is at
most a constant times its weight.  The limit is the position of the edge at a point inside its
heights; at an end it is the critical point, or the end point of the string at the top or at
the bottom of the box. -/
theorem IsMorseLike.exists_edge_data (hM : M.IsMorseLike h p) {f g₀ g₁ : Fin M.c → ℝ → ℂ}
    {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ e, M.IsTip e → ContDiff ℝ ∞ (f e) ∧ ∀ u ∈ Ioo (0 : ℝ) δ,
      M.pos e (M.tipHeight e u) = f e (-u) ∧ M.pos (M.next e) (M.tipHeight e u) = f e u)
    (hg₀ : ∀ e, M.IsFirst e → ContDiff ℝ ∞ (g₀ e) ∧ g₀ e 0 = p (M.strand e) ∧
      ∀ u ∈ Ioo (0 : ℝ) δ, M.pos e (M.hi e - u ^ 2) = g₀ e u)
    (hg₁ : ∀ e, ¬ M.IsTip e → ContDiff ℝ ∞ (g₁ e) ∧ g₁ e 0 = p (M.strand e) ∧
      ∀ u ∈ Ioo (0 : ℝ) δ, M.pos e (M.lo e + u ^ 2) = g₁ e u)
    (e : Fin M.c) {t₀ : ℝ} (ht₀ : M.lo e ≤ t₀ ∧ t₀ ≤ M.hi e) :
    ∃ (z : ℂ) (D : ℝ), 0 ≤ D ∧
      Tendsto (M.pos e) (𝓝[{t | M.Alive e t}] t₀) (𝓝 z) ∧
      (∀ᶠ t in 𝓝 t₀, M.Alive e t → ‖deriv (M.pos e) t‖ ≤ D * M.edgeWeight e t) ∧
      ((M.Alive e t₀ ∧ z = M.pos e t₀) ∨
        (∃ q, M.IsTip q ∧ (e = q ∨ e = M.next q) ∧ M.tipLevel q = t₀ ∧ z = f q 0) ∨
        (t₀ = h ∧ M.IsFirst e ∧ z = p (M.strand e)) ∨
        (t₀ = 0 ∧ ¬ M.IsTip e ∧ z = p (M.strand e))) := by
  -- the chart of a critical point, on each of its two edges
  have htip : ∀ q, M.IsTip q → (e = q ∨ e = M.next q) → M.tipLevel q = t₀ →
      ∃ (z : ℂ) (D : ℝ), 0 ≤ D ∧
        Tendsto (M.pos e) (𝓝[{t | M.Alive e t}] t₀) (𝓝 z) ∧
        (∀ᶠ t in 𝓝 t₀, M.Alive e t → ‖deriv (M.pos e) t‖ ≤ D * M.edgeWeight e t) ∧
        ((M.Alive e t₀ ∧ z = M.pos e t₀) ∨
          (∃ q, M.IsTip q ∧ (e = q ∨ e = M.next q) ∧ M.tipLevel q = t₀ ∧ z = f q 0) ∨
          (t₀ = h ∧ M.IsFirst e ∧ z = p (M.strand e)) ∨
          (t₀ = 0 ∧ ¬ M.IsTip e ∧ z = p (M.strand e))) := by
    intro q hq heq hlev
    have hE : ((if M.up q then (-1 : ℝ) else 1) = 1 ∧ t₀ = M.lo e) ∨
        ((if M.up q then (-1 : ℝ) else 1) = -1 ∧ t₀ = M.hi e) := by
      rw [← hlev, hM.tipLevel_eq hq heq]
      cases hup : M.up q
      · exact Or.inl ⟨by simp, by simp⟩
      · exact Or.inr ⟨by simp, by simp⟩
    rcases heq with rfl | rfl
    · obtain ⟨hlim, D, hD, hev⟩ := M.exists_end_data e (ψ := fun v => f e (-v)) hE
        ((hf e hq).1.comp contDiff_neg) hδ
        (fun v hv => by rw [← hlev, ← M.tipHeight_eq]; exact (((hf e hq).2 v hv).1))
      rw [neg_zero] at hlim
      exact ⟨_, D, hD, hlim, hev, Or.inr (Or.inl ⟨e, hq, Or.inl rfl, hlev, rfl⟩)⟩
    · obtain ⟨hlim, D, hD, hev⟩ := M.exists_end_data (M.next q) (ψ := f q) hE (hf q hq).1 hδ
        (fun v hv => by rw [← hlev, ← M.tipHeight_eq]; exact (((hf q hq).2 v hv).2))
      exact ⟨_, D, hD, hlim, hev, Or.inr (Or.inl ⟨q, hq, Or.inr rfl, hlev, rfl⟩)⟩
  rcases ht₀.1.eq_or_lt with hlo | hlo
  · -- the lower end
    cases hup : M.up e
    · by_cases hq : M.IsTip e
      · refine htip e hq (Or.inl rfl) ?_
        rw [hM.tipLevel_eq hq (Or.inl rfl), hup, if_neg Bool.false_ne_true, hlo]
      · have h0 : M.lo e = 0 := (hM.last e hq).2
        obtain ⟨hlim, D, hD, hev⟩ := M.exists_end_data e (ψ := g₁ e) (E := t₀) (s := 1)
          (Or.inl ⟨rfl, hlo.symm⟩) (hg₁ e hq).1 hδ
          (fun v hv => by rw [one_mul, ← hlo]; exact (hg₁ e hq).2.2 v hv)
        rw [(hg₁ e hq).2.1] at hlim
        exact ⟨_, D, hD, hlim, hev, Or.inr (Or.inr (Or.inr ⟨by rw [← hlo, h0], hq, rfl⟩))⟩
    · have hnf : ¬ M.IsFirst e := fun hfi => by
        have h1 := (hM.first e hfi).1
        rw [hup] at h1
        exact Bool.noConfusion h1
      obtain ⟨q, hq, rfl⟩ := exists_isTip_of_not_isFirst hnf
      have hupq : M.up q = false := by
        have h1 := hM.up_next q hq
        rw [hup] at h1
        cases hq' : M.up q
        · rfl
        · rw [hq'] at h1
          exact Bool.noConfusion h1
      refine htip q hq (Or.inr rfl) ?_
      rw [hM.tipLevel_eq hq (Or.inr rfl), hupq, if_neg Bool.false_ne_true, hlo]
  rcases ht₀.2.eq_or_lt with hhi | hhi
  · -- the upper end
    cases hup : M.up e
    · by_cases hfi : M.IsFirst e
      · have h0 : M.hi e = h := (hM.first e hfi).2
        obtain ⟨hlim, D, hD, hev⟩ := M.exists_end_data e (ψ := g₀ e) (E := t₀) (s := -1)
          (Or.inr ⟨rfl, hhi⟩) (hg₀ e hfi).1 hδ
          (fun v hv => by
            rw [hhi, neg_one_mul, ← sub_eq_add_neg]
            exact (hg₀ e hfi).2.2 v hv)
        rw [(hg₀ e hfi).2.1] at hlim
        exact ⟨_, D, hD, hlim, hev, Or.inr (Or.inr (Or.inl ⟨by rw [hhi, h0], hfi, rfl⟩))⟩
      · obtain ⟨q, hq, rfl⟩ := exists_isTip_of_not_isFirst hfi
        have hupq : M.up q = true := by
          have h1 := hM.up_next q hq
          rw [hup] at h1
          cases hq' : M.up q
          · rw [hq'] at h1
            exact Bool.noConfusion h1
          · rfl
        refine htip q hq (Or.inr rfl) ?_
        rw [hM.tipLevel_eq hq (Or.inr rfl), hupq, if_pos rfl, hhi]
    · have hq : M.IsTip e := hM.isTip_of_up hup
      refine htip e hq (Or.inl rfl) ?_
      rw [hM.tipLevel_eq hq (Or.inl rfl), hup, if_pos rfl, hhi]
  · obtain ⟨hlim, D, hD, hev⟩ := hM.exists_interior_data e ⟨hlo, hhi⟩
    exact ⟨_, D, hD, hlim.mono_left nhdsWithin_le_nhds, hev, Or.inl ⟨⟨hlo, hhi⟩, rfl⟩⟩

/-- The intervals of heights of the edges lie in the box, and the levels of the critical points
strictly inside. -/
theorem IsMorseLike.lo_nonneg_and_hi_le (hM : M.IsMorseLike h p) (e : Fin M.c) :
    0 ≤ M.lo e ∧ M.hi e ≤ h := by
  have htl : ∀ q, M.IsTip q → ∀ g, (g = q ∨ g = M.next q) →
      (M.up q = false → 0 < M.lo g) ∧ (M.up q = true → M.hi g < h) := by
    intro q hq g hg
    have h1 := hM.tipLevel_mem q hq
    rw [hM.tipLevel_eq hq hg] at h1
    constructor
    · intro hup
      rw [hup, if_neg Bool.false_ne_true] at h1
      exact h1.1
    · intro hup
      rw [hup, if_pos rfl] at h1
      exact h1.2
  constructor
  · cases hup : M.up e
    · by_cases hq : M.IsTip e
      · exact ((htl e hq e (Or.inl rfl)).1 hup).le
      · exact ((hM.last e hq).2).ge
    · have hnf : ¬ M.IsFirst e := fun hfi => by
        have h1 := (hM.first e hfi).1
        rw [hup] at h1
        exact Bool.noConfusion h1
      obtain ⟨q, hq, rfl⟩ := exists_isTip_of_not_isFirst hnf
      have hupq : M.up q = false := by
        have h1 := hM.up_next q hq
        rw [hup] at h1
        cases hq' : M.up q
        · rfl
        · rw [hq'] at h1
          exact Bool.noConfusion h1
      exact ((htl q hq _ (Or.inr rfl)).1 hupq).le
  · cases hup : M.up e
    · by_cases hfi : M.IsFirst e
      · exact ((hM.first e hfi).2).le
      · obtain ⟨q, hq, rfl⟩ := exists_isTip_of_not_isFirst hfi
        have hupq : M.up q = true := by
          have h1 := hM.up_next q hq
          rw [hup] at h1
          cases hq' : M.up q
          · rw [hq'] at h1
            exact Bool.noConfusion h1
          · rfl
        exact ((htl q hq _ (Or.inr rfl)).2 hupq).le
    · exact ((htl e (hM.isTip_of_up hup) e (Or.inl rfl)).2 hup).le

/-! ### The two edges at a critical point -/

/-- Near their critical point the sum of the slopes of the two edges at a critical point is at
most a constant over the distance to the critical level times the distance of the two edges. -/
theorem exists_tip_bound (M : StringPicture m) {φ : ℝ → ℂ} {δ : ℝ} (hδ : 0 < δ) (q : Fin M.c)
    (hφ : ContDiff ℝ ∞ φ) (hd : deriv φ 0 ≠ 0)
    (hch : ∀ u ∈ Ioo (0 : ℝ) δ, M.pos q (M.tipHeight q u) = φ (-u) ∧
      M.pos (M.next q) (M.tipHeight q u) = φ u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 (M.tipLevel q),
      0 < (if M.up q then (-1 : ℝ) else 1) * (t - M.tipLevel q) →
      ‖deriv (M.pos q) t‖ + ‖deriv (M.pos (M.next q)) t‖ ≤
        C / |t - M.tipLevel q| * ‖M.pos q t - M.pos (M.next q) t‖ := by
  have hs : (if M.up q then (-1 : ℝ) else 1) = 1 ∨ (if M.up q then (-1 : ℝ) else 1) = -1 := by
    split <;> simp
  obtain ⟨-, D₁, hD₁, hev₁⟩ := tendsto_and_deriv_le_of_chart (ζ := M.pos q)
    (ψ := fun v => φ (-v)) hs (hφ.comp contDiff_neg) hδ
    (fun v hv => by rw [← M.tipHeight_eq]; exact (hch v hv).1)
  obtain ⟨-, D₂, hD₂, hev₂⟩ := tendsto_and_deriv_le_of_chart (ζ := M.pos (M.next q)) (ψ := φ) hs
    hφ hδ (fun v hv => by rw [← M.tipHeight_eq]; exact (hch v hv).2)
  obtain ⟨c, hc, hev₃⟩ := exists_le_norm_sub_of_chart_const (ζ₁ := M.pos q)
    (ζ₂ := M.pos (M.next q)) hs hφ hδ (fun v hv => by rw [← M.tipHeight_eq]; exact hch v hv) hd
  refine ⟨(D₁ + D₂) / c, by positivity, ?_⟩
  filter_upwards [hev₁, hev₂, hev₃] with t h1 h2 h3 hpos
  have hdist : 0 < |t - M.tipLevel q| := by
    rw [abs_eq_sign_mul hs hpos]
    exact hpos
  have hv : 0 < √|t - M.tipLevel q| := Real.sqrt_pos.2 hdist
  have key : D₁ * (√|t - M.tipLevel q|)⁻¹ + D₂ * (√|t - M.tipLevel q|)⁻¹ =
      (D₁ + D₂) / c / (√|t - M.tipLevel q| * √|t - M.tipLevel q|) *
        (c * √|t - M.tipLevel q|) := by
    field_simp
  rw [Real.mul_self_sqrt hdist.le] at key
  calc ‖deriv (M.pos q) t‖ + ‖deriv (M.pos (M.next q)) t‖
      ≤ D₁ * (√|t - M.tipLevel q|)⁻¹ + D₂ * (√|t - M.tipLevel q|)⁻¹ :=
        add_le_add (h1 hpos) (h2 hpos)
    _ = (D₁ + D₂) / c / |t - M.tipLevel q| * (c * √|t - M.tipLevel q|) := key
    _ ≤ (D₁ + D₂) / c / |t - M.tipLevel q| * ‖M.pos q t - M.pos (M.next q) t‖ :=
      mul_le_mul_of_nonneg_left (h3 hpos) (by positivity)

/-! ### The local bound and the uniform bound -/

open Classical in
/-- The inverse distance of a height to the level of the critical point at which the edge `e`
is followed on its string by the edge `f`; zero for the other pairs of edges. -/
def tipWeight (M : StringPicture m) (e f : Fin M.c) (t : ℝ) : ℝ :=
  if M.IsTip e ∧ f = M.next e then |t - M.tipLevel e|⁻¹ else 0

/-- The inverse distance to a critical level is not negative. -/
theorem tipWeight_nonneg (M : StringPicture m) (e f : Fin M.c) (t : ℝ) :
    0 ≤ M.tipWeight e f t := by
  unfold tipWeight
  split_ifs
  · exact inv_nonneg.2 (abs_nonneg _)
  · exact le_rfl

/-- The inverse distance to the level of the critical point between an edge and the next
one. -/
theorem tipWeight_next (M : StringPicture m) {e : Fin M.c} (he : M.IsTip e) (t : ℝ) :
    M.tipWeight e (M.next e) t = |t - M.tipLevel e|⁻¹ := by
  unfold tipWeight
  rw [if_pos ⟨he, rfl⟩]

/-- The sum of the weights of two edges and of the inverse distance to a critical level that
they share is not negative. -/
theorem weight_nonneg (M : StringPicture m) (e f : Fin M.c) (t : ℝ) :
    0 ≤ M.edgeWeight e t + M.edgeWeight f t + M.tipWeight e f t + M.tipWeight f e t :=
  add_nonneg (add_nonneg (add_nonneg (M.edgeWeight_nonneg e t) (M.edgeWeight_nonneg f t))
    (M.tipWeight_nonneg e f t)) (M.tipWeight_nonneg f e t)

/-- The form of a pair of edges is at most a bound of the sum of their slopes by a multiple of
their distance. -/
theorem norm_form_le (M : StringPicture m) (e f : Fin M.c) (t : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hle : ‖deriv (M.pos e) t‖ + ‖deriv (M.pos f) t‖ ≤ B * ‖M.pos e t - M.pos f t‖) :
    ‖M.form (e, f) t‖ ≤ B := by
  change ‖(deriv (M.pos e) t - deriv (M.pos f) t) / (M.pos e t - M.pos f t)‖ ≤ B
  rcases eq_or_lt_of_le (norm_nonneg (M.pos e t - M.pos f t)) with h0 | h0
  · rw [norm_div, ← h0, div_zero]
    exact hB
  · rw [norm_div, div_le_iff₀ h0]
    exact (norm_sub_le _ _).trans hle

/-- Near every height the form of a pair of edges is bounded by a constant times the weights of
the two edges and the inverse distance to a critical point that the two edges share. -/
theorem IsMorseLike.exists_local_form_bound (hM : M.IsMorseLike h p) (hp : Function.Injective p)
    {e f : Fin M.c} (hef : e ≠ f) (t₀ : ℝ) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 t₀, M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤
        C * (M.edgeWeight e t + M.edgeWeight f t + M.tipWeight e f t + M.tipWeight f e t) := by
  have hnot : ∀ g : Fin M.c, ¬ (M.lo g ≤ t₀ ∧ t₀ ≤ M.hi g) → ∀ᶠ t in 𝓝 t₀, ¬ M.Alive g t := by
    intro g hg
    rcases not_and_or.1 hg with h1 | h1
    · exact (eventually_lt_nhds (not_le.1 h1)).mono fun t ht ha => lt_asymm ht ha.1
    · exact (eventually_gt_nhds (not_le.1 h1)).mono fun t ht ha => lt_asymm ht ha.2
  by_cases he : M.lo e ≤ t₀ ∧ t₀ ≤ M.hi e
  swap
  · exact ⟨0, (hnot e he).mono fun t ht ha => absurd ha ht⟩
  by_cases hf : M.lo f ≤ t₀ ∧ t₀ ≤ M.hi f
  swap
  · exact ⟨0, (hnot f hf).mono fun t ht _ ha => absurd ha ht⟩
  obtain ⟨φ, δ, hδ, hφ, hsep, htip⟩ := hM.tips
  obtain ⟨g₀, g₁, δ', hδ', hg₀, hg₁⟩ := hM.ends
  have hδm : 0 < min δ δ' := lt_min hδ hδ'
  have hsub : Ioo (0 : ℝ) (min δ δ') ⊆ Ioo (0 : ℝ) δ := fun u hu =>
    ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
  have hsub' : Ioo (0 : ℝ) (min δ δ') ⊆ Ioo (0 : ℝ) δ' := fun u hu =>
    ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩
  have hφ' : ∀ q, M.IsTip q → ContDiff ℝ ∞ (φ q) ∧ ∀ u ∈ Ioo (0 : ℝ) (min δ δ'),
      M.pos q (M.tipHeight q u) = φ q (-u) ∧ M.pos (M.next q) (M.tipHeight q u) = φ q u :=
    fun q hq => ⟨(hφ q hq).1, fun u hu => (hφ q hq).2.2.2.2 u (hsub hu)⟩
  have hg₀' : ∀ g, M.IsFirst g → ContDiff ℝ ∞ (g₀ g) ∧ g₀ g 0 = p (M.strand g) ∧
      ∀ u ∈ Ioo (0 : ℝ) (min δ δ'), M.pos g (M.hi g - u ^ 2) = g₀ g u :=
    fun g hg => ⟨(hg₀ g hg).1, (hg₀ g hg).2.1, fun u hu => (hg₀ g hg).2.2.2 u (hsub' hu)⟩
  have hg₁' : ∀ g, ¬ M.IsTip g → ContDiff ℝ ∞ (g₁ g) ∧ g₁ g 0 = p (M.strand g) ∧
      ∀ u ∈ Ioo (0 : ℝ) (min δ δ'), M.pos g (M.lo g + u ^ 2) = g₁ g u :=
    fun g hg => ⟨(hg₁ g hg).1, (hg₁ g hg).2.1, fun u hu => (hg₁ g hg).2.2.2 u (hsub' hu)⟩
  obtain ⟨ze, De, hDe, hze, hse, hce⟩ := hM.exists_edge_data hδm hφ' hg₀' hg₁' e he
  obtain ⟨zf, Df, hDf, hzf, hsf, hcf⟩ := hM.exists_edge_data hδm hφ' hg₀' hg₁' f hf
  by_cases hsh : ∃ q, M.IsTip q ∧ (e = q ∨ e = M.next q) ∧ (f = q ∨ f = M.next q) ∧
      M.tipLevel q = t₀
  · -- the two edges meet at a critical point on the level `t₀`
    obtain ⟨q, hq, heq, hfq, rfl⟩ := hsh
    obtain ⟨C, hC, hev⟩ := M.exists_tip_bound hδ q (hφ q hq).1 (hφ q hq).2.1 (hφ q hq).2.2.2.2
    refine ⟨C, ?_⟩
    rcases heq with rfl | rfl
    · rcases hfq with rfl | rfl
      · exact absurd rfl hef
      · filter_upwards [hev] with t ht hae haf
        have h1 := M.norm_form_le e (M.next e) t (by positivity)
          (ht (hM.tip_side hq (Or.inl rfl) hae))
        rw [div_eq_mul_inv, ← M.tipWeight_next hq t] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
        have h2 := M.edgeWeight_nonneg e t
        have h3 := M.edgeWeight_nonneg (M.next e) t
        have h4 := M.tipWeight_nonneg (M.next e) e t
        linarith
    · rcases hfq with rfl | hfq
      · filter_upwards [hev] with t ht hae haf
        have h0 := ht (hM.tip_side hq (Or.inl rfl) haf)
        rw [add_comm, norm_sub_rev] at h0
        have h1 := M.norm_form_le (M.next f) f t (by positivity) h0
        rw [div_eq_mul_inv, ← M.tipWeight_next hq t] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
        have h2 := M.edgeWeight_nonneg f t
        have h3 := M.edgeWeight_nonneg (M.next f) t
        have h4 := M.tipWeight_nonneg (M.next f) f t
        linarith
      · exact absurd hfq.symm hef
  · -- the limits of the two edges differ
    have hbox := hM.lo_nonneg_and_hi_le
    have hlev : ∀ q, M.IsTip q → 0 < M.tipLevel q ∧ M.tipLevel q < h := fun q hq =>
      hM.tipLevel_mem q hq
    have hne : ze ≠ zf := by
      rcases hce with ⟨hae, rfl⟩ | ⟨q, hq, heq, hqt, rfl⟩ | ⟨hth, hfe, rfl⟩ | ⟨ht0, hle, rfl⟩ <;>
        rcases hcf with ⟨haf, rfl⟩ | ⟨q', hq', hfq', hqt', rfl⟩ | ⟨hth', hff, rfl⟩ |
          ⟨ht0', hlf, rfl⟩
      · exact hM.pos_ne e f t₀ hef hae haf
      · subst hqt'
        refine hsep q' e hq' ?_ ?_ hae
        · rintro rfl
          exact hM.not_alive_tipLevel hq' (Or.inl rfl) hae
        · rintro rfl
          exact hM.not_alive_tipLevel hq' (Or.inr rfl) hae
      · exact absurd hae.2 (not_lt.2 (hth' ▸ (hbox e).2))
      · exact absurd hae.1 (not_lt.2 (ht0' ▸ (hbox e).1))
      · subst hqt
        refine (hsep q f hq ?_ ?_ haf).symm
        · rintro rfl
          exact hM.not_alive_tipLevel hq (Or.inl rfl) haf
        · rintro rfl
          exact hM.not_alive_tipLevel hq (Or.inr rfl) haf
      · by_cases hqq : q = q'
        · subst hqq
          exact absurd ⟨q, hq, heq, hfq', hqt⟩ hsh
        · exact htip q q' hq hq' hqq (hqt.trans hqt'.symm)
      · exact absurd (hqt.trans hth') (hlev q hq).2.ne
      · exact absurd (hqt.trans ht0') (hlev q hq).1.ne'
      · exact absurd haf.2 (not_lt.2 (hth ▸ (hbox f).2))
      · exact absurd (hqt'.trans hth) (hlev q' hq').2.ne
      · exact fun hpp => hM.strand_ne_of_isFirst hfe hff hef (hp hpp)
      · have h1 : M.lo e < M.hi e := hM.lo_lt_hi e
        have h2 : M.hi e = h := (hM.first e hfe).2
        have h3 := (hbox e).1
        exact absurd (hth.symm.trans ht0') (by linarith : h ≠ 0)
      · exact absurd haf.1 (not_lt.2 (ht0 ▸ (hbox f).1))
      · exact absurd (hqt'.trans ht0) (hlev q' hq').1.ne'
      · have h1 : M.lo f < M.hi f := hM.lo_lt_hi f
        have h2 : M.hi f = h := (hM.first f hff).2
        have h3 := (hbox f).1
        exact absurd (hth'.symm.trans ht0) (by linarith : h ≠ 0)
      · exact fun hpp => hM.strand_ne_of_not_isTip hle hlf hef (hp hpp)
    have hsubt : Tendsto (fun t => ‖M.pos e t - M.pos f t‖)
        (𝓝[{t | M.Alive e t} ∩ {t | M.Alive f t}] t₀) (𝓝 ‖ze - zf‖) :=
      ((hze.mono_left (nhdsWithin_mono _ inter_subset_left)).sub
        (hzf.mono_left (nhdsWithin_mono _ inter_subset_right))).norm
    have hc : 0 < ‖ze - zf‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hden := hsubt.eventually_const_lt (half_lt_self hc)
    rw [eventually_nhdsWithin_iff] at hden
    refine ⟨(De + Df) / (‖ze - zf‖ / 2), ?_⟩
    filter_upwards [hden, hse, hsf] with t ht1 ht2 ht3 hae haf
    have h1 : ‖ze - zf‖ / 2 < ‖M.pos e t - M.pos f t‖ := ht1 ⟨hae, haf⟩
    have h2 := ht2 hae
    have h3 := ht3 haf
    have hwe := M.edgeWeight_nonneg e t
    have hwf := M.edgeWeight_nonneg f t
    have hform : ‖M.form (e, f) t‖ ≤
        (De + Df) / (‖ze - zf‖ / 2) * (M.edgeWeight e t + M.edgeWeight f t) := by
      refine M.norm_form_le e f t (by positivity) ?_
      calc ‖deriv (M.pos e) t‖ + ‖deriv (M.pos f) t‖
          ≤ De * M.edgeWeight e t + Df * M.edgeWeight f t := add_le_add h2 h3
        _ ≤ (De + Df) * (M.edgeWeight e t + M.edgeWeight f t) := by
          nlinarith [mul_nonneg hDe hwf, mul_nonneg hDf hwe]
        _ = (De + Df) / (‖ze - zf‖ / 2) * (M.edgeWeight e t + M.edgeWeight f t) *
            (‖ze - zf‖ / 2) := by
          field_simp
        _ ≤ (De + Df) / (‖ze - zf‖ / 2) * (M.edgeWeight e t + M.edgeWeight f t) *
            ‖M.pos e t - M.pos f t‖ :=
          mul_le_mul_of_nonneg_left h1.le (mul_nonneg (by positivity) (add_nonneg hwe hwf))
    refine hform.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h4 := M.tipWeight_nonneg e f t
    have h5 := M.tipWeight_nonneg f e t
    linarith

/-- In the picture of a Morse string link with different end points of the strings, the form of
a pair of different edges is bounded by a constant times the sum of the weights of the two
edges and of the inverse distance to a critical point that the two edges share. -/
theorem IsMorseLike.exists_form_bound (hM : M.IsMorseLike h p) (hp : Function.Injective p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (e f : Fin M.c) (t : ℝ), e ≠ f → M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤
        C * (M.edgeWeight e t + M.edgeWeight f t + M.tipWeight e f t + M.tipWeight f e t) := by
  have hpair : ∀ e f : Fin M.c, ∃ C : ℝ, 0 < C ∧ (e ≠ f → ∀ t, M.Alive e t → M.Alive f t →
      ‖M.form (e, f) t‖ ≤
        C * (M.edgeWeight e t + M.edgeWeight f t + M.tipWeight e f t + M.tipWeight f e t)) := by
    intro e f
    by_cases hef : e = f
    · exact ⟨1, one_pos, fun hne => absurd hef hne⟩
    obtain ⟨C, hC, hCb⟩ := exists_pos_forall_mem_of_eventually
      (isCompact_Icc : IsCompact (Icc (M.lo e) (M.hi e)))
      (P := fun C t => M.Alive e t → M.Alive f t → ‖M.form (e, f) t‖ ≤
        C * (M.edgeWeight e t + M.edgeWeight f t + M.tipWeight e f t + M.tipWeight f e t))
      (fun C C' t hCC' hP hae haf => (hP hae haf).trans
        (mul_le_mul_of_nonneg_right hCC' (M.weight_nonneg e f t)))
      (fun t _ => hM.exists_local_form_bound hp hef t)
    exact ⟨C, hC, fun _ t hae haf => hCb t ⟨hae.1.le, hae.2.le⟩ hae haf⟩
  choose C hC hCb using hpair
  have hle : ∀ e f : Fin M.c, C e f ≤ 1 + ∑ e', ∑ f', C e' f' := by
    intro e f
    have h1 : C e f ≤ ∑ f', C e f' :=
      Finset.single_le_sum (fun i _ => (hC e i).le) (Finset.mem_univ f)
    have h2 : ∑ f', C e f' ≤ ∑ e', ∑ f', C e' f' :=
      Finset.single_le_sum (f := fun e' => ∑ f', C e' f')
        (fun i _ => Finset.sum_nonneg fun j _ => (hC i j).le) (Finset.mem_univ e)
    linarith
  refine ⟨1 + ∑ e', ∑ f', C e' f', ?_, fun e f t hef hae haf => ?_⟩
  · have h0 : 0 ≤ ∑ e', ∑ f', C e' f' :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hC i j).le
    linarith
  · exact (hCb e f hef t hae haf).trans
      (mul_le_mul_of_nonneg_right (hle e f) (M.weight_nonneg e f t))

open Classical in
/-- The forms of the picture of a Morse string link with different end points of the strings
are bounded with some positive constant. -/
theorem IsMorseLike.exists_hasFormBound (hM : M.IsMorseLike h p) (hp : Function.Injective p) :
    ∃ C : ℝ, 0 < C ∧ M.HasFormBound C := by
  obtain ⟨C, hC, hb⟩ := hM.exists_form_bound hp
  refine ⟨C, hC, fun e f t hef hae haf => ?_⟩
  have h1 := hb e f t hef hae haf
  have h2 : ∀ e f : Fin M.c, C * M.tipWeight e f t =
      if M.IsTip e ∧ f = M.next e then C / |t - M.tipLevel e| else 0 := by
    intro e f
    unfold tipWeight
    split_ifs
    · rw [div_eq_mul_inv]
    · rw [mul_zero]
  rw [← h2 e f, ← h2 f e]
  linarith

/-- In the picture of a Morse string link the form of a pair of different edges is continuous
on the common heights of the two edges. -/
theorem IsMorseLike.continuousOn_form (hM : M.IsMorseLike h p) {e f : Fin M.c} (hef : e ≠ f) :
    ContinuousOn (M.form (e, f)) {t | M.Alive e t ∧ M.Alive f t} := by
  have hsub_e : {t | M.Alive e t ∧ M.Alive f t} ⊆ Ioo (M.lo e) (M.hi e) := fun t ht => ht.1
  have hsub_f : {t | M.Alive e t ∧ M.Alive f t} ⊆ Ioo (M.lo f) (M.hi f) := fun t ht => ht.2
  have hd : ∀ g : Fin M.c, ContinuousOn (deriv (M.pos g)) (Ioo (M.lo g) (M.hi g)) := fun g =>
    (hM.smooth g).continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)
  have hc : ∀ g : Fin M.c, ContinuousOn (M.pos g) (Ioo (M.lo g) (M.hi g)) := fun g =>
    (hM.smooth g).continuousOn
  exact (((hd e).mono hsub_e).sub ((hd f).mono hsub_f)).div
    (((hc e).mono hsub_e).sub ((hc f).mono hsub_f))
    fun t ht => sub_ne_zero.2 (hM.pos_ne e f t hef ht.1 ht.2)

end StringPicture

end Milnor

end Kontsevich

end
