/-
The part of the tubes about the binding that the strips of a page block.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Special.StripRays

/-!
# Blocked points of the tubes

In the strips of a page the closed triangles between a climbing graph and a line at one height reach
the binding.  A point of the tubes is blocked when a twist by at most a given angle carries it to
such a triangle.  Off the graphs and the lines, turned by this angle, blocked points and free points
form open sets.

## Main definitions

* `FurtherProofs.ContactClass.thinSet F g c`: the triangles.
* `FurtherProofs.ContactClass.HasRays T F g c r`: near the binding the triangles consist of rays.
* `FurtherProofs.ContactClass.blocked T Z h j`: the blocked points.

## Main results

* `FurtherProofs.ContactClass.exists_hasRays`: thin tubes have rays.
* `FurtherProofs.ContactClass.isClosed_blocked`: free points form an open set.
* `FurtherProofs.ContactClass.HasRays.blocked_mem_nhds`: so do blocked points off the curves.
* `FurtherProofs.ContactClass.HasRays.exists_side`: free points near a turned line lie on one side
  of it.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- The closed triangles of the strips `F i` between the graph of `g` and the line at the height
`c`. -/
def thinSet {M κ : Type*} (F : κ → ℝ × ℝ → M) (g : ℝ → ℝ) (c : ℝ) : Set M :=
  ⋃ i, F i '' {p | p.1 ∈ Icc 0 1 ∧ p.2 ∈ uIcc (g p.1) c}

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {π : M → ℂ} {δ : ℝ} {κ : Type*}
  {F : κ → ℝ × ℝ → M} {g h : ℝ → ℝ} {c r : ℝ}

/-- At distance at most `r` from the binding the strips consist of rays, and the triangles lie
towards larger angles from the lines at the height `c`. -/
def HasRays (T : Knot.Tube L) (F : κ → ℝ × ℝ → M) (g : ℝ → ℝ) (c r : ℝ) : Prop :=
  ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ j t, ∀ x ∈ Icc 0 r,
    F i p = T j (t, ((-x : ℝ) : ℂ)) → ∃ (m : ℝ) (e : ℝ → ℝ), Continuous e ∧ e x = p.1 ∧
      (∀ y ∈ Icc 0 r, e y ∈ Icc 0 1 ∧ 0 < m * (g (e y) - c)) ∧
      ∀ y ∈ Icc 0 r, ∀ u ∈ Icc (-1 : ℝ) 1, F i (e y, u) = T j (t + m * (u - p.2), ((-y : ℝ) : ℂ))

/-- Thin tubes have rays, for all triangles whose tips are not close to the binding. -/
theorem exists_hasRays [T2Space M] [Finite κ] (hF : IsStripSystem π T δ F) {m₀ : ℝ} (hm₀ : 0 < m₀) :
    ∃ r > 0, r < 1 ∧ ∀ (g : ℝ → ℝ) (c : ℝ), (∀ s ∈ Icc (0 : ℝ) 1, s ≤ m₀ → g s < c) →
      (∀ s ∈ Icc (0 : ℝ) 1, 1 - m₀ ≤ s → c < g s) → HasRays T F g c r := by
  obtain ⟨r, hr, hr1, h⟩ := exists_forall_ray hF hm₀
  refine ⟨r, hr, hr1, fun g c h0 h1 i p hp j t x hx he => ?_⟩
  obtain ⟨m, e, hec, hex, hm, hray⟩ := h i p hp j t x hx he
  refine ⟨m, e, hec, hex, fun y hy => ?_, hray⟩
  rcases hm with ⟨hm, he⟩ | ⟨hm, he⟩
  · exact ⟨(he y hy).1, mul_pos hm (sub_pos.2 (h1 _ (he y hy).1 (he y hy).2))⟩
  · exact ⟨(he y hy).1, mul_pos_of_neg_of_neg hm (sub_neg.2 (h0 _ (he y hy).1 (he y hy).2))⟩

/-- The points of the tube `j`, with a real second coordinate of either sign, that some twist by at
most the angle `h` carries to `Z`. -/
def blocked (T : Knot.Tube L) (Z : Set M) (h : ℝ → ℝ) (j : Fin n) : Set ℂ :=
  {w | ∃ τ, |τ| ≤ h w.im ∧ T j (w.re + τ, ((-|w.im| : ℝ) : ℂ)) ∈ Z}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The heights between two heights of the strip. -/
theorem uIcc_subset_heights (hg : ∀ s, |g s| < 1) (hc : |c| < 1) (s : ℝ) :
    uIcc (g s) c ⊆ Ioo (-1) 1 :=
  ordConnected_Ioo.uIcc_subset (abs_lt.1 (hg s)) (abs_lt.1 hc)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- The triangles are closed. -/
theorem isClosed_thinSet [T2Space M] [Finite κ]
    (hF : ∀ i, ContinuousOn (F i) (Icc 0 1 ×ˢ Icc (-1) 1)) (hg : Continuous g)
    (hg1 : ∀ s, |g s| < 1) (hc : |c| < 1) : IsClosed (thinSet F g c) := by
  refine isClosed_iUnion_of_finite fun i => ?_
  have hsub : {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.2 ∈ uIcc (g p.1) c} ⊆ Icc 0 1 ×ˢ Icc (-1) 1 :=
    fun p hp => ⟨hp.1, Ioo_subset_Icc_self (uIcc_subset_heights hg1 hc _ hp.2)⟩
  refine (IsCompact.image_of_continuousOn ?_ ((hF i).mono hsub)).isClosed
  refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ hsub
  have h1 : IsClosed {p : ℝ × ℝ | p.1 ∈ Icc (0 : ℝ) 1} := isClosed_Icc.preimage continuous_fst
  have h2 : IsClosed {p : ℝ × ℝ | min (g p.1) c ≤ p.2} := isClosed_le (by fun_prop) continuous_snd
  have h3 : IsClosed {p : ℝ × ℝ | p.2 ≤ max (g p.1) c} := isClosed_le continuous_snd (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- The blocked points form a closed set. -/
theorem isClosed_blocked {Z : Set M} (hZ : IsClosed Z) (hh : Continuous h) (h0 : ∀ x, 0 ≤ h x)
    (j : Fin n) : IsClosed (blocked T Z h j) := by
  have hc : IsClosed {p : Icc (-1 : ℝ) 1 × ℂ |
      T j (p.2.re + p.1 * h p.2.im, ((-|p.2.im| : ℝ) : ℂ)) ∈ Z} :=
    hZ.preimage ((T.continuous j).comp (by fun_prop))
  convert isClosedMap_snd_of_compactSpace _ hc
  ext w
  constructor
  · rintro ⟨τ, hτ, hw⟩
    rcases (h0 w.im).eq_or_lt with h1 | h1
    · rw [← h1] at hτ
      refine ⟨(⟨0, by norm_num⟩, w), ?_, rfl⟩
      rw [abs_nonpos_iff.1 hτ] at hw
      simpa using hw
    · refine ⟨(⟨τ / h w.im, abs_le.1 ?_⟩, w), ?_, rfl⟩
      · rwa [abs_div, abs_of_pos h1, div_le_one h1]
      · rw [mem_ofPred_eq, div_mul_cancel₀ _ h1.ne']
        exact hw
  · rintro ⟨⟨⟨σ, hσ⟩, w⟩, hw, rfl⟩
    refine ⟨σ * h w.im, ?_, hw⟩
    rw [abs_mul, abs_of_nonneg (h0 _)]
    exact mul_le_of_le_one_left (h0 _) (abs_le.2 hσ)

/-- Blocked points are the same after a full turn. -/
theorem mem_blocked_iff_of_apply_eq {Z : Set M} {j k : Fin n} {w v : ℂ}
    (he : T j (w.re, (w.im : ℂ)) = T k (v.re, (v.im : ℂ))) :
    w ∈ blocked T Z h j ↔ v ∈ blocked T Z h k := by
  obtain ⟨rfl, h1, l, hl⟩ := T.injective he
  have h2 : w.im = v.im := Complex.ofReal_injective h1
  simp only [blocked, mem_ofPred_eq, h2]
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  have h3 : T j (w.re + τ, ((-|v.im| : ℝ) : ℂ)) = T j (v.re + τ, ((-|v.im| : ℝ) : ℂ)) :=
    T.apply_eq_iff.2 ⟨rfl, rfl, l, by linarith⟩
  rw [h3]

/-- The heights of a triangle at a given distance from the binding, read on the tube. -/
theorem mem_Icc_ray_iff {m t u G x v : ℝ} (hm : 0 < m * (G - c)) (hx : x = t + m * (v - u)) :
    x ∈ Icc (t + m * (c - u)) (t + m * (G - u)) ↔ v ∈ uIcc G c := by
  subst hx
  simp only [mem_Icc, add_le_add_iff_left]
  rcases lt_trichotomy m 0 with h | rfl | h
  · rw [uIcc_of_le (by nlinarith), mem_Icc, mul_le_mul_left_of_neg h, mul_le_mul_left_of_neg h,
      sub_le_sub_iff_right, sub_le_sub_iff_right, and_comm]
  · simp at hm
  · rw [uIcc_of_ge (by nlinarith), mem_Icc, mul_le_mul_iff_right₀ h, mul_le_mul_iff_right₀ h,
      sub_le_sub_iff_right, sub_le_sub_iff_right]

/-- A point is blocked if its turned copies reach both ends of a triangle. -/
theorem mem_blocked_of_ray (hg1 : ∀ s, |g s| < 1) (hc : |c| < 1) {i : κ} {j : Fin n}
    {m s t u : ℝ} {w : ℂ} (hs : s ∈ Icc (0 : ℝ) 1) (hm : 0 < m * (g s - c))
    (hray : ∀ v ∈ Icc (-1 : ℝ) 1, F i (s, v) = T j (t + m * (v - u), ((-|w.im| : ℝ) : ℂ)))
    (h0 : 0 ≤ h w.im) (h1 : t + m * (c - u) ≤ w.re + h w.im)
    (h2 : w.re - h w.im ≤ t + m * (g s - u)) : w ∈ blocked T (thinSet F g c) h j := by
  have hm0 : m ≠ 0 := left_ne_zero_of_mul hm.ne'
  set x := max (t + m * (c - u)) (w.re - h w.im)
  have hx : x = t + m * (u + (x - t) / m - u) := by
    rw [add_sub_cancel_left, mul_div_cancel₀ _ hm0]
    ring
  have hv := (mem_Icc_ray_iff hm hx).1 ⟨le_max_left _ _, max_le (by linarith) h2⟩
  have h3 : x ≤ w.re + h w.im := max_le h1 (by linarith)
  refine ⟨x - w.re, abs_le.2 ⟨?_, by linarith⟩,
    mem_iUnion.2 ⟨i, (s, u + (x - t) / m), ⟨hs, hv⟩, ?_⟩⟩
  · linarith [le_max_right (t + m * (c - u)) (w.re - h w.im)]
  · rw [hray _ (Ioo_subset_Icc_self (uIcc_subset_heights hg1 hc _ hv)), ← hx, add_sub_cancel]

/-- If the triangles meet a component of the binding, all points of its tube are blocked where the
angle is a half turn. -/
theorem HasRays.mem_blocked (hR : HasRays T F g c r) (hg1 : ∀ s, |g s| < 1) (hc : |c| < 1)
    {j : Fin n} {i : κ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hj : F i (s, c) ∈ range (L j)) {w : ℂ}
    (hw : |w.im| ≤ r) (hh : Real.pi ≤ h w.im) : w ∈ blocked T (thinSet F g c) h j := by
  have hp := Real.pi_pos
  have hc' : c ∈ Icc (-1 : ℝ) 1 := abs_le.1 hc.le
  obtain ⟨t, ht⟩ := hj
  obtain ⟨m, e, -, -, he, hray⟩ := hR i (s, c) ⟨hs, hc'⟩ j t 0 ⟨le_rfl, (abs_nonneg _).trans hw⟩
    (by rw [← ht, ← T.core, neg_zero, Complex.ofReal_zero])
  have hy : |w.im| ∈ Icc 0 r := ⟨abs_nonneg _, hw⟩
  set l := round ((w.re - t) / (2 * Real.pi))
  have h1 := abs_sub_round ((w.re - t) / (2 * Real.pi))
  have h2 : w.re - (t + l * (2 * Real.pi)) = ((w.re - t) / (2 * Real.pi) - l) * (2 * Real.pi) := by
    field_simp
    ring
  have h3 : |w.re - (t + l * (2 * Real.pi))| ≤ Real.pi := by
    rw [h2, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    calc _ ≤ 1 / 2 * (2 * Real.pi) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = Real.pi := by ring
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  have h6 := (he _ hy).2
  refine mem_blocked_of_ray hg1 hc (i := i) (t := t + l * (2 * Real.pi)) (u := c) (he _ hy).1 h6
    (fun v hv => ?_) (hp.le.trans hh) (by linarith) (by linarith)
  rw [hray _ hy v hv, T.apply_eq_iff]
  exact ⟨rfl, rfl, -l, by push_cast; ring⟩

/-- **Blocked points off the curves** have blocked neighbours. -/
theorem HasRays.blocked_mem_nhds (hR : HasRays T F g c r) (hg : Continuous g)
    (hg1 : ∀ s, |g s| < 1) (hc : |c| < 1) (hh : Continuous h) (h0 : ∀ x, 0 ≤ h x) {j : Fin n}
    {w : ℂ} (hw : w ∈ blocked T (thinSet F g c) h j) (hwr : |w.im| < r)
    (hup : T j (w.re + h w.im, ((-|w.im| : ℝ) : ℂ)) ∉ ⋃ i, (fun s => F i (s, c)) '' Icc 0 1)
    (hlow : T j (w.re - h w.im, ((-|w.im| : ℝ) : ℂ)) ∉ ⋃ i, (fun s => F i (s, g s)) '' Icc 0 1) :
    blocked T (thinSet F g c) h j ∈ 𝓝 w := by
  obtain ⟨τ, hτ, hw⟩ := hw
  obtain ⟨i, ⟨s, u⟩, ⟨hs, hu⟩, hZ⟩ := mem_iUnion.1 hw
  have hc' : c ∈ Icc (-1 : ℝ) 1 := abs_le.1 hc.le
  have hx : |w.im| ∈ Icc 0 r := ⟨abs_nonneg _, hwr.le⟩
  obtain ⟨m, e, hec, hes, he, hray⟩ := hR i (s, u)
    ⟨hs, Ioo_subset_Icc_self (uIcc_subset_heights hg1 hc _ hu)⟩ j _ _ hx hZ
  simp only at hes hray
  subst hes
  obtain ⟨hτ1, hτ2⟩ := abs_le.1 hτ
  obtain ⟨ht1, ht2⟩ := (mem_Icc_ray_iff (he _ hx).2 (x := w.re + τ) (t := w.re + τ) (u := u)
    (v := u) (by ring)).2 hu
  have h1 : w.re + τ + m * (c - u) < w.re + h w.im :=
    lt_of_le_of_ne (ht1.trans (by linarith)) fun h1 => hup
      (mem_iUnion.2 ⟨i, e |w.im|, (he _ hx).1, (hray _ hx c hc').trans (by rw [← h1])⟩)
  have h2 : w.re - h w.im < w.re + τ + m * (g (e |w.im|) - u) :=
    lt_of_le_of_ne (le_trans (by linarith) ht2) fun h2 => hlow (mem_iUnion.2 ⟨i, e |w.im|,
      (he _ hx).1, (hray _ hx _ (abs_le.1 (hg1 _).le)).trans (by rw [h2])⟩)
  have h3 : ∀ᶠ w' : ℂ in 𝓝 w, w.re + τ + m * (c - u) < w'.re + h w'.im :=
    (by fun_prop : Continuous fun w' : ℂ => w'.re + h w'.im).continuousAt.eventually_const_lt h1
  have h4 : ∀ᶠ w' : ℂ in 𝓝 w, w'.re - h w'.im < w.re + τ + m * (g (e |w'.im|) - u) :=
    (by fun_prop : Continuous fun w' : ℂ => w'.re - h w'.im).continuousAt.eventually_lt
      (by fun_prop : Continuous fun w' : ℂ => w.re + τ + m * (g (e |w'.im|) - u)).continuousAt h2
  have h5 : ∀ᶠ w' : ℂ in 𝓝 w, |w'.im| < r :=
    (by fun_prop : Continuous fun w' : ℂ => |w'.im|).continuousAt.eventually_lt_const hwr
  filter_upwards [h3, h4, h5] with w' h3 h4 h5
  have hy : |w'.im| ∈ Icc 0 r := ⟨abs_nonneg _, h5.le⟩
  exact mem_blocked_of_ray hg1 hc (he _ hy).1 (he _ hy).2 (hray _ hy) (h0 _) h3.le h4.le

/-- **The free points near a turned line** lie on one side of it, and there are no other lines
close to it. -/
theorem HasRays.exists_side (hR : HasRays T F g c r) (hF : IsStripSystem π T δ F)
    (hg : Continuous g) (hg1 : ∀ s, |g s| < 1) (hc : |c| < 1) (hh : Continuous h)
    (h0 : ∀ x, 0 ≤ h x) {j : Fin n} {w : ℂ} (hwr : |w.im| < r)
    (hup : T j (w.re + h w.im, ((-|w.im| : ℝ) : ℂ)) ∈ ⋃ i, (fun s => F i (s, c)) '' Icc 0 1) :
    (∀ᶠ w' in 𝓝 w, w' ∉ blocked T (thinSet F g c) h j → w'.re + h w'.im < w.re + h w.im) ∧
      ∃ η > 0, ∀ x ∈ Icc 0 r, ∀ t ∈ Ioo (w.re + h w.im - η) (w.re + h w.im),
        T j (t, ((-x : ℝ) : ℂ)) ∉ ⋃ i, (fun s => F i (s, c)) '' Icc 0 1 := by
  have hc' : c ∈ Icc (-1 : ℝ) 1 := abs_le.1 hc.le
  have hx : |w.im| ∈ Icc 0 r := ⟨abs_nonneg _, hwr.le⟩
  obtain ⟨i, s, hs, hup⟩ := mem_iUnion.1 hup
  obtain ⟨m, e, hec, -, he, hray⟩ := hR i (s, c) ⟨hs, hc'⟩ j _ _ hx hup
  simp only at hray
  have hm0 : m ≠ 0 := left_ne_zero_of_mul (he _ hx).2.ne'
  refine ⟨?_, |m| * (1 - |c|), mul_pos (abs_pos.2 hm0) (sub_pos.2 hc), fun x hx' t ht htL => ?_⟩
  · have h2 : w.re - h w.im < w.re + h w.im + m * (g (e |w.im|) - c) := by
      linarith [h0 w.im, (he _ hx).2]
    have h4 : ∀ᶠ w' : ℂ in 𝓝 w, w'.re - h w'.im < w.re + h w.im + m * (g (e |w'.im|) - c) :=
      (by fun_prop : Continuous fun w' : ℂ => w'.re - h w'.im).continuousAt.eventually_lt
        (by fun_prop : Continuous fun w' : ℂ =>
          w.re + h w.im + m * (g (e |w'.im|) - c)).continuousAt h2
    have h5 : ∀ᶠ w' : ℂ in 𝓝 w, |w'.im| < r :=
      (by fun_prop : Continuous fun w' : ℂ => |w'.im|).continuousAt.eventually_lt_const hwr
    filter_upwards [h4, h5] with w' h4 h5 h6
    by_contra! h7
    have hy : |w'.im| ∈ Icc 0 r := ⟨abs_nonneg _, h5.le⟩
    exact h6 (mem_blocked_of_ray hg1 hc (he _ hy).1 (he _ hy).2 (hray _ hy) (h0 _)
      (by rwa [sub_self, mul_zero, add_zero]) h4.le)
  · obtain ⟨k, s', hs', htL⟩ := mem_iUnion.1 htL
    set u := c + (t - (w.re + h w.im)) / m with hu
    have hu1 : |u| ≤ 1 := by
      have h1 : |t - (w.re + h w.im)| / |m| ≤ 1 - |c| := by
        rw [div_le_iff₀' (abs_pos.2 hm0), abs_le]
        constructor <;> nlinarith [ht.1, ht.2, abs_pos.2 hm0]
      have h2 := abs_add_le c ((t - (w.re + h w.im)) / m)
      rw [abs_div] at h2
      linarith
    have h1 : F i (e x, u) = F k (s', c) := by
      refine Eq.trans ?_ htL.symm
      rw [hray x hx' u (abs_le.1 hu1), hu, add_sub_cancel_left, mul_div_cancel₀ _ hm0,
        add_sub_cancel]
    have h2 := (Prod.ext_iff.1 (hF.eq_of_apply_eq ⟨(he x hx').1, abs_le.1 hu1⟩ ⟨hs', hc'⟩ h1).2).2
    have h3 : (t - (w.re + h w.im)) / m = 0 := by simpa [hu] using h2
    rcases div_eq_zero_iff.1 h3 with h3 | h3
    · linarith [ht.2]
    · exact hm0 h3

end FurtherProofs.ContactClass

end
