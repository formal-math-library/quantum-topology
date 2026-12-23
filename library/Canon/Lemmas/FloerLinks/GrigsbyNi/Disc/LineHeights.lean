/-
The lines of a stack rise through its discs.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.Sides

/-!
# Lines crossing the discs of a stack

The arcs of a layer square run between the two discs, so each line crosses each disc upwards:
its flat height grows at the crossing and lies above the level exactly after it.

## Main results

* `FloerLinks.GrigsbyNi.IsLayerSquare.mem_Ioo`: the arcs lie between the discs.
* `FloerLinks.GrigsbyNi.IsLayerStack.deriv_pos_of_crossing`: the crossings are upwards.
* `FloerLinks.GrigsbyNi.IsLayerStack.le_flatHeight_iff`: the sides along a line.
-/

open Set Metric Topology Filter Function
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

/-- A continuous path with ends at two values that it takes nowhere in between lies strictly
between them. -/
theorem mem_Ioo_of_avoid {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b) (h0 : f 0 = a)
    (h1 : f 1 = b) (hav : ∀ t ∈ Ioo (0 : ℝ) 1, f t ≠ a ∧ f t ≠ b) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : f t ∈ Ioo a b := by
  constructor
  · by_contra hc
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc ht.2.le hf.continuousOn
      (show a ∈ Icc (f t) (f 1) from ⟨not_lt.1 hc, h1.symm ▸ hab.le⟩)
    rcases hu.2.lt_or_eq with h | h
    · exact (hav u ⟨ht.1.trans_le hu.1, h⟩).1 hue
    · rw [h, h1] at hue
      exact hab.ne' hue
  · by_contra hc
    obtain ⟨u, hu, hue⟩ := intermediate_value_Icc ht.1.le hf.continuousOn
      (show b ∈ Icc (f 0) (f t) from ⟨h0.symm ▸ hab.le, not_lt.1 hc⟩)
    rcases hu.1.lt_or_eq with h | h
    · exact (hav u ⟨h, hu.2.trans_lt ht.2⟩).2 hue
    · rw [← h, h0] at hue
      exact hab.ne hue

/-- At an end where it attains the least of its values a function has a derivative of the sign
of the side. -/
theorem deriv_nonneg_of_le {f : ℝ → ℝ} {a d x : ℝ} (hd : HasDerivAt f d x) (hx : f x = a)
    (hev : ∀ᶠ t in 𝓝[>] x, a ≤ f t) : 0 ≤ d := by
  have h := hasDerivAt_iff_tendsto_slope.1 hd
  refine ge_of_tendsto (h.mono_left (nhdsWithin_mono x (s := Ioi x) fun t (ht : x < t) => ne_of_gt ht)) ?_
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htx
  rw [slope_def_field, hx]
  exact div_nonneg (sub_nonneg.2 ht) (sub_nonneg.2 (le_of_lt htx))

/-- The version at the other end. -/
theorem deriv_nonneg_of_ge {f : ℝ → ℝ} {a d x : ℝ} (hd : HasDerivAt f d x) (hx : f x = a)
    (hev : ∀ᶠ t in 𝓝[<] x, f t ≤ a) : 0 ≤ d := by
  have h := hasDerivAt_iff_tendsto_slope.1 hd
  refine ge_of_tendsto (h.mono_left (nhdsWithin_mono x (s := Iio x) fun t (ht : t < x) => ne_of_lt ht)) ?_
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htx
  rw [slope_def_field, hx]
  exact div_nonneg_of_nonpos (sub_nonpos.2 ht) (sub_nonpos.2 (le_of_lt htx))

namespace IsLayerSquare

variable {ι : Type*} {γ : ι → ℝ → ℂ × ℝ} {D₀ D₁ : ℂ → ℂ × ℝ} {i : ι} {E : ℝ → ℝ → ℂ × ℝ}
  {a b : ℝ} {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}

/-- The arcs of a square are smooth. -/
theorem contDiff_arc (hE : IsLayerSquare γ D₀ D₁ i E) (s : ℝ) : ContDiff ℝ ∞ (E s) :=
  hE.contDiff.comp (contDiff_const.prodMk contDiff_id)

/-- The ends of the arcs are at the levels. -/
theorem flatHeight_ends (hE : IsLayerSquare γ D₀ D₁ i E) (h₀ : IsLevelDisc a D₀)
    (h₁ : IsLevelDisc b D₁) (hG₀ : IsFlattening a D₀ G) (hG₁ : IsFlattening b D₁ G) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) : flatHeight G (E s 0) = a ∧ flatHeight G (E s 1) = b := by
  obtain ⟨z, hz, he, -⟩ := hE.start s hs
  obtain ⟨w, hw, he', -⟩ := hE.finish s hs
  rw [he, he']
  exact ⟨(hG₀.flatHeight_eq_iff (h₀.mapsTo z hz).le).2 ⟨z, ball_subset_closedBall hz, rfl⟩,
    (hG₁.flatHeight_eq_iff (h₁.mapsTo w hw).le).2 ⟨w, ball_subset_closedBall hw, rfl⟩⟩

/-- A point of the open cylinder at the level lies on the open disc. -/
theorem _root_.FloerLinks.GrigsbyNi.IsFlattening.mem_image_ball {h : ℝ} {D : ℂ → ℂ × ℝ}
    (hG : IsFlattening h D G) (hD : IsLevelDisc h D) {p : ℂ × ℝ} (hp : ‖p.1‖ < 1)
    (he : flatHeight G p = h) : p ∈ D '' ball 0 1 := by
  obtain ⟨z, hz, rfl⟩ := (hG.flatHeight_eq_iff hp.le).1 he
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
  · exact ⟨z, mem_ball_zero_iff.2 h1, rfl⟩
  · obtain ⟨r, hr, hwall⟩ := hD.wall
    rw [hwall z (hr.le.trans h1.ge)] at hp
    exact absurd h1 hp.ne

/-- **The arcs lie between the discs.** -/
theorem mem_Ioo (hE : IsLayerSquare γ D₀ D₁ i E) (hab : a < b) (h₀ : IsLevelDisc a D₀)
    (h₁ : IsLevelDisc b D₁) (hG₀ : IsFlattening a D₀ G) (hG₁ : IsFlattening b D₁ G) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    flatHeight G (E s t) ∈ Ioo a b := by
  obtain ⟨he0, he1⟩ := hE.flatHeight_ends h₀ h₁ hG₀ hG₁ hs
  refine mem_Ioo_of_avoid ((contDiff_flatHeight G).continuous.comp
    (hE.contDiff_arc s).continuous) hab he0 he1 (fun u hu => ?_) ht
  obtain ⟨hin, hn0, hn1⟩ := hE.interior s hs u hu
  exact ⟨fun e => hn0 (hG₀.mem_image_ball h₀ hin e), fun e => hn1 (hG₁.mem_image_ball h₁ hin e)⟩

/-- **The arcs leave and reach the discs upwards.** -/
theorem deriv_ends (hE : IsLayerSquare γ D₀ D₁ i E) (hab : a < b) (h₀ : IsLevelDisc a D₀)
    (h₁ : IsLevelDisc b D₁) (hG₀ : IsFlattening a D₀ G) (hG₁ : IsFlattening b D₁ G) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 < fderiv ℝ (flatHeight G) (E s 0) (deriv (E s) 0) ∧
      0 < fderiv ℝ (flatHeight G) (E s 1) (deriv (E s) 1) := by
  obtain ⟨he0, he1⟩ := hE.flatHeight_ends h₀ h₁ hG₀ hG₁ hs
  have hd : ∀ t, HasDerivAt (fun t => flatHeight G (E s t))
      (fderiv ℝ (flatHeight G) (E s t) (deriv (E s) t)) t := fun t =>
    ((contDiff_flatHeight G).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
      ((hE.contDiff_arc s).differentiable (by simp) t).hasDerivAt
  constructor
  · refine (deriv_nonneg_of_le (hd 0) he0 ?_).lt_of_ne fun e => ?_
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      exact (hE.mem_Ioo hab h₀ h₁ hG₀ hG₁ hs ht).1.le
    · obtain ⟨z, hz, he, hnr⟩ := hE.start s hs
      rw [he] at e
      exact hnr ((hG₀.fderiv_flatHeight h₀ hz _).1 e.symm)
  · refine (deriv_nonneg_of_ge (hd 1) he1 ?_).lt_of_ne fun e => ?_
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      exact (hE.mem_Ioo hab h₀ h₁ hG₀ hG₁ hs ht).2.le
    · obtain ⟨z, hz, he, hnr⟩ := hE.finish s hs
      rw [he] at e
      exact hnr ((hG₁.fderiv_flatHeight h₁ hz _).1 e.symm)

end IsLayerSquare

namespace IsLayerStack

variable {ι : Type*} {γ : ι → ℝ → ℂ × ℝ} {τ : ℕ → ℝ} {D : ℕ → ℂ → ℂ × ℝ} {N : ℕ}

/-- The rule of signs: if the flat heights `g` and `g'` have the same points above the level, a
curve that crosses the level transversally upwards for one does so for the other. -/
theorem fderiv_pos_congr {h : ℝ} {D : ℂ → ℂ × ℝ} {G G' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)}
    (hG : IsFlattening h D G) (hG' : IsFlattening h D G') (hD : IsLevelDisc h D) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) {v : ℂ × ℝ} (hv : 0 < fderiv ℝ (flatHeight G) (D z) v) :
    0 < fderiv ℝ (flatHeight G') (D z) v := by
  have hlev : ∀ F, IsFlattening h D F → flatHeight F (D z) = h := fun F hF =>
    (hF.flatHeight_eq_iff (hD.mapsTo z hz).le).2 ⟨z, ball_subset_closedBall hz, rfl⟩
  have hline : HasDerivAt (fun t : ℝ => D z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (D z)
  have hd : ∀ F : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), HasDerivAt (fun t : ℝ => flatHeight F (D z + t • v))
      (fderiv ℝ (flatHeight F) (D z) v) 0 := fun F => by
    have hF := ((contDiff_flatHeight F).differentiable (by simp) (D z + (0 : ℝ) • v)).hasFDerivAt
    have := hF.comp_hasDerivAt (0 : ℝ) hline
    simpa [Function.comp_def] using this
  refine (deriv_nonneg_of_le (hd G') (by simpa using hlev G' hG') ?_).lt_of_ne fun e => ?_
  · have hpos := (hasDerivAt_iff_tendsto_slope.1 (hd G)).eventually (eventually_gt_nhds hv)
    filter_upwards [hpos.filter_mono (nhdsWithin_mono 0 fun t (ht : (0 : ℝ) < t) => ne_of_gt ht),
      self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    rw [slope_def_field] at ht
    simp only [zero_smul, add_zero, hlev G hG, sub_zero] at ht
    have hgt : h < flatHeight G (D z + t • v) := by
      rw [lt_div_iff₀ ht0] at ht
      linarith
    exact ((hG.lt_flatHeight_iff hG' _).1 hgt).le
  · exact hv.ne' ((hG.fderiv_flatHeight hD hz v).2 ((hG'.fderiv_flatHeight hD hz v).1 e.symm))

variable (h : IsLayerStack γ τ D N)

include h in
/-- In a stack with a layer the lines cross each disc upwards. -/
theorem deriv_pos_of_crossing (hN : 0 < N) {j : ℕ} (hj : j ≤ N)
    {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hG : IsFlattening (τ j) (D j) G) {i : ι} {u : ℝ}
    (hu : γ i u ∈ D j '' ball 0 1) :
    0 < fderiv ℝ (flatHeight G) (γ i u) (deriv (γ i) u) := by
  obtain ⟨k, hk, hjk⟩ : ∃ k < N, j = k ∨ j = k + 1 :=
    (hj.lt_or_eq).elim (fun hlt => ⟨j, hlt, Or.inl rfl⟩)
      fun e => ⟨N - 1, by omega, Or.inr (by omega)⟩
  obtain ⟨E, hE⟩ := h.square k hk i
  have hd₀ := h.disc k hk.le
  have hd₁ := h.disc (k + 1) hk
  obtain ⟨L, hL₀, hL₁⟩ := exists_layer_flattening (h.lt k hk) hd₀ hd₁
    (h.disjoint k (k + 1) (Nat.lt_succ_self k) hk)
  obtain ⟨hp0, hp1⟩ := hE.deriv_ends (h.lt k hk) hd₀ hd₁ hL₀ hL₁ (right_mem_Ioc.2 one_pos)
  obtain ⟨φ, hφ, hφ', heq⟩ := hE.line
  have hder : ∀ t ∈ Icc (0 : ℝ) 1, deriv (E 1) t = deriv φ t • deriv (γ i) (φ t) := by
    intro t ht
    have hc := ((h.contDiff i).differentiable (by simp) (φ t)).hasDerivAt.scomp t
      (hφ.differentiable (by simp) t).hasDerivAt
    have h1 : HasDerivWithinAt (E 1) (deriv φ t • deriv (γ i) (φ t)) (Icc 0 1) t :=
      hc.hasDerivWithinAt.congr (fun x hx => heq x hx) (heq t ht)
    exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
      ((hE.contDiff_arc 1).differentiable (by simp) t).hasDerivAt.hasDerivWithinAt h1
  have hconv : ∀ t ∈ Icc (0 : ℝ) 1, ∀ L' : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ),
      0 < fderiv ℝ (flatHeight L') (E 1 t) (deriv (E 1) t) →
        0 < fderiv ℝ (flatHeight L') (γ i (φ t)) (deriv (γ i) (φ t)) := fun t ht L' hpos => by
    rw [hder t ht, map_smul, smul_eq_mul, heq t ht] at hpos
    exact pos_of_mul_pos_right hpos (hφ' t ht).le
  rcases hjk with rfl | rfl
  · obtain ⟨z, hz, he, -⟩ := hE.start 1 (right_mem_Ioc.2 one_pos)
    have hu' : u = φ 0 := (h.crossing i j hj).unique hu
      ⟨z, hz, (heq 0 (left_mem_Icc.2 zero_le_one) ▸ he).symm⟩
    subst hu'
    have := hconv 0 (left_mem_Icc.2 zero_le_one) L hp0
    rw [← heq 0 (left_mem_Icc.2 zero_le_one), he] at this ⊢
    exact fderiv_pos_congr hL₀ hG hd₀ hz this
  · obtain ⟨z, hz, he, -⟩ := hE.finish 1 (right_mem_Ioc.2 one_pos)
    have hu' : u = φ 1 := (h.crossing i _ hj).unique hu
      ⟨z, hz, (heq 1 (right_mem_Icc.2 zero_le_one) ▸ he).symm⟩
    subst hu'
    have := hconv 1 (right_mem_Icc.2 zero_le_one) L hp1
    rw [← heq 1 (right_mem_Icc.2 zero_le_one), he] at this ⊢
    exact fderiv_pos_congr hL₁ hG hd₁ hz this

include h in
/-- **The sides along a line**: the line is above the disc exactly after its crossing. -/
theorem le_flatHeight_iff (hN : 0 < N) {j : ℕ} (hj : j ≤ N)
    {G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hG : IsFlattening (τ j) (D j) G) {i : ι} {u₀ : ℝ}
    (hu : γ i u₀ ∈ D j '' ball 0 1) (u : ℝ) :
    τ j ≤ flatHeight G (γ i u) ↔ u₀ ≤ u := by
  set f : ℝ → ℝ := fun v => flatHeight G (γ i v)
  have hf : Continuous f := (contDiff_flatHeight G).continuous.comp (h.contDiff i).continuous
  have hzero : ∀ v, f v = τ j → v = u₀ := fun v hv =>
    (h.crossing i j hj).unique (hG.mem_image_ball (h.disc j hj) (h.mapsTo i v) hv) hu
  have hf0 : f u₀ = τ j := by
    obtain ⟨z, hz, he⟩ := hu
    show flatHeight G (γ i u₀) = τ j
    rw [← he]
    exact (hG.flatHeight_eq_iff ((h.disc j hj).mapsTo z hz).le).2
      ⟨z, ball_subset_closedBall hz, rfl⟩
  have hd : HasDerivAt f (fderiv ℝ (flatHeight G) (γ i u₀) (deriv (γ i) u₀)) u₀ :=
    ((contDiff_flatHeight G).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u₀
      ((h.contDiff i).differentiable (by simp) u₀).hasDerivAt
  have hev := (hasDerivAt_iff_tendsto_slope.1 hd).eventually
    (eventually_gt_nhds (h.deriv_pos_of_crossing hN hj hG hu))
  show τ j ≤ f u ↔ u₀ ≤ u
  rcases lt_trichotomy u u₀ with hlt | rfl | hgt
  · refine iff_of_false (fun hle => ?_) hlt.not_ge
    obtain ⟨v, ⟨hv, hvu⟩, hneg⟩ := ((eventually_mem_nhdsWithin (s := Iio u₀)).and
      ((eventually_gt_nhds hlt).filter_mono nhdsWithin_le_nhds)).and
      (hev.filter_mono (nhdsWithin_mono u₀ fun t (ht : t < u₀) => ne_of_lt ht)) |>.exists
    rw [slope_def_field, hf0, lt_div_iff_of_neg (sub_neg.2 hv)] at hneg
    obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hvu.le hf.continuousOn
      (show τ j ∈ Icc (f v) (f u) from ⟨by linarith, hle⟩)
    exact absurd (hzero w hwe) (hw.2.trans_lt hv).ne
  · exact iff_of_true hf0.ge le_rfl
  · refine iff_of_true ?_ hgt.le
    by_contra hle
    obtain ⟨v, ⟨hv, hvu⟩, hpos⟩ := ((eventually_mem_nhdsWithin (s := Ioi u₀)).and
      ((eventually_lt_nhds hgt).filter_mono nhdsWithin_le_nhds)).and
      (hev.filter_mono (nhdsWithin_mono u₀ fun t (ht : u₀ < t) => ne_of_gt ht)) |>.exists
    rw [slope_def_field, hf0, lt_div_iff₀ (sub_pos.2 hv)] at hpos
    obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc' hvu.le hf.continuousOn
      (show τ j ∈ Icc (f u) (f v) from ⟨(not_le.1 hle).le, by linarith⟩)
    exact absurd (hzero w hwe) (lt_of_lt_of_le hv hw.1).ne'

end IsLayerStack

end GrigsbyNi

end FloerLinks
