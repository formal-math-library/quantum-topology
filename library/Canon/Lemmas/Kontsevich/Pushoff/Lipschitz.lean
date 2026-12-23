/-
The edges of a family of pictures whose critical levels do not move depend on the time in a
Lipschitz way.
-/
import Canon.Lemmas.Kontsevich.Invariance.FormBound

/-!
# Families of pictures with constant critical levels

Consider a family of pictures of Morse knots whose edges keep their intervals of heights.  At a
fixed height the position of an edge moves at a bounded speed, uniformly in the height, and the
slope of the edge moves at a speed bounded by a constant times the weight of the edge: near a
critical point the position is a smooth function of the time and of the square root of the
distance to the critical level.

## Main results

* `Kontsevich.Pushoff.exists_lipschitz_pos`: the uniform bounds.
-/

open scoped ContDiff Topology

open Set Filter

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance

/-! ### Charts in the square root of the distance to a fixed level -/

section Chart

variable {Λ : Set ℝ} {E s δ u₀ : ℝ} {ζ φ : ℝ → ℝ → ℂ}

/-- The derivative in the second variable of a function that is smooth on an open set of the
plane is smooth on this set. -/
theorem contDiffOn_deriv_snd {g : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => deriv (g p.1) p.2) U := by
  have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2) p (0, 1)) U :=
    (hg.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  exact h1.congr fun p hp => (hasDerivAt_snd_of_contDiffOn hU hg hp).deriv

/-- Near a point of an open set on which it is smooth a function of two variables is Lipschitz in
the first one. -/
theorem exists_norm_sub_le_of_contDiffOn {g : ℝ → ℝ → ℂ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) U) {u₀ t₀ : ℝ} (hp : (u₀, t₀) ∈ U) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, t₀),
      ‖g y.1 y.2 - g u₀ y.2‖ ≤ D * |y.1 - u₀| := by
  have hc : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => g p.1 p.2) (u₀, t₀) :=
    (hg.contDiffAt (hU.mem_nhds hp)).of_le (by norm_cast)
  obtain ⟨D, V, hV, hD⟩ := hc.exists_lipschitzOnWith
  refine ⟨D, D.2, ?_⟩
  have h1 : Tendsto (fun y : ℝ × ℝ => (u₀, y.2)) (𝓝 (u₀, t₀)) (𝓝 (u₀, t₀)) :=
    (continuous_const.prodMk continuous_snd).tendsto _
  filter_upwards [hV, h1 hV] with y hy hy'
  have h2 := hD.dist_le_mul y hy (u₀, y.2) hy'
  rw [dist_eq_norm, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at h2
  exact h2

/-- The slope of a function that a smooth chart presents in the square root of the distance to a
level. -/
theorem hasDerivAt_of_chart (hΛ : IsOpen Λ) (hs : s = 1 ∨ s = -1)
    (hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ p.1 p.2) (Λ ×ˢ univ))
    (hζ : ∀ u ∈ Λ, ∀ v ∈ Ioo (0 : ℝ) δ, ζ u (E + s * v ^ 2) = φ u v) {u t : ℝ} (hu : u ∈ Λ)
    (ht : 0 < s * (t - E)) (hv : √(s * (t - E)) < δ) :
    HasDerivAt (ζ u) ((s * 1 / (2 * √(s * (t - E)))) • deriv (φ u) (√(s * (t - E)))) t := by
  have heq : ζ u =ᶠ[𝓝 t] fun t' => φ u (√(s * (t' - E))) := by
    have hc : ContinuousAt (fun t' : ℝ => s * (t' - E)) t := by fun_prop
    have e1 : ∀ᶠ t' in 𝓝 t, 0 < s * (t' - E) := hc.eventually (Ioi_mem_nhds ht)
    have e2 : ∀ᶠ t' in 𝓝 t, √(s * (t' - E)) < δ :=
      (Real.continuous_sqrt.continuousAt.comp hc).eventually (Iio_mem_nhds hv)
    filter_upwards [e1, e2] with t' h1' h2'
    exact sqrt_chart_apply (E := fun _ => E) hs hζ hu h1' h2'
  have hin : HasDerivAt (fun t' : ℝ => √(s * (t' - E))) (s * 1 / (2 * √(s * (t - E)))) t :=
    (((hasDerivAt_id' t).sub_const E).const_mul s).sqrt ht.ne'
  have hout : HasDerivAt (φ u) (deriv (φ u) (√(s * (t - E)))) (√(s * (t - E))) :=
    (hasDerivAt_snd_of_contDiffOn (hΛ.prod isOpen_univ) hφ (p := (u, √(s * (t - E))))
      ⟨hu, mem_univ _⟩).differentiableAt.hasDerivAt
  exact (hout.scomp t hin).congr_of_eventuallyEq heq

/-- A function that a smooth chart presents in the square root of the distance to a fixed level
moves at a bounded speed near a point of the level, and its slope at a speed bounded by a constant
over this square root. -/
theorem exists_lipschitz_of_chart (hΛ : IsOpen Λ) (hs : s = 1 ∨ s = -1)
    (hφ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ p.1 p.2) (Λ ×ˢ univ)) (hδ : 0 < δ)
    (hζ : ∀ u ∈ Λ, ∀ v ∈ Ioo (0 : ℝ) δ, ζ u (E + s * v ^ 2) = φ u v) (hu₀ : u₀ ∈ Λ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, E), 0 < s * (y.2 - E) →
      ‖ζ y.1 y.2 - ζ u₀ y.2‖ ≤ D * |y.1 - u₀| ∧
      ‖deriv (ζ y.1) y.2 - deriv (ζ u₀) y.2‖ ≤ D * |y.1 - u₀| * (√|y.2 - E|)⁻¹ := by
  have hU : IsOpen (Λ ×ˢ (univ : Set ℝ)) := hΛ.prod isOpen_univ
  have hp : ((u₀, 0) : ℝ × ℝ) ∈ Λ ×ˢ (univ : Set ℝ) := ⟨hu₀, mem_univ _⟩
  obtain ⟨D₁, hD₁, h1⟩ := exists_norm_sub_le_of_contDiffOn hU hφ hp
  obtain ⟨D₂, hD₂, h2⟩ := exists_norm_sub_le_of_contDiffOn (g := fun u => deriv (φ u)) hU
    (contDiffOn_deriv_snd hU hφ) hp
  have hlim := tendsto_sqrt_abs_sub (E := fun _ => E) hΛ continuousOn_const hu₀
  refine ⟨D₁ + D₂, by positivity, ?_⟩
  filter_upwards [hlim.eventually h1, hlim.eventually h2,
    eventually_mem_and_sqrt_lt (E := fun _ => E) hΛ continuousOn_const hu₀ hδ] with y h1 h2 hy hpos
  obtain ⟨u, t⟩ := y
  simp only at h1 h2 hy hpos ⊢
  rw [abs_eq_sign_mul hs hpos] at h1 h2 hy ⊢
  have hv0 : 0 < √(s * (t - E)) := Real.sqrt_pos.2 hpos
  have ha : 0 ≤ |u - u₀| := abs_nonneg _
  constructor
  · rw [sqrt_chart_apply (E := fun _ => E) hs hζ hy.1 hpos hy.2.2,
      sqrt_chart_apply (E := fun _ => E) hs hζ hu₀ hpos hy.2.2]
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) ha)
  · rw [(hasDerivAt_of_chart hΛ hs hφ hζ hy.1 hpos hy.2.2).deriv,
      (hasDerivAt_of_chart hΛ hs hφ hζ hu₀ hpos hy.2.2).deriv, ← smul_sub, norm_smul,
      Real.norm_eq_abs, mul_comm]
    have hs1 : |s| = 1 := by
      rcases hs with rfl | rfl <;> simp
    have h3 : |s * 1 / (2 * √(s * (t - E)))| ≤ (√(s * (t - E)))⁻¹ := by
      rw [mul_one, abs_div, hs1, abs_of_pos (by positivity), one_div]
      exact inv_anti₀ hv0 (by linarith)
    exact mul_le_mul (h2.trans (mul_le_mul_of_nonneg_right (by linarith) ha)) h3 (abs_nonneg _)
      (by positivity)

end Chart

/-! ### The edges -/

variable {F : PictureFamily} {Λ : Set ℝ}

/-- Near a point of the closed interval of its heights an edge that keeps its interval of heights
moves at a bounded speed, and its slope at a speed bounded by a constant times its weight. -/
theorem exists_local_lipschitz_pos (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Λ) (hlo : ∀ u ∈ Λ, ∀ e, F.lo e u = F.lo e u₀)
    (hhi : ∀ u ∈ Λ, ∀ e, F.hi e u = F.hi e u₀) (e : Fin F.c) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (F.lo e u₀) (F.hi e u₀)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, t₀), (F.pic u₀).Alive e y.2 →
      ‖F.pos e y.1 y.2 - F.pos e u₀ y.2‖ ≤ D * |y.1 - u₀| ∧
      ‖deriv (F.pos e y.1) y.2 - deriv (F.pos e u₀) y.2‖ ≤
        D * |y.1 - u₀| * (F.pic u₀).edgeWeight e y.2 := by
  obtain ⟨f, δ, hδ, hf, -, -⟩ := h.tips
  have hend : ∀ p, (e = p ∨ e = finRotate F.c p) → (F.pic u₀).tipLevel p = t₀ →
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ y : ℝ × ℝ in 𝓝 (u₀, t₀), (F.pic u₀).Alive e y.2 →
        ‖F.pos e y.1 y.2 - F.pos e u₀ y.2‖ ≤ D * |y.1 - u₀| ∧
        ‖deriv (F.pos e y.1) y.2 - deriv (F.pos e u₀) y.2‖ ≤
          D * |y.1 - u₀| * (F.pic u₀).edgeWeight e y.2 := by
    intro p hep hpt
    have hlev : ∀ u ∈ Λ, (F.pic u).tipLevel p = t₀ := by
      intro u hu
      rw [← hpt, h.tipLevel_eq hep hu, h.tipLevel_eq hep hu₀, hlo u hu, hhi u hu]
    have hs : (if F.up p then (-1 : ℝ) else 1) = 1 ∨ (if F.up p then (-1 : ℝ) else 1) = -1 := by
      split <;> simp
    obtain ⟨σ, hσ⟩ := PictureFamily.exists_chart_sign hep (fun u hu => ((hf p).2 u hu).2.2)
    have hφ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => f p q.1 (σ * q.2)) (Λ ×ˢ univ) :=
      (hf p).1.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contDiffOn
        fun q hq => ⟨hq.1, mem_univ _⟩
    obtain ⟨D, hD, hev⟩ := exists_lipschitz_of_chart (E := t₀) (ζ := F.pos e)
      (φ := fun u v => f p u (σ * v)) hΛ hs hφ hδ
      (fun u hu v hv => by rw [← hσ u hu v hv, hlev u hu]) hu₀
    refine ⟨D, hD, ?_⟩
    filter_upwards [hev] with y hy hya
    have hside := h.tip_side hep hu₀ hya
    rw [hpt] at hside
    obtain ⟨h1, h2⟩ := hy hside
    have h3 := h.inv_sqrt_le_edgeWeight hep hu₀ hya
    rw [hpt] at h3
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))⟩
  rcases ht₀.1.eq_or_lt with hlo' | hlo'
  · obtain ⟨p, hep, hup⟩ := h.exists_tip e false
    refine hend p hep ?_
    rw [h.tipLevel_eq hep hu₀, hup, if_neg Bool.false_ne_true, hlo']
  rcases ht₀.2.eq_or_lt with hhi' | hhi'
  · obtain ⟨p, hep, hup⟩ := h.exists_tip e true
    refine hend p hep ?_
    rw [h.tipLevel_eq hep hu₀, hup, if_pos rfl, hhi']
  · have hU := h.isOpen_alive hΛ e
    have hp : ((u₀, t₀) : ℝ × ℝ) ∈
        {p : ℝ × ℝ | p.1 ∈ Λ ∧ F.lo e p.1 < p.2 ∧ p.2 < F.hi e p.1} := ⟨hu₀, hlo', hhi'⟩
    obtain ⟨D₁, hD₁, h1⟩ := exists_norm_sub_le_of_contDiffOn hU (h.smooth e) hp
    obtain ⟨D₂, hD₂, h2⟩ := exists_norm_sub_le_of_contDiffOn (g := fun u => deriv (F.pos e u)) hU
      (contDiffOn_deriv_snd hU (h.smooth e)) hp
    have hR : 0 < F.hi e u₀ - F.lo e u₀ := sub_pos.2 (h.lo_lt_hi u₀ hu₀ e)
    refine ⟨D₁ + D₂ * √(F.hi e u₀ - F.lo e u₀), by positivity, ?_⟩
    filter_upwards [h1, h2] with y hy1 hy2 hya
    have ha : 0 ≤ |y.1 - u₀| := abs_nonneg _
    refine ⟨hy1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha),
      hy2.trans ?_⟩
    change F.lo e u₀ < y.2 ∧ y.2 < F.hi e u₀ at hya
    change _ ≤ _ * ((√(y.2 - F.lo e u₀))⁻¹ + (√(F.hi e u₀ - y.2))⁻¹)
    have h3 : (√(F.hi e u₀ - F.lo e u₀))⁻¹ ≤ (√(y.2 - F.lo e u₀))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by linarith [hya.1])) (Real.sqrt_le_sqrt (by linarith [hya.2]))
    have h4 : 0 ≤ (√(F.hi e u₀ - y.2))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    have h5 : √(F.hi e u₀ - F.lo e u₀) * (√(F.hi e u₀ - F.lo e u₀))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.sqrt_pos.2 hR).ne'
    calc D₂ * |y.1 - u₀|
        = D₂ * √(F.hi e u₀ - F.lo e u₀) * |y.1 - u₀| * (√(F.hi e u₀ - F.lo e u₀))⁻¹ := by
          rw [mul_right_comm D₂, mul_assoc (D₂ * |y.1 - u₀|), h5, mul_one]
      _ ≤ (D₁ + D₂ * √(F.hi e u₀ - F.lo e u₀)) * |y.1 - u₀| *
          ((√(y.2 - F.lo e u₀))⁻¹ + (√(F.hi e u₀ - y.2))⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) ha) (by linarith) (by positivity)
          (by positivity)

/-- **Edges with constant critical levels move at a bounded speed.**  Along a family of pictures of
Morse knots whose edges keep their intervals of heights there is a constant `C` such that, for the
times `u` near `u₀`, every edge moves at each of its heights by at most `C * |u - u₀|`, and its
slope by at most `C * |u - u₀|` times the weight of the edge. -/
theorem exists_lipschitz_pos (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {u₀ : ℝ} (hu₀ : u₀ ∈ Λ)
    (hlo : ∀ u ∈ Λ, ∀ e, F.lo e u = F.lo e u₀) (hhi : ∀ u ∈ Λ, ∀ e, F.hi e u = F.hi e u₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 u₀, ∀ (e : Fin F.c) (t : ℝ), (F.pic u₀).Alive e t →
      ‖F.pos e u t - F.pos e u₀ t‖ ≤ C * |u - u₀| ∧
      ‖deriv (F.pos e u) t - deriv (F.pos e u₀) t‖ ≤
        C * |u - u₀| * (F.pic u₀).edgeWeight e t := by
  have hw : ∀ (e : Fin F.c) (t : ℝ), 0 ≤ (F.pic u₀).edgeWeight e t := fun e t =>
    add_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (inv_nonneg.2 (Real.sqrt_nonneg _))
  -- the bounds grow with the constant
  have hmono : ∀ {C C' : ℝ}, C ≤ C' → ∀ {u : ℝ} {e : Fin F.c} {t : ℝ},
      (‖F.pos e u t - F.pos e u₀ t‖ ≤ C * |u - u₀| ∧
        ‖deriv (F.pos e u) t - deriv (F.pos e u₀) t‖ ≤
          C * |u - u₀| * (F.pic u₀).edgeWeight e t) →
      ‖F.pos e u t - F.pos e u₀ t‖ ≤ C' * |u - u₀| ∧
        ‖deriv (F.pos e u) t - deriv (F.pos e u₀) t‖ ≤
          C' * |u - u₀| * (F.pic u₀).edgeWeight e t := by
    intro C C' hC u e t hb
    have h1 : C * |u - u₀| ≤ C' * |u - u₀| := mul_le_mul_of_nonneg_right hC (abs_nonneg _)
    exact ⟨hb.1.trans h1, hb.2.trans (mul_le_mul_of_nonneg_right h1 (hw e t))⟩
  -- one edge, by compactness of its closed interval of heights
  have hedge : ∀ e : Fin F.c, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Icc (F.lo e u₀) (F.hi e u₀),
      (F.pic u₀).Alive e t → ‖F.pos e u t - F.pos e u₀ t‖ ≤ C * |u - u₀| ∧
        ‖deriv (F.pos e u) t - deriv (F.pos e u₀) t‖ ≤
          C * |u - u₀| * (F.pic u₀).edgeWeight e t := by
    intro e
    refine (isCompact_Icc (a := F.lo e u₀) (b := F.hi e u₀)).induction_on
      (p := fun S => ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in 𝓝 u₀, ∀ t ∈ S, (F.pic u₀).Alive e t →
        ‖F.pos e u t - F.pos e u₀ t‖ ≤ C * |u - u₀| ∧
        ‖deriv (F.pos e u) t - deriv (F.pos e u₀) t‖ ≤
          C * |u - u₀| * (F.pic u₀).edgeWeight e t)
      ⟨0, le_rfl, Eventually.of_forall fun u t ht => absurd ht (notMem_empty t)⟩ ?_ ?_ ?_
    · rintro S T hST ⟨C, hC, hev⟩
      exact ⟨C, hC, hev.mono fun u hu t ht => hu t (hST ht)⟩
    · rintro S T ⟨C₁, hC₁, hev₁⟩ ⟨C₂, -, hev₂⟩
      refine ⟨max C₁ C₂, le_max_of_le_left hC₁, ?_⟩
      filter_upwards [hev₁, hev₂] with u h1 h2 t ht hta
      rcases ht with ht | ht
      · exact hmono (le_max_left _ _) (h1 t ht hta)
      · exact hmono (le_max_right _ _) (h2 t ht hta)
    · intro t₀ ht₀
      obtain ⟨D, hD, hev⟩ := exists_local_lipschitz_pos hΛ h hu₀ hlo hhi e ht₀
      rw [nhds_prod_eq] at hev
      obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hev
      exact ⟨B, mem_nhdsWithin_of_mem_nhds hB, D, hD,
        Filter.mem_of_superset hA fun u hu t ht => hAB (mk_mem_prod hu ht)⟩
  choose C hC hCev using hedge
  refine ⟨∑ e, C e, Finset.sum_nonneg fun e _ => hC e, ?_⟩
  filter_upwards [Filter.eventually_all.2 hCev] with u hu e t hta
  exact hmono (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_univ e))
    (hu e t ⟨hta.1.le, hta.2.le⟩ hta)

end Pushoff

end Kontsevich

end
