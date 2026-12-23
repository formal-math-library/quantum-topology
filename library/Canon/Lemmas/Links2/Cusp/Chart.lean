/-
Coordinates near cusps and horoballs.
-/
import Canon.Published2.Cusp.Chart
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# Coordinates near cusps and horoballs

## Main results

* `Published2.Cusp.isChart_iff`: the function `exp (2 π i σ⁻¹(z) / h)` is a coordinate near a cusp
  if and only if high points are identified by the translations by the multiples of `h` alone, and
  the images of the horoballs are the punctured neighbourhoods of the cusp.
-/

namespace Published2.Cusp

open UpperHalfPlane Filter Function.Periodic Topology
open scoped MatrixGroups

/-- The parameter `exp (2 π i z / h)` maps the half-planes of high points onto the punctured
neighbourhoods of `0`. -/
theorem map_qParam_atImInfty {h : ℝ} (hh : 0 < h) :
    map (fun z : ℍ => qParam h z) atImInfty = 𝓝[≠] 0 := by
  refine le_antisymm ((qParam_tendsto hh).comp tendsto_coe_atImInfty) fun s hs => ?_
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hs
  have h1 := (invQParam_tendsto hh).eventually (preimage_mem_comap (Ici_mem_atTop (max A 1)))
  filter_upwards [h1, self_mem_nhdsWithin] with w hw hw0
  have h2 := max_le_iff.1 (Set.mem_Ici.1 hw)
  have h3 := hA ⟨invQParam h w, one_pos.trans_le h2.2⟩ h2.1
  rwa [Set.mem_preimage, coe_mk, qParam_right_inv hh.ne' hw0] at h3

/-- Two points have the same parameter if and only if they differ by a multiple of `h`. -/
theorem qParam_eq_iff {h : ℝ} (hh : h ≠ 0) {z w : ℂ} :
    qParam h z = qParam h w ↔ ∃ n : ℤ, z = w + n * h := by
  have h0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh
  rw [qParam, qParam, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun n => ?_
  rw [div_eq_iff h0, add_mul, div_mul_cancel₀ _ h0]
  constructor
  · intro e
    exact mul_left_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination e)
  · rintro rfl
    ring

/-- The parameter `exp (2 π i z / h)` is a continuous and open function. -/
theorem map_qParam_nhds {h : ℝ} (hh : h ≠ 0) (z : ℍ) :
    map (fun z : ℍ => qParam h z) (𝓝 z) = 𝓝 (qParam h z) := by
  have h1 : HasStrictDerivAt (qParam h) (qParam h z * (2 * Real.pi * Complex.I / h)) (z : ℂ) := by
    simpa only [id_eq, mul_one] using!
      (((hasStrictDerivAt_id (z : ℂ)).const_mul _).div_const _).cexp
  have h2 := h1.map_nhds_eq (mul_ne_zero (qParam_ne_zero _)
    (div_ne_zero Complex.two_pi_I_ne_zero (Complex.ofReal_ne_zero.2 hh)))
  rw [← h2, ← isOpenEmbedding_coe.map_nhds_eq, map_map]
  rfl

/-- A map that is injective on an open set, and maps the neighbourhoods of every point of it onto
the neighbourhoods of the image, has a continuous inverse. -/
theorem exists_openPartialHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] {f : X → Y} {s : Set X} (hs : IsOpen s) (hf : s.InjOn f)
    (hn : ∀ x ∈ s, map f (𝓝 x) = 𝓝 (f x)) :
    ∃ e : OpenPartialHomeomorph X Y, e.source = s ∧ ⇑e = f := by
  refine ⟨.ofContinuousOpenRestrict (hf.bijOn_image.toPartialEquiv f s (f '' s))
    (fun x hx => ((hn x hx).le.trans' (map_mono nhdsWithin_le_nhds) :)) ?_ hs, rfl, rfl⟩
  refine isOpenMap_iff_nhds_le.2 fun x : s => ?_
  have h := hn x x.2
  rw [← hs.isOpenEmbedding_subtypeVal.map_nhds_eq x, map_map] at h
  exact h.ge

variable {X : Type*} [TopologicalSpace X] {p : ℍ → X} {x x' : X} {σ : SL(2, ℝ)} {h : ℝ}

/-- High points are identified by the translations by the multiples of the width alone. -/
theorem IsChart.eventually_eq_iff (H : IsChart p x σ h) :
    ∃ A : ℝ, ∀ z w : ℍ, A ≤ z.im → A ≤ w.im →
      (p (σ • z) = p (σ • w) ↔ ∃ n : ℤ, (z : ℂ) = w + n * h) := by
  obtain ⟨hh, e, -, -, he⟩ := H
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 he
  refine ⟨A, fun z w hz hw => ?_⟩
  obtain ⟨hz1, hz2⟩ := hA z hz
  obtain ⟨hw1, hw2⟩ := hA w hw
  rw [← qParam_eq_iff hh.ne', ← hz2, ← hw2, e.injOn.eq_iff hz1 hw1]

/-- The images of the horoballs are the punctured neighbourhoods of the cusp. -/
theorem IsChart.map_atImInfty (H : IsChart p x σ h) :
    map (fun z => p (σ • z)) atImInfty = 𝓝[≠] x := by
  obtain ⟨hh, e, hx, hx0, he⟩ := H
  have h0 : (0 : ℂ) ∈ e.target := hx0 ▸ e.map_source hx
  have h1 : (fun z => p (σ • z)) =ᶠ[atImInfty] e.symm ∘ fun z : ℍ => qParam h z :=
    he.mono fun z hz => by rw [Function.comp_apply, ← hz.2, e.left_inv hz.1]
  have h2 : e.symm 0 = x := by rw [← hx0, e.left_inv hx]
  rw [map_congr h1, ← map_map, map_qParam_atImInfty hh, ← h2,
    ← e.symm.map_nhdsWithin_preimage_eq h0]
  refine congrArg _ (nhdsWithin_eq_nhdsWithin h0 e.open_target (Set.ext fun w => ?_))
  refine and_congr_left fun hw => not_congr ?_
  exact (e.symm.injOn.eq_iff hw h0).symm

/-- The width is the length of the shortest translation that identifies high points. -/
theorem IsChart.width_le {h' : ℝ} (H : IsChart p x σ h) (H' : IsChart p x' σ h') : h ≤ h' := by
  obtain ⟨A, hA⟩ := H.eventually_eq_iff
  obtain ⟨B, hB⟩ := H'.eventually_eq_iff
  have hy : 0 < max (max A B) 1 := one_pos.trans_le (le_max_right _ _)
  let z : ℍ := ⟨⟨0, max (max A B) 1⟩, hy⟩
  let w : ℍ := ⟨⟨h', max (max A B) 1⟩, hy⟩
  have h1 : max A B ≤ max (max A B) 1 := le_max_left _ _
  obtain ⟨n, hn⟩ := (hA w z ((le_max_left _ _).trans h1) ((le_max_left _ _).trans h1)).1
    ((hB w z ((le_max_right _ _).trans h1) ((le_max_right _ _).trans h1)).2
      ⟨1, Complex.ext (by simp [z, w]) (by simp [z, w])⟩)
  have h2 : h' = n * h := by simpa [z, w] using congrArg Complex.re hn
  have h3 : 0 < n := by
    have := pos_of_mul_pos_left (h2 ▸ H'.1) H.1.le
    exact_mod_cast this
  rw [h2]
  exact le_mul_of_one_le_left H.1.le (by exact_mod_cast h3)

/-- The coordinate determines the point and the width. -/
theorem IsChart.unique [T2Space X] {h' : ℝ} (H : IsChart p x σ h) (H' : IsChart p x' σ h') :
    x = x' ∧ h = h' :=
  ⟨tendsto_nhds_unique (H.map_atImInfty.le.trans inf_le_left)
    (H'.map_atImInfty.le.trans inf_le_left), (H.width_le H').antisymm (H'.width_le H)⟩

/-- If high points are identified by the translations by the multiples of `h` alone, and the images
of the horoballs are the punctured neighbourhoods of a point, then the parameter is a coordinate. -/
theorem IsChart.of_horoballs (hc : Continuous p) (ho : IsOpenMap p) (hh : 0 < h)
    (H : ∃ A : ℝ, ∀ z w : ℍ, A ≤ z.im → A ≤ w.im →
      (p (σ • z) = p (σ • w) ↔ ∃ n : ℤ, (z : ℂ) = w + n * h))
    (hx : map (fun z => p (σ • z)) atImInfty = 𝓝[≠] x) : IsChart p x σ h := by
  obtain ⟨A, hA, hAx, hA0⟩ : ∃ A : ℝ, (∀ z w : ℍ, A ≤ z.im → A ≤ w.im →
      (p (σ • z) = p (σ • w) ↔ ∃ n : ℤ, (z : ℂ) = w + n * h)) ∧
      (∀ z : ℍ, A ≤ z.im → p (σ • z) ≠ x) ∧ 0 < A := by
    obtain ⟨A, hA⟩ := H
    obtain ⟨B, hB⟩ := (atImInfty_mem _).1 (mem_map.1 (hx ▸ self_mem_nhdsWithin))
    exact ⟨max (max A B) 1, fun z w hz hw => hA z w ((le_max_left _ _).trans
      ((le_max_left _ _).trans hz)) ((le_max_left _ _).trans ((le_max_left _ _).trans hw)),
      fun z hz => hB z ((le_max_right _ _).trans ((le_max_left _ _).trans hz)),
      one_pos.trans_le (le_max_right _ _)⟩
  classical
  let f (z : ℍ) : X := p (σ • z)
  let g (w : ℂ) : X := if H : ∃ z : ℍ, A ≤ z.im ∧ qParam h z = w then f H.choose else x
  have hg {z : ℍ} (hz : A ≤ z.im) : g (qParam h z) = f z := by
    have H : ∃ z' : ℍ, A ≤ z'.im ∧ qParam h z' = qParam h z := ⟨z, hz, rfl⟩
    have h1 := H.choose_spec
    exact (dif_pos H).trans ((hA _ _ h1.1 hz).2 ((qParam_eq_iff hh.ne').1 h1.2))
  have hg0 : g 0 = x := dif_neg fun ⟨z, _, hz⟩ => qParam_ne_zero _ hz
  let s : Set ℂ := Metric.ball 0 (Real.exp (-2 * Real.pi * A / h))
  have hs {w : ℂ} (hw : w ∈ s) : w = 0 ∨ ∃ z : ℍ, A < z.im ∧ qParam h z = w := by
    refine or_iff_not_imp_left.2 fun hw0 => ?_
    have h1 := qParam_right_inv hh.ne' hw0
    have h2 : A < (invQParam h w).im :=
      (norm_qParam_lt_iff hh A _).1 (by rwa [h1, ← mem_ball_zero_iff])
    exact ⟨⟨invQParam h w, hA0.trans h2⟩, h2, h1⟩
  have hf (z : ℍ) : map f (𝓝 z) = 𝓝 (f z) :=
    (ho.comp (isOpenMap_smul σ)).map_nhds_eq (hc.comp (continuous_const_smul σ)).continuousAt
  have hfg {z : ℍ} (hz : A < z.im) : (fun z : ℍ => g (qParam h z)) =ᶠ[𝓝 z] f :=
    (continuous_im.tendsto z).eventually (lt_mem_nhds hz) |>.mono fun z hz => hg hz.le
  have hinj : s.InjOn g := by
    intro w hw w' hw' e
    rcases hs hw with rfl | ⟨z, hz, rfl⟩ <;> rcases hs hw' with rfl | ⟨z', hz', rfl⟩
    · rfl
    · exact (hAx z' hz'.le ((hg hz'.le).symm.trans (e.symm.trans hg0))).elim
    · exact (hAx z hz.le ((hg hz.le).symm.trans (e.trans hg0))).elim
    · rw [hg hz.le, hg hz'.le] at e
      exact (qParam_eq_iff hh.ne').2 ((hA z z' hz.le hz'.le).1 e)
  have hnhds : ∀ w ∈ s, map g (𝓝 w) = 𝓝 (g w) := by
    intro w hw
    rcases hs hw with rfl | ⟨z, hz, rfl⟩
    · have h1 : (fun z : ℍ => g (qParam h z)) =ᶠ[atImInfty] f :=
        (atImInfty_mem _).2 ⟨A, fun z hz => hg hz⟩
      rw [← pure_sup_nhdsNE, map_sup, map_pure, ← map_qParam_atImInfty hh, map_map,
        Function.comp_def, map_congr h1, hx, hg0, pure_sup_nhdsNE]
    · rw [← map_qParam_nhds hh.ne', map_map, Function.comp_def, map_congr (hfg hz), hf, hg hz.le]
  obtain ⟨e, he, heg⟩ := exists_openPartialHomeomorph Metric.isOpen_ball hinj hnhds
  have h0 : (0 : ℂ) ∈ e.source := he ▸ Metric.mem_ball_self (Real.exp_pos _)
  have h1 : e 0 = x := by rw [heg, hg0]
  refine ⟨hh, e.symm, h1 ▸ e.map_source h0, by rw [← h1, e.left_inv h0],
    (atImInfty_mem _).2 ⟨A + 1, fun z hz => ?_⟩⟩
  have h2 : A < z.im := (lt_add_one A).trans_le hz
  have h3 : qParam h z ∈ e.source := by
    rw [he, mem_ball_zero_iff]
    exact (norm_qParam_lt_iff hh A _).2 h2
  have h4 : e (qParam h z) = p (σ • z) := by rw [heg, hg h2.le]
  exact ⟨h4 ▸ e.map_source h3, by rw [← h4, e.left_inv h3]⟩

/-- The function `exp (2 π i σ⁻¹(z) / h)` is a coordinate near a cusp if and only if high points are
identified by the translations by the multiples of `h` alone, and the images of the horoballs are
the punctured neighbourhoods of the cusp. -/
theorem isChart_iff (hc : Continuous p) (ho : IsOpenMap p) (hh : 0 < h) :
    IsChart p x σ h ↔
      (∃ A : ℝ, ∀ z w : ℍ, A ≤ z.im → A ≤ w.im →
        (p (σ • z) = p (σ • w) ↔ ∃ n : ℤ, (z : ℂ) = w + n * h)) ∧
      map (fun z => p (σ • z)) atImInfty = 𝓝[≠] x :=
  ⟨fun H => ⟨H.eventually_eq_iff, H.map_atImInfty⟩,
    fun H => .of_horoballs hc ho hh H.1 H.2⟩

end Published2.Cusp
