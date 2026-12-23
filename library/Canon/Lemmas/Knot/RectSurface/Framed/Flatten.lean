/-
Level stretches of vertical intervals.
-/
import Canon.Lemmas.Knot.RectSurface.Framed.Stretch

/-!
# Level stretches of vertical intervals

A vertical interval has pieces away from the horizontal lines and the branch points
(`exists_generic`), and such a piece of levelled rectilinear data may be made level, the normal
field being carried along (`exists_flattened`).

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped ContDiff Real Topology RealInnerProductSpace

noncomputable section

namespace Knot.SpineModel.Framing

variable {g : ℕ} {a : ℕ → ℝ} {δ : ℝ} {d : SpineData} {r : ℕ → Rail} {k : ℕ} {q : ℤ}

/-- A piece of a vertical interval away from the horizontal lines and the branch points. -/
theorem exists_generic (h : IsRectilinear g a δ d r) (hk : k < 2 * g) {A B : ℝ} (hAB : A < B)
    (hA : (r k).τ (2 * q) ≤ A) (hB : B ≤ (r k).τ (2 * q + 1)) :
    ∃ e₀ e₁, A < e₀ ∧ e₀ < e₁ ∧ e₁ < B ∧
      (∀ j < 2 * g, ∀ i, ∀ θ ∈ Icc e₀ e₁, d.c k θ 1 ≠ (r j).Y i) ∧
      ∀ n : ℤ, (n : ℝ) * π ∉ Icc e₀ e₁ := by
  classical
  set Ys := ⋃ j ∈ Finset.range (2 * g), range (r j).Y with hYs
  have hfin : Ys.Finite := by
    refine (Finset.range (2 * g)).finite_toSet.biUnion fun j hj => ?_
    have hjr := h.rail j (Finset.mem_range.1 hj)
    refine ((Finset.Ico (0 : ℤ) (r j).m).image (r j).Y).finite_toSet.subset ?_
    rintro x ⟨i, rfl⟩
    obtain ⟨i', hi', e⟩ := (show Periodic (r j).Y ((r j).m : ℤ) from
      hjr.periodic_Y).exists_mem_Ico₀ (by exact_mod_cast hjr.pos) i
    exact Finset.mem_image.2 ⟨i', Finset.mem_Ico.2 ⟨hi'.1, hi'.2⟩, e.symm⟩
  set y : ℝ → ℝ := fun θ => d.c k θ 1
  have hy : Continuous y := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
    (h.data.smooth_c k).continuous
  have hsub : Ioo A B ⊆ (r k).vertI q := fun θ hθ => ⟨hA.trans hθ.1.le, hθ.2.le.trans hB⟩
  have hinj : InjOn y (Ioo A B) := fun x hx x' hx' e =>
    ((h.rail k hk).strictMonoOn_vertI ((h.data.smooth_c k).differentiable (by simp)) q).injOn
      (hsub hx) (hsub hx') (by simp only [y] at e; simp only [e])
  have hbad : (Ioo A B ∩ (y ⁻¹' Ys ∪ {θ | Real.sin θ = 0})).Finite := by
    rw [inter_union_distrib_left]
    refine Finite.union (Finite.of_finite_image (hfin.subset ?_) (hinj.mono inter_subset_left)) ?_
    · rintro x ⟨θ, hθ, rfl⟩
      exact hθ.2
    · refine ((Finset.Icc ⌊A / π⌋ ⌈B / π⌉).image fun n : ℤ => (n : ℝ) * π).finite_toSet.subset ?_
      rintro θ ⟨hθ, hs⟩
      obtain ⟨n, rfl⟩ := Real.sin_eq_zero_iff.1 hs
      refine Finset.mem_image.2 ⟨n, Finset.mem_Icc.2 ⟨?_, ?_⟩, rfl⟩
      · exact Int.floor_le_iff.2 (lt_of_lt_of_le ((div_lt_iff₀ Real.pi_pos).2 hθ.1)
          (by linarith))
      · exact Int.le_ceil_iff.2 (lt_of_lt_of_le (by linarith)
          ((lt_div_iff₀ Real.pi_pos).2 hθ.2).le)
  obtain ⟨x, hx, hx'⟩ := ((Ioo_infinite hAB).sdiff hbad).nonempty
  have hgood : x ∉ y ⁻¹' Ys ∪ {θ | Real.sin θ = 0} := fun h' => hx' ⟨hx, h'⟩
  have hopen : IsOpen (Ioo A B \ (y ⁻¹' Ys ∪ {θ | Real.sin θ = 0})) :=
    isOpen_Ioo.sdiff ((hfin.isClosed.preimage hy).union
      (isClosed_eq Real.continuous_sin continuous_const))
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen x ⟨hx, hgood⟩
  have hmem : ∀ θ ∈ Icc x (x + ρ / 2), θ ∈ Ioo A B ∧ y θ ∉ Ys ∧ Real.sin θ ≠ 0 := fun θ hθ => by
    have h1 := hball (show θ ∈ Metric.ball x ρ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hθ.1, hθ.2])
    exact ⟨h1.1, fun h2 => h1.2 (Or.inl h2), fun h2 => h1.2 (Or.inr h2)⟩
  refine ⟨x, x + ρ / 2, hx.1, by linarith, (hmem _ ⟨by linarith, le_rfl⟩).1.2,
    fun j hj i θ hθ e => (hmem θ hθ).2.1 ?_,
    fun n hn => (hmem _ hn).2.2 (Real.sin_int_mul_pi n)⟩
  exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, i, e.symm⟩

/-- **A piece of a vertical interval may be made level.** -/
theorem exists_flattened (hr : IsRoots g a) (hδ : IsWindow g a δ) (h : IsRectilinear g a δ d r)
    (hl : IsLevelled g a d r) (he : IsEmbedded g a d) (hk : k < 2 * g) {e₀ f₀ f₁ e₁ : ℝ}
    (hq : (r k).τ (2 * q) < e₀) (h₀ : e₀ < f₀) (hf : f₀ < f₁) (h₁ : f₁ < e₁)
    (hq' : e₁ < (r k).τ (2 * q + 1)) (hw : ∀ θ ∈ Icc e₀ e₁, ¬ InWindow g a δ k θ) :
    ∃ d' ht, IsFramingStep g a δ k (Icc e₀ e₁) d r d' r ∧ 0 < ht ∧
      (∀ θ ∈ Icc f₀ f₁, d'.c k θ 2 = ht) ∧ ∀ θ, d'.c k θ 1 = d.c k θ 1 := by
  have hrl := h.rail k hk
  have hI : ∀ θ ∈ Icc e₀ e₁, θ ∈ Ioo ((r k).τ (2 * q)) ((r k).τ (2 * q + 1)) := fun θ hθ =>
    ⟨hq.trans_le hθ.1, hθ.2.trans_lt hq'⟩
  have hlt : (r k).τ (2 * q + 1) < (r k).τ (2 * q) + 2 * π := by
    rw [← hrl.period]
    exact hrl.strictMono (by have := hrl.pos; omega)
  have hpos : ∀ θ ∈ Icc e₀ e₁, 0 < d.c k θ 2 := fun θ hθ =>
    (hl.vertical k hk q θ (hI θ hθ)).resolve_right fun ⟨_, hv⟩ =>
      hw θ hθ (IsVertexTime.inWindow (Or.inr hv) hk hδ.1.le)
  set ht := d.c k ((f₀ + f₁) / 2) 2 with hht
  have hht0 : 0 < ht := hpos _ ⟨by linarith, by linarith⟩
  set g₀ := (e₀ + f₀) / 2 with hg₀
  set g₁ := (f₁ + e₁) / 2 with hg₁
  have hg : e₀ < g₀ ∧ g₀ < f₀ ∧ f₁ < g₁ ∧ g₁ < e₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [hg₀, hg₁]; linarith)
  set G : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ =>
    vec 0 0 (plateau g₀ f₀ f₁ g₁ θ * (ht - d.c k θ 2)) with hG
  have hG0 : ∀ θ, θ ∉ Ioo g₀ g₁ → G θ = 0 := fun θ hθ => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hθ
    simp only [hG, plateau_eq_zero hg.2.1 hg.2.2.1 hθ, zero_mul]
    exact ext_coord rfl rfl rfl
  set P := periodicPatch ((r k).τ (2 * q)) G
  set c' : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    Function.update d.c k fun θ => d.c k θ + P θ with hc'
  have hc'k : c' k = fun θ => d.c k θ + P θ := Function.update_self ..
  have hc'ne : ∀ j, j ≠ k → c' j = d.c j := fun j hj => Function.update_of_ne hj ..
  have hcs : ∀ j, ContDiff ℝ ∞ (c' j) := fun j => by
    rcases eq_or_ne j k with rfl | hne
    · rw [hc'k]
      exact (h.data.smooth_c j).add (contDiff_periodicPatch_of (by linarith) (by linarith)
        (contDiff_vec contDiff_const contDiff_const ((contDiff_plateau _ _ _ _).mul
          (contDiff_const.sub (contDiff_coord (h.data.smooth_c j) 2)))) hG0)
    · rw [hc'ne j hne]
      exact h.data.smooth_c j
  have hcp : ∀ j, Periodic (c' j) (2 * π) := fun j => by
    rcases eq_or_ne j k with rfl | hne
    · rw [hc'k]
      intro θ
      simp only [h.data.periodic_c j θ, P, periodic_periodicPatch _ _ θ]
    · rw [hc'ne j hne]
      exact h.data.periodic_c j
  -- the plane coordinates are kept
  have hxy : ∀ j θ (i : Fin 3), i ≠ 2 → c' j θ i = d.c j θ i := fun j θ i hi => by
    rcases eq_or_ne j k with rfl | hne
    · rw [hc'k]
      fin_cases i <;> simp_all [P, periodicPatch]
    · rw [hc'ne j hne]
  -- outside the piece nothing changes
  have hsame : ∀ j θ, (j = k → ∀ n : ℤ, θ + n * (2 * π) ∉ Ioo e₀ e₁) →
      c' j θ = d.c j θ ∧ deriv (c' j) θ = deriv (d.c j) θ := fun j θ hθ => by
    rcases eq_or_ne j k with rfl | hne
    swap
    · rw [hc'ne j hne]
      exact ⟨rfl, rfl⟩
    have e : c' j =ᶠ[𝓝 θ] d.c j := by
      filter_upwards [Metric.ball_mem_nhds θ (show 0 < min (g₀ - e₀) (e₁ - g₁) from
        lt_min (by linarith [hg.1]) (by linarith [hg.2.2.2]))] with y hy
      rw [Metric.mem_ball, Real.dist_eq, lt_min_iff, abs_lt, abs_lt] at hy
      rw [hc'k]
      show d.c j y + periodicPatch _ G y = _
      rw [periodicPatch_eq_zero hG0 fun n hn => hθ rfl n
        ⟨by linarith [hn.1, hy.1.2], by linarith [hn.2, hy.2.1]⟩, add_zero]
    exact ⟨e.eq_of_nhds, e.deriv_eq⟩
  have hz : ∀ j θ, c' j θ 2 = d.c j θ 2 ∨ 0 < c' j θ 2 ∧ 0 < d.c j θ 2 := fun j θ => by
    by_cases hm : j = k ∧ ∃ n : ℤ, θ + n * (2 * π) ∈ Ioo e₀ e₁
    swap
    · exact Or.inl (by rw [(hsame j θ fun hj n hn => hm ⟨hj, n, hn⟩).1])
    obtain ⟨rfl, n, hn⟩ := hm
    have e1 : d.c j θ = d.c j (θ + n * (2 * π)) := by
      simpa using ((h.data.periodic_c j).int_mul n θ).symm
    have e2 : c' j θ = c' j (θ + n * (2 * π)) := by simpa using ((hcp j).int_mul n θ).symm
    set x := θ + n * (2 * π)
    have hx := hI x (Ioo_subset_Icc_self hn)
    have h0 := hpos x (Ioo_subset_Icc_self hn)
    refine Or.inr ⟨?_, e1 ▸ h0⟩
    have hP : P x = G x := periodicPatch_eq ⟨hx.1.le, hx.2.trans hlt⟩
    rw [e2, hc'k]
    simp only [hP, hG, PiLp.add_apply, vec_apply_two]
    obtain ⟨m0, m1⟩ := plateau_mem g₀ f₀ f₁ g₁ x
    rcases eq_or_lt_of_le m1 with e | e
    · rw [e]; linarith
    · nlinarith [mul_pos (sub_pos.2 e) h0, mul_nonneg m0 hht0.le]
  have hdxy : ∀ j θ (i : Fin 3), i ≠ 2 → deriv (c' j) θ i = deriv (d.c j) θ i := fun j θ i hi => by
    rw [← (Rail.hasDerivAt_coord ((hcs j).differentiable (by simp) θ) i).deriv,
      ← (Rail.hasDerivAt_coord ((h.data.smooth_c j).differentiable (by simp) θ) i).deriv,
      funext fun x => hxy j x i hi]
  have hrail' : ∀ j < 2 * g, (r j).IsRailOf (c' j) := fun j hj =>
    have hj' := h.rail j hj
    have hend : ∀ i, deriv (c' j) ((r j).τ i) = deriv (d.c j) ((r j).τ i) := fun i => by
      refine (hsame j _ fun hjk n hn => ?_).2
      subst hjk
      have h1 := hI _ (Ioo_subset_Icc_self hn)
      rw [← hj'.period_int] at h1
      have h2 := hj'.strictMono.lt_iff_lt.1 h1.1
      have h3 := hj'.strictMono.lt_iff_lt.1 h1.2
      omega
    { pos := hj'.pos, strictMono := hj'.strictMono, period := hj'.period
      periodic_X := hj'.periodic_X, periodic_Y := hj'.periodic_Y
      vertical := fun q θ hθ => by rw [hxy j θ 0 (by decide)]; exact hj'.vertical q θ hθ
      horizontal := fun q θ hθ => by rw [hxy j θ 1 (by decide)]; exact hj'.horizontal q θ hθ
      deriv_vertical := fun q θ hθ => by
        rw [hdxy j θ 1 (by decide)]; exact hj'.deriv_vertical q θ hθ
      deriv_horizontal := fun q θ hθ => by
        rw [hdxy j θ 0 (by decide)]; exact hj'.deriv_horizontal q θ hθ
      up := fun q => by rw [hend]; exact hj'.up q
      down := fun q => by rw [hend]; exact hj'.down q }
  have hvert : ∀ j < 2 * g, ∀ θ, IsVertexTime g a j θ → c' j θ = d.c j θ := fun j hj θ hθ =>
    (hsame j θ fun hjk n hn => hw _ (Ioo_subset_Icc_self hn) ((inWindow_add_int θ n).2
      (hjk ▸ hθ.inWindow hj hδ.1.le))).1
  -- the segment of curves separates the points
  have hmeet : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j < 2 * g, ∀ l < 2 * g, ∀ θ φ : ℝ,
      (1 - t) • d.c j θ + t • c' j θ = (1 - t) • d.c l φ + t • c' l φ →
        loop g a j θ = loop g a l φ := by
    intro t htI j hj l hl' θ φ he'
    set c₁ : ℕ → ℝ → EuclideanSpace ℝ (Fin 3) := fun j θ => (1 - t) • d.c j θ + t • c' j θ
    have h2 : ∀ j θ (i : Fin 3), i ≠ 2 → c₁ j θ i = d.c j θ i := fun j θ i hi => by
      simp only [c₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hxy j θ i hi]
      ring
    have h3 : ∀ j θ, c₁ j θ 2 = d.c j θ 2 ∨ 0 < c₁ j θ 2 ∧ 0 < d.c j θ 2 := fun j θ => by
      simp only [c₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rcases hz j θ with e | ⟨p1, p2⟩
      · exact Or.inl (by rw [e]; ring)
      · refine Or.inr ⟨?_, p2⟩
        rcases eq_or_lt_of_le htI.2 with rfl | ht1
        · simpa using p1
        · nlinarith [mul_pos (sub_pos.2 ht1) p2, mul_nonneg htI.1 p1.le]
    refine loop_eq_of_levels (c := d.c) (c₁ := c₁) (η := 0) h.rail
      (fun j hj l hl i i' h0 => h.inj_X j hj l hl i i'
        (sub_eq_zero.1 (abs_nonpos_iff.1 (by simpa using h0))))
      h.inj_Y (fun j θ => by simp only [c₁, h.data.periodic_c j θ, hcp j θ])
      (fun j hj i θ hθ => by rw [h2 j θ 0 (by decide), (h.rail j hj).vertical i θ hθ]; simp)
      (fun j hj i => ((h.rail j hj).strictMonoOn_vertI
        ((h.data.smooth_c j).differentiable (by simp)) i).congr fun θ _ => by
          simp only [h2 j θ 1 (by decide)])
      (fun j hj i θ hθ => by rw [h2 j θ 1 (by decide)]; exact (h.rail j hj).horizontal i θ hθ)
      (fun j hj i => ((h.rail j hj).strictMonoOn_horI
        ((h.data.smooth_c j).differentiable (by simp)) i).congr fun θ _ => by
          simp only [h2 j θ 0 (by decide)])
      (fun j hj i θ hθ => Or.inr ?_) (fun j hj i θ hθ => ?_)
      (fun j hj l hl θ φ hθ hφ he'' => he.inj j hj l hl θ φ ?_) hj hl' he'
    · rcases h3 j θ with e | ⟨p1, -⟩
      · rw [e]
        rcases hl.vertical j hj i θ hθ with h0 | ⟨h0, hv⟩
        exacts [⟨h0.le, fun e => absurd e h0.ne'⟩, ⟨h0.ge, fun _ => Or.inr hv⟩]
      · exact ⟨p1.le, fun e => absurd e p1.ne'⟩
    · rcases h3 j θ with e | ⟨-, p2⟩ <;> rcases hl.horizontal j hj i θ hθ with h0 | ⟨h0, hv⟩
      · exact e ▸ ⟨h0.le, fun e => absurd e h0.ne⟩
      · exact e ▸ ⟨h0.le, fun _ => Or.inl hv⟩
      all_goals linarith
    · simpa only [c₁, hvert j hj θ hθ, hvert l hl φ hφ, ← add_smul, sub_add_cancel, one_smul]
        using he''
  have hwin : ∀ j θ, InWindow g a δ j θ →
      c' j θ = d.c j θ ∧ deriv (c' j) θ = deriv (d.c j) θ := fun j θ hθ =>
    hsame j θ fun hjk n hn => hw _ (Ioo_subset_Icc_self hn)
      ((inWindow_add_int θ n).2 (hjk ▸ hθ))
  obtain ⟨ν', h1, h2, h3, h4⟩ := exists_carried hr hδ h.data he (c' := c') hcs hcp
    (fun j hj θ hθ => hwin j θ (Or.inl ⟨hj, hθ⟩))
    (fun j hj θ hθ => hwin (j + 1) θ (Or.inr ⟨j, rfl, hj, hθ⟩))
    (fun j hj θ => by
      refine ⟨(hrail' j hj).deriv_ne_zero θ, ?_⟩
      have hv := (h.rail j hj).deriv_ne_zero θ
      by_cases hm : j = k ∧ ∃ n : ℤ, θ + n * (2 * π) ∈ Ioo e₀ e₁
      · obtain ⟨rfl, n, hn⟩ := hm
        have e1 : deriv (d.c j) θ = deriv (d.c j) (θ + n * (2 * π)) := by
          simpa using ((periodic_deriv (h.data.periodic_c j)).int_mul n θ).symm
        have h5 := hrl.deriv_vertical q _ (hI _ (Ioo_subset_Icc_self hn))
        refine ⟨vec 0 ((r j).Y q - (r j).Y (q - 1)) 0, ?_, ?_⟩
        · rw [inner_eq, e1]
          simpa using h5
        · rw [inner_eq, hdxy j θ 0 (by decide), hdxy j θ 1 (by decide), e1]
          simpa using h5.le
      · rw [(hsame j θ fun hj n hn => hm ⟨hj, n, hn⟩).2]
        exact ⟨deriv (d.c j) θ, real_inner_self_pos.2 hv, real_inner_self_nonneg⟩)
    (fun j hj l hl θ φ e => hmeet 1 (right_mem_Icc.2 zero_le_one) j hj l hl θ φ (by simpa using e))
    fun j hj l hl θ φ hne t htI e => hne (hmeet t ⟨htI.1.le, htI.2.le⟩ j hj l hl θ φ (by
      rw [← sub_eq_zero, ← e]
      simp only [smul_sub]
      abel))
  have hlev : IsLevelled g a { d with c := c', ν := ν' } r := by
    refine ⟨fun j hj i => ?_, fun j hj i θ hθ => ?_, fun j hj i θ hθ => ?_, hl.axis⟩
    · show c' j ((r j).τ i) 2 = 0
      rcases hz j ((r j).τ i) with e | ⟨-, p⟩
      · rw [e]; exact hl.joint j hj i
      · exact absurd (hl.joint j hj i) p.ne'
    · show 0 < c' j θ 2 ∨ c' j θ 2 = 0 ∧ _
      rcases hz j θ with e | ⟨p, -⟩
      · rw [e]; exact hl.vertical j hj i θ hθ
      · exact Or.inl p
    · show c' j θ 2 < 0 ∨ c' j θ 2 = 0 ∧ _
      rcases hz j θ with e | ⟨-, p⟩
      · rw [e]; exact hl.horizontal j hj i θ hθ
      · rcases hl.horizontal j hj i θ hθ with h0 | ⟨h0, -⟩ <;> linarith
  refine ⟨_, ht, ⟨{ h with data := h1, rail := hrail'
                           crossing := fun j hj l hl i i' θ hθ φ hφ e0 e1 => ?_ },
      hlev, h2, h3, fun j hj => ⟨rfl, hc'ne j hj, funext fun θ => h4 j θ (by rw [hc'ne j hj])⟩,
      fun θ hθ => h4 k θ (hsame k θ fun _ n hn => hθ n (Ioo_subset_Icc_self hn)).2,
      fun θ hθ hF => ?_⟩,
    hht0, fun θ hθ => ?_, fun θ => hxy k θ 1 (by decide)⟩
  · by_cases e2 : c' j θ 2 = c' l φ 2
    swap
    · exact Or.inr e2
    · exact Or.inl (hmeet 1 (right_mem_Icc.2 zero_le_one) j hj l hl θ φ
        (by simpa using ext_coord e0 e1 e2))
  · show (∀ i, _ → ν' k θ 0 ≠ 0) ∧ ∀ i, _ → ν' k θ 1 ≠ 0
    rw [h4 k θ (hsame k θ fun _ n hn => hθ n (Ioo_subset_Icc_self hn)).2]
    exact hF
  · have hx := hI θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    show c' k θ 2 = ht
    have hP : P θ = G θ := periodicPatch_eq ⟨hx.1.le, hx.2.trans hlt⟩
    rw [hc'k]
    simp only [hP, hG, PiLp.add_apply, vec_apply_two,
      plateau_eq_one hg.2.1 hg.2.2.1 hθ.1 hθ.2]
    ring

end Knot.SpineModel.Framing

end
