/-
The sheets of foams whose points are the trace of an isotopy.
-/
import Canon.Lemmas.FloerLinks.TraceBinding
import Canon.FoamCategories.Lasagna.MoveFoams

/-!
# Bindings of traces

Over the inside of a segment of a web the trace of an isotopy is a sheet, with the height and the
parameter of the segment as coordinates.  Three half-planes with a common line do not embed in the
plane by a map that keeps the heights: two of them would have points with one height and one
parameter.  So the bindings of a foam that has the points of a trace lie over the ends of the
segments.

## Main results

* `FloerLinks.Trace.three_pages_false`: three half-planes with a common line are no sheet.
* `FloerLinks.Trace.mem_points_of_isBindingPoint`: bindings lie over the ends of segments.
-/

open GlFoam GlFoam.Triangulation Set Filter Topology

namespace FloerLinks.Trace

/-- The square of parameters of three half-planes lies in a convex set with its corners. -/
theorem rectangle_subset {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {r : ℝ} (hr : 0 < r)
    (h : ∀ a ∈ ({-r, r} : Set ℝ), ∀ b ∈ ({0, r} : Set ℝ), (a, b) ∈ C) :
    Icc (-r) r ×ˢ Icc 0 r ⊆ C := by
  rw [← segment_eq_Icc (by linarith : -r ≤ r), ← segment_eq_Icc hr.le, ← convexHull_pair,
    ← convexHull_pair, ← convexHull_prod]
  exact convexHull_min (fun q hq => h q.1 hq.1 q.2 hq.2) hC

/-- Two functions near a common value on an interval with values on both sides take a value twice
for small parameters. -/
theorem exists_common_value {δ u₀ : ℝ} (hδ : 0 < δ) (f : Fin 2 → ℝ × ℝ → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (Icc (-δ) δ ×ˢ Icc 0 δ))
    (h₀ : ∀ i, (f i (-δ, 0) < u₀ ∧ u₀ < f i (δ, 0)) ∨ (f i (δ, 0) < u₀ ∧ u₀ < f i (-δ, 0))) :
    ∃ b ∈ Ioc 0 δ, ∃ a a', a ∈ Icc (-δ) δ ∧ a' ∈ Icc (-δ) δ ∧ f 0 (a, b) = f 1 (a', b) := by
  have hev : ∀ i, ∀ᶠ b in 𝓝[>] (0 : ℝ), ∃ a ∈ Icc (-δ) δ, f i (a, b) = u₀ := by
    intro i
    have lim : ∀ a ∈ Icc (-δ) δ,
        Tendsto (fun b => f i (a, b)) (𝓝[>] 0) (𝓝 (f i (a, 0))) := fun a ha => by
      refine (hf i (a, 0) ⟨ha, le_rfl, hδ.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT hδ] with b hb
        exact ⟨ha, hb.1.le, hb.2.le⟩
    have hm := lim (-δ) ⟨le_rfl, by linarith⟩
    have hp := lim δ ⟨by linarith, le_rfl⟩
    rcases h₀ i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · filter_upwards [hm.eventually (eventually_lt_nhds h1), hp.eventually (eventually_gt_nhds h2),
        Ioo_mem_nhdsGT hδ] with b b1 b2 hb
      exact intermediate_value_Icc (by linarith)
        ((hf i).comp (continuous_id.prodMk continuous_const).continuousOn
          fun a ha => ⟨ha, hb.1.le, hb.2.le⟩) ⟨b1.le, b2.le⟩
    · filter_upwards [hp.eventually (eventually_lt_nhds h1), hm.eventually (eventually_gt_nhds h2),
        Ioo_mem_nhdsGT hδ] with b b1 b2 hb
      exact intermediate_value_Icc' (by linarith)
        ((hf i).comp (continuous_id.prodMk continuous_const).continuousOn
          fun a ha => ⟨ha, hb.1.le, hb.2.le⟩) ⟨b1.le, b2.le⟩
  obtain ⟨b, ⟨a, ha, e⟩, ⟨a', ha', e'⟩, hb⟩ :=
    ((hev 0).and ((hev 1).and (Ioc_mem_nhdsGT hδ))).exists
  exact ⟨b, hb, a, a', ha, ha', e.trans e'.symm⟩

/-- **Three half-planes are no sheet.**  They have no coordinates made of the height and one
continuous function. -/
theorem three_pages_false {x D : Space} {v : Fin 3 → Space} {S : Set Space} {u : Space → ℝ}
    (hu : ContinuousOn u S) (hinj : InjOn (fun q => (u q, q.2)) S) {δ : ℝ} (hδ : 0 < δ)
    (hmem : ∀ i, ∀ a ∈ Icc (-δ) δ, ∀ b ∈ Icc 0 δ, x + (a • D + b • v i) ∈ S)
    (hsame : ∀ (i : Fin 3) (a b a' b' : ℝ), a • D + b • v i = a' • D + b' • v i → a = a' ∧ b = b')
    (hmeet : ∀ (i j : Fin 3), i ≠ j → ∀ a b a' b' : ℝ, 0 ≤ b → 0 ≤ b' →
      a • D + b • v i = a' • D + b' • v j → b = 0) : False := by
  have hδ' : (0 : ℝ) ∈ Icc (-δ) δ := ⟨by linarith, hδ.le⟩
  have hc : ∀ i, ContinuousOn (fun q : ℝ × ℝ => u (x + (q.1 • D + q.2 • v i)))
      (Icc (-δ) δ ×ˢ Icc 0 δ) := fun i =>
    hu.comp (by fun_prop) fun q hq => hmem i _ hq.1 _ hq.2
  have apart : ∀ (i j : Fin 3), i ≠ j → ∀ a ∈ Icc (-δ) δ, ∀ a' ∈ Icc (-δ) δ, ∀ b ∈ Ioc 0 δ,
      ∀ b' ∈ Icc 0 δ, (a • D + b • v i).2 = (a' • D + b' • v j).2 →
        u (x + (a • D + b • v i)) ≠ u (x + (a' • D + b' • v j)) := by
    intro i j hij a ha a' ha' b hb b' hb' h2 he
    have := hinj (hmem i a ha b ⟨hb.1.le, hb.2⟩) (hmem j a' ha' b' hb')
      (Prod.ext he (by simp only [Prod.snd_add] at h2 ⊢; rw [h2]))
    exact hb.1.ne' (hmeet i j hij a b a' b' hb.1.le hb'.1 (add_left_cancel this))
  by_cases hD : D.2 = 0
  · -- the line is horizontal
    have hline : ContinuousOn (fun a : ℝ => u (x + (a • D + (0 : ℝ) • v 0))) (Icc (-δ) δ) :=
      (hc 0).comp (continuous_id.prodMk continuous_const).continuousOn
        fun a ha => ⟨ha, le_rfl, hδ.le⟩
    have hli : InjOn (fun a : ℝ => u (x + (a • D + (0 : ℝ) • v 0))) (Icc (-δ) δ) :=
      fun a ha a' ha' he => (hsame 0 a 0 a' 0 (add_left_cancel (hinj (hmem 0 a ha 0 ⟨le_rfl, hδ.le⟩)
        (hmem 0 a' ha' 0 ⟨le_rfl, hδ.le⟩) (Prod.ext he (by simp [hD]))))).1
    have hstr := hline.strictMonoOn_of_injOn_Icc' (by linarith : -δ ≤ δ) hli
    have hsplit : (u (x + (-δ) • D) < u x ∧ u x < u (x + δ • D)) ∨
        (u (x + δ • D) < u x ∧ u x < u (x + (-δ) • D)) := by
      have m₁ : -δ ∈ Icc (-δ) δ := ⟨le_rfl, by linarith⟩
      have m₂ : δ ∈ Icc (-δ) δ := ⟨by linarith, le_rfl⟩
      rcases hstr with h | h
      · have a := h m₁ hδ' (by linarith)
        have b := h hδ' m₂ hδ
        simp only [zero_smul, add_zero] at a b
        exact Or.inl ⟨a, b⟩
      · have a := h m₁ hδ' (by linarith)
        have b := h hδ' m₂ hδ
        simp only [zero_smul, add_zero] at a b
        exact Or.inr ⟨b, a⟩
    -- no half-plane is horizontal
    have hv : ∀ i, (v i).2 ≠ 0 := by
      intro i hi
      have lim : Tendsto (fun b : ℝ => u (x + ((0 : ℝ) • D + b • v i))) (𝓝[>] 0) (𝓝 (u x)) := by
        have h₀ := (hc i (0, 0) ⟨hδ', le_rfl, hδ.le⟩).tendsto
        have hin : Tendsto (fun b : ℝ => ((0 : ℝ), b)) (𝓝[>] 0)
            (𝓝[Icc (-δ) δ ×ˢ Icc 0 δ] (0, 0)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · exact ((continuous_const.prodMk continuous_id).tendsto (0 : ℝ)).mono_left
              nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT hδ] with b hb
            exact ⟨hδ', hb.1.le, hb.2.le⟩
        have h := h₀.comp hin
        simp only [Function.comp_def, zero_smul, add_zero] at h
        simpa using h
      obtain ⟨b, hval, hb⟩ : ∃ b : ℝ, (∃ a ∈ Icc (-δ) δ, u (x + (a • D + (0 : ℝ) • v 0)) =
          u (x + ((0 : ℝ) • D + b • v i))) ∧ b ∈ Ioc 0 δ := by
        rcases hsplit with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
          filter_upwards [lim.eventually (eventually_gt_nhds h1),
            lim.eventually (eventually_lt_nhds h2), Ioc_mem_nhdsGT hδ] with b b1 b2 hb
          exact ⟨intermediate_value_Icc (by linarith : -δ ≤ δ) hline
            (by simp only [zero_smul, add_zero] at b1 b2 ⊢; exact ⟨b1.le, b2.le⟩), hb⟩
        · refine Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
          filter_upwards [lim.eventually (eventually_gt_nhds h1),
            lim.eventually (eventually_lt_nhds h2), Ioc_mem_nhdsGT hδ] with b b1 b2 hb
          exact ⟨intermediate_value_Icc' (by linarith : -δ ≤ δ) hline
            (by simp only [zero_smul, add_zero] at b1 b2 ⊢; exact ⟨b1.le, b2.le⟩), hb⟩
      obtain ⟨a, ha, he⟩ := hval
      have := hinj (hmem 0 a ha 0 ⟨le_rfl, hδ.le⟩) (hmem i 0 hδ' b ⟨hb.1.le, hb.2⟩)
        (Prod.ext he (by simp [hD, hi]))
      rcases eq_or_ne i 0 with rfl | hne
      · exact hb.1.ne' ((hsame 0 _ _ _ _ (add_left_cancel this)).2).symm
      · exact hb.1.ne' (hmeet i 0 hne 0 b a 0 hb.1.le le_rfl (add_left_cancel this).symm)
    obtain ⟨i, j, hij, hsign⟩ : ∃ i j : Fin 3, i ≠ j ∧ 0 < (v i).2 * (v j).2 := by
      rcases (hv 0).lt_or_gt with a | a <;> rcases (hv 1).lt_or_gt with b | b <;>
        rcases (hv 2).lt_or_gt with d | d
      all_goals first
        | exact ⟨0, 1, by decide, mul_pos_of_neg_of_neg a b⟩
        | exact ⟨0, 1, by decide, mul_pos a b⟩
        | exact ⟨0, 2, by decide, mul_pos_of_neg_of_neg a d⟩
        | exact ⟨0, 2, by decide, mul_pos a d⟩
        | exact ⟨1, 2, by decide, mul_pos_of_neg_of_neg b d⟩
        | exact ⟨1, 2, by decide, mul_pos b d⟩
    -- both are read at one height
    set ρ := (v i).2 / (v j).2 with hρ
    have hρ0 : 0 < ρ := by
      rw [hρ, show (v i).2 / (v j).2 = (v i).2 * (v j).2 / ((v j).2 * (v j).2) by
        rw [mul_div_mul_right _ _ (hv j)]]
      exact div_pos hsign (mul_self_pos.2 (hv j))
    set δ' := min δ (δ / ρ) with hδ'def
    have hd0 : 0 < δ' := lt_min hδ (div_pos hδ hρ0)
    have hρδ : ∀ b ∈ Icc 0 δ', b * ρ ∈ Icc 0 δ := fun b hb =>
      ⟨mul_nonneg hb.1 hρ0.le, (mul_le_mul_of_nonneg_right (hb.2.trans (min_le_right _ _))
        hρ0.le).trans (div_mul_cancel₀ _ hρ0.ne').le⟩
    have hmul : Icc (-δ') δ' ⊆ Icc (-δ) δ :=
      Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    obtain ⟨b, hb, a, a', ha, ha', he⟩ := exists_common_value hd0
      ![fun q : ℝ × ℝ => u (x + (q.1 • D + q.2 • v i)),
        fun q : ℝ × ℝ => u (x + (q.1 • D + (q.2 * ρ) • v j))]
      (by
        intro k
        fin_cases k
        · exact (hc i).mono (prod_mono hmul (Icc_subset_Icc le_rfl (min_le_left _ _)))
        · exact (hc j).comp (f := fun q : ℝ × ℝ => (q.1, q.2 * ρ)) (by fun_prop)
            fun q hq => ⟨hmul hq.1, hρδ _ hq.2⟩)
      (u₀ := u x) (by
        have m₁ : -δ' ∈ Icc (-δ) δ := hmul ⟨le_rfl, by linarith⟩
        have m₂ : δ' ∈ Icc (-δ) δ := hmul ⟨by linarith, le_rfl⟩
        intro k
        fin_cases k <;> rcases hstr with h | h <;>
        · have a := h m₁ hδ' (by linarith)
          have b := h hδ' m₂ hd0
          simp only [zero_smul, add_zero, neg_smul] at a b
          simp [a, b])
    refine apart i j hij a (hmul ha) a' (hmul ha') b ⟨hb.1, hb.2.trans (min_le_left _ _)⟩ (b * ρ)
      (hρδ b ⟨hb.1.le, hb.2⟩) ?_ he
    simp [hD, hρ]
    field_simp [hv j]
  · -- three rays at one height
    set M := 1 + ∑ i, |(v i).2 / D.2| with hM
    have hM1 : ∀ i, |(v i).2 / D.2| ≤ M ∧ 0 < M := fun i => by
      have := Finset.single_le_sum (f := fun i => |(v i).2 / D.2|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i)
      rw [hM]
      constructor <;> linarith [abs_nonneg ((v i).2 / D.2)]
    set δ' := min δ (δ / M) with hδ'def
    have hd0 : 0 < δ' := lt_min hδ (div_pos hδ (hM1 0).2)
    let g : Fin 3 → ℝ → ℝ := fun i b => u (x + ((-(b * ((v i).2 / D.2))) • D + b • v i))
    have hin : ∀ i, ∀ b ∈ Icc 0 δ',
        (-(b * ((v i).2 / D.2))) ∈ Icc (-δ) δ ∧ b ∈ Icc 0 δ := fun i b hb => by
      have h1 : |b * ((v i).2 / D.2)| ≤ δ := by
        rw [abs_mul, abs_of_nonneg hb.1]
        exact (mul_le_mul (hb.2.trans (min_le_right _ _)) (hM1 i).1 (abs_nonneg _)
          (div_pos hδ (hM1 i).2).le).trans (div_mul_cancel₀ _ (hM1 i).2.ne').le
      exact ⟨⟨by linarith [le_abs_self (b * ((v i).2 / D.2))],
        by linarith [neg_abs_le (b * ((v i).2 / D.2))]⟩, hb.1, hb.2.trans (min_le_left _ _)⟩
    have gc : ∀ i, ContinuousOn (g i) (Icc 0 δ') := fun i =>
      (hc i).comp (f := fun b : ℝ => (-(b * ((v i).2 / D.2)), b)) (by fun_prop)
        fun b hb => ⟨(hin i b hb).1, (hin i b hb).2⟩
    have g0 : ∀ i, g i 0 = u x := fun i => by simp [g]
    have gh : ∀ i b, ((-(b * ((v i).2 / D.2))) • D + b • v i).2 = 0 := fun i b => by
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
    have gne : ∀ i, ∀ b ∈ Ioc 0 δ', g i b ≠ u x := fun i b hb e => by
      have h0 := hinj (hmem i _ (hin i b ⟨hb.1.le, hb.2⟩).1 b (hin i b ⟨hb.1.le, hb.2⟩).2)
        (hmem i 0 hδ' 0 ⟨le_rfl, hδ.le⟩)
        (Prod.ext (by simpa [g] using e) (by simp only [Prod.snd_add, gh]; simp))
      exact hb.1.ne' (hsame i _ _ _ _ (add_left_cancel h0)).2
    have gd : ∀ i j, i ≠ j → ∀ b ∈ Ioc 0 δ', ∀ b' ∈ Icc 0 δ', g i b ≠ g j b' :=
      fun i j hij b hb b' hb' => apart i j hij _ (hin i b ⟨hb.1.le, hb.2⟩).1 _ (hin j b' hb').1 b
        ⟨hb.1, hb.2.trans (min_le_left _ _)⟩ b' (hin j b' hb').2 (by rw [gh, gh])
    have hd : δ' ∈ Ioc 0 δ' := ⟨hd0, le_rfl⟩
    obtain ⟨i, j, hij, hsign⟩ : ∃ i j : Fin 3, i ≠ j ∧
        0 < (g i δ' - u x) * (g j δ' - u x) := by
      have ne : ∀ i, g i δ' - u x ≠ 0 := fun i => sub_ne_zero.2 (gne i δ' hd)
      rcases (ne 0).lt_or_gt with a | a <;> rcases (ne 1).lt_or_gt with b | b <;>
        rcases (ne 2).lt_or_gt with d | d
      all_goals first
        | exact ⟨0, 1, by decide, mul_pos_of_neg_of_neg a b⟩
        | exact ⟨0, 1, by decide, mul_pos a b⟩
        | exact ⟨0, 2, by decide, mul_pos_of_neg_of_neg a d⟩
        | exact ⟨0, 2, by decide, mul_pos a d⟩
        | exact ⟨1, 2, by decide, mul_pos_of_neg_of_neg b d⟩
        | exact ⟨1, 2, by decide, mul_pos b d⟩
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsign with ⟨hi, hj⟩ | ⟨hi, hj⟩
    · rcases le_total (g i δ') (g j δ') with hle | hle
      · obtain ⟨b, hb, e⟩ := intermediate_value_Icc hd0.le (gc j)
          ⟨by rw [g0]; linarith, hle⟩
        exact gd i j hij δ' hd b hb e.symm
      · obtain ⟨b, hb, e⟩ := intermediate_value_Icc hd0.le (gc i)
          ⟨by rw [g0]; linarith, hle⟩
        exact gd j i hij.symm δ' hd b hb e.symm
    · rcases le_total (g i δ') (g j δ') with hle | hle
      · obtain ⟨b, hb, e⟩ := intermediate_value_Icc' hd0.le (gc i)
          ⟨hle, by rw [g0]; linarith⟩
        exact gd j i hij.symm δ' hd b hb e.symm
      · obtain ⟨b, hb, e⟩ := intermediate_value_Icc' hd0.le (gc j)
          ⟨hle, by rw [g0]; linarith⟩
        exact gd i j hij δ' hd b hb e.symm

variable (ψ : FoamCat.PlaneIsotopy)

/-- The point of the trace over a point of the plane at a height. -/
def tracePoint (q : (ℝ × ℝ) × ℝ) : Space :=
  (ψ.toFun q.2 q.1, q.2)

theorem continuous_tracePoint : Continuous (tracePoint ψ) :=
  (ψ.2.1.comp (continuous_snd.prodMk continuous_fst)).prodMk continuous_snd

theorem tracePoint_injective : Function.Injective (tracePoint ψ) := by
  rintro ⟨p, z⟩ ⟨p', z'⟩ h
  obtain ⟨h₁, rfl⟩ := Prod.mk.inj h
  exact Prod.ext ((ψ.toFun z).injective h₁) rfl

variable {ψ} {Γ : PlaneWeb}

/-- Over a segment the trace has continuous coordinates: the parameter and the height. -/
theorem exists_coordinate (e : Fin Γ.numEdges) :
    ∃ u : Space → ℝ, ContinuousOn u
        (tracePoint ψ '' (segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1)) ∧
      InjOn (fun q => (u q, q.2))
        (tracePoint ψ '' (segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1)) := by
  classical
  set K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let Φ : ℝ × ℝ → Space := fun q =>
    tracePoint ψ (Γ.tail e + q.1 • (Γ.head e - Γ.tail e), q.2)
  have hΦ : Continuous Φ := (continuous_tracePoint ψ).comp (by fun_prop)
  have hinj : Function.Injective Φ := fun q q' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (tracePoint_injective ψ h)
    exact Prod.ext (smul_left_injective ℝ (sub_ne_zero.2 (Γ.tail_ne_head e).symm)
      (add_left_cancel h₁)) h₂
  have himg : tracePoint ψ '' (segment ℝ (Γ.tail e) (Γ.head e) ×ˢ Icc (0 : ℝ) 1) = Φ '' K := by
    rw [segment_eq_image']
    ext y
    constructor
    · rintro ⟨⟨_, z⟩, ⟨⟨θ, hθ, rfl⟩, hz⟩, rfl⟩
      exact ⟨(θ, z), ⟨hθ, hz⟩, rfl⟩
    · rintro ⟨⟨θ, z⟩, ⟨hθ, hz⟩, rfl⟩
      exact ⟨_, ⟨⟨θ, hθ, rfl⟩, hz⟩, rfl⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have emb := ((hΦ.comp continuous_subtype_val).isClosedEmbedding
    (f := fun q : K => Φ q) (hinj.comp Subtype.val_injective)).isEmbedding
  let ι := emb.toHomeomorph
  rw [himg]
  have hr : ∀ q ∈ Φ '' K, q ∈ range fun q : K => Φ q := fun _ ⟨a, ha, e⟩ => ⟨⟨a, ha⟩, e⟩
  refine ⟨fun q => if h : q ∈ range (fun q : K => Φ q) then (ι.symm ⟨q, h⟩).1.1 else 0, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_fst.comp (continuous_subtype_val.comp (ι.symm.continuous.comp
      (continuous_subtype_val.subtype_mk fun q => hr q.1 q.2))))).congr fun q => ?_
    simp only [Function.comp_apply, Set.domRestrict_apply]
    rw [dif_pos (hr q.1 q.2)]
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    have back : ∀ c (hc : c ∈ K), ι.symm ⟨Φ c, ⟨c, hc⟩, rfl⟩ = ⟨c, hc⟩ := fun c hc =>
      ι.symm_apply_apply ⟨c, hc⟩
    simp only [dif_pos (hr _ (mem_image_of_mem _ ha)), dif_pos (hr _ (mem_image_of_mem _ hb)),
      back a ha, back b hb] at h₁
    exact congrArg Φ (Prod.ext h₁ h₂)

variable {Γ' : PlaneWeb} {W : FoamBetween Γ Γ'}

/-- **Bindings lie over ends.**  A binding point of a foam with the points of a trace lies over an
end of a segment. -/
theorem mem_points_of_isBindingPoint
    (hW : polyhedron W.vertex = tracePoint ψ '' (FoamCat.webSupport Γ ×ˢ Icc (0 : ℝ) 1))
    {p : ℝ × ℝ} (hp : p ∈ FoamCat.webSupport Γ) {z : ℝ}
    (hb : IsBindingPoint W.vertex (tracePoint ψ (p, z))) : p ∈ Γ.points := by
  by_contra hend
  obtain ⟨s, θ, hθ, hx, hs⟩ := hb
  have h := IsSpatial.of_isEmbedded W.embedded
  obtain ⟨e, he⟩ := mem_iUnion.1 hp
  set x := tail W.vertex s + θ • (head W.vertex s - tail W.vertex s)
  set D := head W.vertex s - tail W.vertex s
  -- near the point the foam lies over that segment
  let R : Set Space := ⋃ e' ∈ {e' | e' ≠ e},
    tracePoint ψ '' (segment ℝ (Γ.tail e') (Γ.head e') ×ˢ Icc (0 : ℝ) 1)
  have hR : IsClosed R := (Set.toFinite _).isClosed_biUnion fun e' _ => by
    rw [segment_eq_image']
    exact ((((isCompact_Icc).image (by fun_prop)).prod isCompact_Icc).image
      (continuous_tracePoint ψ)).isClosed
  have hxR : x ∉ R := by
    rintro hm
    obtain ⟨e', hne, ⟨p', z'⟩, ⟨hp', -⟩, hpz⟩ := mem_iUnion₂.1 hm
    obtain ⟨rfl, -⟩ := Prod.mk.inj (tracePoint_injective ψ (hpz.trans hx))
    have := (Γ.meet e' e hne ⟨hp', he⟩).2
    refine hend ?_
    rw [PlaneWeb.points]
    rcases this with r | r
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨e, Finset.mem_univ _, r.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_univ _, r.symm⟩)
  have hev : ∀ᶠ y in 𝓝 x, y ∉ R := hR.isOpen_compl.eventually_mem hxR
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  let eq := (Finset.equivFinOfCardEq (hs : (sidesAlong W.vertex s).card = 3)).symm
  let v : Fin 3 → Space := fun i => apexFrom W.vertex x (eq i).1
  have hside : ∀ i, (eq i).1 ∈ sidesAlong W.vertex s := fun i => (eq i).2
  have hsmall : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (-r) r ×ˢ Icc 0 r,
      x + (q.1 • D + q.2 • v i) ∈ convexHull ℝ (range (W.vertex (eq i).1.1)) := by
    intro i
    have corner : ∀ a b : ℝ, 0 ≤ b → ∀ᶠ r in 𝓝[>] (0 : ℝ),
        x + r • (a • D + b • v i) ∈ convexHull ℝ (range (W.vertex (eq i).1.1)) := by
      intro a b hb
      obtain ⟨ω, hω1, hω, hpos, hωe⟩ := IsSpatial.eventually_step_eq (hside i) hθ a (b := b)
      filter_upwards [hpos, self_mem_nhdsWithin] with r hr hr0
      refine (mem_hull_iff _ _).2 ⟨ω r, fun j => ?_, hω1 r, hωe r⟩
      have : ∀ j k : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by decide
      rcases this j (eq i).1.2 with rfl | rfl | rfl
      · exact hr.1.le
      · exact hr.2.le
      · rw [hω r]; exact mul_nonneg (le_of_lt hr0) hb
    filter_upwards [corner (-1) 0 le_rfl, corner (-1) 1 zero_le_one, corner 1 0 le_rfl,
      corner 1 1 zero_le_one, self_mem_nhdsWithin] with r c₁ c₂ c₃ c₄ hr
    refine rectangle_subset (C := {q : ℝ × ℝ | x + (q.1 • D + q.2 • v i) ∈
      convexHull ℝ (range (W.vertex (eq i).1.1))}) ?_ hr ?_
    · refine fun q hq q' hq' a b ha hb hab => ?_
      have := convex_convexHull ℝ (range (W.vertex (eq i).1.1)) hq hq' ha hb hab
      rw [mem_ofPred_eq]
      convert this using 1
      simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [← sub_eq_zero]
      have : a + b - 1 = 0 := by linarith
      linear_combination (norm := module) -this • x
    · rintro a (rfl | rfl) b (rfl | rfl) <;> rw [mem_ofPred_eq]
      exacts [by convert c₁ using 2; module, by convert c₂ using 2; module,
        by convert c₃ using 2; module, by convert c₄ using 2; module]
  have hnorm : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (-r) r ×ˢ Icc 0 r,
      dist (x + (q.1 • D + q.2 • v i)) x < δ₀ := by
    intro i
    have hc : Tendsto (fun q : ℝ × ℝ => x + (q.1 • D + q.2 • v i)) (𝓝 (0, 0)) (𝓝 x) := by
      have h : Continuous (fun q : ℝ × ℝ => x + (q.1 • D + q.2 • v i)) := by fun_prop
      simpa using h.tendsto (0, 0)
    obtain ⟨ε, hε, hq⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (Metric.ball_mem_nhds x hδ₀))
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr q hq'
    refine hq ?_
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt ((abs_le.2 hq'.1).trans_lt hr.2)
      ((abs_le.2 ⟨by linarith [hq'.2.1, hr.1], hq'.2.2⟩).trans_lt hr.2)
  obtain ⟨δ, hδ, hδpos⟩ :=
    (((eventually_all.2 hsmall).and (eventually_all.2 hnorm)).and self_mem_nhdsWithin).exists
  obtain ⟨u, hu, hinj⟩ := exists_coordinate (ψ := ψ) e
  refine three_pages_false (x := x) (D := D) (v := v) hu hinj hδpos (fun i a ha b hb => ?_)
    (fun i a b a' b' heq => ?_) fun i j hij a b a' b' hb hb' heq => ?_
  · have hm : x + (a • D + b • v i) ∈ polyhedron W.vertex :=
      mem_iUnion.2 ⟨_, hδ.1 i (a, b) ⟨ha, hb⟩⟩
    have hnR := hball (hδ.2 i (a, b) ⟨ha, hb⟩)
    rw [hW] at hm
    obtain ⟨⟨p', z'⟩, ⟨hp', hz'⟩, hy⟩ := hm
    obtain ⟨e', he'⟩ := mem_iUnion.1 hp'
    obtain rfl : e' = e := by
      by_contra hne
      exact hnR (mem_iUnion₂.2 ⟨e', hne, (p', z'), ⟨he', hz'⟩, hy⟩)
    exact ⟨(p', z'), ⟨he', hz'⟩, hy⟩
  · obtain ⟨ω, hω1, hω, -, hωe⟩ := IsSpatial.eventually_step_eq (hside i) hθ a (b := b)
    obtain ⟨ω', hω1', hω', -, hωe'⟩ := IsSpatial.eventually_step_eq (hside i) hθ a' (b := b')
    have key := h.weights_unique _ (hω1 1) (hω1' 1)
      ((hωe 1).trans (by rw [heq]; exact (hωe' 1).symm))
    have hb : b = b' := by
      have := congrFun key ((eq i).1.2 + 2)
      rwa [hω, hω', one_mul, one_mul] at this
    subst hb
    refine ⟨smul_left_injective ℝ (h.edge_ne_zero s) (add_right_cancel heq), rfl⟩
  · exact h.halfPlanes_meet (hside i) (hside j)
      (fun e => hij (eq.injective (Subtype.ext e))) hθ hb hb' heq

end FloerLinks.Trace
