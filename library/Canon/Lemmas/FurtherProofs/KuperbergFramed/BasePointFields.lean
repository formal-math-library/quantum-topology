/-
The vector fields near the base point of a disc.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.FieldHomotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SideFields

/-!
# Vector fields near the base point of a disc

A homotopy of vectors without zeros on a handlebody extends over the discs and the ball which is
left when it is cut along them if it avoids a suitable field near the boundary. Near the base points
of the rims the homotopy is normal to the surface, as the field is elsewhere. There the two are
changed, on both sides of the disc.

## Main result

* `FurtherProofs.KuperbergFramed.exists_basePoint_fields`: the fields near the base point.
-/

open Set Metric Filter
open scoped Topology unitInterval

namespace FurtherProofs.KuperbergFramed

/-- **The fields near the base point of a disc**, in coordinates: the surface is the plane `y = 0`
of the points `(x, y, s)`, the disc the half plane `s = 0`, `0 < y`; the first coordinate of a
vector is the one along the normal of the surface. The homotopy `b` and the field `V` are changed
near the origin such that `b` is nowhere a non-negative multiple of `V`. -/
theorem exists_basePoint_fields {r : ℝ} (hr : 0 < r) {U : Set (ℝ × ℝ × ℝ)}
    (hU : U = {x ∈ ball 0 r | 0 < x.2.1 ∧ x.2.2 ≠ 0})
    {b V : I × (ℝ × ℝ × ℝ) → ℝ × ℂ} (hb : ContinuousOn b (univ ×ˢ ball 0 r))
    (hb1 : ∀ t, ∀ x ∈ ball 0 r, 0 < (b (t, x)).1) (hb0 : ∀ t, (b (t, 0)).2 = 0)
    (hbS : ∀ t, ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) r, x.2.1 = 0 → x ≠ 0 → (b (t, x)).2 ≠ 0)
    (hbc : ∀ t, ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) r, x.2.1 = 0 → x.2.2 = 0 → x ≠ 0 → (b (t, x)).2.re ≠ 0)
    (hV : ContinuousOn V (univ ×ˢ U)) {C : ℝ} (hC : 0 < C)
    (hV1 : ∀ t, ∀ x ∈ U, C⁻¹ ≤ ‖V (t, x)‖ ∧ ‖V (t, x)‖ ≤ C)
    (hVs : ∀ η > 0, ∀ᶠ x in 𝓝 0, x ∈ U → ∀ t, -η * |x.2.2| ≤ x.2.2 * (V (t, x)).2.im)
    (hVS : ∀ t, ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) r, x.2.1 = 0 → x ≠ 0 →
      Tendsto V (𝓝[univ ×ˢ U] (t, x)) (𝓝 (1, 0)))
    (hVD : ∀ t, ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) r, 0 < x.2.1 → x.2.2 = 0 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ∃ v, Tendsto V (𝓝[{q | q.2 ∈ U ∧ 0 < ε * q.2.2.2}] (t, x)) (𝓝 v) ∧ 0 < ε * v.2.im ∧
        (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, x) ≠ c • v))
    (h01 : ∀ t, t = 0 ∨ t = 1 → ∀ x ∈ U, ∀ c d : ℝ, 0 ≤ c → 0 ≤ d * x.2.2 →
      b (t, x) ≠ c • V (t, x) + (0, (d : ℂ) * Complex.I)) :
    ∃ b' V' : I × (ℝ × ℝ × ℝ) → ℝ × ℂ,
      (∀ t, ∀ x ∉ ball 0 (r / 2), b' (t, x) = b (t, x) ∧ V' (t, x) = V (t, x)) ∧
      (∀ t, t = 0 ∨ t = 1 → ∀ x, b' (t, x) = b (t, x)) ∧
      ContinuousOn b' (univ ×ˢ ball 0 r) ∧ ContinuousOn V' (univ ×ˢ U) ∧
      (∀ t, ∀ x ∈ U, V' (t, x) ≠ 0) ∧
      (∀ t, t = 0 ∨ t = 1 → ∀ x ∈ U, ∀ c : ℝ, 0 ≤ c → b' (t, x) ≠ c • V' (t, x)) ∧
      (∀ t, ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) r, x.2.1 ≤ 0 → b' (t, x) ≠ 0 ∧
        ∀ᶠ q in 𝓝 (b' (t, x)) ×ˢ 𝓝 (t, x), q.2.2 ∈ U → ∀ c : ℝ, 0 ≤ c → q.1 ≠ c • V' q.2) ∧
      ∀ t, ∀ x ∈ ball (0 : ℝ × ℝ × ℝ) r, 0 < x.2.1 → x.2.2 = 0 → ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
        ∃ v, Tendsto V' (𝓝[{q | q.2 ∈ U ∧ 0 < ε * q.2.2.2}] (t, x)) (𝓝 v) ∧ 0 < ε * v.2.im ∧
          (t = 0 ∨ t = 1 → ∀ c : ℝ, 0 ≤ c → b (t, x) ≠ c • v) := by
  have hη : 0 < min (1 / 4) (C⁻¹ / 2) := lt_min (by norm_num) (by positivity)
  obtain ⟨ρ₀, hρ₀, hVρ⟩ := Metric.eventually_nhds_iff_ball.1 (hVs _ hη)
  have hρ : 0 < min ρ₀ (r / 2) / 2 := half_pos (lt_min hρ₀ (half_pos hr))
  have hρ' := half_lt_self (lt_min hρ₀ (half_pos hr))
  set ρ := min ρ₀ (r / 2) / 2
  have hρ1 : ρ < ρ₀ := hρ'.trans_le (min_le_left _ _)
  have hρ2 : ρ < r / 2 := hρ'.trans_le (min_le_right _ _)
  have hOU : ∀ {ε : ℝ} {x}, x ∈ openSide r ε → x ∈ U := fun {ε x} hx => by
    subst hU
    refine ⟨hx.1, hx.2.1, fun h => ?_⟩
    have := hx.2.2
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  have hUO : ∀ x ∈ U, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ x ∈ openSide r ε := fun x hx => by
    subst hU
    rcases lt_or_gt_of_ne hx.2.2 with h | h
    · exact ⟨-1, .inr rfl, hx.1, hx.2.1, by linarith⟩
    · exact ⟨1, .inl rfl, hx.1, hx.2.1, by linarith⟩
  have hset : ∀ ε : ℝ, {q : I × (ℝ × ℝ × ℝ) | q.2 ∈ U ∧ 0 < ε * q.2.2.2} =
      univ ×ˢ openSide r ε := fun ε => by
    ext q
    refine ⟨fun hq => ⟨mem_univ _, ?_⟩, fun hq => ⟨hOU hq.2, hq.2.2.2⟩⟩
    rw [hU] at hq
    exact ⟨hq.1.1, hq.1.2.1, hq.2⟩
  have key : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → _ := fun ε hε =>
    exists_side_fields (r := r) hρ (by linarith) (min_le_left (1 / 4) (C⁻¹ / 2))
      ((min_le_right _ _).trans_lt (half_lt_self (inv_pos.2 hC))) (inv_pos.2 hC) hε
      (b := b) (V := V) (C := C) (hb.mono (prod_mono_right fun x hx => hx.1))
      (fun t x hx => hb1 t x hx.1) hb0
      (fun t x hx => hbS t x hx.1) (fun t x hx => hbc t x hx.1)
      (hV.mono (prod_mono_right fun x => hOU)) (fun t x hx => (hV1 t x (hOU hx)).1)
      (fun t x hx => (hV1 t x (hOU hx)).2) (fun t x hx h1 => by
        have h2 := hVρ x (mem_ball_zero_iff.2 (h1.trans hρ1)) (hOU hx) t
        have h3 := hx.2.2
        rcases hε with rfl | rfl
        · rw [one_mul] at h3
          rw [abs_of_pos h3] at h2
          rw [one_mul]
          nlinarith
        · rw [neg_one_mul, neg_pos] at h3
          rw [abs_of_neg h3] at h2
          nlinarith)
      (fun t x hx h1 h0 => (hVS t x hx.1 h1 h0).mono_left
        (nhdsWithin_mono _ (prod_mono_right fun x => hOU)))
      (fun t x hx h1 h2 => hset ε ▸ hVD t x hx.1 h1 h2 ε hε)
      fun t ht x hx c d hc hd => h01 t ht x (hOU hx) c d hc (by
        have h1 : d * x.2.2 = (ε * d) * (ε * x.2.2) := by
          rcases hε with rfl | rfl <;> ring
        rw [h1]
        exact mul_nonneg hd hx.2.2.le)
  choose! G D hG hD hGV hG0 hGt hGS hGD hGO hD0 using key
  have hOC : ∀ ε : ℝ, openSide r ε ⊆ closedSide r ε \ {0} := fun ε x hx =>
    ⟨openSide_subset hx, fun h => by
      have := hx.2.1
      rw [mem_singleton_iff.1 h] at this
      exact lt_irrefl _ this⟩
  have hdis : ∀ {x}, x ∈ openSide r (-1) → x ∉ openSide r 1 := fun {x} h h' => by
    linarith [h.2.2, h'.2.2]
  classical
  let V' : I × (ℝ × ℝ × ℝ) → ℝ × ℂ := fun q =>
    if q.2 ∈ openSide r 1 then G 1 q else if q.2 ∈ openSide r (-1) then G (-1) q else V q
  have hV' : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ q : I × (ℝ × ℝ × ℝ), q.2 ∈ openSide r ε →
      V' q = G ε q := by
    rintro ε (rfl | rfl) q hq
    · exact if_pos hq
    · exact (if_neg (hdis hq)).trans (if_pos hq)
  let d : I × (ℝ × ℝ × ℝ) → ℂ := fun q =>
    max 0 (1 - |q.2.2.1| / ρ) • (b q).1 • (D 1 (q.1, ⟨q.2.1, q.2.2.2⟩) +
      D (-1) (q.1, ⟨q.2.1, q.2.2.2⟩))
  have hd0 : ∀ t x, t = 0 ∨ t = 1 ∨ ρ < ‖x‖ ∨ x.2.2 = 0 → d (t, x) = 0 := fun t x h => by
    have h1 : ρ < |x.2.1| ∨ t = 0 ∨ t = 1 ∨ ρ < |x.1| ∨ ρ < |x.2.2| ∨ x.2.2 = 0 := by
      rcases h with h | h | h | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · simp only [Prod.norm_def, lt_max_iff, Real.norm_eq_abs] at h
        tauto
      · exact .inr (.inr (.inr (.inr (.inr h))))
    rcases h1 with h1 | h1
    · have : max 0 (1 - |x.2.1| / ρ) = 0 :=
        max_eq_left (sub_nonpos.2 ((one_le_div hρ).2 h1.le))
      simp only [d, this, zero_smul]
    · have : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → D ε (t, ⟨x.1, x.2.2⟩) = 0 := fun ε hε => by
        refine hD0 ε hε t _ ?_
        rcases h1 with h1 | h1 | h1 | h1 | h1
        · exact .inl h1
        · exact .inr (.inl h1)
        · exact .inr (.inr (.inl h1))
        · exact .inr (.inr (.inr (.inl h1)))
        · exact .inr (.inr (.inr (.inr (by simp [h1]))))
      simp only [d, this 1 (.inl rfl), this (-1) (.inr rfl), add_zero, smul_zero]
  refine ⟨fun q => b q + (0, d q), V', fun t x hx => ?_, fun t ht x => ?_, ?_, fun q hq => ?_,
    fun t x hx => ?_, fun t ht x hx c hc => ?_, fun t x hx h1 => ?_, fun t x hx h1 h2 ε hε => ?_⟩
  · rw [mem_ball_zero_iff, not_lt] at hx
    refine ⟨by simp [hd0 t x (.inr (.inr (.inl (hρ2.trans_le hx))))], ?_⟩
    by_cases h1 : x ∈ openSide r 1
    · rw [hV' 1 (.inl rfl) _ h1, hGV 1 (.inl rfl) t x h1 (hρ2.le.trans hx)]
    · by_cases h2 : x ∈ openSide r (-1)
      · rw [hV' (-1) (.inr rfl) _ h2, hGV (-1) (.inr rfl) t x h2 (hρ2.le.trans hx)]
      · exact (if_neg h1).trans (if_neg h2)
  · simp [hd0 t x (by tauto)]
  · refine hb.add (continuousOn_const.prodMk (ContinuousOn.smul
      (f := fun q : I × (ℝ × ℝ × ℝ) => max 0 (1 - |q.2.2.1| / ρ)) (by fun_prop)
      (ContinuousOn.smul (f := fun q => (b q).1) hb.fst ?_)))
    · have h1 : Continuous fun q : I × (ℝ × ℝ × ℝ) => (q.1, (⟨q.2.1, q.2.2.2⟩ : ℂ)) :=
        continuous_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_snd.fst.prodMk continuous_snd.snd.snd))
      exact (((hD 1 (.inl rfl)).comp h1).add ((hD (-1) (.inr rfl)).comp h1)).continuousOn
  · obtain ⟨ε, hε, hx⟩ := hUO _ hq.2
    have h1 : univ ×ˢ openSide r ε ∈ 𝓝 q :=
      (isOpen_univ.prod (isOpen_openSide r ε)).mem_nhds ⟨mem_univ _, hx⟩
    refine ContinuousAt.continuousWithinAt (((hG ε hε).continuousAt (mem_of_superset h1
      (prod_mono_right (hOC ε)))).congr ?_)
    filter_upwards [h1] with q hq using (hV' ε hε q hq.2).symm
  · obtain ⟨ε, hε, hx⟩ := hUO x hx
    rw [hV' ε hε _ hx]
    exact hG0 ε hε t x hx
  · obtain ⟨ε, hε, hx⟩ := hUO x hx
    have h1 := hOC ε hx
    rw [hV' ε hε (t, x) hx]
    have h2 : (fun q => b q + (0, d q)) (t, x) = b (t, x) := by simp [hd0 t x (by tauto)]
    rw [h2]
    exact hGt ε hε t ht x h1.1 h1.2 c hc
  · refine ⟨fun h => ?_, ?_⟩
    · have := congrArg Prod.fst h
      simp only [Prod.fst_add, add_zero, Prod.fst_zero] at this
      exact (hb1 t x hx).ne' this
    suffices h : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∀ᶠ q in 𝓝 (b (t, x) + (0, d (t, x))) ×ˢ 𝓝 (t, x),
        q.2.2 ∈ openSide r ε → ∀ c : ℝ, 0 ≤ c → q.1 ≠ c • G ε q.2 by
      filter_upwards [h 1 (.inl rfl), h (-1) (.inr rfl)] with q h2 h3 hq c hc
      obtain ⟨ε, hε, hq⟩ := hUO _ hq
      rw [hV' ε hε _ hq]
      rcases hε with rfl | rfl
      exacts [h2 hq c hc, h3 hq c hc]
    intro ε hε
    have hcl : IsClosed {x : ℝ × ℝ × ℝ | 0 ≤ x.2.1 ∧ 0 ≤ ε * x.2.2} :=
      (isClosed_le continuous_const continuous_snd.fst).inter
        (isClosed_le continuous_const (continuous_const.mul continuous_snd.snd))
    by_cases h2 : 0 ≤ x.2.1 ∧ 0 ≤ ε * x.2.2
    · by_cases h0 : x = 0
      · subst h0
        rw [hd0 t 0 (by simp), Prod.mk_zero_zero, add_zero]
        exact hGO ε hε t
      · have h3 : x ∈ closedSide r ε := ⟨hx, h2⟩
        have h4 := le_antisymm h1 h2.1
        obtain ⟨h5, h6⟩ := hGS ε hε t x h3 h4 h0
        have h7 : d (t, x) = (b (t, x)).1 • D ε (t, ⟨x.1, x.2.2⟩) := by
          have e1 : max 0 (1 - |x.2.1| / ρ) = 1 := by simp [h4]
          have e2 : D (-ε) (t, ⟨x.1, x.2.2⟩) = 0 :=
            hD0 _ (by rcases hε with rfl | rfl <;> simp) t _
              (.inr (.inr (.inr (.inr (by simpa using h2.2)))))
          simp only [d, e1, one_smul]
          rcases hε with rfl | rfl
          · rw [e2, add_zero]
          · rw [neg_neg] at e2
            rw [e2, zero_add]
        rw [h7]
        have h8 : Tendsto (G ε) (𝓝[univ ×ˢ (closedSide r ε \ {0})] (t, x)) (𝓝 (G ε (t, x))) :=
          hG ε hε (t, x) ⟨mem_univ _, h3, h0⟩
        have h9 := tendsto_snd (f := 𝓝 (b (t, x) + (0, (b (t, x)).1 • D ε (t, ⟨x.1, x.2.2⟩))))
          (g := 𝓝[univ ×ˢ (closedSide r ε \ {0})] (t, x))
        have h10 := (((h8.comp h9).norm.smul tendsto_fst).sub
          (tendsto_fst.norm.smul (h8.comp h9))).eventually_ne ((forall_ne_smul_iff h5).1 h6)
        obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 h10
        obtain ⟨B', hB', hBB⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hB
        filter_upwards [prod_mem_prod hA hB'] with w hw hw'
        have h11 : ‖G ε w.2‖ • w.1 - ‖w.1‖ • G ε w.2 ≠ 0 :=
          hAB ⟨hw.1, hBB ⟨hw.2, mem_univ _, hOC ε hw'⟩⟩
        exact (forall_ne_smul_iff (hG0 ε hε _ _ hw')).2 h11
    · have h3 : ∀ᶠ q : I × (ℝ × ℝ × ℝ) in 𝓝 (t, x), ¬ (0 ≤ q.2.2.1 ∧ 0 ≤ ε * q.2.2.2) :=
        (hcl.isOpen_compl.preimage continuous_snd).mem_nhds h2
      filter_upwards [h3.prod_inr _] with q hq hq'
      exact absurd ⟨hq'.2.1.le, hq'.2.2.le⟩ hq
  · have h3 : x ∈ closedSide r ε := ⟨hx, h1.le, by simp [h2]⟩
    have h0 : x ≠ 0 := fun h => by
      rw [h] at h1
      exact lt_irrefl _ h1
    refine ⟨G ε (t, x), ?_, hGD ε hε t x h3 h1 h2, fun ht => hGt ε hε t ht x h3 h0⟩
    rw [hset]
    refine ((hG ε hε (t, x) ⟨mem_univ _, h3, h0⟩).mono_left
      (nhdsWithin_mono _ (prod_mono_right (hOC ε)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using (hV' ε hε q hq.2).symm

end FurtherProofs.KuperbergFramed
