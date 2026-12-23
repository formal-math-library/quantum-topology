/-
The frontier of a compact set transverse to a flow becomes a smooth level along the orbits.
-/
import Canon.Lemmas.FurtherProofs.Exterior.FlowAverage
import Canon.Lemmas.FurtherProofs.Exterior.TransverseCollar
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smoothing a frontier along a transverse flow

If a flow crosses the frontier of a compact set `A` outwards, a smooth function `f` has a regular
zero set that meets each orbit of the collar once, and moving the points along their orbits is an
isotopy from the identity to a homeomorphism that carries `A` to `{f ≤ 0}` and the frontier to
the zero set.  The function is an average along the flow of an approximation of the collar time.

## Main results

* `HQFTExterior.exists_smooth_level`: the function and the isotopy.
-/

open Set Filter
open scoped Topology Manifold ContDiff unitInterval

noncomputable section

namespace HQFTExterior

variable {M : Type*} [TopologicalSpace M] [T2Space M] {θ : ℝ → M → M}

/-- Shifting the points of a band of orbits, linearly in the time from the frontier and less than
the width of the band, is a homeomorphism. -/
theorem exists_shift [CompactSpace M] (hθ : Continuous fun p : ℝ × M => θ p.1 p.2)
    (h0 : ∀ x, θ 0 x = x) (hadd : ∀ s t x, θ (s + t) x = θ s (θ t x)) {F B : Set M} {τ : M → ℝ}
    {ε b : ℝ} (hb : 0 < b) (hbε : b < ε) (hFc : IsCompact F) (hB : IsOpen B)
    (hτc : ContinuousOn τ B) (hτ : ∀ q ∈ B, τ q ∈ Ioo (-ε) ε ∧ θ (-τ q) q ∈ F)
    (hθτ : ∀ p ∈ F, ∀ t ∈ Ioo (-ε) ε, θ t p ∈ B ∧ τ (θ t p) = t) {c : M → ℝ}
    (hc : ContinuousOn c F) (hcb : ∀ p ∈ F, |c p| < b) :
    ∃ G : I → M ≃ₜ M, Continuous (fun x : I × M => G x.1 x.2) ∧ (∀ q, G 0 q = q) ∧
      (∀ p ∈ F, ∀ t ∈ Icc (-b) b, G 1 (θ t p) = θ (t + c p * (1 - |t| / b)) p) ∧
      ∀ l q, (∀ p ∈ F, ∀ t ∈ Icc (-b) b, θ t p ≠ q) → G l q = q := by
  classical
  let δ : M → ℝ := fun q => if q ∈ B then c (θ (-τ q) q) * max 0 (1 - |τ q| / b) else 0
  set C := (fun x : ℝ × M => θ x.1 x.2) '' (Icc (-b) b ×ˢ F)
  have hC : IsClosed C := ((isCompact_Icc.prod hFc).image hθ).isClosed
  have hδC : ∀ q, q ∉ C → δ q = 0 := by
    intro q hq
    by_cases hqB : q ∈ B
    · have hlt : b < |τ q| := by
        by_contra hle
        refine hq ⟨(τ q, θ (-τ q) q), ⟨abs_le.1 (not_lt.1 hle), (hτ q hqB).2⟩, ?_⟩
        simp [← hadd, h0]
      simp only [δ, if_pos hqB, max_eq_left (show 1 - |τ q| / b ≤ 0 by
        rw [sub_nonpos, one_le_div hb]; exact hlt.le), mul_zero]
    · simp only [δ, if_neg hqB]
  have hδ : Continuous δ := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hqB : q ∈ B
    · refine ContinuousAt.congr ?_ (eventually_of_mem (hB.mem_nhds hqB)
        fun x hx => (if_pos hx).symm)
      have hproj : ContinuousOn (fun x => θ (-τ x) x) B :=
        hθ.comp_continuousOn (hτc.neg.prodMk continuousOn_id)
      exact ((hc.comp hproj fun x hx => (hτ x hx).2).mul
        (continuous_max.comp_continuousOn (continuousOn_const.prodMk
          (continuousOn_const.sub (hτc.abs.div_const b))))).continuousAt
        (hB.mem_nhds hqB)
    · have hqC : q ∉ C := by
        rintro ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
        exact hqB (hθτ p hp t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
      exact continuousAt_const.congr (eventually_of_mem (hC.isOpen_compl.mem_nhds hqC)
        fun x hx => (hδC x hx).symm)
  have happly : ∀ (l : I) p, p ∈ F → ∀ t ∈ Icc (-b) b,
      θ ((l : ℝ) * δ (θ t p)) (θ t p) = θ (t + (l : ℝ) * c p * (1 - |t| / b)) p := by
    intro l p hp t ht
    obtain ⟨hmem, ht'⟩ := hθτ p hp t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hp' : θ (-t) (θ t p) = p := by simp [← hadd, h0]
    have hle : |t| ≤ b := abs_le.2 ht
    rw [show δ (θ t p) = c p * (1 - |t| / b) by
      simp only [δ, if_pos hmem, ht', hp']
      rw [max_eq_right (by rw [sub_nonneg, div_le_one hb]; exact hle)], ← hadd]
    congr 1
    ring
  have hmono : ∀ (l : I) p, p ∈ F →
      StrictMono fun t : ℝ => t + (l : ℝ) * c p * (1 - |t| / b) := by
    intro l p hp s t hst
    have hl : |(l : ℝ) * c p| / b < 1 := by
      rw [div_lt_one hb, abs_mul, abs_of_nonneg l.2.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) l.2.2) (hcb p hp)
    have h : |(l : ℝ) * c p * (|t| / b - |s| / b)| < t - s := by
      have habs : abs (|t| - |s|) ≤ t - s := (abs_abs_sub_abs_le_abs_sub t s).trans
        (le_of_eq (abs_of_pos (sub_pos.2 hst)))
      calc |(l : ℝ) * c p * (|t| / b - |s| / b)| = |(l : ℝ) * c p| / b * abs (|t| - |s|) := by
            rw [← sub_div, abs_mul, abs_div, abs_of_pos hb]; ring
        _ ≤ |(l : ℝ) * c p| / b * (t - s) := mul_le_mul_of_nonneg_left habs (by positivity)
        _ < 1 * (t - s) := mul_lt_mul_of_pos_right hl (sub_pos.2 hst)
        _ = t - s := one_mul _
    have h1 := (abs_lt.1 h).2
    linarith
  have hend : ∀ (l : I) p, ∀ t : ℝ, |t| = b → t + (l : ℝ) * c p * (1 - |t| / b) = t := by
    intro l p t ht
    rw [ht, div_self hb.ne']
    ring
  have hrange : ∀ (l : I) p, p ∈ F → ∀ t ∈ Icc (-b) b,
      t + (l : ℝ) * c p * (1 - |t| / b) ∈ Icc (-b) b := by
    intro l p hp t ht
    have h1 := (hmono l p hp).monotone ht.1
    have h2 := (hmono l p hp).monotone ht.2
    rw [hend l p (-b) (by simp [abs_of_pos hb])] at h1
    rw [hend l p b (abs_of_pos hb)] at h2
    exact ⟨h1, h2⟩
  have hout : ∀ (l : I) q, q ∉ C → θ ((l : ℝ) * δ q) q = q := fun l q hq => by
    rw [hδC q hq, mul_zero, h0]
  have hbij : ∀ l : I, Function.Bijective fun q => θ ((l : ℝ) * δ q) q := by
    intro l
    constructor
    · intro q q' he
      simp only at he
      by_cases hq : q ∈ C <;> by_cases hq' : q' ∈ C
      · obtain ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩ := hq
        obtain ⟨⟨t', p'⟩, ⟨ht', hp'⟩, rfl⟩ := hq'
        rw [happly l p hp t ht, happly l p' hp' t' ht'] at he
        have hs := hrange l p hp t ht
        have hs' := hrange l p' hp' t' ht'
        have e1 := (hθτ p hp (t + (l : ℝ) * c p * (1 - |t| / b))
          ⟨by linarith [hs.1], by linarith [hs.2]⟩).2
        rw [he, (hθτ p' hp' (t' + (l : ℝ) * c p' * (1 - |t'| / b))
          ⟨by linarith [hs'.1], by linarith [hs'.2]⟩).2] at e1
        have hpp : p = p' := by
          have e := congrArg (θ (-(t + (l : ℝ) * c p * (1 - |t| / b)))) he
          rw [← e1, ← hadd, ← hadd, neg_add_cancel, h0] at e
          simpa [h0] using e
        subst hpp
        rw [(hmono l p hp).injective e1]
      · obtain ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩ := hq
        rw [happly l p hp t ht, hout l q' hq'] at he
        exact absurd ⟨⟨_, p⟩, ⟨hrange l p hp t ht, hp⟩, he⟩ hq'
      · obtain ⟨⟨t', p'⟩, ⟨ht', hp'⟩, rfl⟩ := hq'
        rw [happly l p' hp' t' ht', hout l q hq] at he
        exact absurd ⟨⟨_, p'⟩, ⟨hrange l p' hp' t' ht', hp'⟩, he.symm⟩ hq
      · rwa [hout l q hq, hout l q' hq'] at he
    · intro y
      by_cases hy : y ∈ C
      · obtain ⟨⟨u, p⟩, ⟨hu, hp⟩, rfl⟩ := hy
        have hcont : Continuous fun t : ℝ => t + (l : ℝ) * c p * (1 - |t| / b) := by fun_prop
        obtain ⟨t, ht, htu⟩ := intermediate_value_Icc (by linarith : -b ≤ b) hcont.continuousOn
          (show u ∈ Icc _ _ by
            rw [hend l p (-b) (by simp [abs_of_pos hb]), hend l p b (abs_of_pos hb)]
            exact hu)
        refine ⟨θ t p, ?_⟩
        simp only at htu ⊢
        rw [happly l p hp t ht, htu]
      · exact ⟨y, hout l y hy⟩
  have hcont : Continuous fun x : I × M => θ ((x.1 : ℝ) * δ x.2) x.2 :=
    hθ.comp (((continuous_subtype_val.comp continuous_fst).mul
      (hδ.comp continuous_snd)).prodMk continuous_snd)
  refine ⟨fun l => (show Continuous (Equiv.ofBijective _ (hbij l)) from
      hcont.comp (continuous_const.prodMk continuous_id)).homeoOfEquivCompactToT2,
    hcont, fun q => ?_, fun p hp t ht => ?_, fun l q hq => hout l q ?_⟩
  · show θ ((0 : I) * δ q) q = q
    simp [h0]
  · show θ ((1 : I) * δ (θ t p)) (θ t p) = _
    rw [happly 1 p hp t ht]
    simp
  · rintro ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
    exact hq p hp t ht rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [ChartedSpace H M]
  [IsManifold J ∞ M]

/-- A flow with compact support in the interior that crosses the frontier of a compact set
outwards gives a smooth function with regular zero set and an isotopy along the orbits from the
identity to a homeomorphism that carries the set to the non-positive values. -/
theorem exists_smooth_level [CompactSpace M] {V : ∀ x : M, TangentSpace J x}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun p : ℝ × M => θ p.1 p.2) (h0 : ∀ x, θ 0 x = x)
    (hadd : ∀ s t x, θ (s + t) x = θ s (θ t x))
    (hint : ∀ x, IsMIntegralCurve (fun t => θ t x) V) {K : Set M} (hK : IsCompact K)
    (hKint : ∀ x ∈ K, J.IsInteriorPoint x) (hfix : ∀ t x, x ∉ K → θ t x = x)
    (hmaps : ∀ t x, x ∈ K → θ t x ∈ K) {A : Set M} (hA : IsCompact A) (hAK : A ⊆ K)
    (hcr : ∀ p ∈ frontier A, ∃ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∀ q ∈ U, ∀ s t, -ε < s → s < t → t < ε →
      θ t q ∈ A → θ s q ∈ interior A)
    {O : Set M} (hO : IsOpen O) (hFO : frontier A ⊆ O) :
    ∃ (f : M → ℝ) (G : I → M ≃ₜ M) (c : M → ℝ), ContMDiff J 𝓘(ℝ) ∞ f ∧
      (∀ q, f q = 0 → q ∈ K ∧ 0 < (show ℝ from mfderiv J 𝓘(ℝ) f q (V q))) ∧
      Continuous (fun x : I × M => G x.1 x.2) ∧ (∀ q, G 0 q = q) ∧
      (∀ l q, q ∉ K → G l q = q) ∧ (∀ l q, q ∉ O → G l q = q) ∧
      (∀ q ∈ interior A, f (G 1 q) < 0) ∧ (∀ q ∈ frontier A, f (G 1 q) = 0) ∧
      (∀ q, q ∉ A → 0 < f (G 1 q)) ∧
      ContinuousOn c (frontier A) ∧ ∀ p ∈ frontier A, G 1 p = θ (c p) p := by
  classical
  have hθc : Continuous fun p : ℝ × M => θ p.1 p.2 := hθ.continuous
  obtain ⟨ε₀, hε₀, B₀, τ, hB₀, hτc₀, hτ₀', hθτ₀, hneg₀, hpos₀⟩ := exists_collar hθc h0 hadd hA hcr
  -- shorter times stay in the open set
  obtain ⟨ε₁, hε₁, hO₁⟩ : ∃ ε₁ > (0 : ℝ), ∀ p ∈ frontier A, ∀ t ∈ Ioo (-ε₁) ε₁, θ t p ∈ O := by
    obtain ⟨u, v, hu, -, hu0, hv, huv⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0 : ℝ)))
      (hA.of_isClosed_subset isClosed_frontier hA.isClosed.frontier_subset) (hO.preimage hθc)
      (by rintro ⟨t, p⟩ ⟨rfl, hp⟩; exact show θ 0 p ∈ O from (h0 p).symm ▸ hFO hp)
    obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 hu 0 (hu0 rfl)
    exact ⟨ε₁, hε₁, fun p hp t ht => huv (a := (t, p))
      ⟨hball (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]), hv hp⟩⟩
  obtain ⟨ε, hε, hεε₀, hεO⟩ : ∃ ε > (0 : ℝ), ε ≤ ε₀ ∧
      ∀ p ∈ frontier A, ∀ t ∈ Ioo (-ε) ε, θ t p ∈ O :=
    ⟨min ε₀ ε₁, lt_min hε₀ hε₁, min_le_left _ _, fun p hp t ht => hO₁ p hp t
      ⟨by linarith [ht.1, min_le_right ε₀ ε₁], ht.2.trans_le (min_le_right _ _)⟩⟩
  set B := B₀ ∩ τ ⁻¹' Ioo (-ε) ε
  have hB : IsOpen B := hτc₀.isOpen_inter_preimage hB₀ isOpen_Ioo
  have hτc : ContinuousOn τ B := hτc₀.mono inter_subset_left
  have hτ : ∀ q ∈ B, τ q ∈ Ioo (-ε) ε ∧ θ (-τ q) q ∈ frontier A :=
    fun q hq => ⟨hq.2, (hτ₀' q hq.1).2⟩
  have hθτ : ∀ p ∈ frontier A, ∀ t ∈ Ioo (-ε) ε, θ t p ∈ B ∧ τ (θ t p) = t := fun p hp t ht => by
    obtain ⟨h1, h2⟩ := hθτ₀ p hp t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨⟨h1, show τ (θ t p) ∈ Ioo (-ε) ε from h2.symm ▸ ht⟩, h2⟩
  have hneg : ∀ p ∈ frontier A, ∀ t ∈ Ioo (-ε) 0, θ t p ∈ interior A :=
    fun p hp t ht => hneg₀ p hp t ⟨by linarith [ht.1], ht.2⟩
  have hpos : ∀ p ∈ frontier A, ∀ t ∈ Ioo 0 ε, θ t p ∉ A :=
    fun p hp t ht => hpos₀ p hp t ⟨ht.1, by linarith [ht.2]⟩
  set F := frontier A
  have hFA : F ⊆ A := hA.isClosed.frontier_subset
  have hFc : IsCompact F := hA.of_isClosed_subset isClosed_frontier hFA
  set a := ε / 2 with ha
  set b := a / 2 with hb
  set r := a / 4 with hr
  set η := a / 8 with hη
  have ha0 : 0 < a := by positivity
  have hback : ∀ t x, θ (-t) (θ t x) = x := fun t x => by rw [← hadd, neg_add_cancel, h0]
  have hfwd : ∀ t x, θ t (θ (-t) x) = x := fun t x => by rw [← hadd, add_neg_cancel, h0]
  have hsign : ∀ p ∈ F, ∀ t ∈ Ioo (-ε) ε, (t < 0 → θ t p ∈ interior A) ∧ (0 < t → θ t p ∉ A) :=
    fun p hp t ht => ⟨fun h => hneg p hp t ⟨ht.1, h⟩, fun h => hpos p hp t ⟨h, ht.2⟩⟩
  -- the clamped time
  set ψ : M → ℝ := fun q =>
    if q ∈ B then max (-a) (min a (τ q)) else if q ∈ A then -a else a
  set C := (fun x : ℝ × M => θ x.1 x.2) '' (Icc (-a) a ×ˢ F)
  have hC : IsClosed C := ((isCompact_Icc.prod hFc).image hθc).isClosed
  have hmemC : ∀ q ∈ B, |τ q| ≤ a → q ∈ C := fun q hq h =>
    ⟨(τ q, θ (-τ q) q), ⟨abs_le.1 h, (hτ q hq).2⟩, hfwd _ _⟩
  have hψC : ∀ q, q ∉ C → (q ∈ A → q ∈ interior A ∧ ψ q = -a) ∧ (q ∉ A → ψ q = a) := by
    intro q hq
    by_cases hqB : q ∈ B
    · obtain ⟨ht, hp⟩ := hτ q hqB
      have hs := hsign _ hp _ ht
      rw [hfwd] at hs
      have habs : a < |τ q| := not_le.1 fun h => hq (hmemC q hqB h)
      simp only [ψ, if_pos hqB]
      rcases lt_abs.1 habs with h | h
      · exact ⟨fun hqA => absurd hqA (hs.2 (by linarith)),
          fun _ => by rw [min_eq_left h.le, max_eq_right (by linarith)]⟩
      · refine ⟨fun _ => ⟨hs.1 (by linarith), ?_⟩, fun hqA => absurd (interior_subset
          (hs.1 (by linarith))) hqA⟩
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    · refine ⟨fun hqA => ⟨?_, by simp [ψ, hqB, hqA]⟩, fun hqA => by simp [ψ, hqB, hqA]⟩
      by_contra hi
      refine hqB ?_
      have := (hθτ q ⟨subset_closure hqA, hi⟩ 0 ⟨neg_neg_of_pos hε, hε⟩).1
      rwa [h0] at this
  have hψ : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro q
    by_cases hqB : q ∈ B
    · refine ContinuousAt.congr ?_ (eventually_of_mem (hB.mem_nhds hqB)
        fun x hx => (if_pos hx).symm)
      exact (continuous_max.comp_continuousOn (continuousOn_const.prodMk
        (continuous_min.comp_continuousOn (continuousOn_const.prodMk hτc)))).continuousAt
        (hB.mem_nhds hqB)
    · have hqC : q ∉ C := by
        rintro ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩
        exact hqB (hθτ p hp t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
      by_cases hqA : q ∈ A
      · exact continuousAt_const.congr (eventually_of_mem ((hC.isOpen_compl.inter
          isOpen_interior).mem_nhds ⟨hqC, ((hψC q hqC).1 hqA).1⟩)
          fun x hx => ((hψC x hx.1).1 (interior_subset hx.2)).2.symm)
      · exact continuousAt_const.congr (eventually_of_mem ((hC.isOpen_compl.inter
          hA.isClosed.isOpen_compl).mem_nhds ⟨hqC, hqA⟩) fun x hx => ((hψC x hx.1).2 hx.2).symm)
  obtain ⟨τ₀, hτ₀, -⟩ := hψ.exists_contMDiff_approx J (⊤ : ℕ∞)
    (ε := fun _ => η) continuous_const (fun _ => by positivity)
  set f : M → ℝ := fun q => (∫ s in (-r)..r, τ₀ (θ s q)) / (2 * r) with hfdef
  have hf : ContMDiff J 𝓘(ℝ) ∞ f :=
    (contDiff_id.div_const (2 * r)).contMDiff.comp
      (contMDiff_flowIntegral hθ hK hKint hfix τ₀.contMDiff _ _)
  have hder : ∀ q t, HasDerivAt (fun t => f (θ t q))
      ((τ₀ (θ (r + t) q) - τ₀ (θ (-r + t) q)) / (2 * r)) t := fun q t =>
    (hasDerivAt_flowIntegral hθc hadd τ₀.contMDiff.continuous (-r) r q t).div_const _
  have hτ₀c : ∀ q, Continuous fun s : ℝ => τ₀ (θ s q) := fun q =>
    τ₀.contMDiff.continuous.comp (hθc.comp (continuous_id.prodMk continuous_const))
  -- the values near the frontier
  have hclamp : ∀ p ∈ F, ∀ t ∈ Icc (-a) a, ψ (θ t p) = t := by
    intro p hp t ht
    obtain ⟨h1, h2⟩ := hθτ p hp t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp [ψ, h1, h2, ht.1, ht.2]
  have happrox : ∀ p ∈ F, ∀ t ∈ Icc (-b) b, ∀ s ∈ Icc (-r) r,
      |τ₀ (θ s (θ t p)) - (t + s)| < η := by
    intro p hp t ht s hs
    have h := hτ₀ (θ (s + t) p)
    rw [hclamp p hp _ ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩, Real.dist_eq] at h
    rw [← hadd, show t + s = s + t by ring]
    exact h
  have hnear : ∀ p ∈ F, ∀ t ∈ Icc (-b) b, |f (θ t p) - t| ≤ η := by
    intro p hp t ht
    have hr0 : 0 < 2 * r := by positivity
    have h1 : (∫ s in (-r)..r, (t + s)) = 2 * r * t := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id]
      simp only [smul_eq_mul]
      ring
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -r) (b := r) (C := η)
      (f := fun s => τ₀ (θ s (θ t p)) - (t + s)) fun s hs => by
        rw [uIoc_of_le (by linarith)] at hs
        exact (happrox p hp t ht s ⟨hs.1.le, hs.2⟩).le
    have hlin : Continuous fun s : ℝ => t + s := by fun_prop
    rw [intervalIntegral.integral_sub ((hτ₀c _).intervalIntegrable _ _)
      (hlin.intervalIntegrable _ _)] at h2
    rw [h1, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ r - -r by linarith)] at h2
    have he : f (θ t p) - t = ((∫ s in (-r)..r, τ₀ (θ s (θ t p))) - 2 * r * t) / (2 * r) := by
      simp only [hfdef]
      rw [sub_div _ _ (2 * r), mul_div_cancel_left₀ t hr0.ne']
    rw [he, abs_div, abs_of_pos hr0, div_le_iff₀ hr0]
    linarith
  have hfmono : ∀ p ∈ F, StrictMonoOn (fun t => f (θ t p)) (Icc (-b) b) := by
    intro p hp
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t _ => (hder p t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hder p t).deriv]
    have h1 := abs_lt.1 (happrox p hp t (Ioo_subset_Icc_self ht) r ⟨by linarith, le_rfl⟩)
    have h2 := abs_lt.1 (happrox p hp t (Ioo_subset_Icc_self ht) (-r) ⟨le_rfl, by linarith⟩)
    rw [← hadd] at h1 h2
    exact div_pos (by linarith [h1.1, h2.2]) (by positivity)
  -- the values away from the frontier
  have hfar : ∀ q, (∀ p ∈ F, ∀ t ∈ Icc (-b) b, θ t p ≠ q) →
      (q ∈ A → f q < 0) ∧ (q ∉ A → 0 < f q) := by
    intro q hq
    have hbig : ∀ s ∈ Icc (-r) r, b - r ≤ |ψ (θ s q)| := by
      intro s hs
      by_cases hx : θ s q ∈ C
      · obtain ⟨⟨t, p⟩, ⟨ht, hp⟩, e⟩ := hx
        rw [← e, hclamp p hp t ht]
        by_contra hlt
        have hlt' := abs_lt.1 (not_le.1 hlt)
        refine hq p hp (-s + t) ⟨by linarith [hlt'.1, hs.2], by linarith [hlt'.2, hs.1]⟩ ?_
        rw [hadd, show θ t p = θ s q from e, hback]
      · rcases em (θ s q ∈ A) with h | h
        · rw [((hψC _ hx).1 h).2, abs_neg, abs_of_pos ha0]; linarith
        · rw [(hψC _ hx).2 h, abs_of_pos ha0]; linarith
    have hpc := (isPreconnected_Icc (a := -r) (b := r)).image (fun s => ψ (θ s q))
      (hψ.comp (hθc.comp (continuous_id.prodMk continuous_const))).continuousOn
    have hz : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, by linarith⟩
    have hne : (0 : ℝ) ∉ (fun s => ψ (θ s q)) '' Icc (-r) r := by
      rintro ⟨s, hs, e⟩
      have := hbig s hs
      rw [show ψ (θ s q) = 0 from e, abs_zero] at this
      linarith
    have hside : ∀ s ∈ Icc (-r) r, ψ (θ s q) < 0 ↔ ψ q < 0 := by
      intro s hs
      have hm1 := mem_image_of_mem (fun s => ψ (θ s q)) hs
      have hm0 := mem_image_of_mem (fun s => ψ (θ s q)) hz
      simp only [h0] at hm0
      constructor <;> intro h <;> by_contra h'
      · exact hne (hpc.ordConnected.out hm1 hm0 ⟨h.le, not_lt.1 h'⟩)
      · exact hne (hpc.ordConnected.out hm0 hm1 ⟨h.le, not_lt.1 h'⟩)
    have hval : ∀ u ∈ Icc (-b) b, ∀ p ∈ F, θ u p ≠ q := fun u hu p hp => hq p hp u hu
    have hψq : (q ∈ A → ψ q < 0) ∧ (q ∉ A → ¬ψ q < 0) := by
      by_cases hqC : q ∈ C
      · obtain ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩ := hqC
        rw [hclamp p hp t ht]
        have hs := hsign p hp t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        refine ⟨fun hA' => ?_, fun hA' ht0 => hA' (interior_subset (hs.1 ht0))⟩
        refine lt_of_le_of_ne (not_lt.1 fun h => hs.2 h hA') fun e => ?_
        exact hval t ⟨by rw [e]; linarith, by rw [e]; linarith⟩ p hp rfl
      · exact ⟨fun hA' => by rw [((hψC q hqC).1 hA').2]; linarith,
          fun hA' => by rw [(hψC q hqC).2 hA']; linarith⟩
    have hr0 : 0 < 2 * r := by positivity
    constructor <;> intro hqA
    · refine div_neg_of_neg_of_pos ?_ hr0
      refine lt_of_le_of_lt (b := ∫ _ in (-r)..r, -η) (intervalIntegral.integral_mono_on
        (by linarith) ((hτ₀c q).intervalIntegrable _ _) intervalIntegrable_const fun s hs => ?_) ?_
      · have h := abs_lt.1 (Real.dist_eq _ _ ▸ hτ₀ (θ s q))
        have h1 := hbig s hs
        rw [abs_of_neg ((hside s hs).2 (hψq.1 hqA))] at h1
        linarith [h.2]
      · rw [intervalIntegral.integral_const, smul_eq_mul]
        nlinarith
    · refine div_pos ?_ hr0
      refine lt_of_lt_of_le (b := ∫ _ in (-r)..r, η) ?_ (intervalIntegral.integral_mono_on
        (by linarith) intervalIntegrable_const ((hτ₀c q).intervalIntegrable _ _) fun s hs => ?_)
      · rw [intervalIntegral.integral_const, smul_eq_mul]
        nlinarith
      · have h := abs_lt.1 (Real.dist_eq _ _ ▸ hτ₀ (θ s q))
        have h1 := hbig s hs
        have hnn : 0 ≤ ψ (θ s q) :=
          not_lt.1 fun hlt => hψq.2 hqA ((hside s hs).1 hlt)
        rw [abs_of_nonneg hnn] at h1
        linarith [h.1]
  -- the time of the zero
  have hexc : ∀ p ∈ F, ∃ t ∈ Icc (-η) η, f (θ t p) = 0 := by
    intro p hp
    refine intermediate_value_Icc (by linarith)
      (fun t _ => (hder p t).continuousAt.continuousWithinAt) ⟨?_, ?_⟩
    · have := abs_le.1 (hnear p hp (-η) ⟨by linarith, by linarith⟩)
      linarith [this.2]
    · have := abs_le.1 (hnear p hp η ⟨by linarith, by linarith⟩)
      linarith [this.1]
  let c : M → ℝ := fun p => if hp : p ∈ F then (hexc p hp).choose else 0
  have hcspec : ∀ p ∈ F, c p ∈ Icc (-η) η ∧ f (θ (c p) p) = 0 := fun p hp => by
    simp only [c, dif_pos hp]
    exact (hexc p hp).choose_spec
  have hcont : ContinuousOn c F := by
    intro p hp
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro d hd
    set d' := min d η
    have hd' : 0 < d' := lt_min hd (by positivity)
    obtain ⟨⟨hl, hu⟩, hz⟩ := hcspec p hp
    have hd'η : d' ≤ η := min_le_right _ _
    have hlo : f (θ (c p - d') p) < 0 := hz ▸ hfmono p hp
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hhi : 0 < f (θ (c p + d') p) := hz ▸ hfmono p hp
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hfθ : ∀ t, Continuous fun x => f (θ t x) := fun t =>
      hf.continuous.comp (hθc.comp (continuous_const.prodMk continuous_id))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((hfθ _).continuousAt.preimage_mem_nhds (Iio_mem_nhds hlo)),
      mem_nhdsWithin_of_mem_nhds ((hfθ _).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hhi))]
      with q hq h1 h2
    obtain ⟨⟨hl', hu'⟩, hz'⟩ := hcspec q hq
    have hm := hfmono q hq
    have hmem : c q ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
    have e1 : c p - d' < c q := (hm.lt_iff_lt ⟨by linarith, by linarith⟩ hmem).1
      (show f (θ (c p - d') q) < f (θ (c q) q) by rw [hz']; exact h1)
    have e2 : c q < c p + d' := (hm.lt_iff_lt hmem ⟨by linarith, by linarith⟩).1
      (show f (θ (c q) q) < f (θ (c p + d') q) by rw [hz']; exact h2)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left d η]
  have hcb : ∀ p ∈ F, |c p| < b := fun p hp => by
    have := (hcspec p hp).1
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2]
  obtain ⟨G, hGc, hG0, hGband, hGout⟩ := exists_shift hθc h0 hadd (by positivity : 0 < b)
    (by linarith : b < ε) hFc hB hτc hτ hθτ hcont hcb
  have hGF : ∀ p ∈ F, G 1 p = θ (c p) p := fun p hp => by
    have := hGband p hp 0 ⟨by linarith, by linarith⟩
    simpa [h0] using this
  -- the sign along each orbit of the band
  have hGsign : ∀ p ∈ F, ∀ t ∈ Icc (-b) b,
      (t < 0 → f (G 1 (θ t p)) < 0) ∧ (0 < t → 0 < f (G 1 (θ t p))) := by
    intro p hp t ht
    have hbb : 0 < b := by positivity
    have hc' := abs_lt.1 (hcb p hp)
    have hfac : 0 ≤ 1 - |t| / b ∧ 1 - |t| / b ≤ 1 :=
      ⟨by rw [sub_nonneg, div_le_one hbb]; exact abs_le.2 ht,
        sub_le_self _ (by positivity)⟩
    have hs : t + c p * (1 - |t| / b) ∈ Icc (-b) b := by
      have hle : |t| ≤ b := abs_le.2 ht
      have h1 : |c p * (1 - |t| / b)| ≤ b - |t| := by
        rw [abs_mul, abs_of_nonneg hfac.1, show b - |t| = b * (1 - |t| / b) by field_simp]
        exact mul_le_mul_of_nonneg_right (hcb p hp).le hfac.1
      have := abs_le.1 h1
      constructor <;> linarith [neg_abs_le t, le_abs_self t]
    have hz := (hcspec p hp).2
    have hmem : c p ∈ Icc (-b) b := ⟨by linarith, by linarith⟩
    rw [hGband p hp t ht]
    constructor <;> intro h0t
    · refine hz ▸ (hfmono p hp hs hmem ?_)
      rw [abs_of_neg h0t, neg_div, sub_neg_eq_add]
      have : t / b * (b + c p) < 0 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos h0t hbb)
        (by linarith)
      have he : t + c p * (1 + t / b) = c p + t / b * (b + c p) := by field_simp; ring
      linarith
    · refine hz ▸ (hfmono p hp hmem hs ?_)
      rw [abs_of_pos h0t]
      have : 0 < t / b * (b - c p) := mul_pos (div_pos h0t hbb) (by linarith)
      have he : t + c p * (1 - t / b) = c p + t / b * (b - c p) := by field_simp; ring
      linarith
  refine ⟨f, G, c, hf, fun q hq => ?_, hGc, hG0, fun l q hq => hGout l q ?_,
    fun l q hq => hGout l q fun p hp t ht e => hq (e ▸ hεO p hp t
      ⟨by linarith [ht.1], by linarith [ht.2]⟩), fun q hq => ?_,
    fun q hq => by rw [hGF q hq]; exact (hcspec q hq).2, fun q hq => ?_, hcont, hGF⟩
  · obtain ⟨p, hp, t, ht, rfl⟩ : ∃ p ∈ F, ∃ t ∈ Icc (-b) b, θ t p = q := by
      by_contra hne
      push Not at hne
      rcases em (q ∈ A) with h | h
      · exact ((hfar q hne).1 h).ne hq
      · exact ((hfar q hne).2 h).ne' hq
    refine ⟨hmaps t p (hAK (hFA hp)), ?_⟩
    have h := (((hf (θ 0 (θ t p))).mdifferentiableAt (by simp)).hasMFDerivAt).comp (0 : ℝ)
      (hint (θ t p) 0)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h
    have h' : HasDerivAt (fun s => f (θ s (θ t p))) _ (0 : ℝ) := HasFDerivAt.hasDerivAt h
    have heq := h'.unique (hder (θ t p) 0)
    let g : M → ℝ := fun y => mfderiv J 𝓘(ℝ) f y (V y)
    have hg : g (θ 0 (θ t p)) = _ := Eq.trans
      (by show _ = (mfderiv J 𝓘(ℝ) f (θ 0 (θ t p))) ((1 : ℝ) • V (θ 0 (θ t p)))
          rw [one_smul]) heq
    rw [h0, add_zero, add_zero] at hg
    show 0 < g (θ t p)
    rw [hg]
    have h1 := abs_lt.1 (happrox p hp t ht r ⟨by linarith, le_rfl⟩)
    have h2 := abs_lt.1 (happrox p hp t ht (-r) ⟨le_rfl, by linarith⟩)
    exact div_pos (by linarith [h1.1, h2.2]) (by positivity)
  · intro p hp t _ e
    exact hq (e ▸ hmaps t p (hAK (hFA hp)))
  · by_cases hband : ∀ p ∈ F, ∀ t ∈ Icc (-b) b, θ t p ≠ q
    · rw [hGout 1 q hband]
      exact (hfar q hband).1 (interior_subset hq)
    · push Not at hband
      obtain ⟨p, hp, t, ht, rfl⟩ := hband
      refine (hGsign p hp t ht).1 (lt_of_le_of_ne (not_lt.1 fun h =>
        (hsign p hp t ⟨by linarith [ht.1], by linarith [ht.2]⟩).2 h (interior_subset hq)) ?_)
      rintro rfl
      rw [h0] at hq
      exact hp.2 hq
  · by_cases hband : ∀ p ∈ F, ∀ t ∈ Icc (-b) b, θ t p ≠ q
    · rw [hGout 1 q hband]
      exact (hfar q hband).2 hq
    · push Not at hband
      obtain ⟨p, hp, t, ht, rfl⟩ := hband
      refine (hGsign p hp t ht).2 (lt_of_le_of_ne (not_lt.1 fun h => hq (interior_subset
        ((hsign p hp t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1 h))) ?_)
      rintro rfl
      rw [h0] at hq
      exact hq (hFA hp)

end HQFTExterior
