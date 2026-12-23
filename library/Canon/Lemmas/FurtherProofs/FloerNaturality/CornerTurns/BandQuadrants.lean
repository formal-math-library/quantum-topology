/-
The point measure at a crossing from any quarter, in band coordinates about the two curves.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.SpinPairing.QuadrantMean
import Canon.Lemmas.Sutured.CountedSpinc.Bands

/-!
# Point measures in band coordinates

Let two families of circles cross on a surface, and let the circles through a crossing be the
cores of positive bands.  In every neighbourhood of the crossing there is, for any two signs, a
point off the circles whose heights in the two bands have these signs.  A function that is constant
on the regions has there the point measure of the crossing plus half of the two jumps, with the
signs.

## Main results

* `FurtherProofs.FloerNaturality.eventually_sub_eq_of_hasJump`: jumps in band coordinates.
* `FurtherProofs.FloerNaturality.exists_quarter`: the point measure from any quarter.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.SpinPairing Sutured.CountedSpinc

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- Small heights over the core of a band are off a closed set that the core misses there, and off
the core. -/
theorem eventually_notMem_band {G : ℝ × ℝ → S} (hG : IsBand G) {c : Circle → S}
    (hcG : ∀ s, G (s, 0) = c (Circle.exp s)) {C' : Set S} (hC' : IsClosed C') {θ : ℝ}
    (hθ : G (θ, 0) ∉ C') :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (-r) r, t ≠ 0 → G (θ, t) ∉ range c ∪ C' := by
  have hc : Continuous fun t : ℝ => G (θ, t) :=
    hG.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hC'.isOpen_compl.preimage hc).mem_nhds (show (0 : ℝ) ∈ _ from hθ))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with r hr t ht ht0
  have htr : |t| < min ε 1 := (abs_le.2 ht).trans_lt hr.2
  rintro (⟨z, hz⟩ | h)
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [← hcG] at hz
    exact ht0 (hG.injective (s, 0) (θ, t) (by simp) (htr.trans_le (min_le_right _ _)) hz).1.symm
  · exact hball t (by simpa [Real.dist_eq] using htr.trans_le (min_le_left _ _)) h

variable {g : ℕ} {a b : Fin g → Circle → S} {P : S → ℤ}

/-- **Jumps in band coordinates.** -/
theorem eventually_sub_eq_of_hasJump (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hP : ∀ z ∈ offCurves (range ∘ a) (range ∘ b),
      ∀ z' ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) z, P z' = P z)
    {i : Fin g} {G : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0)
    (hcG : ∀ s, G (s, 0) = a i (Circle.exp s)) {A : ℤ} {θ : ℝ}
    (hθ : ∀ j, a i (Circle.exp θ) ∉ range (b j)) (hA : HasJump P (a i) θ A) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (G (θ, δ)) - P (G (θ, -δ)) = A := by
  set C' : Set S := (⋃ k : {k // k ≠ i}, range (a k)) ∪ ⋃ k, range (b k)
  have hC' : IsClosed C' := (isClosed_iUnion_of_finite fun k : {k // k ≠ i} => (isCompact_range
    (ha.continuous k)).isClosed).union (isClosed_iUnion_of_finite fun k => (isCompact_range
      (hb.continuous k)).isClosed)
  have hoff : (offCurves (range ∘ a) (range ∘ b))ᶜ ⊆ range (a i) ∪ C' := by
    intro x hx
    rcases not_not.1 hx with h | h <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    · by_cases hki : k = i
      · exact Or.inl (hki ▸ hk)
      · exact Or.inr (Or.inl (mem_iUnion.2 ⟨⟨k, hki⟩, hk⟩))
    · exact Or.inr (Or.inr (mem_iUnion.2 ⟨k, hk⟩))
  have hmem : G (θ, 0) ∉ C' := by
    rw [hcG]
    rintro (h | h) <;> obtain ⟨k, hk⟩ := mem_iUnion.1 h
    · exact disjoint_left.1 (ha.disjoint k.2) hk (mem_range_self _)
    · exact hθ k hk
  filter_upwards [eventually_notMem_band hG hcG hC' hmem, self_mem_nhdsWithin] with r hr hr0
  refine sub_eq_of_hasJump hG hpos (ha.contMDiff i) (ha.injective i) (ha.velocity_ne_zero i) hcG
    (C := (offCurves (range ∘ a) (range ∘ b))ᶜ) (isOpen_offCurves ha.isClosed_range
      hb.isClosed_range).isClosed_compl hC' hoff (by simpa using hP) hA hmem hr0
    fun t ht ht0 h => hr t ht ht0 (hoff h)

omit [RiemannSurface S] in
/-- The height in a band. -/
theorem exists_band_height {G : ℝ × ℝ → S} (hG : IsBand G) {c : Circle → S}
    (hcG : ∀ s, G (s, 0) = c (Circle.exp s)) :
    ∃ (W : Set S) (h : S → ℝ), IsOpen W ∧ range c ⊆ W ∧ ContinuousOn h W ∧
      (∀ x ∈ W, |h x| < 1 ∧ ∃ θ, x = G (θ, h x)) ∧ (∀ x ∈ W, h x = 0 ↔ x ∈ range c) ∧
      ∀ θ t, |t| < 1 → h (G (θ, t)) = t := by
  set h : S → ℝ := bandExtend G Prod.snd 0
  have hval : ∀ p : ℝ × ℝ, |p.2| < 1 → h (G p) = p.2 := fun p hp =>
    bandExtend_apply hG (fun y θ => rfl) hp
  refine ⟨G '' {p | |p.2| < 1}, h, hG.isOpen_image (isOpen_lt continuous_snd.abs continuous_const)
    fun p hp => hp, ?_, ?_, ?_, ?_, fun θ t ht => hval (θ, t) ht⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    exact ⟨(s, 0), by simp, hcG s⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact continuousWithinAt_bandExtend hG (fun y θ => rfl) hp continuous_snd.continuousWithinAt
  · rintro _ ⟨p, hp, rfl⟩
    rw [hval p hp]
    exact ⟨hp, p.1, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hval p hp]
    refine ⟨fun h0 => ⟨Circle.exp p.1, by rw [← hcG, ← h0]⟩, ?_⟩
    rintro ⟨z, hz⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [← hcG] at hz
    exact (hG.injective (s, 0) p (by simp) hp hz).1.symm

/-- **The point measure from any quarter.** -/
theorem exists_quarter (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hP : ∀ z ∈ offCurves (range ∘ a) (range ∘ b),
      ∀ z' ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) z, P z' = P z)
    {i j : Fin g} {G G' : ℝ × ℝ → S} (hG : IsBand G) (hpos : IsPositiveAt G 0)
    (hcG : ∀ s, G (s, 0) = a i (Circle.exp s)) (hG' : IsBand G') (hpos' : IsPositiveAt G' 0)
    (hcG' : ∀ s, G' (s, 0) = b j (Circle.exp s)) {A A' : ℤ}
    (hA : ∀ θ, (∀ k, a i (Circle.exp θ) ∉ range (b k)) → HasJump P (a i) θ A)
    (hA' : ∀ θ, (∀ k, b j (Circle.exp θ) ∉ range (a k)) → HasJump P (b j) θ A')
    {p : S} (hpa : p ∈ range (a i)) (hpb : p ∈ range (b j)) {V : Set S} (hV : V ∈ 𝓝 p)
    {σ σ' : ℤ} (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) :
    ∃ q ∈ V ∩ offCurves (range ∘ a) (range ∘ b),
      (∃ θ t, |t| < 1 ∧ 0 < (σ : ℝ) * t ∧ q = G (θ, t)) ∧
      (∃ θ t, |t| < 1 ∧ 0 < (σ' : ℝ) * t ∧ q = G' (θ, t)) ∧
      pointMeasureAt (range ∘ a) (range ∘ b) P p =
        (P q : ℚ) - (σ * A : ℤ) / 2 - (σ' * A' : ℤ) / 2 := by
  obtain ⟨Wa, hh, hWa, hWac, hhc, hhb, hh0, hhline⟩ := exists_band_height hG hcG
  obtain ⟨Wb, kk, hWb, hWbc, hkc, hkb, hk0, hkline⟩ := exists_band_height hG' hcG'
  have hWan := hWa.mem_nhds (hWac hpa)
  have hWbn := hWb.mem_nhds (hWbc hpb)
  obtain ⟨s, rfl⟩ := hpa
  obtain ⟨t, ht⟩ := hpb
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ₀, rfl⟩ := Circle.exp_surjective t
  obtain ⟨r, σ₀, Ψ, -, -, -, -, hΨ, hsub, hsa, hsb, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff ht.symm
    (inter_mem hV (inter_mem hWan hWbn))
  set p := a i (Circle.exp θ₀)
  have hc : Manifold3.IsCrossingChart univ (curveUnion (range ∘ a)) (curveUnion (range ∘ b)) p
      (CornerChart.onUniv Ψ) :=
    CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, Ψ.symm z ∈ Ψ.source := fun z hz =>
    Ψ.map_target (hΨ.target_eq ▸ hz)
  have haxz : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ ⋃ k, range (a k) ↔ z.im = 0) ∧
      (Ψ.symm z ∈ ⋃ k, range (b k) ↔ z.re = 0) := fun z hz => by
    have h := hax _ (hmem z hz)
    rwa [Ψ.right_inv (hΨ.target_eq ▸ hz)] at h
  have hia : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ range (a i) ↔ z.im = 0) := fun z hz =>
    ⟨fun h => (haxz z hz).1.1 (mem_iUnion.2 ⟨i, h⟩), fun h => ⟨_, by
      rw [← hsa z.re ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)),
        show ((z.re : ℂ)) = z from Complex.ext rfl (by simp [h])]⟩⟩
  have hjb : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ range (b j) ↔ z.re = 0) := fun z hz =>
    ⟨fun h => (haxz z hz).2.1 (mem_iUnion.2 ⟨j, h⟩), fun h => ⟨_, by
      rw [← hsb z.im ((Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)),
        show ((z.im : ℂ) * Complex.I) = z from Complex.ext (by simp [h]) (by simp)]⟩⟩
  have hconst : ∀ z ∈ ball (0 : ℂ) 1, ∀ z' ∈ ball (0 : ℂ) 1,
      0 < z.im * z'.im → 0 < z.re * z'.re → P (Ψ.symm z) = P (Ψ.symm z') := by
    intro z hz z' hz' hi hr
    obtain ⟨k, hk⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz)
      (left_ne_zero_of_mul hr.ne') (left_ne_zero_of_mul hi.ne')
    have hk' : z' ∈ sector k := by
      obtain ⟨-, h2, h3⟩ := (Manifold3.mem_sector_iff k z).1 hk
      rw [Manifold3.mem_sector_iff]
      exact ⟨mem_ball_zero_iff.1 hz',
        pos_of_mul_pos_left ((mul_pos h2 hr).trans_eq (by ring)) (mul_self_nonneg z.re),
        pos_of_mul_pos_left ((mul_pos h3 hi).trans_eq (by ring)) (mul_self_nonneg z.im)⟩
    exact (CornerChart.apply_eq_quadrantPoint hP hc hk).trans
      (CornerChart.apply_eq_quadrantPoint hP hc hk').symm
  -- the paths across the axes
  have hγ : ∀ {H : ℝ × ℝ → S} {h : S → ℝ} {θ : ℝ} {z₀ : ℂ} {K : ℤ}, IsBand H →
      (∀ θ t, |t| < 1 → h (H (θ, t)) = t) → z₀ ∈ ball (0 : ℂ) 1 → H (θ, 0) = Ψ.symm z₀ →
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), P (H (θ, δ)) - P (H (θ, -δ)) = K) →
      ∃ γ : ℝ → ℂ, Tendsto γ (𝓝 0) (𝓝 z₀) ∧ (∀ᶠ δ in 𝓝 (0 : ℝ), h (Ψ.symm (γ δ)) = δ) ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (Ψ.symm (γ δ)) - P (Ψ.symm (γ (-δ))) = K := by
    intro H h θ z₀ K hH hline hz₀ h0 hjump
    have hlim : Tendsto (fun δ : ℝ => H (θ, δ)) (𝓝 0) (𝓝 (Ψ.symm z₀)) :=
      (hH.contMDiff.continuous.comp (continuous_const.prodMk continuous_id)).tendsto' 0 _ h0
    have hin : ∀ᶠ δ in 𝓝 (0 : ℝ), Ψ.symm (Ψ (H (θ, δ))) = H (θ, δ) :=
      (hlim.eventually (Ψ.open_source.eventually_mem (hmem z₀ hz₀))).mono fun δ hδ =>
        Ψ.left_inv hδ
    refine ⟨fun δ => Ψ (H (θ, δ)), ?_, ?_, ?_⟩
    · have := (Ψ.continuousAt (hmem z₀ hz₀)).tendsto.comp hlim
      rwa [Ψ.right_inv (hΨ.target_eq ▸ hz₀)] at this
    · filter_upwards [hin, ball_mem_nhds (0 : ℝ) one_pos] with δ h1 h2
      rw [h1, hline θ δ (by simpa [Real.dist_eq] using h2)]
    · filter_upwards [hjump, hin.filter_mono nhdsWithin_le_nhds,
        ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hin).filter_mono
          nhdsWithin_le_nhds] with δ h1 h2 h3
      rw [h2, h3, h1]
  have hγa : ∀ z₀ ∈ ball (0 : ℂ) 1, z₀.im = 0 → z₀.re ≠ 0 → ∃ γ : ℝ → ℂ,
      Tendsto γ (𝓝 0) (𝓝 z₀) ∧ (∀ᶠ δ in 𝓝 (0 : ℝ), hh (Ψ.symm (γ δ)) = δ) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (Ψ.symm (γ δ)) - P (Ψ.symm (γ (-δ))) = A := by
    intro z₀ hz₀ h0 h0'
    obtain ⟨u, hu⟩ := (hia z₀ hz₀).2 h0
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have hθ : ∀ k, a i (Circle.exp θ) ∉ range (b k) := fun k hk =>
      h0' ((haxz z₀ hz₀).2.1 (hu ▸ mem_iUnion.2 ⟨k, hk⟩))
    exact hγ hG hhline hz₀ ((hcG θ).trans hu)
      (eventually_sub_eq_of_hasJump ha hb hP hG hpos hcG hθ (hA θ hθ))
  have hγb : ∀ z₀ ∈ ball (0 : ℂ) 1, z₀.re = 0 → z₀.im ≠ 0 → ∃ γ : ℝ → ℂ,
      Tendsto γ (𝓝 0) (𝓝 z₀) ∧ (∀ᶠ δ in 𝓝 (0 : ℝ), kk (Ψ.symm (γ δ)) = δ) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (Ψ.symm (γ δ)) - P (Ψ.symm (γ (-δ))) = A' := by
    intro z₀ hz₀ h0 h0'
    obtain ⟨u, hu⟩ := (hjb z₀ hz₀).2 h0
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    have hθ : ∀ k, b j (Circle.exp θ) ∉ range (a k) := fun k hk =>
      h0' ((haxz z₀ hz₀).1.1 (hu ▸ mem_iUnion.2 ⟨k, hk⟩))
    have hP' : ∀ z ∈ offCurves (range ∘ b) (range ∘ a),
        ∀ z' ∈ connectedComponentIn (offCurves (range ∘ b) (range ∘ a)) z, P z' = P z := by
      rwa [show offCurves (range ∘ b) (range ∘ a) = offCurves (range ∘ a) (range ∘ b) from
        congrArg compl (union_comm _ _)]
    exact hγ hG' hkline hz₀ ((hcG' θ).trans hu)
      (eventually_sub_eq_of_hasJump hb ha hP' hG' hpos' hcG' hθ (hA' θ hθ))
  have hsymm : ContinuousOn Ψ.symm (ball (0 : ℂ) 1) := hΨ.target_eq ▸ Ψ.continuousOn_symm
  have hb' : ∀ x y : ℝ, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → (⟨x, y⟩ : ℂ) ∈ ball (0 : ℂ) 1 := by
    intro x y hx hy
    rw [abs_le] at hx hy
    rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_mk]
    nlinarith
  obtain ⟨eA, heA, hsA, hjA⟩ := exists_axis_jump (f := fun z => hh (Ψ.symm z))
    (P := fun z => P (Ψ.symm z)) (A := A) Complex.imCLM Complex.reCLM
    (hhc.comp hsymm fun z hz => (hsub (hmem z hz)).2.1)
    (fun z hz => (hh0 _ (hsub (hmem z hz)).2.1).trans (hia z hz)) hconst hγa
    (hb' (1 / 2) 0 (by norm_num) (by norm_num)) rfl (by simp)
  obtain ⟨eB, heB, hsB, hjB⟩ := exists_axis_jump (f := fun z => kk (Ψ.symm z))
    (P := fun z => P (Ψ.symm z)) (A := A') Complex.reCLM Complex.imCLM
    (hkc.comp hsymm fun z hz => (hsub (hmem z hz)).2.2)
    (fun z hz => (hk0 _ (hsub (hmem z hz)).2.2).trans (hjb z hz))
    (fun z hz z' hz' h h' => hconst z hz z' hz' h' h) hγb
    (hb' 0 (1 / 2) (by norm_num) (by norm_num)) rfl (by simp)
  set m : ℝ → ℝ → ℂ := fun x y => ⟨x / 2, y / 2⟩
  have hm : ∀ x y : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → m x y ∈ ball (0 : ℂ) 1 := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact hb' _ _ (by norm_num)
      (by norm_num)
  -- the jumps between the four quarters
  have h1 : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have h1' : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have eb : ∀ y : ℝ, (y = 1 ∨ y = -1) →
      P (Ψ.symm (m 1 y)) - P (Ψ.symm (m (-1) y)) = eB * A' := fun y hy =>
    hjB _ (hm 1 y h1 hy) _ (hm (-1) y h1' hy) (by simp [m]) (by simp [m]; norm_num)
      (by simp [m]) ⟨0, y / 2⟩ (hb' 0 _ (by norm_num) (by rcases hy with rfl | rfl <;> norm_num))
      rfl (by rcases hy with rfl | rfl <;> norm_num [m])
  have ea : ∀ x : ℝ, (x = 1 ∨ x = -1) →
      P (Ψ.symm (m x 1)) - P (Ψ.symm (m x (-1))) = eA * A := fun x hx =>
    hjA _ (hm x 1 hx h1) _ (hm x (-1) hx h1') (by simp [m]) (by simp [m]; norm_num)
      (by simp [m]) ⟨x / 2, 0⟩ (hb' _ 0 (by rcases hx with rfl | rfl <;> norm_num) (by norm_num))
      rfl (by rcases hx with rfl | rfl <;> norm_num [m])
  -- the chosen quarter
  have hx : ((eB * σ' : ℤ) : ℝ) = 1 ∨ ((eB * σ' : ℤ) : ℝ) = -1 := by
    rcases heB with rfl | rfl <;> rcases hσ' with rfl | rfl <;> simp
  have hy : ((eA * σ : ℤ) : ℝ) = 1 ∨ ((eA * σ : ℤ) : ℝ) = -1 := by
    rcases heA with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
  have hq := hm _ _ hx hy
  have hqs := hsub (hmem _ hq)
  have hre : (m ((eB * σ' : ℤ) : ℝ) ((eA * σ : ℤ) : ℝ)).re ≠ 0 := by
    rcases hx with h | h <;> simp only [m, h] <;> norm_num
  have him : (m ((eB * σ' : ℤ) : ℝ) ((eA * σ : ℤ) : ℝ)).im ≠ 0 := by
    rcases hy with h | h <;> simp only [m, h] <;> norm_num
  refine ⟨Ψ.symm (m ((eB * σ' : ℤ) : ℝ) ((eA * σ : ℤ) : ℝ)), ⟨hqs.1, ?_⟩, ?_, ?_, ?_⟩
  · rintro (h | h)
    · exact him ((haxz _ hq).1.1 h)
    · exact hre ((haxz _ hq).2.1 h)
  · obtain ⟨h1, θ, h2⟩ := hhb _ hqs.2.1
    refine ⟨θ, _, h1, ?_, h2⟩
    have h3 := hsA _ hq him
    simp only [Complex.imCLM_apply, m] at h3 ⊢
    rcases heA with rfl | rfl <;> push_cast at h3 ⊢ <;> linarith
  · obtain ⟨h1, θ, h2⟩ := hkb _ hqs.2.2
    refine ⟨θ, _, h1, ?_, h2⟩
    have h3 := hsB _ hq hre
    simp only [Complex.reCLM_apply, m] at h3 ⊢
    rcases heB with rfl | rfl <;> push_cast at h3 ⊢ <;> linarith
  -- the four quarters
  have hcross : IsCrossing (range ∘ a) (range ∘ b) p := ⟨_, hc⟩
  obtain ⟨d₁, d₂, h₁, h₂, hflip⟩ := CornerChart.exists_quarterFlip (f := P) hP
    (Classical.choose_spec hcross : Manifold3.IsCrossingChart univ _ _ p (crossingChart hcross))
    hc
  have hflip' : ∀ k, P (quadrantPoint (crossingChart hcross) k) =
      P (quadrantPoint (CornerChart.onUniv Ψ) (CornerChart.quarterFlip d₁ d₂ k)) := hflip
  rw [pointMeasureAt, dif_pos hcross, Fintype.sum_equiv
    (IND.involutive_quarterFlip h₁ h₂).toPerm _
    (fun k => (P (quadrantPoint (CornerChart.onUniv Ψ) k) : ℚ)) fun k =>
      congrArg (fun n : ℤ => (n : ℚ)) (hflip' k)]
  have hmid : ∀ k : ZMod 4, quadrantPoint (CornerChart.onUniv Ψ) k =
      Ψ.symm ((1 + Complex.I) / 2 * Complex.I ^ k.val) := fun k => rfl
  have hsum : ∀ v : ZMod 4 → ℚ, ∑ k, v k = v 0 + v 1 + v 2 + v 3 := fun v => Fin.sum_univ_four v
  rw [hsum, hmid 0, hmid 1, hmid 2, hmid 3]
  rw [show (1 + Complex.I) / 2 * Complex.I ^ ZMod.val (0 : ZMod 4) = m 1 1 by
      simp [m, Complex.ext_iff],
    show (1 + Complex.I) / 2 * Complex.I ^ ZMod.val (1 : ZMod 4) = m (-1) 1 by
      rw [show (1 : ZMod 4).val = 1 from rfl]; norm_num [m, Complex.ext_iff],
    show (1 + Complex.I) / 2 * Complex.I ^ ZMod.val (2 : ZMod 4) = m (-1) (-1) by
      rw [show (2 : ZMod 4).val = 2 from rfl]; norm_num [m, Complex.ext_iff],
    show (1 + Complex.I) / 2 * Complex.I ^ ZMod.val (3 : ZMod 4) = m 1 (-1) by
      rw [show (3 : ZMod 4).val = 3 from rfl]; norm_num [m, Complex.ext_iff, pow_succ]]
  have q1 := congrArg (fun n : ℤ => (n : ℚ)) (eb 1 h1)
  have q2 := congrArg (fun n : ℤ => (n : ℚ)) (eb (-1) h1')
  have q3 := congrArg (fun n : ℤ => (n : ℚ)) (ea 1 h1)
  have q4 := congrArg (fun n : ℤ => (n : ℚ)) (ea (-1) h1')
  rcases heA with rfl | rfl <;> rcases heB with rfl | rfl <;> rcases hσ with rfl | rfl <;>
    rcases hσ' with rfl | rfl <;> push_cast at q1 q2 q3 q4 ⊢ <;> norm_num at q1 q2 q3 q4 ⊢ <;>
    linarith

end FurtherProofs.FloerNaturality
