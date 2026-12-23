/-
A homeomorphism of surfaces straightened at the crossing of the loops.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingGerm
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingTopChart
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.CarriedCurves

/-!
# The crossing in a tame diagram

A homeomorphism onto the surface of a tame diagram that carries the curves reads, in the chart of
the code at the crossing and the top of the product, as a germ that keeps the axes and their
directions.  After a twist supported in the chart it is the identity near the crossing, so the
chart of the code becomes a chart of the tube.

## Main results

* `FloerTheory.BorderedUniqueness.exists_splittingSetup`: **the choices for the tube**.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Topology Filter BorderedFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- A germ that keeps the zero line of a functional, takes some positive point to a positive one
and some negative value keeps the sign of the functional. -/
private theorem sign_apply_eq {G : ℂ → ℂ} {r : ℝ} (L : ℂ →L[ℝ] ℝ)
    (hG : ContinuousOn G (ball 0 r)) (hzero : ∀ z ∈ ball (0 : ℂ) r, L (G z) = 0 ↔ L z = 0)
    (hpos : ∃ z ∈ ball (0 : ℂ) r, 0 < L z ∧ 0 < L (G z))
    (hneg : ∃ z ∈ ball (0 : ℂ) r, L (G z) < 0) :
    ∀ z ∈ ball (0 : ℂ) r, SignType.sign (L (G z)) = SignType.sign (L z) := by
  have hside : ∀ s : Set ℂ, IsPreconnected s → s ⊆ ball 0 r → (∀ z ∈ s, L z ≠ 0) →
      ∀ z ∈ s, ∀ w ∈ s, 0 < L (G z) → 0 < L (G w) := by
    intro s hs hsb hs0 z hz w hw hpz
    refine lt_of_not_ge fun hle => ?_
    obtain ⟨v, hv, hv0⟩ := (hs.image (fun z => L (G z))
      (L.continuous.comp_continuousOn (hG.mono hsb))).Icc_subset (mem_image_of_mem _ hw)
      (mem_image_of_mem _ hz) ⟨hle, hpz.le⟩
    exact hs0 v hv ((hzero v (hsb hv)).1 hv0)
  have hP : IsPreconnected (ball (0 : ℂ) r ∩ {z | 0 < L z}) :=
    ((convex_ball _ _).inter (convex_halfSpace_gt L.toLinearMap.isLinear 0)).isPreconnected
  have hN : IsPreconnected (ball (0 : ℂ) r ∩ {z | L z < 0}) :=
    ((convex_ball _ _).inter (convex_halfSpace_lt L.toLinearMap.isLinear 0)).isPreconnected
  obtain ⟨p, hp, hp1, hp2⟩ := hpos
  obtain ⟨q, hq, hq2⟩ := hneg
  have hplus : ∀ z ∈ ball (0 : ℂ) r, 0 < L z → 0 < L (G z) := fun z hz h =>
    hside _ hP inter_subset_left (fun v hv => (show 0 < L v from hv.2).ne') p ⟨hp, hp1⟩ z ⟨hz, h⟩
      hp2
  have hq1 : L q < 0 := by
    rcases lt_trichotomy (L q) 0 with h | h | h
    · exact h
    · exact absurd ((hzero q hq).2 h) hq2.ne
    · exact absurd (hplus q hq h) hq2.le.not_gt
  intro z hz
  rcases lt_trichotomy (L z) 0 with h | h | h
  · rw [sign_neg h, sign_neg]
    refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) fun e => h.ne ((hzero z hz).1 e)
    exact hq2.not_gt (hside _ hN inter_subset_left (fun v hv => (show L v < 0 from hv.2).ne) z
      ⟨hz, h⟩ q ⟨hq, hq1⟩ h')
  · rw [h, (hzero z hz).2 h]
  · rw [sign_pos h, sign_pos (hplus z hz h)]

/-- In the middle square the axes are the zero lines of the coordinates. -/
private theorem top_mem_loop_iff {M : Type*} [TopologicalSpace M] {bd : Set M} {φ : ℝ × ℝ → M}
    {g : ℕ} {C U : Set M} {a : Fin g → Circle → M} {l : Fin 2 → Circle → M}
    {e : Fin g → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → M} {P : (ℝ × ℝ) × ℝ → M}
    (hφ : IsBorderedStructure bd φ) (hB : IsTameCompressionBody bd φ C U a l e P) {z : ℂ}
    (hz : ‖z‖ < 1) :
    (P (squareMap z, 1) ∈ range (l 0) ↔ z.im = 0) ∧
      (P (squareMap z, 1) ∈ range (l 1) ↔ z.re = 0) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hn := norm_squareMap z
  have hs := sign_squareMap z
  have hzero : ∀ {x y : ℝ}, SignType.sign x = -SignType.sign y → (x = 0 ↔ y = 0) :=
      fun {x y} h => by
    rw [← sign_eq_zero_iff (a := x), h, ← sign_eq_zero_iff (a := y)]
    cases SignType.sign y <;> decide
  have h12 : |(squareMap z).1| < 1 / 2 ∧ |(squareMap z).2| < 1 / 2 := by
    rw [← max_lt_iff, ← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Prod.norm_def, hn]
    linarith
  have key : ∀ (x : ℝ) (n : ℤ), |x| < 1 / 2 → x = n → x = 0 := fun x n hx e => by
    rw [abs_lt] at hx
    have e1 : (-1 : ℝ) < n := by linarith
    have e2 : (n : ℝ) < 1 := by linarith
    have e1' : -1 < n := by exact_mod_cast e1
    have e2' : n < 1 := by exact_mod_cast e2
    obtain rfl : n = 0 := by omega
    simpa using e
  have hiff : ∀ s : Fin 2, P (squareMap z, 1) ∈ range (l s) ↔
      (if s = 0 then (squareMap z).1 else (squareMap z).2) = 0 := fun s => by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      rw [show θ = 2 * π * (θ / (2 * π)) by field_simp, ← hB.apply_axis] at hu
      obtain ⟨i, j, hij⟩ := (hφ.apply_eq_iff _ _).1 ((hB.apply_eq_iff _ _ 1 h1 1 h1).1 hu.symm).2
      fin_cases s
      · exact key _ i h12.1 (by simpa [axisPoint] using congrArg Prod.fst hij)
      · exact key _ j h12.2 (by simpa [axisPoint] using congrArg Prod.snd hij)
    · intro h
      refine ⟨Circle.exp (2 * π * if s = 0 then (squareMap z).2 else (squareMap z).1), ?_⟩
      rw [← hB.apply_axis]
      fin_cases s <;> simp [axisPoint] at h ⊢ <;> rw [← h]
  refine ⟨(hiff 0).trans ?_, (hiff 1).trans ?_⟩
  · simpa using hzero hs.1
  · simpa using hzero hs.2

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {g : ℕ} {C U C' U' : Set M} {a a' : Fin g → Circle → M}
  {b b' : Fin (g + 1) → Circle → M} {l l' : Fin 2 → Circle → M}

/-- **The choices for the tube**, and the homeomorphism straightened at the crossing. -/
theorem exists_splittingSetup (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ)
    (hd : IsTameDiagram ((𝓡∂ 3).boundary M) φ g C' U' a' b' l')
    {h : ↥(C ∩ U) ≃ₜ ↥(C' ∩ U')} (ha : IsCarried h a a') (hb : IsCarried h b b')
    (hl : IsCarried h l l') {c₀ : OpenPartialHomeomorph ↥(C ∩ U) ℂ}
    (hct : c₀.target = ball 0 1) (hc0 : ((c₀.symm 0 : ↥(C ∩ U)) : M) = l 0 1)
    (hax : ∀ z ∈ ball (0 : ℂ) 1,
      ((c₀.symm z : M) ∈ range (l 0) ↔ z.im = 0) ∧ ((c₀.symm z : M) ∈ range (l 1) ↔ z.re = 0) ∧
      ((c₀.symm z : M) ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (l s) → z.im = 0 ∨ z.re = 0) ∧
      (c₀.symm z : M) ∉ ⋃ j, range (b j))
    (hdir : ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      (∃ r ∈ Ioo (0 : ℝ) 1, l 0 (Circle.exp (2 * π * -t)) = (c₀.symm (r : ℂ) : M)) ∧
      ∃ r ∈ Ioo (0 : ℝ) 1, l 1 (Circle.exp (2 * π * -t)) = (c₀.symm (r * Complex.I) : M)) :
    ∃ (d : SplittingSetup φ C' U' a' b' l') (k : ↥(C ∩ U) ≃ₜ ↥(C' ∩ U')),
      d.chart.target = ball 0 1 ∧ (∀ z, d.chart.symm z = k (c₀.symm z)) ∧
      (∀ i x, (k x : M) ∈ range (a' i) ↔ (x : M) ∈ range (a i)) ∧
      (∀ j x, (k x : M) ∈ range (b' j) ↔ (x : M) ∈ range (b j)) ∧
      ∀ s x, (k x : M) ∈ range (l' s) ↔ (x : M) ∈ range (l s) := by
  obtain ⟨e, P, hB⟩ := hd.exists_compressionBody
  obtain ⟨γ, hγ⟩ := hd.exists_collar
  obtain ⟨δ, hδ, hδ8, hface, T, hTs, hT⟩ := hB.exists_topChart hφ
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the map read in the two charts
  set G := c₀.symm.trans (h.toOpenPartialHomeomorph.trans T.symm)
  have hGs : ∀ z ∈ G.source, ‖z‖ < 1 ∧ h (c₀.symm z) ∈ T.target ∧ G z ∈ ball (0 : ℂ) δ := by
    intro z hz
    refine ⟨mem_ball_zero_iff.1 (hct ▸ hz.1), hz.2.2, ?_⟩
    rw [← hTs]
    exact T.map_target hz.2.2
  have hGT : ∀ z ∈ G.source, (h (c₀.symm z) : M) = P (squareMap (G z), 1) := fun z hz => by
    rw [← hT _ (hGs z hz).2.2]
    exact congrArg Subtype.val (T.right_inv (hGs z hz).2.1).symm
  have hcross : h (c₀.symm 0) = T 0 := by
    refine Subtype.ext ?_
    obtain ⟨x, hx, hx'⟩ := hl 0 1
    rw [hT 0 (mem_ball_self hδ), show c₀.symm 0 = x from Subtype.ext (hc0.trans hx.symm), hx',
      squareMap_zero, ← Circle.exp_zero, ← mul_zero (2 * π), ← hB.apply_axis]
    rfl
  have hG0m : (0 : ℂ) ∈ G.source := by
    refine ⟨hct ▸ mem_ball_self one_pos, mem_univ _, ?_⟩
    show h (c₀.symm 0) ∈ T.target
    rw [hcross]
    exact T.map_source (hTs ▸ mem_ball_self hδ)
  have hG0 : G 0 = 0 := by
    show T.symm (h (c₀.symm 0)) = 0
    rw [hcross]
    exact T.left_inv (hTs ▸ mem_ball_self hδ)
  obtain ⟨r, hr, hrG⟩ := Metric.mem_nhds_iff.1 (G.open_source.mem_nhds hG0m)
  -- it keeps the signs
  have hzero : ∀ z ∈ ball (0 : ℂ) r, ((G z).im = 0 ↔ z.im = 0) ∧ ((G z).re = 0 ↔ z.re = 0) := by
    intro z hz
    obtain ⟨h2, h3, h4⟩ := hGs z (hrG hz)
    obtain ⟨e1, e2⟩ := top_mem_loop_iff hφ hB
      ((mem_ball_zero_iff.1 h4).trans (by linarith : δ < 1))
    obtain ⟨f1, f2, -⟩ := hax z (mem_ball_zero_iff.2 h2)
    rw [← hGT z (hrG hz), hl.mem_range_iff, f1] at e1
    rw [← hGT z (hrG hz), hl.mem_range_iff, f2] at e2
    exact ⟨e1.symm, e2.symm⟩
  obtain ⟨ε, hε, hdir⟩ := hdir
  have hnear : ∀ s : Fin 2, ∃ t ∈ Ioo (0 : ℝ) ε, ∃ z ∈ ball (0 : ℂ) r,
      G z = squareMap.symm (axisPoint s (-t)) ∧
        (c₀.symm z : M) = l s (Circle.exp (2 * π * -t)) := by
    intro s
    have hw : Continuous fun t : ℝ => squareMap.symm (axisPoint s (-t)) :=
      squareMap.symm.continuous.comp (by unfold axisPoint; split_ifs <;> fun_prop)
    have hw0 : squareMap.symm (axisPoint s (-0)) = 0 := by
      rw [← squareMap.symm_apply_apply 0, squareMap_zero, neg_zero]
      congr 1
      fin_cases s <;> simp [axisPoint]
    have hW : G '' ball 0 r ∈ 𝓝 (0 : ℂ) :=
      (G.isOpen_image_of_subset_source isOpen_ball hrG).mem_nhds ⟨0, mem_ball_self hr, hG0⟩
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        squareMap.symm (axisPoint s (-t)) ∈ G '' ball 0 r ∧ t ∈ Ioo 0 ε :=
      (((hw.tendsto' 0 0 hw0).mono_left nhdsWithin_le_nhds).eventually_mem hW).and
        (Ioo_mem_nhdsGT hε)
    obtain ⟨t, ⟨z, hz, hzt⟩, ht⟩ := hev.exists
    refine ⟨t, ht, z, hz, hzt, ?_⟩
    have e1 := hGT z (hrG hz)
    rw [hzt, squareMap.apply_symm_apply, hB.apply_axis] at e1
    obtain ⟨x, hx, hx'⟩ := hl s (Circle.exp (2 * π * -t))
    rw [← hx', Subtype.coe_inj] at e1
    rw [h.injective e1, hx]
  have hGc : ContinuousOn G (ball 0 r) := G.continuousOn.mono hrG
  have hGneg : ∀ L : ℂ →L[ℝ] ℝ, (∃ v, L v = -1) → ∃ z ∈ ball (0 : ℂ) r, L (G z) < 0 := by
    rintro L ⟨v, hv⟩
    have hW : G '' ball 0 r ∈ 𝓝 (0 : ℂ) :=
      (G.isOpen_image_of_subset_source isOpen_ball hrG).mem_nhds ⟨0, mem_ball_self hr, hG0⟩
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • v ∈ G '' ball 0 r ∧ 0 < t :=
      ((((continuous_id.smul continuous_const).tendsto' (0 : ℝ) (0 : ℂ) (zero_smul ℝ v)).mono_left
        nhdsWithin_le_nhds).eventually_mem hW).and self_mem_nhdsWithin
    obtain ⟨t, ⟨z, hz, hzt⟩, ht⟩ := hev.exists
    exact ⟨z, hz, by rw [hzt, map_smul, hv, smul_eq_mul]; linarith⟩
  have hposre : ∃ z ∈ ball (0 : ℂ) r, 0 < z.re ∧ 0 < (G z).re := by
    obtain ⟨t, ht, z, hz, hzt, hzl⟩ := hnear 0
    obtain ⟨⟨u, hu, hul⟩, -⟩ := hdir t ht
    rw [hul, Subtype.coe_inj] at hzl
    have hzu : z = (u : ℂ) := c₀.symm.injOn (hrG hz).1
      (show (u : ℂ) ∈ c₀.target by
        rw [hct, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hu.1.le]
        exact hu.2) hzl
    refine ⟨z, hz, by rw [hzu]; exact hu.1, ?_⟩
    have := (sign_squareMap (G z)).2
    rw [hzt] at this ⊢
    rw [squareMap.apply_symm_apply] at this
    simp only [axisPoint, if_pos] at this ⊢
    rw [sign_neg (show (-t : ℝ) < 0 by linarith [ht.1])] at this
    exact sign_eq_one_iff.1 (by rw [← neg_neg (SignType.sign (Complex.re _)), ← this]; rfl)
  have hposim : ∃ z ∈ ball (0 : ℂ) r, 0 < z.im ∧ 0 < (G z).im := by
    obtain ⟨t, ht, z, hz, hzt, hzl⟩ := hnear 1
    obtain ⟨-, u, hu, hul⟩ := hdir t ht
    rw [hul, Subtype.coe_inj] at hzl
    have hzu : z = (u : ℂ) * Complex.I := c₀.symm.injOn (hrG hz).1
      (show (u : ℂ) * Complex.I ∈ c₀.target by
        rw [hct, mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hu.1.le]
        exact hu.2) hzl
    refine ⟨z, hz, by rw [hzu]; simpa using hu.1, ?_⟩
    have := (sign_squareMap (G z)).1
    rw [hzt] at this ⊢
    rw [squareMap.apply_symm_apply] at this
    simp only [axisPoint, one_ne_zero, if_false] at this ⊢
    rw [sign_neg (show (-t : ℝ) < 0 by linarith [ht.1])] at this
    exact sign_eq_one_iff.1 (by rw [← neg_neg (SignType.sign (Complex.im _)), ← this]; rfl)
  have hsign : ∀ z ∈ ball (0 : ℂ) r, KeepsSigns G z := fun z hz =>
    ⟨sign_apply_eq Complex.reCLM hGc (fun w hw => (hzero w hw).2) hposre
      (hGneg _ ⟨-1, by simp⟩) z hz,
    sign_apply_eq Complex.imCLM hGc (fun w hw => (hzero w hw).1) hposim
      (hGneg _ ⟨-Complex.I, by simp⟩) z hz⟩
  have hr2 : closedBall (0 : ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (half_lt_self hr)
  obtain ⟨Φ, hΦG, hΦout, hΦs⟩ := exists_homeomorph_extend_crossGerm (G := G) (half_pos hr)
    (ρ := 1 / 2) (by norm_num) (hGc.mono hr2) (G.injOn.mono (hr2.trans hrG))
    fun z hz => hsign z (hr2 hz)
  have hΦout' : ∀ z, 1 / 2 ≤ ‖z‖ → Φ.symm z = z := fun z hz => by
    conv_lhs => rw [← hΦout z hz]
    exact Φ.symm_apply_apply z
  obtain ⟨ψ, hψc, hψo⟩ := exists_chartTwist c₀ hct Φ.symm (by norm_num : (1 / 2 : ℝ) < 1) hΦout'
  set k := ψ.trans h
  -- the curves are kept
  have hψR : ∀ R : Set M, (∀ x : ↥(C ∩ U), (x : M) ∈ R → x ∉ c₀.source) →
      ∀ x, (ψ x : M) ∈ R ↔ (x : M) ∈ R := fun R hR x => by
    by_cases hs : x ∈ c₀.source
    · refine iff_of_false (fun hm => hR _ hm ?_) fun hm => hR x hm hs
      obtain ⟨z, hz, rfl⟩ : ∃ z ∈ ball (0 : ℂ) 1, c₀.symm z = x :=
        ⟨c₀ x, hct ▸ c₀.map_source hs, c₀.left_inv hs⟩
      rw [hψc z hz]
      refine c₀.map_target (hct ▸ ?_)
      rw [mem_ball_zero_iff] at hz ⊢
      by_contra hh
      rw [not_lt] at hh
      have e := hΦout' _ ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hh)
      rw [Φ.symm.injective e] at hh
      exact hz.not_ge hh
    · rw [hψo x hs]
  have hψl : ∀ s x, (ψ x : M) ∈ range (l s) ↔ (x : M) ∈ range (l s) := fun s x => by
    by_cases hs : x ∈ c₀.source
    · obtain ⟨z, hz, rfl⟩ : ∃ z ∈ ball (0 : ℂ) 1, c₀.symm z = x :=
        ⟨c₀ x, hct ▸ c₀.map_source hs, c₀.left_inv hs⟩
      rw [hψc z hz]
      have hz' : Φ.symm z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff] at hz ⊢
        by_contra hh
        rw [not_lt] at hh
        have e := hΦout' _ ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hh)
        rw [Φ.symm.injective e] at hh
        exact hz.not_ge hh
      obtain ⟨e1, e2⟩ := hΦs (Φ.symm z)
      rw [Φ.apply_symm_apply] at e1 e2
      obtain rfl | rfl : s = 0 ∨ s = 1 := by fin_cases s <;> simp
      · rw [(hax _ hz').1, (hax z hz).1, ← sign_eq_zero_iff, ← e2, sign_eq_zero_iff]
      · rw [(hax _ hz').2.1, (hax z hz).2.1, ← sign_eq_zero_iff, ← e1, sign_eq_zero_iff]
    · rw [hψo x hs]
  have hkl : ∀ s x, (k x : M) ∈ range (l' s) ↔ (x : M) ∈ range (l s) := fun s x =>
    (hl.mem_range_iff (ψ x)).trans (hψl s x)
  have hka : ∀ i x, (k x : M) ∈ range (a' i) ↔ (x : M) ∈ range (a i) := fun i x =>
    (ha.mem_range_iff (ψ x)).trans <| hψR _ (fun y hy hs => by
      have hz := hct ▸ c₀.map_source hs
      have hcases := (hax _ hz).2.2.1 (by rw [c₀.left_inv hs]; exact .inl (mem_iUnion.2 ⟨i, hy⟩))
      have hyl : ∀ s, (y : M) ∈ range (l s) → False := fun s hys => by
        have h3 := (ha.mem_range_iff (i := i) y).2 hy
        rw [← hB.slab_rim i] at h3
        obtain ⟨w, -, hw⟩ := h3
        exact disjoint_left.1 (hB.slab_loop i s) ⟨w, hw⟩ ((hl.mem_range_iff y).2 hys)
      rcases hcases with h0 | h0
      · exact hyl 0 (c₀.left_inv hs ▸ (hax _ hz).1.2 h0)
      · exact hyl 1 (c₀.left_inv hs ▸ (hax _ hz).2.1.2 h0)) x
  have hkb : ∀ j x, (k x : M) ∈ range (b' j) ↔ (x : M) ∈ range (b j) := fun j x =>
    (hb.mem_range_iff (ψ x)).trans <| hψR _ (fun y hy hs => by
      refine (hax _ (hct ▸ c₀.map_source hs)).2.2.2 ?_
      rw [c₀.left_inv hs]
      exact mem_iUnion.2 ⟨j, hy⟩) x
  -- near the crossing the chart is the top of the product
  have hΦ0 : Φ.symm 0 = 0 := by
    have h0 : Φ 0 = 0 := by
      obtain ⟨e1, e2⟩ := hΦs 0
      refine Complex.ext ?_ ?_
      · exact sign_eq_zero_iff.1 (e1.trans sign_zero)
      · exact sign_eq_zero_iff.1 (e2.trans sign_zero)
    rw [Φ.symm_apply_eq, h0]
  obtain ⟨ρ, hρ, hρΦ⟩ := Metric.eventually_nhds_iff_ball.1
    ((Φ.symm.continuous.tendsto' 0 0 hΦ0).eventually (hΦG.and (ball_mem_nhds 0 hr)))
  have hgerm : ∀ z ∈ ball (0 : ℂ) (min ρ δ), (k (c₀.symm z) : M) = P (squareMap z, 1) ∧
      ‖z‖ < 1 := by
    intro z hz
    rw [mem_ball_zero_iff, lt_min_iff] at hz
    have hz1 : ‖z‖ < 1 := by linarith [hz.2]
    obtain ⟨hG1, hr1⟩ := hρΦ z (mem_ball_zero_iff.2 hz.1)
    rw [Φ.apply_symm_apply] at hG1
    refine ⟨?_, hz1⟩
    show (h (ψ (c₀.symm z)) : M) = _
    rw [hψc z (mem_ball_zero_iff.2 hz1), hGT _ (hrG hr1), ← hG1]
  set σ := min ρ δ / 4 with hσ
  have hσpos : 0 < σ := by rw [hσ]; exact div_pos (lt_min hρ hδ) (by norm_num)
  refine ⟨{
    slab := e
    prod := P
    collar := γ
    chart := k.symm.transOpenPartialHomeomorph c₀
    σ := σ
    δ := δ
    isTameDiagram := hd
    isBorderedStructure := hφ
    isCompressionBody := hB
    collar_spec := hγ
    σ_pos := hσpos
    σ_le := by linarith [min_le_right ρ δ]
    δ_lt := hδ8
    chart_target := fun z hz => by
      show z ∈ c₀.target
      rw [hct, mem_ball_zero_iff]
      exact (hgerm z (by rwa [hσ, mul_div_cancel₀ _ (four_ne_zero)] at hz)).2
    chart_apply := fun z hz => (hgerm z (by rwa [hσ, mul_div_cancel₀ _ (four_ne_zero)] at hz)).1
    beta_off := fun j z hz hm => by
      obtain ⟨h2, h3⟩ := hgerm z (by rwa [hσ, mul_div_cancel₀ _ (four_ne_zero)] at hz)
      rw [← h2, hkb] at hm
      exact (hax z (mem_ball_zero_iff.2 h3)).2.2.2 (mem_iUnion.2 ⟨j, hm⟩)
    face_off := hface }, k, hct, fun z => rfl, hka, hkb, hkl⟩

end FloerTheory.BorderedUniqueness

end
