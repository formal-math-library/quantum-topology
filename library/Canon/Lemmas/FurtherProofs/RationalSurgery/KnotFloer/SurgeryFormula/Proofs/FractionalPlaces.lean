/-
The places where the lower circles cross the parallels between two windows exist.
-/
import Canon.Lemmas.FloerAnalysis.ISO.GraphCurves
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalCrossings

/-!
# The places between the windows exist

Straightened along the longitude the band of the parallels has the lower circles as radii.  A
radius of a crossing strictly between two windows is, read in the position, the graph of a
place.  There are finitely many, and nearer the windows the transition of the gap keeps the
parallels off the lower circles.

## Main results

* `KnotFloer.SurgeryFormula.IsParallelGap.exists_isGapPlaces`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The positions strictly between two windows keep the angle of a slot. -/
theorem gapAngle_of_mem {a₀ δ₀ : ℝ} (hδ : 0 < δ₀) (σ : ℝ × ℝ → ℝ) (c : ℝ) {x : ℝ}
    (hx : x ∈ Ioo (a₀ + δ₀ * (7 / 8)) (a₀ + 2 * π - δ₀ * (7 / 8))) :
    gapAngle a₀ δ₀ σ c x = c := by
  rw [gapAngle, transitionAngle_of_le σ c (θ := -(x - a₀) / δ₀) (le_abs.2 (Or.inr (by
      rw [← neg_div, neg_neg, le_div_iff₀ hδ]; linarith [hx.1]))),
    transitionAngle_of_le σ c (θ := -(x - a₀ - 2 * π) / δ₀) (le_abs.2 (Or.inl (by
      rw [le_div_iff₀ hδ]; linarith [hx.2])))]
  ring

/-- Two positions of one gap that differ by whole turns are equal. -/
theorem int_eq_zero_of_mem_gap {a₀ x y d : ℝ} (hd : 0 < d) {k : ℤ}
    (hx : x ∈ Ioo (a₀ + d) (a₀ + 2 * π - d)) (hy : y ∈ Ioo (a₀ + d) (a₀ + 2 * π - d))
    (h : x - y = k * (2 * π)) : k = 0 := by
  have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; nlinarith [hx.1, hy.2, Real.pi_pos]
  have h2 : (k : ℝ) < 1 := by nlinarith [hx.2, hy.1, Real.pi_pos]
  have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
  have h2' : k < (1 : ℤ) := by exact_mod_cast h2
  omega

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] {ι : S → Y}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {η' : ℝ} {Pl : ℝ × ℝ → S}

/-- **The places exist**, the same for all small gaps. -/
theorem IsParallelGap.exists_isGapPlaces (hP : IsParallelGap T φ ι F σ η' Pl)
    (W : IsTubeFrame T φ ι F a₀ δ₀ σ) (hι : Injective ι) :
    ∃ η₁ > 0, ∃ (P : Type) (_ : Fintype P) (c : P → Fin (t + 1)) (X : P → ℝ → ℝ),
      ∀ η, 0 < η → η ≤ η₁ → IsGapPlaces T ι F a₀ δ₀ σ η c X := by
  have hδ := W.pos
  have hδ1 := W.le_one
  have hπ := Real.pi_gt_three
  obtain ⟨e, he, he1, P₂, hP₂, -, ⟨s₂, hs₂, hs₂2, hs₂0, hP₂e⟩, hrad⟩ :=
    hP.isBand.exists_straighten F.lower_isSmoothEmbedding
      (fun i j s hi hj => by_contra fun hne => disjoint_left.1 (F.lower_disjoint hne) hi hj)
      fun i u s hu => hP.transverse i u (s, 0) (by simp) hu
  set Lv : Fin (t + 1) → Set ℝ := fun i => {s | Pl (s, 0) ∈ range (F.lower i)}
  set J : Set ℝ := Ioo (a₀ + δ₀ * (7 / 8)) (a₀ + 2 * π - δ₀ * (7 / 8)) with hJ
  -- read in the three-manifold
  have hpt : ∀ (s v : ℝ), |v| < 1 → ι (P₂ (s, v)) = torusPoint T (s₂ (s, v)) (F.s₀ + η' * e * v) :=
    fun s v hv => by
      rw [hP₂e (s, v) hv, hP.level_parallel _ (abs_mul_lt he (by linarith) hv), torusPoint]
      simp only [mul_assoc]
  -- crossings with the longitude are strictly between the windows
  have hfar : ∀ i, ∀ s ∈ Lv i, ∀ k : ℤ, δ₀ * (7 / 8) < |s - a₀ - k * (2 * π)| := by
    intro i s hs k
    by_contra! hle
    set θ := -(s - a₀ - k * (2 * π)) / δ₀ with hθd
    have hθ : |θ| < 1 := by
      rw [hθd, abs_div, abs_neg, abs_of_pos hδ, div_lt_one hδ]
      linarith
    refine F.notMem_lower hθ (mem_iUnion.2 ⟨i, ?_⟩)
    rwa [show F.band F.μ (F.s₀, θ) = Pl (s, 0) from hι (by
      rw [W.level_band _ hθ, hP.level_parallel _ (by simp), angle_radius W hθ]
      refine torusPoint_eq_iff.2 ⟨⟨-k, ?_⟩, 0, by simp⟩
      rw [hθd, mul_div_cancel₀ _ hδ.ne']
      push_cast
      ring)]
  have hinJ : ∀ i, ∀ s ∈ Lv i, s ∈ Icc a₀ (a₀ + 2 * π) → s ∈ J := fun i s hs hs' => by
    have h0 := hfar i s hs 0
    have h1 := hfar i s hs 1
    simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_one, one_mul] at h0 h1
    rw [abs_of_nonneg (by linarith [hs'.1])] at h0
    rw [abs_of_nonpos (by linarith [hs'.2])] at h1
    exact ⟨by linarith, by linarith⟩
  -- they are finitely many
  set U : Set (Fin (t + 1) × ℝ) := {z | z.2 ∈ Lv z.1 ∧ z.2 ∈ Icc a₀ (a₀ + 2 * π)} with hU
  have hUfin : U.Finite := by
    have : ∀ i, (Lv i ∩ Icc a₀ (a₀ + 2 * π)).Finite := fun i => by
      have hc : IsCompact (Lv i ∩ Icc a₀ (a₀ + 2 * π)) :=
        isCompact_Icc.inter_left ((isCompact_range
          (F.lower_isSmoothEmbedding i).isEmbedding.continuous).isClosed.preimage
            (hP.isBand.contMDiff.continuous.comp (by fun_prop)))
      refine hc.finite ⟨discreteTopology_subtype_iff'.2 fun x hx => ?_⟩
      obtain ⟨O, hOm, hO, hxO⟩ := _root_.mem_nhds_iff.1 (hrad.discrete i x hx.1)
      exact ⟨O, hO, Subset.antisymm (fun y hy => hOm hy.1 hy.2.1)
        (singleton_subset_iff.2 ⟨hxO, hx⟩)⟩
    refine (finite_iUnion fun i => (finite_singleton i).prod (this i)).subset fun z hz => ?_
    exact mem_iUnion.2 ⟨z.1, rfl, hz⟩
  have : Fintype U := hUfin.fintype
  -- for small heights the graphs stay between the windows
  set X : U → ℝ → ℝ := fun p u => s₂ (p.1.2, u / (η' * e)) with hX
  have hXc : ∀ p, Continuous (X p) := fun p => hs₂.continuous.comp (by fun_prop)
  have hev : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ p, X p u ∈ J := eventually_all.2 fun p =>
    (hXc p).continuousAt.eventually (isOpen_Ioo.mem_nhds (by
      simp only [hX, zero_div, hs₂0]
      exact hinJ p.1.1 p.1.2 p.2.1 p.2.2))
  obtain ⟨ζ, hζ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have he' : 0 < η' * e := mul_pos hP.pos he
  refine ⟨min (η' * e) ζ, lt_min he' hζ, U, inferInstance, fun p => p.1.1, X,
    fun η hη hle => ?_⟩
  have hu : ∀ u, |u| ≤ η / 2 → (∀ p, X p u ∈ J) ∧ |u / (η' * e)| < 1 ∧
      |F.s₀ + u - F.s₀| < η' := by
    intro u hu
    have h1 := le_min_iff.1 hle
    refine ⟨hball (by rw [Real.dist_eq, sub_zero]; linarith), ?_, ?_⟩
    · rw [abs_div, abs_of_pos he', div_lt_one he']
      linarith
    · rw [add_sub_cancel_left]
      nlinarith [hP.pos]
  have hval : ∀ u, F.s₀ + η' * e * (u / (η' * e)) = F.s₀ + u := fun u => by
    rw [mul_div_cancel₀ _ he'.ne']
  refine ⟨fun p => (hXc p).continuousOn, fun p u hu' => ?_, fun p u y hu' hy => ?_,
    fun x u y i hx hu' hy hm => ?_, fun p p' u hu' he'' => ?_⟩
  · obtain ⟨h1, h2⟩ := (hu u hu').1 p
    exact ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨hJu, hv, -⟩ := hu u hu'
    rw [gapAngle_of_mem hδ σ _ (hJu p)] at hy
    obtain rfl : y = P₂ (p.1.2, u / (η' * e)) := hι (by
      rw [hy, hpt _ _ hv, hval])
    exact (hrad.mem_iff p.1.1 (_, _) hv).2 p.2.1
  · obtain ⟨hJu, hv, hc⟩ := hu u hu'
    set c := F.s₀ + u
    have hwin : ∀ k : ℤ, |x - a₀ - k * (2 * π)| ≤ δ₀ * (7 / 8) →
        gapAngle a₀ δ₀ σ c x = transitionAngle σ c (-(x - a₀ - k * (2 * π)) / δ₀) → False := by
      intro k hk hgap
      set θ := -(x - a₀ - k * (2 * π)) / δ₀ with hθd
      have hθ : |θ| ≤ 7 / 8 := by
        rw [hθd, abs_div, abs_neg, abs_of_pos hδ, div_le_iff₀ hδ]
        linarith
      have hθ1 : |θ| < 1 := hθ.trans_lt (by norm_num)
      obtain ⟨z, hz⟩ := FloerAnalysis.Isotopy.surjective_of_add_period
        (h := fun z => σ (z, θ)) (W.contDiff_angle.continuous.comp (by fun_prop))
        (fun z => W.angle_add_two_pi z θ) (transitionAngle σ c θ)
      simp only at hz
      obtain rfl : y = F.band F.μ (z, θ) := hι (by
        rw [hy, hgap, W.level_band _ hθ1, hz]
        refine torusPoint_eq_iff.2 ⟨⟨k, ?_⟩, 0, by simp⟩
        rw [hθd, mul_div_cancel₀ _ hδ.ne']
        ring)
      refine hP.transition c z θ _ i 0 hc hθ (heightCutoff_mem (13 / 16) (7 / 8) θ) ?_
        (((F.isRadial F.μ).mem_iff i (z, θ) hθ1).1 hm)
      rw [hz, transitionAngle, angleStrands, clampedHeight, heightCutoff_of_le (by norm_num) hθ,
        mul_one]
      simp
    obtain ⟨hc₀, hc₁⟩ := gapAngle_cases hδ hδ1 σ c x
    rcases le_or_gt (x - a₀) (δ₀ * (7 / 8)) with h0 | h0
    · refine (hwin 0 ?_ ?_).elim
      · rw [Int.cast_zero, zero_mul, sub_zero, abs_of_nonneg (by nlinarith [hx.1])]
        exact h0
      · rw [hc₀ (by nlinarith)]
        simp
    rcases le_or_gt (a₀ + 2 * π - δ₀ * (7 / 8)) x with h1 | h1
    · refine (hwin 1 ?_ ?_).elim
      · rw [Int.cast_one, one_mul, abs_of_nonpos (by nlinarith [hx.2])]
        linarith
      · rw [hc₁ (by nlinarith)]
        simp
    have hxJ : x ∈ J := ⟨by linarith, h1⟩
    rw [gapAngle_of_mem hδ σ c hxJ] at hy
    set v := u / (η' * e)
    obtain ⟨s, hs⟩ := FloerAnalysis.Isotopy.surjective_of_add_period
      (h := fun s => s₂ (s, v)) (hs₂.continuous.comp (by fun_prop)) (fun s => hs₂2 s v) x
    simp only at hs
    obtain rfl : y = P₂ (s, v) := hι (by rw [hy, hpt _ _ hv, hval, hs])
    have hsL : s ∈ Lv i := (hrad.mem_iff i (s, v) hv).1 hm
    set k := toIcoDiv Real.two_pi_pos a₀ s
    have hr : s - k * (2 * π) = toIcoMod Real.two_pi_pos a₀ s := by
      rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    have hmem : s - k * (2 * π) ∈ Lv i ∧ s - k * (2 * π) ∈ Icc a₀ (a₀ + 2 * π) := by
      refine ⟨?_, hr ▸ Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _)⟩
      show Pl (s - k * (2 * π), 0) ∈ range (F.lower i)
      rw [← hP.isBand.periodic_int k, sub_add_cancel]
      exact hsL
    refine ⟨⟨(i, s - k * (2 * π)), hmem⟩, ?_⟩
    have hp : Periodic (fun z => s₂ (z, v) - z) (2 * π) := fun z => by simp only [hs₂2]; ring
    have e1 := hp.int_mul k (s - k * (2 * π))
    simp only [sub_add_cancel] at e1
    have hXp : x - X ⟨(i, s - k * (2 * π)), hmem⟩ u = k * (2 * π) := by
      simp only [hX]
      linarith
    have hk := int_eq_zero_of_mem_gap (by positivity) hxJ (hJu _) hXp
    have h0 : (k : ℝ) * (2 * π) = 0 := by simp [hk]
    linarith
  · obtain ⟨-, hv, -⟩ := hu u hu'
    have hband : P₂ (p.1.2, u / (η' * e)) = P₂ (p'.1.2, u / (η' * e)) := hι (by
      rw [hpt _ _ hv, hpt _ _ hv]
      exact congrArg (fun x => torusPoint T x (F.s₀ + η' * e * (u / (η' * e)))) he'')
    obtain ⟨-, k, hk⟩ := hP₂.injective (p.1.2, _) (p'.1.2, _) hv hv hband
    have hk0 := int_eq_zero_of_mem_gap (by positivity) (hinJ _ _ p.2.1 p.2.2)
      (hinJ _ _ p'.2.1 p'.2.2) hk
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    have hk' : p.1.2 = p'.1.2 := hk
    refine Subtype.ext (Prod.ext (by_contra fun hne => ?_) hk')
    refine disjoint_left.1 (F.lower_disjoint hne) p.2.1 ?_
    rw [hk']
    exact p'.2.1

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
