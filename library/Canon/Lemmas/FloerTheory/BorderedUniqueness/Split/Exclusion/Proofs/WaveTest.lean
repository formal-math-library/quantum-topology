/-
Lemmas only: periodic functions of a wave and the cores that are non-negative opposite to the tops.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.WaveThin
import Canon.Lemmas.FloerAnalysis.HS.TranslateSigns

/-!
# Periodic functions opposite to the tops

A small sine wave and the cores cut out two lenses in each band, which meet at the angle opposite
to the top.  A periodic function of the two families that vanishes outside the strips and is
non-negative off the windows of the tops has no jumps: short segments across the band on the two
sides of that angle show that a jump and its opposite are both non-negative.

## Main results

* `FloerTheory.BorderedUniqueness.mul_jump_nonneg`: the sign of a jump on one segment.
* `FloerTheory.BorderedUniqueness.exists_wave_jump_zero`: no jumps, for either order.
-/

open Set Function Filter Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave waveArg topAngle)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The phase of two waves with one cosine coefficient is zero or half a turn. -/
theorem waveArg_eq_zero_or_pi {v v' : ℝ × ℝ} (h : v.2 = v'.2) :
    waveArg v v' = 0 ∨ waveArg v v' = π := by
  rw [waveArg, show (⟨(v' - v).1, -(v' - v).2⟩ : ℂ) = ((v' - v).1 : ℝ) from
    Complex.ext rfl (by simp [h])]
  rcases le_or_gt 0 (v' - v).1 with h0 | h0
  · exact Or.inl (Complex.arg_ofReal_of_nonneg h0)
  · exact Or.inr (Complex.arg_ofReal_of_neg h0)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {K : Set S} {G : Fin d → ℝ × ℝ → S} {a : Fin d → Circle → S}

omit [RiemannSurface S] in
/-- The angle opposite to the top of two such waves is a whole number of half turns. -/
theorem exists_topAngle_add_pi {v v' : ℝ × ℝ} (h : v.2 = v'.2) (i : Fin d) :
    ∃ k : Fin 4, topAngle G v v' i + π = (k : ℕ) * π := by
  classical
  rw [topAngle]
  rcases waveArg_eq_zero_or_pi h with hw | hw <;> rw [hw] <;> split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨2, by simp; ring⟩
  · exact ⟨2, by simp; ring⟩
  · exact ⟨3, by simp; ring⟩

/-- **The sign of a jump on a segment.**  A periodic function of two waves that is zero at the ends
of a segment across a band and non-negative between the waves jumps on the first one with the sign
of their difference and of the orientation. -/
theorem mul_jump_nonneg (hG : IsBandFamily K G) {v v' : ℝ × ℝ}
    (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) {P : S → ℤ}
    (hP : ∀ u ∈ offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v'),
      ∀ u' ∈ connectedComponentIn
        (offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v')) u, P u' = P u)
    {i : Fin d} {n : ℤ} {φ τ : ℝ} {x₀ : S} (hn : HasJump P (bandCurve G v i) φ n) (hτ : τ < 1)
    (hvτ : |wave v φ| < τ) (hvτ' : |wave v' φ| < τ) (hne : wave v φ ≠ wave v' φ)
    (hsrc : G i (φ, wave v φ) ∈ (chartAt ℂ x₀).source)
    (harea : HS.bandArea (G i) x₀ (φ, wave v φ) ≠ 0)
    (hlo : P (G i (φ, -τ)) = 0) (hhi : P (G i (φ, τ)) = 0)
    (hmid : 0 ≤ P (G i (φ, (wave v φ + wave v' φ) / 2))) :
    0 ≤ HS.bandArea (G i) x₀ (φ, wave v φ) * (wave v' φ - wave v φ) * n := by
  set p := wave v φ
  set q := wave v' φ
  set C := circleSet (bandCurve G v) ∪ circleSet (bandCurve G v')
  have hclosed : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → IsClosed (circleSet (bandCurve G w)) :=
    fun hw => isClosed_iUnion_of_finite fun k =>
      (isCompact_range ((hG.isCurveFamily_bandCurve hw).continuous k)).isClosed
  have hoff : ∀ t, |t| ≤ τ → t ≠ p → t ≠ q → G i (φ, t) ∉ C := by
    have hmeet : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → ∀ t, |t| ≤ τ →
        G i (φ, t) ∈ circleSet (bandCurve G w) → t = wave w φ := by
      intro w hw t ht h
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
      obtain ⟨s, rfl⟩ := Circle.exp_surjective s
      rw [hG.bandCurve_exp hw] at hs
      have h1 : |wave w s| < 1 := (Isotopy.abs_wave_le w s).trans_lt hw
      obtain rfl := hG.eq_of_apply_eq j i _ (φ, t) h1 (ht.trans_lt hτ) hs
      obtain ⟨e, k, hk⟩ := (hG.isBand _).injective _ (φ, t) h1 (ht.trans_lt hτ) hs
      change s - φ = k * (2 * π) at hk
      rw [← show wave w s = t from e, show φ = s - k * (2 * π) by linarith,
        (Isotopy.periodic_wave w).sub_int_mul_eq k]
    exact fun t ht hp hq h => h.elim (fun h => hp (hmeet hv t ht h)) fun h => hq (hmeet hv' t ht h)
  have hseg : ∀ s t, -τ ≤ s → s ≤ t → t ≤ τ → (∀ u ∈ Icc s t, u ≠ p ∧ u ≠ q) →
      P (G i (φ, t)) = P (G i (φ, s)) := by
    intro s t hs hst ht hav
    have hpre : IsPreconnected ((fun u => G i (φ, u)) '' Icc s t) :=
      isPreconnected_Icc.image _
        ((hG.isBand i).contMDiff.continuous.comp (by fun_prop)).continuousOn
    have hsub : (fun u => G i (φ, u)) '' Icc s t ⊆ Cᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      exact hoff u (abs_le.2 ⟨hs.trans hu.1, hu.2.trans ht⟩) (hav u hu).1 (hav u hu).2
    exact hP _ (hsub ⟨s, left_mem_Icc.2 hst, rfl⟩) _
      (hpre.subset_connectedComponentIn ⟨s, left_mem_Icc.2 hst, rfl⟩ hsub
        ⟨t, right_mem_Icc.2 hst, rfl⟩)
  have hb := hG.isCurveFamily_bandCurve hv
  set C' := circleSet (bandCurve G v') ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin d)), range (bandCurve G v j)
  have hC' : IsClosed C' := (hclosed hv').union ((toFinite _).isClosed_biUnion fun j _ =>
    (isCompact_range (hb.continuous j)).isClosed)
  have hsub : C ⊆ range (bandCurve G v i) ∪ C' := by
    rintro u (hu | hu)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hu
      by_cases he : j = i
      · exact Or.inl (he ▸ hj)
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨j, he, hj⟩))
    · exact Or.inr (Or.inl hu)
  have hnot : G i (φ, p) ∉ C' := by
    rintro (h | h)
    · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
      obtain ⟨s, rfl⟩ := Circle.exp_surjective s
      rw [hG.bandCurve_exp hv'] at hs
      have h1 : |wave v' s| < 1 := (Isotopy.abs_wave_le v' s).trans_lt hv'
      obtain rfl := hG.eq_of_apply_eq j i _ (φ, p) h1 (hvτ.trans hτ) hs
      obtain ⟨e, k, hk⟩ := (hG.isBand _).injective _ (φ, p) h1 (hvτ.trans hτ) hs
      change s - φ = k * (2 * π) at hk
      refine hne ?_
      rw [show q = wave v' φ from rfl, show φ = s - k * (2 * π) by linarith,
        (Isotopy.periodic_wave v').sub_int_mul_eq k]
      exact e.symm
    · obtain ⟨j, hji, s, hs⟩ := mem_iUnion₂.1 h
      obtain ⟨s, rfl⟩ := Circle.exp_surjective s
      rw [hG.bandCurve_exp hv] at hs
      exact hji (hG.eq_of_apply_eq j i _ (φ, p) ((Isotopy.abs_wave_le v s).trans_lt hv)
        (hvτ.trans hτ) hs)
  set r := min (|q - p| / 4) ((τ - |p|) / 2)
  have hr0 : 0 < r :=
    lt_min (div_pos (abs_pos.2 (sub_ne_zero.2 hne.symm)) four_pos) (half_pos (sub_pos.2 hvτ))
  obtain ⟨hr1, hr2⟩ : r ≤ |q - p| / 4 ∧ r ≤ (τ - |p|) / 2 := ⟨min_le_left _ _, min_le_right _ _⟩
  obtain ⟨hp1, hp2⟩ := abs_lt.1 hvτ
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hvτ'
  have hp3 := le_abs_self p
  have hp4 := neg_abs_le p
  obtain ⟨hpos, hneg⟩ := HS.sub_eq_of_band_segment (hG.isBand i) (x₀ := x₀)
    ((hclosed hv).union (hclosed hv')) hP (hb.injective i) (hb.contMDiff i)
    (hb.velocity_ne_zero i) (h := wave v)
    ((Isotopy.contDiff_wave v).differentiable (by simp) φ) (hG.bandCurve_exp hv i) hn hC' hsub
    hnot hsrc hr0 fun t ht ht0 => by
      have h1 : |t| ≤ r := abs_le.2 ht
      refine hoff (p + t) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by simpa using ht0)
        fun he => ?_
      rw [show t = q - p by linarith] at h1
      linarith
  set m := (p + q) / 2 with hm
  rcases lt_or_gt_of_ne hne with h | h
  · -- the second wave above the first
    rw [abs_of_pos (sub_pos.2 h)] at hr1
    have e1 : P (G i (φ, p - r)) = 0 := (hseg (-τ) (p - r) le_rfl (by linarith)
      (by linarith) fun u hu => ⟨by linarith [hu.2], by linarith [hu.2]⟩).trans hlo
    have e2 : P (G i (φ, p + r)) = P (G i (φ, m)) := (hseg (p + r) m (by linarith)
      (by linarith) (by linarith) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩).symm
    rw [e1, e2, sub_zero] at hpos hneg
    rcases lt_or_gt_of_ne harea with ha | ha
    · refine mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg ha.le (sub_pos.2 h).le) ?_
      exact_mod_cast (by linarith [hneg ha] : n ≤ 0)
    · refine mul_nonneg (mul_nonneg ha.le (sub_pos.2 h).le) ?_
      exact_mod_cast (by linarith [hpos ha] : 0 ≤ n)
  · -- the second wave below the first
    rw [abs_of_neg (sub_neg.2 h)] at hr1
    have e1 : P (G i (φ, p + r)) = 0 := (hseg (p + r) τ (by linarith) (by linarith)
      le_rfl fun u hu => ⟨by linarith [hu.1], by linarith [hu.1]⟩).symm.trans hhi
    have e2 : P (G i (φ, p - r)) = P (G i (φ, m)) := hseg m (p - r) (by linarith)
      (by linarith) (by linarith) fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [e1, e2, zero_sub] at hpos hneg
    rcases lt_or_gt_of_ne harea with ha | ha
    · refine mul_nonneg (mul_nonneg_of_nonpos_of_nonpos ha.le (sub_neg.2 h).le) ?_
      exact_mod_cast (by linarith [hneg ha] : 0 ≤ n)
    · refine mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_neg.2 h).le) ?_
      exact_mod_cast (by linarith [hpos ha] : n ≤ 0)

/-- **No jumps.**  Finitely many points of the bands off the windows of the tops such that a
periodic function of a wave and the cores that is non-negative at them and zero outside the strips
has no jumps on the first family. -/
theorem exists_wave_jump_zero (hG : IsBandFamily K G) (ha : IsCurveFamily a)
    (hoff : ∀ i u, Real.sin u = 0 → G i (u, 0) ∉ circleSet a) :
    ∃ τ ∈ Ioc (0 : ℝ) 1, ∀ {ε : ℝ}, 0 < ε → ∀ {c : ℝ}, c ≠ 0 → |c| < τ →
      ∀ {v v' : ℝ × ℝ}, v = 0 ∧ v' = (c, 0) ∨ v = (c, 0) ∧ v' = 0 →
      ∃ M : Set S, M.Finite ∧
        (∀ u ∈ M, u ∉ circleSet a ∧ u ∉ circleSet (bandCurve G v) ∧
          u ∉ circleSet (bandCurve G v') ∧
          u ∈ interior {p | ∀ i (q : ℝ × ℝ), |q.2| < 1 →
            ε - 1 < Real.cos (q.1 - topAngle G v v' i) → G i q ≠ p} ∧
          u ∈ ⋃ i, G i '' {q | |q.2| < 1}) ∧
        ∀ (P : S → ℤ) (n : Fin d → ℤ),
        (∀ u ∈ offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v'),
          ∀ u' ∈ connectedComponentIn
            (offCurves (range ∘ bandCurve G v) (range ∘ bandCurve G v')) u, P u' = P u) →
        (∀ u ∈ M, 0 ≤ P u) →
        (∀ p, p ∉ circleSet (bandCurve G v) → p ∉ circleSet (bandCurve G v') →
          (∀ i (q : ℝ × ℝ), |q.2| < τ → G i q ≠ p) → P p = 0) →
        (∀ k t, bandCurve G v k (Circle.exp t) ∉ circleSet (bandCurve G v') →
          HasJump P (bandCurve G v k) t (n k)) → ∀ k, n k = 0 := by
  have hA : IsClosed (circleSet a) :=
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  choose δ hδ hbox using fun (i : Fin d) (k : Fin 4) => HS.exists_oriented_box (hG.isBand i) hA
    (φ₀ := (k : ℕ) * π) (hoff i _ (Real.sin_nat_mul_pi _))
  obtain ⟨τ, hτ⟩ := ((eventually_all.2 fun i => eventually_all.2 fun k =>
      Iic_mem_nhds (hδ i k).1 : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i k, r ≤ δ i k).filter_mono
      nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT (one_half_pos : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨hτδ, hτ0, hτ1⟩ := hτ
  refine ⟨τ, ⟨hτ0, by linarith⟩, fun {ε} hε {c} hc hcτ {v v'} hvv' => ?_⟩
  have hv2 : v.2 = v'.2 := by rcases hvv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hsmall : |v.1| + |v.2| < τ ∧ |v'.1| + |v'.2| < τ := by
    rcases hvv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hcτ, hτ0]
  choose k hk using exists_topAngle_add_pi (G := G) hv2
  set η := min τ ε
  have hη : 0 < η := lt_min hτ0 hε
  have hcos : 1 - ε < Real.cos η := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := η), min_le_right τ ε, min_le_left τ ε]
  set φ₀ : Fin d → ℝ := fun i => topAngle G v v' i + π
  set x₀ : Fin d → S := fun i => G i (φ₀ i, 0)
  have hbox' : ∀ i (p : ℝ × ℝ), |p.1 - φ₀ i| ≤ η → |p.2| ≤ τ →
      G i p ∉ circleSet a ∧ G i p ∈ (chartAt ℂ (x₀ i)).source ∧
        0 < HS.bandArea (G i) (x₀ i) p * HS.bandArea (G i) (x₀ i) (φ₀ i, 0) := fun i p h1 h2 => by
    simp only [x₀, φ₀, hk] at h1 ⊢
    exact hbox i (k i) p (h1.trans ((min_le_left τ ε).trans (hτδ i (k i))))
      (h2.trans (hτδ i (k i)))
  -- the difference of the waves changes its sign between the two angles
  have hsin : ∀ i, Real.sin (φ₀ i) = 0 := fun i => by simp [φ₀, hk]
  have hcos0 : ∀ i, Real.cos (φ₀ i) ≠ 0 := fun i h0 => by
    nlinarith [Real.sin_sq_add_cos_sq (φ₀ i), hsin i]
  have hsη : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη
    (by linarith [Real.pi_gt_three, min_le_left τ ε])
  obtain ⟨κ, hκ, hdiff⟩ : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ t, wave v' t - wave v t = κ * Real.sin t := by
    rcases hvv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨c, hc, fun t => by simp [wave]⟩
    · exact ⟨-c, neg_ne_zero.2 hc, fun t => by simp [wave]⟩
  set D : Fin d → ℝ := fun i => κ * Real.cos (φ₀ i) * Real.sin η
  have hD : ∀ i, D i ≠ 0 := fun i => mul_ne_zero (mul_ne_zero hκ (hcos0 i)) hsη.ne'
  have e : ∀ i, wave v' (φ₀ i + η) - wave v (φ₀ i + η) = D i ∧
      wave v' (φ₀ i - η) - wave v (φ₀ i - η) = -D i := fun i => by
    constructor <;> simp [D, hdiff, Real.sin_add, Real.sin_sub, hsin i] <;> ring
  have hne : ∀ i, ∀ φ ∈ ({φ₀ i - η, φ₀ i + η} : Set ℝ), wave v φ ≠ wave v' φ := by
    rintro i φ (rfl | rfl) h
    · exact hD i (by linarith [(e i).2])
    · exact hD i (by linarith [(e i).1])
  have hw : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < τ → ∀ φ, |wave w φ| < τ := fun h φ =>
    (Isotopy.abs_wave_le _ φ).trans_lt h
  have hmeet : ∀ i φ {w : ℝ × ℝ}, |w.1| + |w.2| < τ → ∀ t, |t| ≤ τ →
      G i (φ, t) ∈ circleSet (bandCurve G w) → t = wave w φ := by
    intro i φ w hw t ht h
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
    obtain ⟨s, rfl⟩ := Circle.exp_surjective s
    rw [hG.bandCurve_exp (hw.trans (by linarith))] at hs
    have h1 : |wave w s| < 1 := (Isotopy.abs_wave_le w s).trans_lt (hw.trans (by linarith))
    have ht1 : |t| < 1 := ht.trans_lt (by linarith)
    obtain rfl := hG.eq_of_apply_eq j i _ (φ, t) h1 ht1 hs
    obtain ⟨e, l, hl⟩ := (hG.isBand _).injective _ (φ, t) h1 ht1 hs
    change s - φ = l * (2 * π) at hl
    rw [← show wave w s = t from e, show φ = s - l * (2 * π) by linarith,
      (Isotopy.periodic_wave w).sub_int_mul_eq l]
  have hmτ : ∀ φ, |(wave v φ + wave v' φ) / 2| < τ := fun φ => by
    have h1 := abs_lt.1 (hw hsmall.1 φ)
    have h2 := abs_lt.1 (hw hsmall.2 φ)
    rw [abs_lt]; constructor <;> linarith
  have hφabs : ∀ i, ∀ φ ∈ ({φ₀ i - η, φ₀ i + η} : Set ℝ), |φ - φ₀ i| = η := by
    rintro i φ (rfl | rfl) <;> simp [abs_of_pos hη]
  refine ⟨⋃ i, (fun φ => G i (φ, (wave v φ + wave v' φ) / 2)) '' {φ₀ i - η, φ₀ i + η},
    finite_iUnion fun i => ((finite_singleton _).insert _).image _, ?_,
    fun P n hP hnn hout hjump i => ?_⟩
  · intro u hu
    obtain ⟨i, φ, hφ, rfl⟩ := mem_iUnion.1 hu
    refine ⟨(hbox' i _ (hφabs i φ hφ).le (hmτ φ).le).1,
      fun h => hne i φ hφ (by linarith [hmeet i φ hsmall.1 _ (hmτ φ).le h]),
      fun h => hne i φ hφ (by linarith [hmeet i φ hsmall.2 _ (hmτ φ).le h]),
      mem_interior.2 ?_,
      mem_iUnion.2 ⟨i, _, show |((φ, _) : ℝ × ℝ).2| < 1 from (hmτ φ).trans (by linarith), rfl⟩⟩
    refine ⟨G i '' {p | |p.2| < 1 ∧ Real.cos (p.1 - topAngle G v v' i) < ε - 1}, ?_,
      (hG.isBand i).isOpen_image (?_ : IsOpen {p : ℝ × ℝ |
        |p.2| < 1 ∧ Real.cos (p.1 - topAngle G v v' i) < ε - 1}) fun p hp => hp.1,
      ⟨(φ, _), ⟨(hmτ φ).trans (by linarith), ?_⟩, rfl⟩⟩
    · rintro _ ⟨p, ⟨hp, hpc⟩, rfl⟩ j q hq hqc he
      obtain rfl := hG.eq_of_apply_eq j i q p hq hp he
      obtain ⟨-, l, hl⟩ := (hG.isBand _).injective q p hq hp he
      rw [show q.1 - topAngle G v v' j = p.1 - topAngle G v v' j + l * (2 * π) by linarith,
        Real.cos_add_int_mul_two_pi] at hqc
      linarith
    · exact (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
        (isOpen_lt (Real.continuous_cos.comp (continuous_fst.sub continuous_const))
          continuous_const)
    · show Real.cos (φ - topAngle G v v' i) < ε - 1
      rw [show φ - topAngle G v v' i = (φ - φ₀ i) + π by simp [φ₀]; ring, Real.cos_add_pi,
        ← Real.cos_abs, hφabs i φ hφ]
      linarith
  -- the two segments
  have key : ∀ φ ∈ ({φ₀ i - η, φ₀ i + η} : Set ℝ),
      0 ≤ HS.bandArea (G i) (x₀ i) (φ₀ i, 0) * (wave v' φ - wave v φ) * n i := by
    intro φ hφ
    have hb := hbox' i (φ, wave v φ) (hφabs i φ hφ).le (hw hsmall.1 φ).le
    have hend : ∀ t : ℝ, |t| = τ → P (G i (φ, t)) = 0 := fun t ht => by
      refine hout _ (fun h => ?_) (fun h => ?_) fun j q hq he => ?_
      · exact absurd ((congrArg abs (hmeet i φ hsmall.1 t ht.le h)).symm.trans ht)
          (hw hsmall.1 φ).ne
      · exact absurd ((congrArg abs (hmeet i φ hsmall.2 t ht.le h)).symm.trans ht)
          (hw hsmall.2 φ).ne
      · have ht1 : |t| < 1 := by rw [ht]; linarith
        obtain rfl := hG.eq_of_apply_eq j i q (φ, t) (hq.trans (by linarith)) ht1 he
        obtain ⟨e, -⟩ := (hG.isBand _).injective q (φ, t) (hq.trans (by linarith)) ht1 he
        rw [show q.2 = t from e, ht] at hq
        exact lt_irrefl τ hq
    have h := mul_jump_nonneg hG (hsmall.1.trans (by linarith)) (hsmall.2.trans (by linarith)) hP
      (hjump i φ fun h => hne i φ hφ (hmeet i φ hsmall.2 _ (hw hsmall.1 φ).le
        (by rwa [hG.bandCurve_exp (hsmall.1.trans (by linarith))] at h)))
      (by linarith) (hw hsmall.1 φ) (hw hsmall.2 φ) (hne i φ hφ) hb.2.1
      (left_ne_zero_of_mul hb.2.2.ne')
      (hend _ (by rw [abs_neg, abs_of_pos hτ0])) (hend _ (abs_of_pos hτ0))
      (hnn _ (mem_iUnion.2 ⟨i, φ, hφ, rfl⟩))
    rcases mul_pos_iff.1 hb.2.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [mul_assoc] at h ⊢
      exact mul_nonneg h4.le (nonneg_of_mul_nonneg_right h h3)
    · rw [mul_assoc] at h ⊢
      exact mul_nonneg_of_nonpos_of_nonpos h4.le (nonpos_of_mul_nonneg_right h h3)
  have h1 := key (φ₀ i + η) (Or.inr rfl)
  have h2 := key (φ₀ i - η) (Or.inl rfl)
  rw [(e i).1] at h1
  rw [(e i).2] at h2
  have h0 : HS.bandArea (G i) (x₀ i) (φ₀ i, 0) * D i * (n i : ℝ) = 0 :=
    le_antisymm (by linarith) h1
  have hA0 : HS.bandArea (G i) (x₀ i) (φ₀ i, 0) ≠ 0 := right_ne_zero_of_mul
    (hbox' i (φ₀ i, 0) (by simpa using hη.le) (by simpa using hτ0.le)).2.2.ne'
  simpa [hA0, hD i] using h0

end FloerTheory.BorderedUniqueness

end
