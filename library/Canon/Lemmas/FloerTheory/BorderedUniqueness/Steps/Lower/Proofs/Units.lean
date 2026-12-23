/-
Lemmas only: partners and pairs of a slide of lower circles count one.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.ThinSlidePairs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Matched
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.Regions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.SlideTriples
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsDual
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsPair
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsWaveCount

/-!
# The units of a slide

For windows at the crossings small enough, a thin band sum and then a small wave, partners of a
slide have one rigid triangle in each of the two triples, those of the small triangles at the
crossings, and the pairs are corners of straight rectangles, which count one.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.eventually_isSlideMatched_of_partners`: partners and pairs
  without a cycle make a matched slide.
-/

open Set Function Filter Topology HeegaardFloer Manifold3
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerAnalysis.Isotopy (IsBand IsBandFamily IsCircleWitness bandCurve)
open FarFloer.Based (BasedDiagram AnalyticData MultiAnalyticData)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower
  isDiagramFamily_upper)
open SymmetricProductSpace (points)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {D : BasedDiagram} {Q : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface}
  {s j : Fin D.d} {ψ : ℝ × ℝ → D.Surface} {u₀ w₀ δ ε η : ℝ} {c : Fin D.d → Circle → D.Surface}

/-- Circles in bands meet a part of one band only in the circle of that band. -/
theorem circleSet_inter_band_subset (hG : IsBandFamily (range D.w ∪ Q) G)
    {a : Fin D.d → Circle → D.Surface} (ha : ∀ k, range (a k) ⊆ G k '' {p | |p.2| < 1})
    {k : Fin D.d} {K : Set D.Surface} (hK : K ⊆ G k '' {p | |p.2| < 1}) :
    circleSet a ∩ K ⊆ range (a k) := by
  rintro z ⟨hz, hzK⟩
  obtain ⟨k', hk'⟩ := mem_iUnion.1 hz
  obtain ⟨p, hp, rfl⟩ := ha k' hk'
  obtain ⟨q, hq, e⟩ := hK hzK
  obtain rfl := hG.eq_of_apply_eq k k' q p hq hp e
  exact hk'

/-- The slab of a band sum at the slid circle and nothing at the others. -/
theorem exists_slabFamily (hG : IsBandFamily (range D.w ∪ Q) G) {B : Set D.Surface}
    (hψ : IsBandPath G B s j ψ u₀ w₀ δ) (hψK : Disjoint (pathRect ψ δ 1) (range D.w ∪ Q))
    (hsum : IsBandSum G s j ψ u₀ w₀ ε η c) (hε : ε < δ) (hη : η < δ) :
    ∃ R : Fin D.d → Set D.Surface, (∀ k, k ≠ s → R k = ∅) ∧
      (∀ k, Disjoint (range D.w ∪ Q) (closure (R k))) ∧
      (∀ k, ∀ x ∉ circleSet c, (∀ t, G k (t, 0) ≠ x) → ∀ᶠ y in 𝓝 x, y ∈ R k ↔ x ∈ R k) ∧
      (∀ k t, G k (t, 0) ∉ circleSet c → Real.sin t < 0 ∧
        ∀ᶠ p in 𝓝 (t, (0 : ℝ)), G k p ∈ R k ↔ 0 ≤ p.2) ∧
      (∀ k k' θ, Real.sin θ = 0 → ∃ above : Prop,
        ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), p.2 ≠ 0 → (G k' p ∈ R k ↔ above ∧ 0 < p.2)) ∧
      G s (0, 0) ∉ closure (R s) := by
  classical
  obtain ⟨R, hcl, hR₁, hR₂, hR₃⟩ := exists_slab hG hψ hsum hε hη
  have hη1 : η < 1 := by linarith [hψ.lt]
  refine ⟨fun k => if k = s then R else ∅, fun k hk => if_neg hk, fun k => ?_,
    fun k x hx hne => ?_, fun k t h => ?_, fun k k' θ hθ => ?_, ?_⟩ <;> beta_reduce
  · split_ifs with hk
    · refine disjoint_right.2 fun q hq hqQ => (hcl hq).elim
        (fun h => disjoint_left.1 hψK h hqQ) ?_
      rintro ⟨p, hp, rfl⟩
      exact hG.notMem j p (lt_of_le_of_lt hp hη1) hqQ
    · simp
  · split_ifs with hk
    · exact hR₁ x hx (hk ▸ hne)
    · simp
  · obtain ⟨rfl, -⟩ := (core_mem_bandSum hG hψ hsum hε k t).resolve_left h
    simpa using hR₂ t h
  · split_ifs with hk
    · exact ⟨k' = j, (hR₃ k' θ hθ).mono fun p hp _ => hp⟩
    · exact ⟨False, by simp⟩
  · rw [if_pos rfl]
    intro h
    rcases hcl h with ⟨⟨y, z⟩, hyz, e⟩ | ⟨p, hp, e⟩
    · have hy : |y| ≤ δ := abs_le.2 hyz.1
      rcases band_eq_path hG hψ (p := ((0 : ℝ), (0 : ℝ))) (by simpa using hψ.pos.le) hy hyz.2
        e.symm with ⟨-, -, m, hm⟩ | ⟨hsj, -⟩
      · have := sin_neg_of_start hψ hy m
        rw [← hm] at this
        simp at this
      · exact hψ.ne hsj
    · exact hψ.ne (hG.eq_of_apply_eq j s p _ (lt_of_le_of_lt hp hη1) (by simp) e).symm

/-- The lower circles in the bands of which they are the cores. -/
theorem mem_circleSet_lower_band (hG : IsBandFamily (range D.w ∪ Q) G)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0)) {k : Fin D.d} {p : ℝ × ℝ}
    (hp : |p.2| < 1) : G k p ∈ circleSet D.lower ↔ p.2 = 0 := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨k, (hcore k).superset
    ⟨p.1, congrArg (G k) (Prod.ext rfl h.symm)⟩⟩⟩
  obtain ⟨k', hk'⟩ := mem_iUnion.1 h
  obtain ⟨u, hu⟩ := (hcore k').subset hk'
  obtain rfl := hG.eq_of_apply_eq k' k (u, 0) p (by simp) hp hu
  exact ((hG.isBand k').injective (u, 0) p (by simp) hp hu).1.symm

/-- The wave lies in the bands. -/
theorem range_wave_subset_band (hG : IsBandFamily (range D.w ∪ Q) G) {τ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ < 1) (k : Fin D.d) :
    range (bandCurve G (τ, 0) k) ⊆ G k '' {p | |p.2| < 1} := by
  rw [range_wave_eq hG k]
  rintro _ ⟨t, rfl⟩
  exact ⟨_, (abs_mul τ _).trans_lt (by
    rw [abs_of_pos hτ]
    nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]), rfl⟩

/-- A crossing of the lower and the upper circles is on a core away from the zeros of the wave. -/
theorem exists_crossing_angle (hG : IsBandFamily (range D.w ∪ Q) G)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0))
    (hzero : ∀ k, G k (0, 0) ∉ circleSet D.upper ∧ G k (π, 0) ∉ circleSet D.upper) {p : D.Surface}
    (hp : p ∈ circleSet D.lower ∩ circleSet D.upper) :
    ∃ (k m : Fin D.d) (u : ℝ), u ∈ Ioo 0 (2 * π) ∧ u ≠ π ∧ G k (u, 0) = p ∧
      p ∈ range (D.upper m) := by
  obtain ⟨hp, hp'⟩ := hp
  obtain ⟨k, hk⟩ := mem_iUnion.1 hp
  obtain ⟨m, hm⟩ := mem_iUnion.1 hp'
  obtain ⟨t, rfl⟩ := (hcore k).subset hk
  have e := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 t
  rw [zsmul_eq_mul] at e
  set u := toIcoMod Real.two_pi_pos 0 t
  have hu := toIcoMod_mem_Ico Real.two_pi_pos 0 t
  rw [zero_add] at hu
  have he : G k (u, 0) = G k (t, 0) := by rw [← e, (hG.isBand k).periodic_int]
  refine ⟨k, m, u, ⟨hu.1.lt_of_ne fun h => (hzero k).1 ?_, hu.2⟩, fun h => (hzero k).2 ?_, he, hm⟩
  · rw [show u = 0 from h.symm] at he
    rw [he]
    exact hp'
  · rw [show u = π from h] at he
    rw [he]
    exact hp'

/-- Between an angle and a zero of the sine, widened by a margin, there is no turn of the other
zero. -/
theorem exists_window_margin {u : ℝ} (hu : u ∈ Ioo 0 (2 * π)) (huπ : u ≠ π) :
    ∃ ρ > 0, (∀ m : ℤ, (0 : ℝ) + m * (2 * π) ∉ Icc (min u π - ρ) (max u π + ρ)) ∧
      ∀ m : ℤ, π + m * (2 * π) ∉ if u < π then Icc (-ρ) (u + ρ) else Icc (u - ρ) (2 * π + ρ) := by
  have hπ := Real.pi_pos
  obtain ⟨hu0, hu2⟩ := hu
  set ρ := min (min u (2 * π - u)) |u - π| / 2
  have h1 : ρ ≤ u / 2 := by
    simp only [ρ]; linarith [min_le_left (min u (2 * π - u)) |u - π|, min_le_left u (2 * π - u)]
  have h2 : ρ ≤ (2 * π - u) / 2 := by
    simp only [ρ]; linarith [min_le_left (min u (2 * π - u)) |u - π|, min_le_right u (2 * π - u)]
  have h3 : ρ ≤ |u - π| / 2 := by
    simp only [ρ]; linarith [min_le_right (min u (2 * π - u)) |u - π|]
  have hρ : 0 < ρ :=
    half_pos (lt_min (lt_min hu0 (by linarith)) (abs_pos.2 (sub_ne_zero.2 huπ)))
  have hint : ∀ m : ℤ, ¬(-(2 * π) < (m : ℝ) * (2 * π) ∧ (m : ℝ) * (2 * π) < 0 ∨
      0 < (m : ℝ) * (2 * π) ∧ (m : ℝ) * (2 * π) < 2 * π) := by
    rintro m (hb | hb)
    · have hm0 : (-1 : ℝ) < m := by nlinarith
      have hm1 : (m : ℝ) < 0 := by nlinarith
      norm_cast at hm0 hm1
      omega
    · have hm0 : (0 : ℝ) < m := by nlinarith
      have hm1 : (m : ℝ) < 1 := by nlinarith
      norm_cast at hm0 hm1
      omega
  refine ⟨ρ, hρ, fun m hm => hint m (Or.inr ?_), fun m hm => hint m ?_⟩
  · obtain ⟨h5, h6⟩ := hm
    rcases lt_or_gt_of_ne huπ with h | h
    · rw [min_eq_left h.le, max_eq_right h.le] at *
      constructor <;> linarith
    · rw [min_eq_right h.le, max_eq_left h.le] at *
      constructor <;> linarith
  · rcases lt_or_gt_of_ne huπ with h | h
    · rw [abs_of_neg (sub_neg.2 h)] at h3
      simp only [h, if_true] at hm
      exact Or.inl ⟨by linarith [hm.1], by linarith [hm.2]⟩
    · rw [abs_of_pos (sub_pos.2 h)] at h3
      simp only [h.not_gt, if_false] at hm
      exact Or.inr ⟨by linarith [hm.1], by linarith [hm.2]⟩

/-- A lower circle meets a small wave at the zeros of the sine only. -/
theorem sin_eq_zero_of_mem_lower (hG : IsBandFamily (range D.w ∪ Q) G)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0)) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1)
    {k : Fin D.d} {t : ℝ} (h : G k (t, τ * Real.sin t) ∈ circleSet D.lower) : Real.sin t = 0 :=
  (mul_eq_zero.1 ((mem_circleSet_lower_band hG hcore (show |τ * Real.sin t| < 1 by
    rw [abs_mul, abs_of_pos hτ]
    nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)])).1 h)).resolve_left hτ.ne'

/-- Near a zero of the sine the lower circles are the cores. -/
theorem eventually_mem_lower_iff (hG : IsBandFamily (range D.w ∪ Q) G)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0)) (k : Fin D.d) (θ : ℝ) :
    ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), G k p ∈ circleSet D.lower ↔ p.2 = 0 :=
  ((continuous_snd.abs.tendsto (θ, (0 : ℝ))).eventually
    (gt_mem_nhds (show |(0 : ℝ)| < 1 by simp))).mono fun _ hp =>
      mem_circleSet_lower_band hG hcore hp

/-- **One triangle through the zeros at `0`** at regions over windows off the turns of `π`. -/
theorem eventually_ncard_startRegions (hG : IsBandFamily (range D.w ∪ Q) G)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0))
    (hwit : IsCircleWitness (range D.w) Q D.lower D.upper) {τ : ℝ} (hτ : 0 < τ) (hτ4 : τ < 1 / 4)
    {hM : IsDiagramFamily D (bandCurve G (τ, 0))}
    {hMβ : CurveFamily.Crosses (bandCurve G (τ, 0)) D.upper}
    {hlM : CurveFamily.Crosses D.lower (bandCurve G (τ, 0))}
    {hlu : CurveFamily.Crosses D.lower D.upper}
    {h₂ : circleSet D.lower ∩ circleSet (bandCurve G (τ, 0)) ∩ circleSet D.upper = ∅}
    (Δ : MultiAnalyticData
      (withTriple (isDiagramFamily_lower D) hM (isDiagramFamily_upper D) hlM hMβ hlu h₂))
    (π' : Equiv.Perm (Fin D.d)) {u ρ : Fin D.d → ℝ}
    (hρ : ∀ k (m : ℤ), π + m * (2 * π) ∉
      if u k < π then Icc (-ρ k) (u k + ρ k) else Icc (u k - ρ k) (2 * π + ρ k))
    {p y : Fin D.d → D.Surface}
    (hK : ∀ k, ∃ K E Φ Ψ φ, HS.IsTranslateRegion (circleSet D.upper) (D.upper (π' k))
        (D.lower k) (bandCurve G (τ, 0) k) K E Φ Ψ φ ∧
        K ⊆ G k '' ((if u k < π then Icc (-ρ k) (u k + ρ k)
          else Icc (u k - ρ k) (2 * π + ρ k)) ×ˢ Icc (-(3 * τ)) (3 * τ)) ∧
        Ψ (-Complex.I) = p k ∧ Ψ Complex.I = y k ∧ Ψ (-1) = G k (0, 0))
    {Y V : SymmetricProductSpace D.Surface D.d} (hY : Y = SymmetricProductSpace.mk y)
    (hV : V = SymmetricProductSpace.mk p) {T : ℝ} (hT : 1 ≤ T)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hJlim : Tendsto (fun n => J n 1) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))))
    {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF : ∀ n, IsTriangleFamily (range ∘ D.lower) (range ∘ bandCurve G (τ, 0)) (range ∘ D.upper)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
    (hFlim : Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d))) :
    ∀ᶠ n in atTop, (rigidTriangles (range ∘ D.lower) (range ∘ bandCurve G (τ, 0))
      (range ∘ D.upper) D.w (F n) (startPoint G) Y V).ncard = 1 := by
  choose K E Φ Ψ φ hK1 hK2 hK4 hK5 hK6 using hK
  have hstrip : ∀ k (I : Set ℝ),
      G k '' (I ×ˢ Icc (-(3 * τ)) (3 * τ)) ⊆ G k '' {p | |p.2| < 1} := fun k I =>
    image_mono fun p hp => show |p.2| < 1 from
      abs_lt.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  exact eventually_ncard_of_bandRegions Δ (j := 1) (l := 0) (by decide) (by decide) (by decide)
    hwit hG hτ (by linarith) (fun k => range_wave_eq hG k)
    (fun k t h => sin_eq_zero_of_mem_lower hG hcore hτ (by linarith) h)
    (fun k θ _ => eventually_mem_lower_iff hG hcore k θ) ⟨0, D.d_pos⟩
    (R := fun _ => ∅) (fun _ _ => rfl) (fun _ => by simp) (fun _ _ _ _ => by simp)
    (fun k t h => absurd ((mem_circleSet_lower_band hG hcore (by simp)).2 rfl) h)
    (fun _ _ _ _ => ⟨False, by simp⟩) Real.sin_pi (by simp) π' hK1
    (lo := fun k => if u k < π then -ρ k else u k - ρ k)
    (hi := fun k => if u k < π then u k + ρ k else 2 * π + ρ k)
    (r := fun _ => 3 * τ) (fun _ => by linarith)
    (fun k => (hK2 k).trans (image_mono (prod_mono (by split_ifs <;> exact subset_rfl) subset_rfl)))
    (fun k m hm => hρ k m (by split_ifs at hm ⊢ <;> exact hm))
    (fun k => circleSet_inter_band_subset hG
      (fun k' => (hcore k').trans_subset (range_subset_iff.2 fun u =>
        mem_image_of_mem (G k') (show |((u, 0) : ℝ × ℝ).2| < 1 by simp)))
      ((hK2 k).trans (hstrip k _)))
    (fun k => circleSet_inter_band_subset hG
      (range_wave_subset_band hG hτ (by linarith)) ((hK2 k).trans (hstrip k _)))
    (congrArg SymmetricProductSpace.mk (funext fun k => (hK6 k).symm))
    (hY.trans (congrArg SymmetricProductSpace.mk (funext fun k => (hK5 k).symm)))
    (hV.trans (congrArg SymmetricProductSpace.mk (funext fun k => (hK4 k).symm)))
    hT hJ hJlim hF hFlim

/-- **The units.**  For small windows at the crossings, a thin band sum and then a small wave,
partners and pairs of the slide without a cycle make a matched slide. -/
theorem eventually_isSlideMatched_of_partners
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (hcore : ∀ k, range (D.lower k) = range fun u => G k (u, 0))
    (hwit : IsCircleWitness (range D.w) Q D.lower D.upper)
    (hzero : ∀ k, G k (0, 0) ∉ circleSet D.upper ∧ G k (π, 0) ∉ circleSet D.upper)
    (hψ : IsBandPath G (circleSet D.upper) s j ψ u₀ w₀ δ)
    (hψK : Disjoint (pathRect ψ δ 1) (range D.w ∪ Q)) :
    ∃ U : D.Surface → Set D.Surface, (∀ p ∈ circleSet D.lower ∩ circleSet D.upper, U p ∈ 𝓝 p) ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ c, IsBandSum G s j ψ u₀ w₀ ε η c →
      ∀ (hc : IsDiagramFamily D c) (hcβ : CurveFamily.Crosses c D.upper),
      IsCircleWitness (range D.w) Q c D.upper →
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ (hM : IsDiagramFamily D (bandCurve G (τ, 0)))
        (hMβ : CurveFamily.Crosses (bandCurve G (τ, 0)) D.upper)
        (hMc : CurveFamily.Crosses (bandCurve G (τ, 0)) c)
        (hlM : CurveFamily.Crosses D.lower (bandCurve G (τ, 0)))
        (hlu : CurveFamily.Crosses D.lower D.upper)
        (h₁ : circleSet (bandCurve G (τ, 0)) ∩ circleSet c ∩ circleSet D.upper = ∅)
        (h₂ : circleSet D.lower ∩ circleSet (bandCurve G (τ, 0)) ∩ circleSet D.upper = ∅)
        (E : Type) (σ : D.Generator ≃ WaveGenerator hM hMβ)
        (e : D.Generator ⊕ (E ⊕ E) ≃ SlidGenerator hc hcβ),
        IsSlidePartners σ e U s j w₀ η → (∀ p, ¬ Relation.TransGen (SlideStep σ e) p p) →
          IsSlideMatched σ e hMc hlM hlu h₁ h₂ := by
  classical
  have hπ := Real.pi_pos
  obtain ⟨N, hN, hpairs⟩ := exists_pairWindows hG hcore hψ
  set X := circleSet D.lower ∩ circleSet D.upper
  have : Finite X := (FloerAnalysis.finite_curves_inter D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses).to_subtype
  choose ki mi ui hui huiπ hpi hmi using fun p : X => exists_crossing_angle hG hcore hzero p.2
  choose ρ hρ hρ0 hρπ using fun p : X => exists_window_margin (hui p) (huiπ p)
  choose W₁ hW₁ _ hreg using fun p : X => exists_slideRegions hG hcore hψ (ki p) (mi p) (hui p)
    (huiπ p) ((hpi p).symm ▸ hmi p) univ_mem (hρ p)
  set U : D.Surface → Set D.Surface :=
    fun p => N p ∩ if h : p ∈ X then W₁ ⟨p, h⟩ else univ with hU
  refine ⟨U, fun p hp => inter_mem (hN p) ?_, ?_⟩
  · rw [dif_pos hp]
    simpa only [hpi ⟨p, hp⟩] using hW₁ ⟨p, hp⟩
  filter_upwards [eventually_all.2 hreg, hpairs, Ioo_mem_nhdsGT hψ.pos] with ε hregε hpairε hε
  filter_upwards [eventually_all.2 hregε, hpairε, Ioo_mem_nhdsGT hψ.pos] with η hregη hpairη hη
  intro c hsum hc hcβ hwitc
  filter_upwards [eventually_all.2 fun p => hregη p c hsum, Ioo_mem_nhdsGT hη.1,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with τ hregτ hτ hτ4
  intro hM hMβ hMc hlM hlu h₁ h₂ E σ e hpart hacyc
  obtain ⟨hτ0, hτη⟩ := hτ
  have hτ2 : τ < 1 / 2 := by linarith [hτ4.2]
  have hstrip : ∀ (k : Fin D.d) (I : Set ℝ),
      G k '' (I ×ˢ Icc (-(3 * τ)) (3 * τ)) ⊆ G k '' {p | |p.2| < 1} := fun k I =>
    image_mono fun p hp => show |p.2| < 1 from
      abs_lt.2 ⟨by linarith [hp.2.1, hτ4.2], by linarith [hp.2.2, hτ4.2]⟩
  -- the data at the partners of one generator
  have hdata : ∀ x : D.Generator, ∃ (π' : Equiv.Perm (Fin D.d)) (q : Fin D.d → X)
      (y : Fin D.d → D.Surface), x.1 = SymmetricProductSpace.mk (fun k => (q k).1) ∧
      (σ x).1 = SymmetricProductSpace.mk y ∧
      ∀ k, ki (q k) = k ∧ mi (q k) = π' k ∧
        range (bandCurve G (τ, 0) k) ∩ range (D.upper (π' k)) ∩ W₁ (q k) = {y k} := by
    intro x
    obtain ⟨-, π', p, y, hxp, hxy, hpy⟩ := hpart.partner x
    have hpX : ∀ k, p k ∈ X := fun k =>
      ⟨mem_iUnion.2 ⟨k, (hpy k).1.1⟩, mem_iUnion.2 ⟨_, (hpy k).1.2⟩⟩
    refine ⟨π', fun k => ⟨p k, hpX k⟩, y, hxp, hxy, fun k => ?_⟩
    have hk : ki ⟨p k, hpX k⟩ = k := by
      obtain ⟨u, hu⟩ := (hcore k).subset (hpy k).1.1
      exact hG.eq_of_apply_eq _ k (_, 0) (u, 0) (by simp) (by simp)
        ((hpi ⟨p k, hpX k⟩).trans hu.symm)
    have hm : mi ⟨p k, hpX k⟩ = π' k := by_contra fun hne =>
      disjoint_left.1 (D.upper_disjoint hne) (hmi ⟨p k, hpX k⟩) (hpy k).1.2
    obtain ⟨z, -, hz, -⟩ := hregτ ⟨p k, hpX k⟩
    rw [hk, hm] at hz
    have hy : y k ∈ range (bandCurve G (τ, 0) k) ∩ range (D.upper (π' k)) ∩
        W₁ ⟨p k, hpX k⟩ :=
      ⟨(hpy k).2.1, (show y k ∈ N (p k) ∩ W₁ ⟨p k, hpX k⟩ by
        simpa only [hU, dif_pos (hpX k)] using (hpy k).2.2).2⟩
    refine ⟨hk, hm, hz.trans ?_⟩
    rw [hz, mem_singleton_iff] at hy
    rw [hy]
  have := D.finite_generator
  refine ⟨fun Δ J hJ hJlim T hT F hF hFlim => eventually_all.2 fun x => ?_,
    fun Δ J hJ hJlim T hT F hF hFlim => eventually_all.2 fun x => ?_, fun A => ?_, hacyc⟩
  · obtain ⟨π', q, y, hxp, hxy, hq⟩ := hdata x
    have hK : ∀ k, ∃ K E Φ Ψ φ, HS.IsTranslateRegion (circleSet D.upper) (D.upper (π' k))
        (bandCurve G (τ, 0) k) (c k) K E Φ Ψ φ ∧
        K ⊆ G k '' (Icc (min (ui (q k)) π - ρ (q k)) (max (ui (q k)) π + ρ (q k)) ×ˢ
          Icc (-(3 * τ)) (3 * τ)) ∧
        (∀ k', (K ∩ range (c k')).Nonempty → k' = k) ∧
        Ψ (-Complex.I) = y k ∧ Ψ Complex.I = (q k).1 ∧ Ψ (-1) = G k (π, 0) := fun k => by
      obtain ⟨z, -, hz, ⟨K, E, Φ, Ψ, φ, h1, h2, h3, h4, h5, h6⟩, -⟩ := hregτ (q k)
      rw [(hq k).1, (hq k).2.1, (hq k).2.2] at hz
      rw [(hq k).1, (hq k).2.1] at h1
      rw [(hq k).1] at h2 h3 h6
      rw [hpi] at h5
      exact ⟨K, E, Φ, Ψ, φ, h1, h2, h3, h4.trans (singleton_eq_singleton_iff.1 hz).symm, h5, h6⟩
    choose K E' Φ Ψ φ hK1 hK2 hK3 hK4 hK5 hK6 using hK
    obtain ⟨R, hRs, hRQ, hR₁, hR₂, hR₃, hθR⟩ := exists_slabFamily hG hψ hψK hsum hε.2 hη.2
    exact eventually_ncard_of_bandRegions Δ (j := 0) (l := 1) (by decide) (by decide) (by decide)
      hwitc hG hτ0 hτ2 (fun k => range_wave_eq hG k)
      (fun k t h => bandSum_mem_graph hG hψ hsum hε.2 hη.2 hτ0 hτη h)
      (fun k θ hθ => eventually_mem_bandSum_iff hG hψ hsum hε.2 hη.2 k hθ)
      s hRs hRQ hR₁ hR₂ hR₃ Real.sin_zero hθR π' hK1
      (r := fun _ => 3 * τ) (fun _ => by linarith [hτ4.2]) hK2
      (fun k m => hρ0 (q k) m)
      (fun k => circleSet_inter_band_subset hG
        (range_wave_subset_band hG hτ0 (by linarith)) ((hK2 k).trans (hstrip k _)))
      (fun k z hz => by
        obtain ⟨k', hk'⟩ := mem_iUnion.1 hz.1
        exact hK3 k k' ⟨z, hz.2, hk'⟩ ▸ hk')
      (congrArg SymmetricProductSpace.mk (funext fun k => (hK6 k).symm))
      (((hpart.partner x).1.trans hxp).trans
        (congrArg SymmetricProductSpace.mk (funext fun k => (hK5 k).symm)))
      (hxy.trans (congrArg SymmetricProductSpace.mk (funext fun k => (hK4 k).symm)))
      hT hJ (hJlim 1) hF hFlim
  · obtain ⟨π', q, y, hxp, hxy, hq⟩ := hdata x
    have hK : ∀ k, ∃ K E Φ Ψ φ, HS.IsTranslateRegion (circleSet D.upper) (D.upper (π' k))
        (D.lower k) (bandCurve G (τ, 0) k) K E Φ Ψ φ ∧
        K ⊆ G k '' ((if ui (q k) < π then Icc (-ρ (q k)) (ui (q k) + ρ (q k))
          else Icc (ui (q k) - ρ (q k)) (2 * π + ρ (q k))) ×ˢ Icc (-(3 * τ)) (3 * τ)) ∧
        Ψ (-Complex.I) = (q k).1 ∧ Ψ Complex.I = y k ∧ Ψ (-1) = G k (0, 0) := fun k => by
      obtain ⟨z, -, hz, -, K, E, Φ, Ψ, φ, h1, h2, h4, h5, h6⟩ := hregτ (q k)
      rw [(hq k).1, (hq k).2.1, (hq k).2.2] at hz
      rw [(hq k).1, (hq k).2.1] at h1
      rw [(hq k).1] at h2 h6
      rw [hpi] at h4
      exact ⟨K, E, Φ, Ψ, φ, h1, h2, h4, h5.trans (singleton_eq_singleton_iff.1 hz).symm, h6⟩
    exact eventually_ncard_startRegions hG hcore hwit hτ0 hτ4.2 Δ π' (fun k => hρπ (q k)) hK hxy
      hxp hT hJ (hJlim 1) hF hFlim
  · have : Finite (withCircles hc (isDiagramFamily_upper D) hcβ).Generator :=
      BasedDiagram.finite_generator _
    have : Finite E := Finite.of_injective (fun i => e (.inr (.inl i))) fun a b h => by
      simpa using e.injective h
    refine eventually_all.2 fun i => ?_
    obtain ⟨w, w', u, u', p, hw, hww, hw', -, -, hmu, hmu', hwU, hwU', huU, huU', -, hx, hy⟩ :=
      hpart.pair i
    obtain ⟨m, hm⟩ := mem_iUnion.1 hwU
    obtain ⟨m', hm'⟩ := mem_iUnion.1 hwU'
    obtain ⟨φ, V, L, x₀, x₁, P, e₀, e₁, e₂, e₃, hoff⟩ := hpairη c hsum w w' u u' hw hww hw' hwU
      hwU' (mem_iUnion.2 ⟨m, hmu m hm⟩) (mem_iUnion.2 ⟨m', hmu' m' hm'⟩) huU.1 huU'.1
    have hpts : ∀ a b : D.Surface, points (SymmetricProductSpace.mk (update (update p s a) j b)) =
        b ::ₘ a ::ₘ ((Finset.univ.erase j).erase s).val.map p := fun a b => by
      rw [FarFloer.Signs.points_mk_update_pair _ hψ.ne.symm, update_self]
      refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun k hk => update_of_ne ?_ _ _))
      exact (Finset.mem_erase.1 (Finset.mem_def.2 hk)).1
    exact eventually_hatMatrix_eq_one_of_rectangle A hwitc P
      (R := ((Finset.univ.erase j).erase s).val.map p)
      (by rw [hx, hpts, e₀, e₃]) (by rw [hy, hpts, e₁, e₂]) hoff

end FloerTheory.BorderedUniqueness.Lower

end
