import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FlatTranslates
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.RisenLens
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.TriangleReduction

/-!
# Triangles that vanish near the translates

There are points beside the idle crossings, off the circles, such that two classes of triangles
through the distinguished point with the same corners and without negative multiplicities that
vanish at them differ by a class of discs with the difference of their multiplicities everywhere.
At points off the thin strips the difference from any class that vanishes there is a class of
discs with the multiplicities of the other.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.exists_lensPoints`:
  the points.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.exists_class_vanishing`:
  off the strips.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.exists_class_of_lensPoints`:
  everywhere. -/

open scoped Manifold ContDiff Topology Real

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing _root_.FloerTheory.TorsionNonvanishing.WindFrame

open FurtherProofs.DInvariant

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

open FloerTheory.AbsoluteGrading (IsTorsionAt)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {d k : ℕ} {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- A point off a circle is off the thin strips about it. -/
theorem IsSmallTranslate.eventually_notMem_strip (hh : F.IsSmallTranslate n h) {q : Fin d} {w : X}
    (hw : w ∉ range (F.family A n h q)) :
    ∀ᶠ η in 𝓝 (0 : ℝ), ∀ s r, |r| < 1 → |r - h q s| ≤ 2 * |η| →
      F.windBand A n q (s, r) ≠ w := by
  by_cases hin : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ F.windBand A n q p = w
  · obtain ⟨⟨s₀, r₀⟩, hr₀, rfl⟩ := hin
    have hne : r₀ ≠ h q s₀ := fun e =>
      hw ⟨Circle.exp s₀, by rw [F.family_exp A n (hh.periodic q), ← e]⟩
    have ht : Tendsto (fun η : ℝ => 2 * |η|) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_abs (G := ℝ)).const_mul 2).tendsto 0
    filter_upwards [ht.eventually (gt_mem_nhds (abs_pos.2 (sub_ne_zero.2 hne)))] with η hη s r hr
      hsr e
    obtain ⟨e2, m, hm⟩ := (F.isBand_windBand A n q).injective (s, r) (s₀, r₀) hr hr₀ e
    simp only at e2 hm
    rw [show s = s₀ + m * (2 * π) by linarith, (hh.periodic q).int_mul, e2] at hsr
    linarith
  · exact Eventually.of_forall fun η s r hr _ e => hin ⟨(s, r), hr, e⟩

variable (A) in
/-- About each idle crossing there is a box off the lower circles, within the band. -/
theorem IsSmallTranslate.exists_lensBox (hh : F.IsSmallTranslate n h) (q : Fin d) (T : ℝ)
    (hT : F.windBand A n q (T, h q T) ∉ circleSet F.lower) :
    ∃ δ ρ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ρ ∧ (∀ s, |h q s| + ρ < 1) ∧
      ∀ s ∈ Icc (T - δ) (T + δ), ∀ r ∈ Icc (-1 : ℝ) 1,
        F.windBand A n q (s, h q s + ρ * r) ∉ circleSet F.lower := by
  have := F.isOfType.t2Space
  have hcl : IsClosed (circleSet F.lower) :=
    isClosed_iUnion_of_finite F.isCurveFamily_lower.isClosed_range
  have hc : Continuous fun p : ℝ × ℝ => F.windBand A n q (p.1, h q p.1 + p.2) :=
    (F.isBand_windBand A n q).contMDiff.continuous.comp
      (continuous_fst.prodMk (((hh.contDiff q).continuous.comp continuous_fst).add continuous_snd))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto (T, 0)).eventually (hcl.isOpen_compl.mem_nhds (by simpa using hT)))
  obtain ⟨s₀, -, hs₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_isMaxOn
    (nonempty_Icc.2 Real.two_pi_pos.le) (hh.contDiff q).continuous.abs.continuousOn
  have hmax : ∀ s, |h q s| ≤ |h q s₀| := fun s => by
    obtain ⟨y, hy, hsy⟩ := (hh.periodic q).exists_mem_Ico₀ Real.two_pi_pos s
    rw [hsy]
    exact hs₀ (Ico_subset_Icc_self hy)
  refine ⟨min (ε / 2) (1 / 2), min (ε / 2) ((1 - |h q s₀|) / 2), lt_min (by linarith)
    (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    lt_min (by linarith) (by linarith [hh.abs_lt q s₀]), fun s => ?_, fun s hs r hr => ?_⟩
  · have := min_le_right (ε / 2) ((1 - |h q s₀|) / 2)
    linarith [hmax s, hh.abs_lt q s₀]
  · refine hball (y := (s, min (ε / 2) ((1 - |h q s₀|) / 2) * r)) (max_lt ?_ ?_)
    · rw [Real.dist_eq]
      have := abs_le.2 (⟨by linarith [hs.1], by linarith [hs.2]⟩ :
        -min (ε / 2) (1 / 2) ≤ s - T ∧ s - T ≤ min (ε / 2) (1 / 2))
      linarith [min_le_left (ε / 2) (1 / 2)]
    · rw [Real.dist_eq, sub_zero, abs_mul]
      have h0 : 0 < min (ε / 2) ((1 - |h q s₀|) / 2) :=
        lt_min (by linarith) (by linarith [hh.abs_lt q s₀])
      rw [abs_of_pos h0]
      have := mul_le_mul_of_nonneg_left (abs_le.2 hr) h0.le
      linarith [min_le_left (ε / 2) ((1 - |h q s₀|) / 2)]

variable (A) in
/-- **The points beside the idle crossings**: the corners of the boxes about them, off the
circles and off the dual band of the index. -/
theorem IsSmallTranslate.exists_lensPoints (hh : F.IsSmallTranslate n h) (j : Fin k) {ψ : ℝ}
    (hψ : ∀ q, ∀ m : ℤ, F.windBand A n q (ψ + m * π, h q (ψ + m * π)) ∉ circleSet F.lower) :
    ∃ (δ ρ : Fin d → ℝ) (L : Set X), L.Finite ∧
      (∀ w ∈ L, w ∉ circleSet F.lower ∪ circleSet (F.family A n h) ∧
        ∀ p : ℝ × ℝ, |p.2| < 1 → F.dual j p ≠ w) ∧
      ∀ q, (0 < δ q ∧ δ q < 1 ∧ 0 < ρ q ∧ ∀ s, |h q s| + ρ q < 1) ∧
        (∀ s ∈ Icc (F.thetaAngle A n ψ q + π - δ q) (F.thetaAngle A n ψ q + π + δ q),
          ∀ r ∈ Icc (-1 : ℝ) 1, F.windBand A n q (s, h q s + ρ q * r) ∉ circleSet F.lower) ∧
        (q ≠ F.idx j → ∀ s r,
          (s = F.thetaAngle A n ψ q + π - δ q ∨ s = F.thetaAngle A n ψ q + π + δ q) →
          (r = -1 ∨ r = 1) → F.windBand A n q (s, h q s + ρ q * r) ∈ L) := by
  set T : Fin d → ℝ := fun q => F.thetaAngle A n ψ q + π with hT
  choose δ ρ hδ hδ1 hρ hρ1 hbox using fun q => hh.exists_lensBox A q (T q) (by
    obtain ⟨m, hm⟩ : ∃ m : ℤ, T q = ψ + m * π := by
      simp only [T, thetaAngle]
      split_ifs
      exacts [⟨1, by simp⟩, ⟨2, by push_cast; ring⟩]
    rw [hm]
    exact hψ q m)
  set f : Fin d → ℝ × ℝ → X := fun q e => F.windBand A n q (e.1, h q e.1 + ρ q * e.2) with hf
  refine ⟨δ, ρ, ⋃ q ∈ {q | q ≠ F.idx j}, f q '' ({T q - δ q, T q + δ q} ×ˢ {-1, 1}),
    (toFinite _).biUnion fun q _ => ((toFinite _).prod (toFinite _)).image _, fun w hw => ?_,
    fun q => ⟨⟨hδ q, hδ1 q, hρ q, hρ1 q⟩, hbox q, fun hq s r hs hr =>
      mem_iUnion₂.2 ⟨q, hq, (s, r), ⟨hs, hr⟩, rfl⟩⟩⟩
  obtain ⟨q, hq, ⟨s, r⟩, ⟨hs, hr⟩, rfl⟩ := mem_iUnion₂.1 hw
  have hr1 : |r| = 1 := by rcases hr with rfl | rfl <;> simp
  have hlt : |h q s + ρ q * r| < 1 := (abs_add_le _ _).trans_lt (by
    rw [abs_mul, hr1, abs_of_pos (hρ q), mul_one]
    exact hρ1 q s)
  refine ⟨fun hm => hm.elim (hbox q s ?_ r (abs_le.1 hr1.le)) fun hm => ?_,
    fun p hp e => hq (F.eq_idx_of_windBand_eq_dual hlt hp e.symm)⟩
  · rcases hs with rfl | rfl <;> constructor <;> linarith [hδ q]
  · obtain ⟨i, u, hu⟩ := mem_iUnion.1 hm
    obtain ⟨t, rfl⟩ := Circle.exp_surjective u
    rw [F.family_exp A n (hh.periodic i)] at hu
    obtain rfl := F.windBand_disjoint A n (hh.abs_lt i t) hlt hu
    obtain ⟨e2, m, hm⟩ := (F.isBand_windBand A n i).injective (t, h i t) (s, _)
      (hh.abs_lt i t) hlt hu
    simp only at e2 hm
    rw [show t = s + m * (2 * π) by linarith, (hh.periodic i).int_mul] at e2
    have : ρ i * r = 0 := by linarith
    rw [mul_eq_zero, or_iff_right (hρ i).ne'] at this
    rw [this, abs_zero] at hr1
    exact zero_ne_one hr1

namespace IsThetaShift

variable {j : Fin k} {η ψ : ℝ} (hs : F.IsThetaShift A j n h η ψ)

include hs

/-- A point off the thin strips and off the dual circle is off the second translates. -/
theorem notMem_erase_of_notMem_strip {w : X} (hdual : ∀ s, F.dual j (s, -3 / 4) ≠ w)
    (hstrip : ∀ q, q ≠ F.idx j → ∀ s r, |r - h q s| ≤ 2 * |η| → F.windBand A n q (s, r) ≠ w)
    (i : Fin d) : w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) i) := by
  rintro ⟨v, e⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective v
  rcases eq_or_ne i (F.idx j) with rfl | hi
  · exact hdual s (by rwa [hs.erase_idx_exp] at e)
  · rw [hs.erase_exp hi] at e
    refine hstrip i hi s _ ?_ e
    rw [add_sub_cancel_left, abs_mul]
    linarith [mul_le_of_le_one_right (abs_nonneg η) (Real.abs_sin_le_one (s - ψ)), abs_nonneg η]

variable [Nonempty X]

/-- **Off the strips**: the difference from a class that vanishes at points off the strips. -/
theorem exists_class_vanishing (hb : ∀ q s, |h q s| + 2 * |η| ≤ 1)
    {x g v : SymmetricProductSpace X d} (hxl : x ∈ torus (range ∘ F.lower))
    (hxA : x ∈ torus (range ∘ F.family A n h)) (hgl : g ∈ torus (range ∘ F.lower))
    (hgA : g ∈ torus (range ∘ F.family A n h)) (hvl : v ∈ torus (range ∘ F.lower))
    (hvA : v ∈ torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)))
    (φ₀ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h)) x g)
    {e : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) x
        (F.thetaPoint A j n h ψ) v}
    {e₀ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ))) g
        (F.thetaPoint A j n h ψ) v}
    (he : IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
      (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e 0)
    (he₀ : IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
      (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e₀ 0)
    {f : X → ℤ} (hf : HS.IsTriangleMultiplicities F.lower (F.family A n h)
      (F.family (A.erase j) n (F.shiftHeights j h η ψ)) e f)
    {W : Set X} (hW : ∀ w ∈ W, (∀ i, w ∉ range (F.lower i)) ∧
      (∀ i, w ∉ range (F.family A n h i)) ∧
      (∀ i, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) i)) ∧
      ∀ q, q ≠ F.idx j → ∀ s r, |r - h q s| ≤ 2 * |η| → F.windBand A n q (s, r) ≠ w)
    (h0 : ∀ w ∈ W, IsTriangleMultiplicity w e₀ 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h)) x g)
      (H : X → ℤ), IsMaslovIndex (range ∘ F.lower) (range ∘ F.family A n h) φ 0 ∧
      IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ H ∧ ∀ w ∈ W, H w = f w := by
  obtain ⟨f₀, hf₀⟩ := HS.exists_isTriangleMultiplicities e₀
  obtain ⟨φ, hφ, hmult⟩ := hs.exists_class_of_triangles hb hxl hxA hgl hgA hvl hvA φ₀ he he₀ hf hf₀
  rw [sub_zero] at hφ
  obtain ⟨H, hH⟩ := exists_isDomain φ
  refine ⟨φ, H, hφ, hH, fun w hwW => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hW w hwW
  have h0' := (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ e₀).unique (h0 w hwW)
    (hf₀ w h₁ h₂ h₃)
  have := (hH w (fun hm => hm.elim (fun hm => (mem_iUnion.1 hm).elim h₁) fun hm =>
    (mem_iUnion.1 hm).elim h₂) _).1 (hmult w h₁ h₂ h₃ h₄)
  omega

omit [Nonempty X] in
/-- A point of a second translate beside the idle crossing is off the other circles. -/
theorem notMem_beside {q : Fin d} (hq : q ≠ F.idx j) {δ ρ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    (hρ : |η| ≤ ρ)
    (hoff : ∀ s ∈ Icc (F.thetaAngle A n ψ q + π - δ) (F.thetaAngle A n ψ q + π + δ),
      ∀ r ∈ Icc (-1 : ℝ) 1, F.windBand A n q (s, h q s + ρ * r) ∉ circleSet F.lower) :
    (∀ i, F.family (A.erase j) n (F.shiftHeights j h η ψ) q
        (Circle.exp (F.thetaAngle A n ψ q + π + δ)) ∉ range (F.lower i)) ∧
      ∀ i, F.family (A.erase j) n (F.shiftHeights j h η ψ) q
        (Circle.exp (F.thetaAngle A n ψ q + π + δ)) ∉ range (F.family A n h i) := by
  set s := F.thetaAngle A n ψ q + π + δ with hs'
  have hρ0 : 0 < ρ := (abs_pos.2 hs.ne_zero).trans_le hρ
  have hsin : Real.sin (s - ψ) ≠ 0 := by
    have hpos := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith [Real.two_le_pi])
    rw [hs', thetaAngle]
    split_ifs
    · rw [show ψ + π + δ - ψ = δ + π by ring, Real.sin_add_pi]
      exact neg_ne_zero.2 hpos.ne'
    · rw [show ψ + π + π + δ - ψ = δ + 2 * π by ring, Real.sin_add_two_pi]
      exact hpos.ne'
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [hs.erase_exp hq] at hi
    refine hoff s ⟨by linarith, le_rfl⟩ (η * Real.sin (s - ψ) / ρ) (abs_le.1 ?_) ?_
    · rw [abs_div, abs_mul, abs_of_pos hρ0, div_le_one hρ0]
      exact (mul_le_of_le_one_right (abs_nonneg η) (Real.abs_sin_le_one _)).trans hρ
    · rw [mul_div_cancel₀ _ hρ0.ne']
      exact mem_iUnion.2 ⟨i, hi⟩
  · obtain ⟨rfl, ⟨hqj, -⟩ | ⟨-, m, hm⟩⟩ := hs.eq_or_eq_of_mem hi (mem_range_self _)
    · exact hq hqj
    · rw [hs.erase_exp hq] at hm
      have hlt := hs.small_shift.abs_lt q s
      rw [F.shiftHeights_of_ne hq] at hlt
      obtain ⟨e2, m', hm'⟩ := (F.isBand_windBand A n q).injective (s, _)
        (ψ + m * π, h q (ψ + m * π)) hlt (hs.small.abs_lt q _) hm
      simp only at e2 hm'
      have hper : h q (s + ((-m' : ℤ) : ℝ) * (2 * π)) = h q s :=
        (hs.small.periodic q).int_mul (-m') s
      rw [show s + ((-m' : ℤ) : ℝ) * (2 * π) = ψ + m * π by push_cast; linarith] at hper
      exact hsin ((mul_eq_zero.1 (by linarith : η * Real.sin (s - ψ) = 0)).resolve_left hs.ne_zero)

/-- **Everywhere**: two triangles without negative multiplicities that vanish beside the idle
crossings differ by a class of discs. -/
theorem exists_class_of_lensPoints (hd : 0 < d) (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
    (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ)
    {g : (hs.triple hd hA hA').Generator 0 1} {g' : (hs.triple hd hA hA').Generator 0 2}
    (φ₀ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (g.1 : SymmetricProductSpace X d) g.1)
    {e e₁ : TriangleClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (torus (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)))
      (g.1 : SymmetricProductSpace X d) (F.thetaPoint A j n h ψ) g'.1}
    (he : IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
      (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e 0)
    (he₁ : IsTriangleIndex (range ∘ F.lower) (range ∘ F.family A n h)
      (range ∘ F.family (A.erase j) n (F.shiftHeights j h η ψ)) e₁ 0)
    {f f₁ : X → ℤ} (hf : HS.IsTriangleMultiplicities F.lower (F.family A n h)
      (F.family (A.erase j) n (F.shiftHeights j h η ψ)) e f)
    (hf₁ : HS.IsTriangleMultiplicities F.lower (F.family A n h)
      (F.family (A.erase j) n (F.shiftHeights j h η ψ)) e₁ f₁)
    (hpos : ∀ w, (∀ l, w ∉ range (F.lower l)) → (∀ l, w ∉ range (F.family A n h l)) →
      (∀ l, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l)) → 0 ≤ f w ∧ 0 ≤ f₁ w)
    {δ ρ : Fin d → ℝ}
    (hbox : ∀ q, (0 < δ q ∧ δ q < 1 ∧ 0 < ρ q ∧ ∀ s, |h q s| + ρ q < 1) ∧
      ∀ s ∈ Icc (F.thetaAngle A n ψ q + π - δ q) (F.thetaAngle A n ψ q + π + δ q),
        ∀ r ∈ Icc (-1 : ℝ) 1, F.windBand A n q (s, h q s + ρ q * r) ∉ circleSet F.lower)
    (hη : ∀ q, |η| < ρ q)
    (hzero : ∀ q, q ≠ F.idx j → ∀ s r,
      (s = F.thetaAngle A n ψ q + π - δ q ∨ s = F.thetaAngle A n ψ q + π + δ q) →
      (r = -1 ∨ r = 1) → f (F.windBand A n q (s, h q s + ρ q * r)) = 0 ∧
        f₁ (F.windBand A n q (s, h q s + ρ q * r)) = 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
        (g.1 : SymmetricProductSpace X d) g.1) (H : X → ℤ),
      IsMaslovIndex (range ∘ F.lower) (range ∘ F.family A n h) φ 0 ∧
      IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ H ∧
      ∀ w, (∀ l, w ∉ range (F.lower l)) → (∀ l, w ∉ range (F.family A n h l)) →
        (∀ l, w ∉ range (F.family (A.erase j) n (F.shiftHeights j h η ψ) l)) →
        H w = f w - f₁ w := by
  have ha := F.isCurveFamily_lower
  have hB := hs.small.isCurveFamily A
  have hC := hs.small_shift.isCurveFamily (A.erase j)
  have hac := hs.small_shift.crosses_lower_family (A.erase j)
  have hθ := hs.thetaPoint_mem
  obtain ⟨t₀, ht₁, ht₂⟩ := HS.exists_angle_notMem_two ha hC hB
    (Duality.crosses_symm hac) (Duality.crosses_symm hs.crosses) (F.idx j)
  obtain ⟨i₀, hi₀⟩ := HS.exists_hasJump_third ha hB hC hf₁ ht₁ ht₂
  obtain ⟨i₁, hi₁⟩ := HS.exists_hasJump_third ha hB hC hf ht₁ ht₂
  have hdual : i₁ = i₀ := by
    refine hs.hasJump_dual_eq φ₀ hf hf₁ (fun hmem => ?_) (fun hmem => ?_) hi₁ hi₀
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      exact ht₁ i (by rwa [hs.erase_idx_exp])
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
      exact ht₂ i (by rwa [hs.erase_idx_exp])
  obtain ⟨φ, hφ, hmult⟩ := HS.exists_class_difference_third ha hB hC
    (hs.small.crosses_lower_family A) hs.crosses hac g.2.1 g.2.2 g.2.1 g.2.2 hθ.1 hθ.2 g'.2.1
    g'.2.2 he₁ he hf₁ hf fun q => by
      obtain ⟨⟨hδ, hδ1, -, hρ1⟩, hoff⟩ := hbox q
      rcases eq_or_ne q (F.idx j) with rfl | hq
      · exact ⟨t₀, i₀, ht₁, ht₂, hdual ▸ hi₁, hi₀⟩
      · obtain ⟨h₁, h₂⟩ := hs.notMem_beside hq hδ hδ1 (hη q).le hoff
        exact ⟨_, 0, h₁, h₂,
          hs.hasJump_third_zero hd hA hA' (θ := ⟨_, hθ⟩) rfl e hf
            (fun w a b c => (hpos w a b c).1) hq hδ hδ1 (hη q) hρ1 hoff
            fun s r hs' hr => (hzero q hq s r hs' hr).1,
          hs.hasJump_third_zero hd hA hA' (θ := ⟨_, hθ⟩) rfl e₁ hf₁
            (fun w a b c => (hpos w a b c).2) hq hδ hδ1 (hη q) hρ1 hoff
            fun s r hs' hr => (hzero q hq s r hs' hr).2⟩
  rw [sub_zero] at hφ
  obtain ⟨H, hH⟩ := exists_isDomain φ
  exact ⟨φ, H, hφ, hH, fun w h₁ h₂ h₃ => ((hH w (fun hm => hm.elim
    (fun hm => (mem_iUnion.1 hm).elim h₁) fun hm => (mem_iUnion.1 hm).elim h₂) _).1
      (hmult w h₁ h₂ h₃)).symm⟩

end IsThetaShift

/-- A class from a torsion generator to itself of index zero has a periodic domain. -/
theorem IsWinding.isPeriodicDomain_of_selfClass [Nonempty X] (hw : F.IsWinding n h) (hd : 0 < d)
    {y : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z (hw.z_notMem A)).Generator}
    (hy : IsTorsionAt _ y)
    {φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.family A n h))
      (y.1 : SymmetricProductSpace X d) y.1}
    {G : X → ℤ} (hμ : IsMaslovIndex (range ∘ F.lower) (range ∘ F.family A n h) φ 0)
    (hG : IsDomain (range ∘ F.lower) (range ∘ F.family A n h) φ G) :
    IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} G := by
  have hz : F.z ∈ offCurves (range ∘ F.lower) (range ∘ F.family A n h) := hw.z_notMem A
  have h0 : G F.z = 0 := by
    have := hy (HeegaardFloer.maslovDifference 0 fun _ : Fin 1 => G F.z)
      ⟨φ, 0, fun _ => G F.z, hμ, fun _ => (hG F.z hz _).2 rfl, rfl⟩
    simpa [HeegaardFloer.maslovDifference] using this
  have hp : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h))
      (range fun _ : Fin 1 => F.z) fun p => G p - 0 :=
    (hw.isSmallTranslate.diagram hd A (hw.isPreconnected A) F.z
      (hw.z_notMem A)).isPeriodicDomain_sub_const (x := y) hG (c := 0) fun _ => h0
  simpa [range_const] using hp

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
