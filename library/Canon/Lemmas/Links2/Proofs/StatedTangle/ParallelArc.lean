/-
Simple arcs of a surface that are homotopic with ends moving in the boundary.
-/
import Canon.Lemmas.QuantumTrace.BadArc.CornerBand
import Canon.Lemmas.Skein.CornerEnd
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Other.Proofs.Skein.Stated.Reduced
import Canon.Skein.MullerBasis

/-!
# Parallel arcs

The proofs call two arcs of tangles homotopic when their projections to the surface are homotopic
with ends moving in the boundary (`Canon.Skein.Tangle.AreHomotopicArcs`), and an arc parallel to a
corner when it is homotopic to the corner arc there.  Officially a corner arc at a boundary puncture
is told by what it cuts off, through a topological chart at the puncture
(`Skein.IsCornerCurveAt`).  Here the notion of the proofs is formed for all curves of a surface, and
the official corner arcs at one puncture are shown to be parallel.

## Main definitions

* `Published2.Links.StatedTangle.IsSimpleArc`: simple arcs that meet the boundary in their ends.
* `Published2.Links.StatedTangle.IsParallel`: curves homotopic with ends moving in the boundary.

## Main results

* `Published2.Links.StatedTangle.areHomotopicArcs_iff`: the notion of the proofs.
* `Published2.Links.StatedTangle.isParallel_of_eventually_mem`: two charts at one puncture have
  parallel standard curves.
* `Published2.Links.StatedTangle.IsSimpleArc.isParallel_of_isCornerCurveAt`: a corner arc at the
  puncture of a chart is parallel to the standard curve of the chart.
-/

open Set Topology Filter Skein Canon.Skein Skein.PuncturedHalfPlane
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- The curve `γ` on `[0, 1]` is a simple arc of the surface that meets the boundary exactly in its
two ends. -/
structure IsSimpleArc (γ : ℝ → F) : Prop where
  continuousOn : ContinuousOn γ (Icc 0 1)
  injOn : InjOn γ (Icc 0 1)
  mem_boundary_iff : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1

/-- The curve `γ` on `[0, 1]` is homotopic to the curve `γ'`, perhaps turned round, the ends moving
in the boundary. -/
def IsParallel (γ γ' : ℝ → F) : Prop :=
  ∃ (r : Bool) (H : ℝ × ℝ → F), ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (0, t) = γ t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, H (1, t) = γ' (if r then 1 - t else t)) ∧
    ∀ b, ∀ s ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (H (s, endTime b))

/-- Two arcs of tangles are homotopic in the sense of the proofs when their projections are parallel
curves. -/
theorem areHomotopicArcs_iff [IsManifold (𝓡∂ 2) ∞ F] {T T' : Tangle F} {i : Fin T.numArcs}
    {j : Fin T'.numArcs} : T.AreHomotopicArcs i T' j ↔
      IsParallel (fun t => (T.arc i t).proj.1) fun t => (T'.arc j t).proj.1 :=
  Iff.rfl

namespace IsParallel

variable {γ γ' γ'' : ℝ → F}

/-- A parameter turned round is a parameter. -/
theorem turn_mem {r : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (if r then 1 - t else t) ∈ Icc (0 : ℝ) 1 := by
  cases r <;> simp_all

/-- The parameter of an end, turned round, is that of an end. -/
theorem exists_turn_endTime (r b : Bool) :
    ∃ b', (if r then 1 - endTime b else endTime b) = endTime b' := by
  cases r
  · exact ⟨b, rfl⟩
  · exact ⟨!b, by cases b <;> simp [endTime]⟩

/-- Curves that agree on `[0, 1]` may replace each other. -/
theorem congr (h : IsParallel γ γ') {δ δ' : ℝ → F} (e : ∀ t ∈ Icc (0 : ℝ) 1, δ t = γ t)
    (e' : ∀ t ∈ Icc (0 : ℝ) 1, δ' t = γ' t) : IsParallel δ δ' := by
  obtain ⟨r, H, hH, h₀, h₁, hb⟩ := h
  exact ⟨r, H, hH, fun t ht => (h₀ t ht).trans (e t ht).symm,
    fun t ht => (h₁ t ht).trans (e' _ (turn_mem ht)).symm, hb⟩

/-- Being homotopic with ends moving in the boundary is symmetric. -/
theorem symm (h : IsParallel γ γ') : IsParallel γ' γ := by
  obtain ⟨r, H, hH, h₀, h₁, hb⟩ := h
  refine ⟨r, fun p => H (1 - p.1, if r then 1 - p.2 else p.2),
    hH.comp (Continuous.continuousOn ((continuous_const.sub continuous_fst).prodMk
      (Continuous.if_const _ (by fun_prop) (by fun_prop)))) fun p hp =>
        ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, turn_mem hp.2⟩,
    fun t ht => ?_, fun t ht => ?_, fun b s hs => ?_⟩
  · simp only [sub_zero]
    rw [h₁ _ (turn_mem ht)]
    cases r <;> simp
  · simp only [sub_self]
    exact h₀ _ (turn_mem ht)
  · obtain ⟨b', e⟩ := exists_turn_endTime r b
    simp only [e]
    exact hb b' _ ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- A curve may be turned round. -/
theorem of_turn (h : IsParallel γ fun t => γ' (1 - t)) : IsParallel γ γ' := by
  obtain ⟨r, H, hH, h₀, h₁, hb⟩ := h
  refine ⟨!r, H, hH, h₀, fun t ht => (h₁ t ht).trans (congrArg γ' ?_), hb⟩
  cases r <;> simp

/-- Being homotopic with ends moving in the boundary is transitive. -/
theorem trans (h : IsParallel γ γ') (h' : IsParallel γ' γ'') : IsParallel γ γ'' := by
  obtain ⟨r, H, hH, h₀, h₁, hb⟩ := h
  obtain ⟨r', H', hH', h₀', h₁', hb'⟩ := h'
  refine ⟨r ^^ r', fun p => if p.1 ≤ 1 / 2 then H (2 * p.1, p.2) else
    H' (2 * p.1 - 1, if r then 1 - p.2 else p.2), ?_, fun t ht => ?_, fun t ht => ?_,
    fun b s hs => ?_⟩
  · refine ContinuousOn.if (fun p hp => ?_) ?_ ?_
    · have e : p.1 = 1 / 2 := by
        simpa using frontier_le_subset_eq continuous_fst continuous_const hp.2
      simp only [e]
      norm_num
      rw [h₁ _ hp.1.2, h₀' _ (turn_mem hp.1.2)]
    · refine hH.comp (Continuous.continuousOn (by fun_prop)) fun p hp => ⟨?_, hp.1.2⟩
      have e : p.1 ≤ 1 / 2 :=
        closure_minimal (subset_refl _) (isClosed_le continuous_fst continuous_const) hp.2
      exact ⟨by linarith [hp.1.1.1], by linarith⟩
    · refine hH'.comp (Continuous.continuousOn (Continuous.prodMk (by fun_prop)
        (Continuous.if_const _ (by fun_prop) (by fun_prop)))) fun p hp => ⟨?_, turn_mem hp.1.2⟩
      have e : 1 / 2 ≤ p.1 := closure_minimal (fun q hq => (not_le.1 hq).le)
        (isClosed_le continuous_const continuous_fst) hp.2
      exact ⟨by linarith, by linarith [hp.1.1.2]⟩
  · norm_num
    exact h₀ t ht
  · norm_num
    rw [h₁' _ (turn_mem ht)]
    cases r <;> cases r' <;> simp
  · by_cases hc : s ≤ 1 / 2
    · simp only [if_pos hc]
      exact hb b _ ⟨by linarith [hs.1], by linarith⟩
    · obtain ⟨b', e⟩ := exists_turn_endTime r b
      simp only [if_neg hc, e]
      exact hb' b' _ ⟨by linarith [not_le.1 hc], by linarith [hs.2]⟩

end IsParallel

/-- **Homotopies in a chart at a boundary puncture.**  Two curves of the half-plane that meet the
boundary exactly in their ends, and these at the same sides of the origin, have images under the
chart that are homotopic with ends moving in the boundary. -/
theorem isParallel_comp {ψ : EuclideanHalfSpace 2 → F} (hψ : IsCornerChart (𝓡∂ 2) ψ)
    {g c : ℝ → EuclideanHalfSpace 2} (hg : ContinuousOn g (Icc 0 1))
    (hc : ContinuousOn c (Icc 0 1)) (hi : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (g t).1 0)
    (he : ∀ b, (g (endTime b)).1 0 = 0 ∧ (c (endTime b)).1 0 = 0 ∧
      0 < (g (endTime b)).1 1 * (c (endTime b)).1 1)
    (hi' : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (c t).1 0) :
    IsParallel (fun t => ψ (g t)) fun t => ψ (c t) := by
  have hx (k : Fin 2) : Continuous fun x : EuclideanHalfSpace 2 => x.1 k :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  set s : ℝ → ℝ := fun u => projIcc (0 : ℝ) 1 zero_le_one u with hs
  have hs01 (u : ℝ) : 0 ≤ s u ∧ s u ≤ 1 := (projIcc (0 : ℝ) 1 zero_le_one u).2
  have hsc : Continuous s := continuous_subtype_val.comp continuous_projIcc
  let K : ℝ × ℝ → EuclideanHalfSpace 2 := fun p =>
    pt ((1 - s p.1) * (g p.2).1 0 + s p.1 * (c p.2).1 0)
      ((1 - s p.1) * (g p.2).1 1 + s p.1 * (c p.2).1 1)
      (add_nonneg (mul_nonneg (by linarith [(hs01 p.1).2]) (g p.2).2)
        (mul_nonneg (hs01 p.1).1 (c p.2).2))
  have hKc : ContinuousOn K (Icc 0 1 ×ˢ Icc 0 1) := by
    refine (IsInducing.subtypeVal : IsInducing (Subtype.val : EuclideanHalfSpace 2 →
      EuclideanSpace ℝ (Fin 2))).continuousOn_iff.2 ?_
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    have h1 : ContinuousOn (fun p : ℝ × ℝ => s p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
      (hsc.comp continuous_fst).continuousOn
    have hgk (k : Fin 2) : ContinuousOn (fun p : ℝ × ℝ => (g p.2).1 k) (Icc 0 1 ×ˢ Icc 0 1) :=
      (hx k).comp_continuousOn (hg.comp continuous_snd.continuousOn fun p hp => hp.2)
    have hck (k : Fin 2) : ContinuousOn (fun p : ℝ × ℝ => (c p.2).1 k) (Icc 0 1 ×ˢ Icc 0 1) :=
      (hx k).comp_continuousOn (hc.comp continuous_snd.continuousOn fun p hp => hp.2)
    fin_cases i
    · exact ((continuousOn_const.sub h1).mul (hgk 0)).add (h1.mul (hck 0))
    · exact ((continuousOn_const.sub h1).mul (hgk 1)).add (h1.mul (hck 1))
  have hpos {a b u : ℝ} (hu : 0 ≤ u ∧ u ≤ 1) (ha : 0 < a) (hb : 0 < b) :
      0 < (1 - u) * a + u * b := by
    rcases hu.2.lt_or_eq with h | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) ha) (mul_nonneg hu.1 hb.le)
    · simpa using hb
  have hend (b : Bool) (u : ℝ) : (K (u, endTime b)).1 0 = 0 ∧ K (u, endTime b) ≠ 0 := by
    obtain ⟨h0, h0', h1⟩ := he b
    refine ⟨by simp [K, h0, h0'], ne_zero_of_val (Or.inr ?_)⟩
    simp only [K, pt_val_one]
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact (hpos (hs01 u) ha hb).ne'
    · have := hpos (hs01 u) (neg_pos.2 ha) (neg_pos.2 hb)
      intro h
      linarith
  have hne : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, K p ≠ 0 := by
    rintro ⟨u, t⟩ ⟨-, ht⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with h | h | h
    · exact (congrArg (fun x => K (u, x) ≠ 0) h).mpr (hend false u).2
    · exact (congrArg (fun x => K (u, x) ≠ 0) h).mpr (hend true u).2
    · refine ne_zero_of_val (Or.inl ?_)
      simp only [K, pt_val_zero]
      exact (hpos (hs01 u) (hi t h) (hi' t h)).ne'
  have h0 : s 0 = 0 := by simp [hs]
  have h1 : s 1 = 1 := by simp [hs]
  refine ⟨false, fun p => ψ (K p), hψ.1.comp hKc hne, fun t _ => congrArg ψ ?_,
    fun t _ => congrArg ψ ?_, fun b u _ => (hψ.2.2 _ (hend b u).2).2 (hend b u).1⟩
  · exact ext_val (by simp [K, h0]) (by simp [K, h0])
  · exact ext_val (by simp [K, h1]) (by simp [K, h1])

/-- The small squares at the origin of the half-plane form a basis of its neighbourhoods. -/
theorem exists_square_subset {s : Set (EuclideanHalfSpace 2)} (hs : s ∈ 𝓝 0) :
    ∃ δ > 0, δ ≤ 3 ∧ ∀ x : EuclideanHalfSpace 2, x.1 0 < δ → |x.1 1| < δ → x ∈ s := by
  obtain ⟨U, hU, hUs⟩ := mem_nhds_induced Subtype.val (0 : EuclideanHalfSpace 2) s |>.1 hs
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨min (ε / 2) 3, by positivity, min_le_right _ _, fun x h₀ h₁ => hUs (hball ?_)⟩
  rw [Metric.mem_ball, show (0 : EuclideanHalfSpace 2).val = 0 from rfl, dist_zero_right,
    EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  have e0 : x.1 0 < ε / 2 := h₀.trans_le (min_le_left _ _)
  have e1 : |x.1 1| < ε / 2 := h₁.trans_le (min_le_left _ _)
  rw [Real.sqrt_lt (by positivity) hε.le]
  nlinarith [x.2, abs_lt.1 e1, abs_nonneg (x.1 1)]

/-- The points of a small square lie in the standard half-disc. -/
theorem mem_standardHalfDisc {δ : ℝ} (hδ : δ ≤ 3) {x : EuclideanHalfSpace 2} (h₀ : x.1 0 < δ)
    (h₁ : |x.1 1| < δ) : x ∈ standardHalfDisc := fun k => by
  fin_cases k
  · exact (abs_of_nonneg x.2).le.trans (h₀.le.trans hδ)
  · exact h₁.le.trans hδ

/-- A chart at a boundary puncture leaves every compact set near the puncture. -/
theorem exists_pos_forall_notMem {ψ : EuclideanHalfSpace 2 → F} (hψ : IsCornerChart (𝓡∂ 2) ψ)
    {K : Set F} (hK : IsCompact K) :
    ∃ δ > 0, δ ≤ 3 ∧ ∀ x : EuclideanHalfSpace 2, x ≠ 0 → x.1 0 < δ → |x.1 1| < δ → ψ x ∉ K := by
  have hT2 : T2Space (EuclideanHalfSpace 2) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have hP := (hψ.2.1.isCompact_preimage hK).image continuous_subtype_val
  obtain ⟨δ, hδ, hδ3, h⟩ := exists_square_subset (hP.isClosed.isOpen_compl.mem_nhds
    (x := 0) fun ⟨y, _, hy⟩ => y.2.2 hy)
  exact ⟨δ, hδ, hδ3, fun x hx h₀ h₁ hxK =>
    h x h₀ h₁ ⟨⟨x, mem_standardHalfDisc hδ3 h₀ h₁, hx⟩, hxK, rfl⟩⟩

/-- The standard curve of the half-plane. -/
abbrev standardCurve : ℝ → EuclideanHalfSpace 2 :=
  arch fun t => 2 * t - 1

/-- The standard curve meets the boundary line exactly in its ends, on the two sides of the
origin. -/
theorem standardCurve_spec :
    Continuous standardCurve ∧ (∀ t ∈ Ioo (0 : ℝ) 1, 0 < (standardCurve t).1 0) ∧
      ∀ b, (standardCurve (endTime b)).1 0 = 0 ∧
        (standardCurve (endTime b)).1 1 = cond b 1 (-1) := by
  refine ⟨(((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => by
    fin_cases j <;> simp <;> fun_prop)).subtype_mk _ : Continuous (arch fun t : ℝ => 2 * t - 1)),
    fun t ht => ?_, fun b => ?_⟩
  · rw [arch_val_zero]
    exact lt_max_of_lt_left (mul_pos ht.1 (by linarith [ht.2]))
  · rw [arch_val_zero, arch_val_one]
    cases b <;> norm_num [endTime]

/-- **Charts at one boundary puncture.**  If two charts of a surface are at the same boundary
puncture, then their standard curves are homotopic with ends moving in the boundary. -/
theorem isParallel_of_eventually_mem {ψ₀ ψ : EuclideanHalfSpace 2 → F}
    (hψ₀ : IsCornerChart (𝓡∂ 2) ψ₀) (hψ : IsCornerChart (𝓡∂ 2) ψ)
    (h : ∀ᶠ x in 𝓝[≠] (0 : EuclideanHalfSpace 2), ψ x ∈ ψ₀ '' (standardHalfDisc \ {0})) :
    IsParallel (fun t => ψ (standardCurve t)) fun t => ψ₀ (standardCurve t) := by
  have hx (k : Fin 2) : Continuous fun x : EuclideanHalfSpace 2 => x.1 k :=
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  -- a small square, read in the other chart
  obtain ⟨δ, hδ, hδ3, hmem⟩ : ∃ δ > (0 : ℝ), δ ≤ 3 ∧ ∀ x : EuclideanHalfSpace 2, x ≠ 0 →
      x.1 0 < δ → |x.1 1| < δ → ∃ z ∈ standardHalfDisc \ {0}, ψ₀ z = ψ x := by
    obtain ⟨δ, hδ, hδ3, h⟩ := exists_square_subset (mem_nhdsWithin_iff_eventually.1 h)
    exact ⟨δ, hδ, hδ3, fun x hx h₀ h₁ => h x h₀ h₁ hx⟩
  choose! y hyD hy using hmem
  set Q : Set (EuclideanHalfSpace 2) := {x | x ≠ 0 ∧ x.1 0 < δ ∧ |x.1 1| < δ} with hQ
  have hyc : ContinuousOn y Q := by
    have hc : Continuous fun x : Q => (⟨y x, hyD x x.2.1 x.2.2.1 x.2.2.2⟩ :
        ↥(standardHalfDisc \ ({0} : Set (EuclideanHalfSpace 2)))) :=
      hψ₀.2.1.isEmbedding.continuous_iff.2 ((hψ.1.mono fun x hx => hx.1).domRestrict.congr
        fun x => (hy x x.2.1 x.2.2.1 x.2.2.2).symm)
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hc)
  have hy0 : ∀ x ∈ Q, (y x).1 0 = 0 ↔ x.1 0 = 0 := fun x hx => by
    rw [← hψ₀.2.2 _ (hyD x hx.1 hx.2.1 hx.2.2).2, hy x hx.1 hx.2.1 hx.2.2]
    exact hψ.2.2 x hx.1
  -- the two rays of the boundary
  set f : ℝ → ℝ := fun u => (y (bd u)).1 1 with hf
  have hbQ : ∀ u : ℝ, u ≠ 0 → |u| < δ → bd u ∈ Q := fun u hu h =>
    ⟨bd_ne_zero hu, by simpa [bd] using hδ, by simpa [bd] using h⟩
  have hf0 : ∀ u : ℝ, u ≠ 0 → |u| < δ → f u ≠ 0 := fun u hu h h' =>
    (hyD _ (hbQ u hu h).1 (hbQ u hu h).2.1 (hbQ u hu h).2.2).2
      (ext_val ((hy0 _ (hbQ u hu h)).2 (by simp [bd])) h')
  have hfi : ∀ u v : ℝ, u ≠ 0 → v ≠ 0 → |u| < δ → |v| < δ → f u = f v → u = v := by
    intro u v hu hv hu' hv' e
    have e1 : y (bd u) = y (bd v) :=
      ext_val (((hy0 _ (hbQ u hu hu')).2 (by simp [bd])).trans
        ((hy0 _ (hbQ v hv hv')).2 (by simp [bd])).symm) e
    have e2 : ψ (bd u) = ψ (bd v) := by
      rw [← hy _ (hbQ u hu hu').1 (hbQ u hu hu').2.1 (hbQ u hu hu').2.2,
        ← hy _ (hbQ v hv hv').1 (hbQ v hv hv').2.1 (hbQ v hv hv').2.2, e1]
    have hD : ∀ w : ℝ, w ≠ 0 → |w| < δ → bd w ∈ standardHalfDisc \ {0} := fun w hw hw' =>
      ⟨mem_standardHalfDisc hδ3 (hbQ w hw hw').2.1 (hbQ w hw hw').2.2, (hbQ w hw hw').1⟩
    have e3 := congrArg Subtype.val
      (hψ.2.1.injective (a₁ := ⟨bd u, hD u hu hu'⟩) (a₂ := ⟨bd v, hD v hv hv'⟩) e2)
    simpa [bd] using congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) e3
  have hfs : ∀ ε > 0, ∃ u > 0, ∀ v : ℝ, v ≠ 0 → |v| < u → |v| < δ → |f v| < ε := by
    intro ε hε
    have hcl : IsClosed {z : EuclideanHalfSpace 2 | ε ≤ |z.1 1|} :=
      isClosed_le continuous_const (hx 1).abs
    have hK := ((TwoPunctures.isCompact_standardHalfDisc.inter_right hcl).image_of_continuousOn
      (hψ₀.1.mono fun z hz hz0 => ?_))
    · obtain ⟨u, hu, -, h⟩ := exists_pos_forall_notMem hψ hK
      refine ⟨u, hu, fun v hv hvu hvδ => not_le.1 fun hle => h (bd v) (bd_ne_zero hv)
        (by simpa [bd] using hu) (by simpa [bd] using hvu) ?_⟩
      have hQv := hbQ v hv hvδ
      exact ⟨_, ⟨(hyD _ hQv.1 hQv.2.1 hQv.2.2).1, hle⟩, hy _ hQv.1 hQv.2.1 hQv.2.2⟩
    · obtain rfl : z = 0 := hz0
      have : ε ≤ |(0 : EuclideanHalfSpace 2).1 1| := hz.2
      rw [show (0 : EuclideanHalfSpace 2).1 1 = 0 from rfl, abs_zero] at this
      linarith
  have hopp : ∀ c : ℝ, 0 < c → c < δ → f (-c) * f c < 0 := by
    intro c hc hcδ
    have hcabs : |c| < δ := by rwa [abs_of_pos hc]
    have hcabs' : |-c| < δ := by rwa [abs_neg]
    by_contra hle
    obtain ⟨e, he, hA, hAB⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ 0 < f (-(e * c)) * f (e * c) ∧
        |f (-(e * c))| ≤ |f (e * c)| := by
      have hpos : 0 < f (-c) * f c := lt_of_le_of_ne (not_lt.1 hle)
        (mul_ne_zero (hf0 _ (by linarith) hcabs') (hf0 _ hc.ne' hcabs)).symm
      rcases le_total |f (-c)| |f c| with h | h
      · exact ⟨1, Or.inl rfl, by simpa using hpos, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa [mul_comm] using hpos, by simpa using h⟩
    have heabs (v : ℝ) : |e * v| = |v| := by rcases he with rfl | rfl <;> simp
    have he0 (v : ℝ) (hv : v ≠ 0) : e * v ≠ 0 := by rcases he with rfl | rfl <;> simpa using hv
    obtain ⟨u, hu, hsm⟩ := hfs _ (abs_pos.2 (hf0 _ (neg_ne_zero.2 (he0 c hc.ne'))
      (by rwa [abs_neg, heabs])))
    set w := min (u / 2) c with hw
    have hw0 : 0 < w := lt_min (half_pos hu) hc
    have hwc : w ≤ c := min_le_right _ _
    have hfw := hsm (e * w) (he0 w hw0.ne')
      (by rw [heabs, abs_of_pos hw0]; linarith [min_le_left (u / 2) c])
      (by rw [heabs, abs_of_pos hw0]; linarith)
    have hcont : ContinuousOn (fun v => f (e * v)) (uIcc w c) := by
      rw [uIcc_of_le hwc]
      refine (hx 1).comp_continuousOn (hyc.comp (continuous_bd.comp (by fun_prop)).continuousOn
        fun v hv => hbQ _ (he0 v (hw0.trans_le hv.1).ne') ?_)
      rw [heabs, abs_of_pos (hw0.trans_le hv.1)]
      exact hv.2.trans_lt hcδ
    obtain ⟨v, hv, hv'⟩ := intermediate_value_uIcc hcont
      (show f (-(e * c)) ∈ uIcc (f (e * w)) (f (e * c)) by
        rw [mem_uIcc]
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_pos h1] at hfw hAB
          rw [abs_of_pos h2] at hAB
          exact Or.inl ⟨(le_abs_self _).trans hfw.le, hAB⟩
        · rw [abs_of_neg h1] at hfw hAB
          rw [abs_of_neg h2] at hAB
          exact Or.inr ⟨by linarith, by linarith [neg_abs_le (f (e * w))]⟩)
    rw [uIcc_of_le hwc] at hv
    have := hfi _ _ (he0 v (hw0.trans_le hv.1).ne') (neg_ne_zero.2 (he0 c hc.ne'))
      (by rw [heabs, abs_of_pos (hw0.trans_le hv.1)]; exact hv.2.trans_lt hcδ)
      (by rwa [abs_neg, heabs]) hv'
    have h3 : e * (v + c) = 0 := by linarith
    exact he0 (v + c) (by linarith [hw0.trans_le hv.1]) h3
  -- the curve is made small
  have hc : 0 < δ / 2 := half_pos hδ
  set c := δ / 2 with hcdef
  have hcδ : c < δ := half_lt_self hδ
  obtain ⟨hS, hSi, hSe⟩ := standardCurve_spec
  let g : ℝ → EuclideanHalfSpace 2 := fun t =>
    pt (c * (standardCurve t).1 0) (c * (standardCurve t).1 1)
      (mul_nonneg hc.le (standardCurve t).2)
  have hg : Continuous g := TwoPunctures.continuous_pt
    (continuous_const.mul ((hx 0).comp hS)) (continuous_const.mul ((hx 1).comp hS)) _
  have hgi : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (g t).1 0 := fun t ht => by
    simp only [g, pt_val_zero]
    exact mul_pos hc (hSi t ht)
  have hge (b : Bool) : g (endTime b) = bd (cond b c (-c)) := by
    refine ext_val ?_ ?_
    · simp [g, bd, (hSe b).1]
    · simp only [g, bd, pt_val_one, (hSe b).2]
      cases b <;> simp
  have hgQ : ∀ t ∈ Icc (0 : ℝ) 1, g t ∈ Q := fun t ht => by
    refine ⟨?_, ?_, ?_⟩
    · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
      · exact (hge false).trans_ne (bd_ne_zero (neg_ne_zero.2 hc.ne'))
      · exact (hge true).trans_ne (bd_ne_zero hc.ne')
      · exact ne_zero_of_val (Or.inl (hgi t h).ne')
    · simp only [g, pt_val_zero, arch_val_zero]
      rw [max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))]
      exact (mul_le_of_le_one_right hc.le (by nlinarith [ht.1, sq_nonneg t])).trans_lt hcδ
    · simp only [g, pt_val_one, arch_val_one, abs_mul, abs_of_pos hc]
      have : |2 * t - 1| ≤ 1 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      nlinarith
  have hgy : IsParallel (fun t => ψ (standardCurve t)) fun t => ψ₀ (y (g t)) :=
    (isParallel_comp hψ hS.continuousOn hg.continuousOn hSi (fun b => by
      rw [hge]
      refine ⟨(hSe b).1, by simp [bd], ?_⟩
      rw [(hSe b).2]
      cases b <;> simpa [bd] using hc) hgi).congr (fun _ _ => rfl)
      fun t ht => hy _ (hgQ t ht).1 (hgQ t ht).2.1 (hgQ t ht).2.2
  have hyg : ContinuousOn (fun t => y (g t)) (Icc 0 1) := hyc.comp hg.continuousOn hgQ
  have hygi : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (y (g t)).1 0 := fun t ht =>
    lt_of_le_of_ne (y (g t)).2 fun h =>
      (hgi t ht).ne' ((hy0 _ (hgQ t (Ioo_subset_Icc_self ht))).1 h.symm)
  have hyge (b : Bool) : (y (g (endTime b))).1 0 = 0 ∧
      (y (g (endTime b))).1 1 = f (cond b c (-c)) := by
    rw [hge]
    refine ⟨(hy0 _ (hbQ _ ?_ ?_)).2 (by simp [bd]), rfl⟩ <;> cases b <;>
      simp [hc.ne', abs_of_pos hc, hcδ]
  refine hgy.trans ?_
  rcases mul_neg_iff.1 (hopp c hc hcδ) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine IsParallel.of_turn (isParallel_comp hψ₀ hyg (c := fun t => standardCurve (1 - t))
      (hS.comp (by fun_prop)).continuousOn hygi (fun b => ?_) fun t ht =>
        hSi _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    have e : 1 - endTime b = endTime (!b) := by cases b <;> simp [endTime]
    rw [e, (hyge b).2, (hSe (!b)).2]
    refine ⟨(hyge b).1, (hSe (!b)).1, ?_⟩
    cases b <;> simpa
  · refine isParallel_comp hψ₀ hyg hS.continuousOn hygi (fun b => ?_) hSi
    rw [(hyge b).2, (hSe b).2]
    refine ⟨(hyge b).1, (hSe b).1, ?_⟩
    cases b <;> simpa

/-- The standard curve of a chart at a boundary puncture is a simple arc. -/
theorem isSimpleArc_standardCurve {ψ : EuclideanHalfSpace 2 → F} (hψ : IsCornerChart (𝓡∂ 2) ψ) :
    IsSimpleArc fun t => ψ (standardCurve t) := by
  refine ⟨(hψ.1.comp_continuous standardCurve_spec.1 fun t => arch_ne_zero t).continuousOn,
    fun s hs t ht e => ?_, fun t ht => (hψ.2.2 _ (arch_ne_zero t)).trans ?_⟩
  · have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : standardCurve t ∈ standardHalfDisc \ {0} :=
      ⟨arch_mem_standardHalfDisc ht, arch_ne_zero t⟩
    have e1 := congrArg Subtype.val
      (hψ.2.1.injective (a₁ := ⟨_, hD s hs⟩) (a₂ := ⟨_, hD t ht⟩) e)
    have e2 : 2 * s - 1 = 2 * t - 1 := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) e1
    linarith
  · rw [arch_val_zero, max_eq_left (mul_nonneg ht.1 (by linarith [ht.2])), mul_eq_zero, sub_eq_zero]
    exact or_congr Iff.rfl eq_comm

/-- Two simple arcs with the same points are homotopic with ends moving in the boundary. -/
theorem IsSimpleArc.isParallel_of_image_eq [T2Space F] {γ γ' : ℝ → F} (hγ : IsSimpleArc γ)
    (hγ' : IsSimpleArc γ') (h : γ '' Icc 0 1 = γ' '' Icc 0 1) : IsParallel γ γ' := by
  let e : I → F := fun t => γ' t
  have he : IsEmbedding e := (hγ'.continuousOn.domRestrict.isClosedEmbedding
    fun s t h => Subtype.ext (hγ'.injOn s.2 t.2 h)).isEmbedding
  have hm (t : I) : ∃ u : I, e u = γ t := by
    obtain ⟨u, hu, hut⟩ := h.le (mem_image_of_mem γ t.2)
    exact ⟨⟨u, hu⟩, hut⟩
  choose φ hφ using hm
  have hφc : Continuous φ := he.continuous_iff.2
    (hγ.continuousOn.domRestrict.congr fun t => (hφ t).symm)
  have hφb (t : I) (ht : t = 0 ∨ t = 1) : φ t = 0 ∨ φ t = 1 := by
    have h1 : e (φ t) ∈ (𝓡∂ 2).boundary F := by
      rw [hφ]
      exact (hγ.mem_boundary_iff t t.2).2 (ht.imp (congrArg Subtype.val) (congrArg Subtype.val))
    exact ((hγ'.mem_boundary_iff _ (φ t).2).1 h1).imp Subtype.ext Subtype.ext
  have hne : φ 0 ≠ φ 1 := fun h => zero_ne_one (hγ.injOn (by simp) (by simp)
    (show γ (0 : I) = γ (1 : I) by rw [← hφ, ← hφ, h]))
  obtain ⟨r, hr0, hr1⟩ : ∃ r : Bool, (φ 0 : ℝ) = (if r then 1 else 0) ∧
      (φ 1 : ℝ) = if r then 0 else 1 := by
    rcases hφb 0 (Or.inl rfl) with h0 | h0 <;> rcases hφb 1 (Or.inr rfl) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · exact ⟨false, by simp [h0], by simp [h1]⟩
    · exact ⟨true, by simp [h0], by simp [h1]⟩
    · exact absurd (h0.trans h1.symm) hne
  set p : ℝ → I := projIcc 0 1 zero_le_one with hp
  have hpc : Continuous p := continuous_projIcc
  have hpt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : p t = ⟨t, ht⟩ := projIcc_of_mem _ ht
  let K : ℝ × ℝ → ℝ := fun x =>
    (1 - (p x.1 : ℝ)) * φ (p x.2) + p x.1 * if r then 1 - (p x.2 : ℝ) else p x.2
  have hK : Continuous K := by
    refine Continuous.add (by fun_prop) (Continuous.mul (by fun_prop)
      (Continuous.if_const _ (by fun_prop) (by fun_prop)))
  have hKI (x : ℝ × ℝ) : K x ∈ Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) (φ (p x.2)).2 (IsParallel.turn_mem (p x.2).2)
      (by linarith [(p x.1).2.2]) (p x.1).2.1 (by ring)
  refine ⟨r, fun x => γ' (K x), hγ'.continuousOn.comp hK.continuousOn fun x _ => hKI x,
    fun t ht => ?_, fun t ht => congrArg γ' ?_, fun b s _ => (hγ'.mem_boundary_iff _ (hKI _)).2 ?_⟩
  · have : K (0, t) = φ ⟨t, ht⟩ := by simp [K, hp, projIcc_of_mem _ ht]
    exact (congrArg γ' this).trans (hφ ⟨t, ht⟩)
  · simp [K, hp, projIcc_of_mem _ ht]
  · cases b
    · have h0 : p (endTime false) = 0 := by simp [hp, endTime]
      simp only [K, h0, hr0]
      cases r <;> simp
    · have h1 : p (endTime true) = 1 := by simp [hp, endTime]
      simp only [K, h1, hr1]
      cases r <;> simp

/-- **Corner curves.**  A simple arc that is a corner curve at the puncture of a chart is homotopic
to the standard curve of this chart, the ends moving in the boundary. -/
theorem IsSimpleArc.isParallel_of_isCornerCurveAt [T2Space F] {γ : ℝ → F} (hγ : IsSimpleArc γ)
    {ψ₀ : EuclideanHalfSpace 2 → F} (hψ₀ : IsCornerChart (𝓡∂ 2) ψ₀)
    (h : IsCornerCurveAt (𝓡∂ 2) ψ₀ (γ '' Icc 0 1)) :
    IsParallel γ fun t => ψ₀ (standardCurve t) := by
  obtain ⟨ψ, hψ, hnear, himg⟩ := h
  refine (hγ.isParallel_of_image_eq (isSimpleArc_standardCurve hψ) ?_).trans
    (isParallel_of_eventually_mem hψ₀ hψ hnear)
  rw [← himg, TwoPunctures.cornerCurve_eq_image_arch, image_image]

end Published2.Links.StatedTangle
